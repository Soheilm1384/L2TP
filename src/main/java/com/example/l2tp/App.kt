package com.example.l2tp

import android.animation.ObjectAnimator
import android.animation.PropertyValuesHolder
import android.animation.ValueAnimator
import android.app.Activity
import android.content.Context
import android.content.Intent
import android.graphics.Canvas
import android.graphics.Paint
import android.graphics.Typeface
import android.graphics.drawable.GradientDrawable
import android.net.VpnService
import android.os.Bundle
import android.os.Handler
import android.os.Looper
import android.os.ParcelFileDescriptor
import android.text.InputType
import android.view.Gravity
import android.view.View
import android.widget.*
import java.io.*
import java.net.*
import java.nio.ByteBuffer
import java.security.MessageDigest
import javax.crypto.Cipher
import javax.crypto.spec.SecretKeySpec
import kotlin.concurrent.thread
import kotlin.random.Random


object Crypto {
    fun md4(m: ByteArray): ByteArray {
        val n = m.size; val pl = ((n + 8) / 64 + 1) * 64
        val b = ByteArray(pl); System.arraycopy(m, 0, b, 0, n); b[n] = 0x80.toByte()
        val bits = n.toLong() * 8
        for (i in 0..7) b[pl - 8 + i] = (bits ushr (8 * i)).toByte()
        var a0 = 0x67452301; var b0 = 0xefcdab89.toInt(); var c0 = 0x98badcfe.toInt(); var d0 = 0x10325476
        val x = IntArray(16)
        val s1 = intArrayOf(3, 7, 11, 19); val s2 = intArrayOf(3, 5, 9, 13); val s3 = intArrayOf(3, 9, 11, 15)
        val k3 = intArrayOf(0, 8, 4, 12, 2, 10, 6, 14, 1, 9, 5, 13, 3, 11, 7, 15)
        for (off in 0 until pl step 64) {
            for (i in 0..15) {
                val q = off + i * 4
                x[i] = (b[q].toInt() and 255) or ((b[q + 1].toInt() and 255) shl 8) or
                    ((b[q + 2].toInt() and 255) shl 16) or ((b[q + 3].toInt() and 255) shl 24)
            }
            var A = a0; var B = b0; var C = c0; var D = d0
            for (i in 0..47) {
                val j = i % 16; val k: Int; val f: Int; val s: Int; val c: Int
                when (i / 16) {
                    0 -> { k = j; f = (B and C) or (B.inv() and D); s = s1[j % 4]; c = 0 }
                    1 -> { k = (j % 4) * 4 + j / 4; f = (B and C) or (B and D) or (C and D); s = s2[j % 4]; c = 0x5a827999 }
                    else -> { k = k3[j]; f = B xor C xor D; s = s3[j % 4]; c = 0x6ed9eba1 }
                }
                val t = Integer.rotateLeft(A + f + x[k] + c, s)
                A = D; D = C; C = B; B = t
            }
            a0 += A; b0 += B; c0 += C; d0 += D
        }
        val r = ByteArray(16)
        intArrayOf(a0, b0, c0, d0).forEachIndexed { i, v -> for (j in 0..3) r[i * 4 + j] = (v ushr (8 * j)).toByte() }
        return r
    }

    private fun des(key7: ByteArray, data: ByteArray): ByteArray {
        var v = 0L
        for (i in 0..6) v = (v shl 8) or (key7[i].toLong() and 255)
        val k = ByteArray(8) { (((v ushr (49 - 7 * it)) and 0x7f).toInt() shl 1).toByte() }
        val c = Cipher.getInstance("DES/ECB/NoPadding")
        c.init(Cipher.ENCRYPT_MODE, SecretKeySpec(k, "DES"))
        return c.doFinal(data)
    }

    /** MS-CHAPv2 NT-Response (RFC 2759) */
    fun ntResponse(user: String, pass: String, authCh: ByteArray, peerCh: ByteArray): ByteArray {
        val ch = MessageDigest.getInstance("SHA-1").digest(peerCh + authCh + user.toByteArray()).copyOf(8)
        val h = md4(pass.toByteArray(Charsets.UTF_16LE)).copyOf(21)
        return des(h.copyOfRange(0, 7), ch) + des(h.copyOfRange(7, 14), ch) + des(h.copyOfRange(14, 21), ch)
    }
}

/** Plain L2TPv2 (no IPsec) + PPP (PAP / CHAP / MS-CHAPv2) over VpnService. */
class L2tpClient(
    private val svc: VpnService, private val host: String,
    private val user: String, private val pass: String, private val log: (String) -> Unit
) {
    private val sock by lazy { DatagramSocket() }
    private lateinit var dst: SocketAddress
    @Volatile private var alive = true
    @Volatile private var out: FileOutputStream? = null
    private var tun: ParcelFileDescriptor? = null
    private var locked = false
    private val tid = Random.nextInt(1, 65535); private val sid = Random.nextInt(1, 65535)
    private var peerTid = 0; private var peerSid = 0; private var ns = 0; private var nr = 0
    private var lastCtrl: ByteArray? = null
    private val rx = ByteArray(4096)
    private var lcpId = 0; private var ipcpId = 0
    private var lcpOur = false; private var lcpPeer = false; private var auth = 0 // 0 none,1 PAP,2 CHAP,3 MSCHAPv2
    private var authStarted = false; private var authDone = false
    private var ipcpOur = false; private var ipcpPeer = false; private var wantDns = true
    private var myIp = ByteArray(4); private var dns1 = ByteArray(4); private var dns2 = ByteArray(4)

    class Pkt(val ctrl: Boolean, val ns: Int, val body: ByteArray)

    private fun u16(b: ByteArray, o: Int) = ((b[o].toInt() and 255) shl 8) or (b[o + 1].toInt() and 255)
    private fun s2(v: Int) = byteArrayOf((v shr 8).toByte(), v.toByte())
    private fun i4(v: Int) = ByteBuffer.allocate(4).putInt(v).array()
    private fun avp(t: Int, v: ByteArray, m: Boolean = true) =
        s2((if (m) 0x8000 else 0) or (6 + v.size)) + s2(0) + s2(t) + v
    private fun send(b: ByteArray) { sock.send(DatagramPacket(b, b.size, dst)) }

    private fun ctrl(session: Int, vararg a: ByteArray) {
        val body = a.fold(ByteArray(0)) { x, y -> x + y }
        val p = s2(0xC802) + s2(12 + body.size) + s2(peerTid) + s2(session) + s2(ns) + s2(nr) + body
        if (body.isNotEmpty()) { ns = (ns + 1) and 0xFFFF; lastCtrl = p }
        send(p)
    }

    private fun recv(ms: Int): Pkt? {
        sock.soTimeout = ms
        val dp = DatagramPacket(rx, rx.size)
        try { sock.receive(dp) } catch (e: SocketTimeoutException) { return null }
        if (!locked) dst = dp.socketAddress
        val d = rx; val n = dp.length
        if (n < 8) return Pkt(false, 0, ByteArray(0))
        val f = u16(d, 0); var p = 2
        if (f and 0x4000 != 0) p += 2
        p += 4
        var pns = 0
        if (f and 0x0800 != 0) { pns = u16(d, p); p += 4 }
        if (f and 0x0200 != 0) p += 2 + u16(d, p)
        if (p > n) return Pkt(false, 0, ByteArray(0))
        return Pkt(f and 0x8000 != 0, pns, d.copyOfRange(p, n))
    }

    private fun avps(b: ByteArray): Map<Int, ByteArray> {
        val m = HashMap<Int, ByteArray>(); var i = 0
        while (i + 6 <= b.size) {
            val l = u16(b, i) and 0x3FF
            if (l < 6 || i + l > b.size) break
            m[u16(b, i + 4)] = b.copyOfRange(i + 6, i + l); i += l
        }
        return m
    }

    private fun handleCtrl(p: Pkt) {
        if (p.body.isEmpty()) return
        nr = (p.ns + 1) and 0xFFFF
        val t = u16(avps(p.body)[0] ?: return, 0)
        if (t == 6) ctrl(peerSid) else if (t == 4 || t == 14) throw IOException("سرور اتصال رو بست")
    }

    private fun expect(type: Int): Map<Int, ByteArray> {
        var tries = 0
        while (alive) {
            val p = recv(1500)
            if (p == null) { if (++tries > 5) throw IOException("سرور جواب نداد (پورت 1701 UDP؟)"); lastCtrl?.let { send(it) }; continue }
            if (!p.ctrl || p.body.isEmpty()) continue
            val a = avps(p.body); val t = u16(a[0] ?: continue, 0)
            if (t == type) { nr = (p.ns + 1) and 0xFFFF; return a }
            handleCtrl(p)
        }
        throw IOException("متوقف شد")
    }

    // ---------- PPP ----------
    private fun pkt(code: Int, id: Int, data: ByteArray) = byteArrayOf(code.toByte(), id.toByte()) + s2(4 + data.size) + data
    private fun sendPpp(proto: Int, data: ByteArray) =
        send(s2(2) + s2(peerTid) + s2(peerSid) + byteArrayOf(0xFF.toByte(), 3) + s2(proto) + data)

    private fun opts(o: ByteArray, f: (Int, ByteArray) -> Unit) {
        var i = 0
        while (i + 2 <= o.size) {
            val l = o[i + 1].toInt() and 255
            if (l < 2 || i + l > o.size) break
            f(o[i].toInt() and 255, o.copyOfRange(i + 2, i + l)); i += l
        }
    }

    private fun lcpReq() = sendPpp(0xC021, pkt(1, ++lcpId, ByteArray(0)))

    private fun ipcpReq() {
        var o = byteArrayOf(3, 6) + myIp
        if (wantDns) o += byteArrayOf(0x81.toByte(), 6) + dns1 + byteArrayOf(0x83.toByte(), 6) + dns2
        sendPpp(0x8021, pkt(1, ++ipcpId, o))
    }

    private fun authOk() { authDone = true; log("احراز هویت OK"); ipcpReq() }

    private fun handlePpp(b0: ByteArray) {
        var o = 0
        if (b0.size > 2 && b0[0] == 0xFF.toByte() && b0[1] == 3.toByte()) o = 2
        if (b0.size < o + 2) return
        var proto = b0[o].toInt() and 255
        if ((proto and 1) == 1) o += 1 else { proto = (proto shl 8) or (b0[o + 1].toInt() and 255); o += 2 }
        val d = b0.copyOfRange(o, b0.size)
        when (proto) {
            0x0021 -> out?.write(d)
            0xC021 -> lcp(d)
            0xC023, 0xC223 -> authPkt(proto, d)
            0x8021 -> ipcp(d)
            else -> sendPpp(0xC021, pkt(8, ++lcpId, s2(proto) + d.copyOf(minOf(d.size, 100)))) // reject CCP/MPPE etc.
        }
    }

    private fun lcp(d: ByteArray) {
        if (d.size < 4) return
        val code = d[0].toInt(); val id = d[1].toInt() and 255
        val o = d.copyOfRange(4, minOf(u16(d, 2), d.size))
        when (code) {
            1 -> {
                val rej = ByteArrayOutputStream(); val nak = ByteArrayOutputStream(); var a = auth
                var i = 0
                while (i + 2 <= o.size) {
                    val t = o[i].toInt() and 255; val l = o[i + 1].toInt() and 255
                    if (l < 2 || i + l > o.size) break
                    if (t == 3) {
                        val ap = if (l >= 4) u16(o, i + 2) else 0
                        val alg = if (l >= 5) (o[i + 4].toInt() and 255) else 0
                        if (ap == 0xC023) a = 1
                        else if (ap == 0xC223 && alg == 5) a = 2
                        else if (ap == 0xC223 && alg == 0x81) a = 3
                        else nak.write(byteArrayOf(3, 5, 0xC2.toByte(), 0x23, 0x81.toByte()))
                    } else if (t != 1 && t != 5) rej.write(o, i, l)
                    i += l
                }
                if (rej.size() > 0) sendPpp(0xC021, pkt(4, id, rej.toByteArray()))
                else if (nak.size() > 0) sendPpp(0xC021, pkt(3, id, nak.toByteArray()))
                else { auth = a; lcpPeer = true; sendPpp(0xC021, pkt(2, id, o)) }
            }
            2 -> lcpOur = true
            3, 4 -> lcpReq()
            9 -> sendPpp(0xC021, pkt(10, id, ByteArray(4) + (if (o.size > 4) o.copyOfRange(4, o.size) else ByteArray(0))))
            5 -> { sendPpp(0xC021, pkt(6, id, ByteArray(0))); throw IOException("سرور قطع کرد") }
            6 -> throw IOException("سرور قطع کرد")
        }
        if (lcpOur && lcpPeer && !authStarted) {
            authStarted = true
            when (auth) {
                0 -> { authDone = true; ipcpReq() }
                1 -> { val u = user.toByteArray(); val p = pass.toByteArray()
                    sendPpp(0xC023, pkt(1, 1, byteArrayOf(u.size.toByte()) + u + byteArrayOf(p.size.toByte()) + p)) }
            }
        }
    }

    private fun authPkt(proto: Int, d: ByteArray) {
        if (d.size < 5 && proto == 0xC223 && d.isNotEmpty() && d[0].toInt() == 1) return
        if (d.size < 4) return
        val code = d[0].toInt(); val id = d[1].toInt() and 255
        if (proto == 0xC023) {
            if (code == 2) authOk() else if (code == 3) throw IOException("یوزر یا پسورد اشتباهه")
            return
        }
        when (code) {
            1 -> {
                val vs = d[4].toInt() and 255; val ch = d.copyOfRange(5, 5 + vs)
                val resp: ByteArray
                if (auth == 3) {
                    val pc = Random.nextBytes(16)
                    val nt = Crypto.ntResponse(user.substringAfterLast('\\'), pass, ch, pc)
                    resp = pc + ByteArray(8) + nt + byteArrayOf(0)
                } else resp = MessageDigest.getInstance("MD5").digest(byteArrayOf(id.toByte()) + pass.toByteArray() + ch)
                sendPpp(0xC223, pkt(2, id, byteArrayOf(resp.size.toByte()) + resp + user.toByteArray()))
            }
            3 -> authOk()
            4 -> throw IOException("احراز هویت رد شد (یوزر/پسورد؟)")
        }
    }

    private fun setIp(t: Int, v: ByteArray) {
        if (v.size != 4) return
        if (t == 3) myIp = v
        if (t == 0x81) dns1 = v
        if (t == 0x83) dns2 = v
    }

    private fun ipcp(d: ByteArray) {
        if (d.size < 4) return
        val code = d[0].toInt(); val id = d[1].toInt() and 255
        val o = d.copyOfRange(4, minOf(u16(d, 2), d.size))
        when (code) {
            1 -> {
                val rej = ByteArrayOutputStream()
                opts(o) { t, v -> if (t != 3) rej.write(byteArrayOf(t.toByte(), (v.size + 2).toByte()) + v) }
                if (rej.size() > 0) sendPpp(0x8021, pkt(4, id, rej.toByteArray()))
                else { ipcpPeer = true; sendPpp(0x8021, pkt(2, id, o)) }
            }
            2 -> { opts(o) { t, v -> setIp(t, v) }; ipcpOur = true }
            3 -> { opts(o) { t, v -> setIp(t, v) }; ipcpReq() }
            4 -> { wantDns = false; ipcpReq() }
            5 -> throw IOException("سرور قطع کرد")
        }
    }

    // ---------- main ----------
    fun start() {
        try {
            L2tpVpnService.update(1)
            val addr = InetAddress.getByName(host)
            svc.protect(sock)
            dst = InetSocketAddress(addr, 1701)
            log("اتصال به $host ...")
            ctrl(0, avp(0, s2(1)), avp(2, s2(0x100)), avp(3, i4(3)), avp(7, "android".toByteArray(), false), avp(9, s2(tid)))
            peerTid = u16(expect(2)[9] ?: throw IOException("tunnel id نیومد"), 0)
            locked = true
            ctrl(0, avp(0, s2(3)))
            ctrl(0, avp(0, s2(10)), avp(14, s2(sid)), avp(15, i4(Random.nextInt(1, 100000))))
            peerSid = u16(expect(11)[14] ?: throw IOException("session id نیومد"), 0)
            ctrl(peerSid, avp(0, s2(12)), avp(24, i4(100_000_000)), avp(19, i4(1)))
            log("تونل L2TP برقراره، شروع PPP ...")

            lcpReq()
            val end = System.currentTimeMillis() + 30000
            while (alive && !(ipcpOur && ipcpPeer)) {
                if (System.currentTimeMillis() > end) throw IOException("مذاکره PPP تموم نشد")
                val p = recv(2000)
                if (p == null) { if (!lcpOur) lcpReq() else if (authDone && !ipcpOur) ipcpReq(); continue }
                if (p.ctrl) handleCtrl(p) else handlePpp(p.body)
            }
            if (!alive) return

            val ip = InetAddress.getByAddress(myIp).hostAddress
            val b = svc.Builder().setSession("L2TP").addAddress(ip!!, 32).addRoute("0.0.0.0", 0).setMtu(1400)
            var anyDns = false
            for (dn in listOf(dns1, dns2)) if (dn.any { it != 0.toByte() }) { b.addDnsServer(InetAddress.getByAddress(dn)); anyDns = true }
            if (!anyDns) b.addDnsServer("8.8.8.8")
            val t = b.establish() ?: throw IOException("ساخت TUN ناموفق بود")
            tun = t
            val inp = FileInputStream(t.fileDescriptor); out = FileOutputStream(t.fileDescriptor)
            log("وصل شد ✅  IP: $ip")
            L2tpVpnService.update(2, ip ?: "")
            thread {
                val buf = ByteArray(2000)
                try { while (alive) { val n = inp.read(buf); if (n > 0) sendPpp(0x0021, buf.copyOf(n)) } } catch (e: Exception) {}
            }
            var lastRx = System.currentTimeMillis()
            while (alive) {
                val p = recv(20000)
                if (p == null) {
                    if (System.currentTimeMillis() - lastRx > 90000) throw IOException("ارتباط با سرور قطع شد")
                    sendPpp(0xC021, pkt(9, ++lcpId, ByteArray(4))); continue
                }
                lastRx = System.currentTimeMillis()
                if (p.ctrl) handleCtrl(p) else handlePpp(p.body)
            }
        } catch (e: Exception) {
            if (alive) log("خطا: ${e.message}")
        } finally { stop(); L2tpVpnService.update(0); log("قطع شد") }
    }

    fun stop() {
        alive = false
        try { sock.close() } catch (e: Exception) {}
        try { tun?.close() } catch (e: Exception) {}
    }
}

class L2tpVpnService : VpnService() {
    companion object {
        @Volatile var log: ((String) -> Unit)? = null
        @Volatile var state: ((Int, String) -> Unit)? = null
        @Volatile var client: L2tpClient? = null
        @Volatile var cur = 0
        @Volatile var curInfo = ""
        @Volatile var since = 0L
        fun update(st: Int, info: String = "") {
            cur = st; curInfo = info
            if (st == 2) since = System.currentTimeMillis()
            state?.invoke(st, info)
        }
    }

    override fun onStartCommand(i: Intent?, f: Int, s: Int): Int {
        if (i == null || i.action == "STOP") { client?.stop(); stopSelf(); return START_NOT_STICKY }
        client?.stop()
        val c = L2tpClient(this, i.getStringExtra("h") ?: "", i.getStringExtra("u") ?: "", i.getStringExtra("p") ?: "") { log?.invoke(it) }
        client = c
        Thread { c.start(); stopSelf() }.start()
        return START_NOT_STICKY
    }

    override fun onRevoke() { client?.stop(); super.onRevoke() }
    override fun onDestroy() { client?.stop(); super.onDestroy() }
}

class PowerView(c: Context) : View(c) {
    private val p = Paint(Paint.ANTI_ALIAS_FLAG).apply {
        style = Paint.Style.STROKE; strokeCap = Paint.Cap.ROUND; color = 0xFFFFFFFF.toInt()
    }
    fun setColor(col: Int) {
        val d = GradientDrawable()
        d.shape = GradientDrawable.OVAL
        d.setColor(col)
        d.setStroke(10, 0x55FFFFFF)
        background = d
    }
    override fun onDraw(canvas: Canvas) {
        val w = width.toFloat(); val cx = w / 2f; val cy = height / 2f; val r = w * 0.2f
        p.strokeWidth = w * 0.05f
        canvas.drawArc(cx - r, cy - r, cx + r, cy + r, -60f, 300f, false, p)
        canvas.drawLine(cx, cy - r * 1.15f, cx, cy - r * 0.1f, p)
    }
}

class MainActivity : Activity() {
    private lateinit var power: PowerView
    private lateinit var status: TextView
    private lateinit var sub: TextView
    private lateinit var logTv: TextView
    private lateinit var h: EditText
    private lateinit var u: EditText
    private lateinit var p: EditText
    private var state = 0
    private var t0 = 0L
    private var ip = ""
    private var err = ""
    private val lines = ArrayList<String>()
    private val handler = Handler(Looper.getMainLooper())
    private var pulse: ObjectAnimator? = null
    private val tick = object : Runnable {
        override fun run() {
            if (state != 2) return
            val s = (System.currentTimeMillis() - t0) / 1000
            sub.text = "IP: " + ip + "  •  " + String.format("%02d:%02d:%02d", s / 3600, s % 3600 / 60, s % 60)
            handler.postDelayed(this, 1000)
        }
    }

    private fun dp(v: Int) = (v * resources.displayMetrics.density).toInt()
    private fun round(color: Int, r: Int): GradientDrawable {
        val d = GradientDrawable()
        d.setColor(color)
        d.cornerRadius = dp(r).toFloat()
        return d
    }

    override fun onCreate(b: Bundle?) {
        super.onCreate(b)
        window.statusBarColor = 0xFF0F172A.toInt()
        window.navigationBarColor = 0xFF0F172A.toInt()
        val sp = getSharedPreferences("c", MODE_PRIVATE)

        fun field(hint: String, k: String, kind: Int) = EditText(this).apply {
            this.hint = hint
            setText(sp.getString(k, ""))
            setSingleLine()
            inputType = kind
            gravity = Gravity.CENTER
            textSize = 16f
            setTextColor(0xFFF1F5F9.toInt())
            setHintTextColor(0xFF64748B.toInt())
            background = round(0xFF1E293B.toInt(), 14)
            setPadding(dp(16), dp(14), dp(16), dp(14))
        }
        fun tv(sz: Float, col: Int, bold: Boolean) = TextView(this).apply {
            textSize = sz
            setTextColor(col)
            gravity = Gravity.CENTER
            if (bold) setTypeface(typeface, Typeface.BOLD)
        }
        fun lp(top: Int) = LinearLayout.LayoutParams(-1, -2).apply { topMargin = dp(top) }

        h = field("آدرس سرور (IP یا دامنه)", "h", InputType.TYPE_CLASS_TEXT or InputType.TYPE_TEXT_VARIATION_URI)
        u = field("نام کاربری", "u", InputType.TYPE_CLASS_TEXT or InputType.TYPE_TEXT_FLAG_NO_SUGGESTIONS)
        p = field("رمز عبور", "p", InputType.TYPE_CLASS_TEXT or InputType.TYPE_TEXT_VARIATION_PASSWORD)

        val head = tv(20f, 0xFFF1F5F9.toInt(), true)
        head.text = "L2TP VPN"
        status = tv(24f, 0xFF94A3B8.toInt(), true)
        sub = tv(14f, 0xFF64748B.toInt(), false)
        power = PowerView(this)
        val pl = LinearLayout.LayoutParams(dp(180), dp(180))
        pl.gravity = Gravity.CENTER_HORIZONTAL
        pl.topMargin = dp(28)
        pl.bottomMargin = dp(20)
        power.layoutParams = pl
        power.setOnClickListener { onPower() }

        val toggle = tv(13f, 0xFF64748B.toInt(), false)
        toggle.text = "نمایش جزئیات"
        toggle.setPadding(0, dp(28), 0, dp(8))
        logTv = TextView(this)
        logTv.textSize = 11f
        logTv.setTextColor(0xFF94A3B8.toInt())
        logTv.visibility = View.GONE
        toggle.setOnClickListener {
            val show = logTv.visibility != View.VISIBLE
            logTv.visibility = if (show) View.VISIBLE else View.GONE
            toggle.text = if (show) "پنهان کردن جزئیات" else "نمایش جزئیات"
        }

        val col = LinearLayout(this)
        col.orientation = LinearLayout.VERTICAL
        col.setPadding(dp(24), dp(40), dp(24), dp(32))
        col.addView(head)
        col.addView(power)
        col.addView(status)
        col.addView(sub)
        col.addView(h, lp(34))
        col.addView(u, lp(10))
        col.addView(p, lp(10))
        col.addView(toggle)
        col.addView(logTv)

        val root = ScrollView(this)
        root.setBackgroundColor(0xFF0F172A.toInt())
        root.isFillViewport = true
        root.addView(col)
        setContentView(root)

        L2tpVpnService.log = { m -> runOnUiThread { addLog(m) } }
        L2tpVpnService.state = { st, info -> runOnUiThread { setState(st, info) } }
    }

    override fun onResume() {
        super.onResume()
        setState(L2tpVpnService.cur, L2tpVpnService.curInfo)
    }

    private fun addLog(m: String) {
        if (m.startsWith("خطا")) err = m
        lines.add(m)
        if (lines.size > 14) lines.removeAt(0)
        logTv.text = lines.joinToString("\n")
    }

    private fun setState(st: Int, info: String) {
        state = st
        handler.removeCallbacks(tick)
        pulse?.cancel()
        pulse = null
        power.scaleX = 1f
        power.scaleY = 1f
        if (st == 1) {
            err = ""
            status.text = "در حال اتصال..."
            sub.text = h.text.toString().trim()
            val a = ObjectAnimator.ofPropertyValuesHolder(
                power,
                PropertyValuesHolder.ofFloat("scaleX", 1f, 1.07f),
                PropertyValuesHolder.ofFloat("scaleY", 1f, 1.07f)
            )
            a.duration = 700
            a.repeatCount = ValueAnimator.INFINITE
            a.repeatMode = ValueAnimator.REVERSE
            a.start()
            pulse = a
        } else if (st == 2) {
            ip = info
            t0 = if (L2tpVpnService.since > 0) L2tpVpnService.since else System.currentTimeMillis()
            status.text = "وصل شد"
            tick.run()
        } else if (err.isEmpty()) {
            status.text = "قطع"
            sub.text = "برای اتصال دکمه رو بزن"
        } else {
            status.text = "اتصال ناموفق"
            sub.text = err.removePrefix("خطا:").trim()
        }
        val c: Int = if (st == 1) 0xFFF59E0B.toInt()
            else if (st == 2) 0xFF22C55E.toInt()
            else if (err.isEmpty()) 0xFF475569.toInt()
            else 0xFFEF4444.toInt()
        power.setColor(c)
        status.setTextColor(if (st == 0 && err.isEmpty()) 0xFF94A3B8.toInt() else c)
        for (e in listOf(h, u, p)) {
            e.isEnabled = st == 0
            e.alpha = if (st == 0) 1f else 0.5f
        }
    }

    private fun onPower() {
        if (state != 0) {
            startService(Intent(this, L2tpVpnService::class.java).setAction("STOP"))
            return
        }
        val host = h.text.toString().trim()
        if (host.isEmpty() || u.text.isEmpty() || p.text.isEmpty()) {
            Toast.makeText(this, "آدرس سرور، نام کاربری و رمز رو وارد کن", Toast.LENGTH_SHORT).show()
            return
        }
        getSharedPreferences("c", MODE_PRIVATE).edit()
            .putString("h", host).putString("u", u.text.toString()).putString("p", p.text.toString()).apply()
        val i = VpnService.prepare(this)
        if (i != null) startActivityForResult(i, 1) else connect()
    }

    override fun onActivityResult(r: Int, res: Int, d: Intent?) {
        if (r == 1 && res == RESULT_OK) connect()
    }

    private fun connect() {
        startService(Intent(this, L2tpVpnService::class.java)
            .putExtra("h", h.text.toString().trim())
            .putExtra("u", u.text.toString())
            .putExtra("p", p.text.toString()))
    }
}
