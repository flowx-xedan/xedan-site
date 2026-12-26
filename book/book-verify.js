/* تحقق رابط الحجز. ملف محلي جنب الصفحة. مفيش أي عرض لمحتوى الرابط قبل ما يرجّع ok.
   الرابط بعد #:  V1 L2 W9 | K1 S5 E3 | D(L حرف) | G86 | C4 */
var BookVerify = (function () {
  'use strict';
  var A62 = '0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz';
  var EPOCH = Date.UTC(2026, 0, 1), DAY = 86400000;
  var HEAD = 12, X = 9, SIG = 86, CRC = 4;

  // المفاتيح العامة: حرف المفتاح -> النقطة غير المضغوطة (65 بايت) base64. مفتاح جديد = سطر زيادة، والقديم يفضل.
  var KEYS = { A: 'BEOTexOuJaFKmF6uAd10Q4u/uNdeprCg0hTU21HwlJkOobw4hSDs7fHe8WCFgdUizwEzGGxrnikHfxIfZregzj4=' };

  function num(s) { var n = 0; for (var i = 0; i < s.length; i++) n = n * 62 + A62.indexOf(s[i]); return n; }

  // base62 -> بايتات بطول ثابت، من غير BigInt (متصفحات قديمة). null لو الرقم أكبر من الطول.
  function bytes62(s, len) {
    var out = new Uint8Array(len);
    for (var i = 0; i < s.length; i++) {
      var c = A62.indexOf(s[i]);
      if (c < 0) return null;
      for (var j = len - 1; j >= 0; j--) { c += out[j] * 62; out[j] = c & 255; c >>= 8; }
      if (c) return null;
    }
    return out;
  }

  // CRC-32 العادي (بتاع zip) على حروف ASCII، والناتج % 62^4 في 4 حروف.
  function crc62(s) {
    var c = 0xffffffff;
    for (var i = 0; i < s.length; i++) {
      c ^= s.charCodeAt(i);
      for (var k = 0; k < 8; k++) c = (c >>> 1) ^ (c & 1 ? 0xedb88320 : 0);
    }
    var v = ((c ^ 0xffffffff) >>> 0) % 14776336, r = '';
    for (var n = 0; n < 4; n++) { r = A62[v % 62] + r; v = Math.floor(v / 62); }
    return r;
  }

  // القطع والتلف. ده مش أمان: أي حد يقدر يحسب CRC.
  function parse(hash) {
    var s = /^[0-9A-Za-z]*/.exec(String(hash).replace(/^#/, ''))[0];
    if (!s) return { err: 'empty' };
    if (s[0] !== '1') return { err: 'version' };
    if (s.length < HEAD + X) return { err: 'cut' };
    var L = num(s.substr(1, 2)), total = HEAD + X + L + SIG + CRC;
    if (s.length < total) return { err: 'cut' };
    s = s.slice(0, total); // أي زيادة بعد كده بتتجاهل
    if (crc62(s.slice(0, -CRC)) !== s.slice(-CRC)) return { err: 'damaged' };
    var x = s.substr(HEAD, X), d = s.substr(HEAD + X, L);
    return { head: s.slice(0, HEAD), x: x, kid: x[0], shop: x.substr(1, 5), exp: num(x.slice(6)),
      data: d, sig: s.substr(HEAD + X + L, SIG), phone: String(num(s.substr(3, 9))) };
  }

  function b64(s) { return Uint8Array.from(atob(s), function (c) { return c.charCodeAt(0); }); }
  function utf8(s) { return Uint8Array.from(s, function (c) { return c.charCodeAt(0); }); } // ASCII بس
  function hex(b) { return Array.prototype.map.call(new Uint8Array(b), function (x) { return ('0' + x.toString(16)).slice(-2); }).join(''); }

  // قايمة الحظر + وقت السيرفر. فشل النت = آخر نسخة محفوظة، ولو مفيش = قايمة فاضية (الصفحة بتفتح).
  function loadRevoked(url) {
    var LS = 'flowx-book-revoked';
    function norm(j) {
      return { shops: Array.isArray(j && j.shops) ? j.shops : [], links: Array.isArray(j && j.links) ? j.links : [] };
    }
    var ac = typeof AbortController === 'function' ? new AbortController() : null;
    var o1 = { cache: 'no-cache', credentials: 'omit' };
    if (ac) o1.signal = ac.signal;
    var net = fetch(url, o1).then(function (r) {
      if (!r.ok) throw new Error('http');
      var now = Date.parse(r.headers.get('Date') || '');
      return r.json().then(function (j) {
        try { localStorage.setItem(LS, JSON.stringify(j)); } catch (e) {}
        var o = norm(j); o.now = now || Date.now(); return o;
      });
    });
    var late = new Promise(function (_, no) { setTimeout(function () { no(new Error('timeout')); if (ac) ac.abort(); }, 4000); });
    return Promise.race([net, late]).catch(function () {
      var j = null;
      try { j = JSON.parse(localStorage.getItem(LS)); } catch (e) {}
      var o = norm(j); o.now = Date.now(); return o;
    });
  }

  // بيرجّع {ok:true, phone, data, shop} أو {ok:false, err}
  async function verify(hash, opt) {
    opt = opt || {};
    var p = parse(hash);
    if (p.err) return { ok: false, err: p.err };
    if (!window.isSecureContext || !window.crypto || !crypto.subtle) return { ok: false, err: 'unsupported' };
    var keys = opt.keys || KEYS;
    if (!Object.prototype.hasOwnProperty.call(keys, p.kid)) return { ok: false, err: 'unsigned' };
    var revoked = loadRevoked(opt.revokedUrl || 'revoked.json');
    var digest, good;
    try {
      var key = await crypto.subtle.importKey('raw', b64(keys[p.kid]), { name: 'ECDSA', namedCurve: 'P-256' }, false, ['verify']);
      digest = hex(await crypto.subtle.digest('SHA-256', utf8(p.head + p.data)));
      var sig = bytes62(p.sig, 64);
      good = !!sig && await crypto.subtle.verify({ name: 'ECDSA', hash: 'SHA-256' }, key, sig,
        utf8('flowx-book-v1\n' + p.x + '\n' + digest));
    } catch (e) { return { ok: false, err: 'unsupported' }; }
    if (good !== true) return { ok: false, err: 'unsigned' };
    var r = await revoked;
    if (r.shops.indexOf(p.shop) >= 0 || r.links.indexOf(digest) >= 0) return { ok: false, err: 'revoked' };
    if (p.exp && Math.floor((r.now - EPOCH) / DAY) > p.exp) return { ok: false, err: 'expired' };
    return { ok: true, phone: p.phone, data: p.data, shop: p.shop };
  }

  var MSG = {
    empty: 'افتح رابط الحجز اللي المحل بعتهولك.',
    version: 'الرابط ده مش مفهوم. حدّث الصفحة، ولو فضل كده اطلب من المحل رابط جديد.',
    cut: 'الرابط ناقص. ارجع لمحادثة المحل واطلب منه يبعته تاني.',
    damaged: 'الرابط تالف. ارجع لمحادثة المحل واطلب منه يبعته تاني.',
    unsigned: 'الرابط مش صادر من محل مرخّص من XEDAN.',
    revoked: 'الرابط ده اتوقف ومابقاش شغال.',
    expired: 'الرابط ده انتهى. اطلب من المحل رابط جديد.',
    unsupported: 'المتصفح ده مش بيقدر يتأكد من الرابط. انسخ الرابط وافتحه من Chrome أو Safari بعد تحديثه.'
  };
  return { verify: verify, parse: parse, crc62: crc62, MSG: MSG };
})();
