/* صفحة حجز FlowX (رابط الإصدار 1، موقّع من XEDAN). كل بيانات المحل جوه الرابط بعد #.
   الترتيب: book-verify.js (الطول ← CRC ← التوقيع ← الحظر/الانتهاء) وبعدها بس فك الضغط والعرض.
   الطلب الوحيد: revoked.json و rules.json من نفس الدومين. أي نص من الرابط بيتعرض بـ textContent بس. */
(function (root) {
  'use strict';
  var BLOCK = 32;
  var EPOCH = 18262; /* 2020-01-01 بالأيام من 1970 (تاريخ النشر والإجازات) */
  var DAYS = ['الأحد', 'الاتنين', 'التلات', 'الأربع', 'الخميس', 'الجمعة', 'السبت'];
  var ABC = '0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz';
  var MAPS = ['https://maps.app.goo.gl/', 'https://goo.gl/maps/', 'https://www.google.com/maps', 'https://maps.google.com/', 'https://google.com/maps', 'https://www.google.com.eg/maps'];
  var MAX = { shop: 40, name: 30, question: 60, street: 50 };
  var REJECTED = 'الرابط ده مش مقبول.';
  var LIVES = [0, 7, 14, 30]; /* مدة صلاحية الرابط بالأيام (0 = من غير انتهاء) */
  var COLORS = 8; /* .c0..c7 في book.css */

  function fflate() { return root.fflate; }
  function lists() { return root.BL_LISTS_V1; }
  function allServices() { return lists().activities.reduce(function (a, x) { return a.concat(x.services); }, []).concat((lists().extra || []).map(function (e) { return e.name; })); }

  /* ---------- base62 (كتل 32 بايت) ---------- */
  function blockChars(n) { return Math.ceil(n * 8 / Math.log2(62)); }
  function chars(bytes) { return Math.floor(bytes / BLOCK) * blockChars(BLOCK) + blockChars(bytes % BLOCK); }
  function fixed(v, width) { var s = ''; for (var i = 0; i < width; i++) { s = ABC.charAt(v % 62) + s; v = Math.floor(v / 62); } return s; }
  function bytesFor(len) {
    var full = Math.floor(len / blockChars(BLOCK)), rest = len % blockChars(BLOCK);
    for (var r = 0; r < BLOCK; r++) if (blockChars(r) === rest) return full * BLOCK + r;
    return null;
  }
  function encode62(data) {
    var out = '';
    for (var o = 0; o < data.length; o += BLOCK) {
      var num = Array.prototype.slice.call(data, o, o + BLOCK), n = num.length, w = blockChars(n), s = '';
      for (var i = 0; i < w; i++) {
        var rem = 0;
        for (var j = 0; j < n; j++) { var cur = rem * 256 + num[j]; num[j] = Math.floor(cur / 62); rem = cur % 62; }
        s = ABC.charAt(rem) + s;
      }
      out += s;
    }
    return out;
  }
  function decode62(s, bytes) {
    if (s.length !== chars(bytes)) return null;
    var out = [], p = 0;
    for (var o = 0; o < bytes; o += BLOCK) {
      var n = Math.min(BLOCK, bytes - o), w = blockChars(n), num = [];
      for (var z = 0; z < n; z++) num.push(0);
      for (var i = 0; i < w; i++) {
        var carry = ABC.indexOf(s.charAt(p++));
        if (carry < 0) return null;
        for (var j = n - 1; j >= 0; j--) { var cur = num[j] * 62 + carry; num[j] = cur & 255; carry = Math.floor(cur / 256); }
        if (carry) return null;
      }
      out = out.concat(num);
    }
    return Uint8Array.from(out);
  }

  /* ---------- الحروف ---------- */
  function varPush(a, v) { while (v >= 128) { a.push((v % 128) | 128); v = Math.floor(v / 128); } a.push(v); }
  function encodeChars(s) {
    var out = [];
    for (var ch of s) {
      var r = ch.codePointAt(0);
      if (r < 128) out.push(r);
      else if (r >= 0x600 && r <= 0x67E) out.push(0x80 + r - 0x600);
      else { out.push(255); varPush(out, r); }
    }
    return out;
  }
  function Reader(b) { this.b = b; this.i = 0; }
  Reader.prototype.u8 = function () { if (this.i >= this.b.length) throw new Error('short'); return this.b[this.i++]; };
  Reader.prototype.u16 = function () { var a = this.u8(); return a * 256 + this.u8(); };
  Reader.prototype.vint = function () { var v = 0, m = 1; for (var k = 0; k < 6; k++) { var x = this.u8(); v += (x % 128) * m; if (x < 128) return v; m *= 128; } throw new Error('int'); };
  Reader.prototype.money = function () { var v = this.vint(); return v % 2 === 0 ? (v / 2) * 100 : (v - 1) / 2; };
  Reader.prototype.str = function () {
    var n = this.vint(), end = this.i + n, s = '';
    if (end > this.b.length) throw new Error('short');
    while (this.i < end) {
      var x = this.b[this.i++];
      if (x < 128) s += String.fromCharCode(x);
      else if (x < 255) s += String.fromCharCode(0x600 + x - 128);
      else { var r = this.vint(); s += String.fromCodePoint(r); }
    }
    return s;
  };
  Reader.prototype.list = function (fn) { var n = this.vint(), a = []; if (n > 2000) throw new Error('count'); for (var i = 0; i < n; i++) a.push(fn(this)); return a; };

  /* ---------- فك البيانات (بعد ما التوقيع يتأكد) ---------- */
  function mapRestOk(i, rest) {
    var low = rest.toLowerCase();
    if (!/^[A-Za-z0-9._~%!$&'()*+,;=:@\/?-]*$/.test(rest) || low.indexOf('..') >= 0 || low.indexOf('%2e') >= 0) return false;
    if (i === 0 || i === 1) return rest !== '';
    if (i === 3) return rest.charAt(0) === '?' || rest.indexOf('maps') === 0;
    return rest === '' || rest.charAt(0) === '/' || rest.charAt(0) === '?';
  }
  function pick(list, ref) { if (ref < 1 || ref > list.length) throw new Error('list'); return list[ref - 1]; }

  function parsePayload(bytes, phone) {
    var r = new Reader(bytes), m = {}, services = allServices();
    m.mode = r.u8(); m.published = r.u16();
    m.life = r.vint();
    if (LIVES.indexOf(m.life) < 0) throw new Error('life');
    m.linkId = [r.u8(), r.u8(), r.u8()]; m.phone = phone;
    m.shop = r.str(); m.label = r.u8();
    var mask = r.u8(); m.hours = [];
    for (var d = 0; d < 7; d++) m.hours.push((mask >> d) & 1 ? [r.vint(), r.vint()] : null);
    m.holidays = r.list(function (x) { return x.u16(); });
    m.step = r.vint(); m.lead = r.vint(); m.maxDays = r.vint();
    m.providers = r.list(function (x) { return x.str(); });
    m.services = r.list(function (x) {
      var ref = x.vint(), name = ref === 0 ? x.str() : pick(services, ref);
      return { r: ref, n: name, d: x.vint(), p: x.money(), m: x.vint() };
    });
    m.questions = r.list(function (x) {
      var v = x.vint(), ref = Math.floor(v / 2);
      return { ref: ref, r: v % 2 === 1, q: ref === 0 ? x.str() : pick(lists().questions, ref) };
    });
    m.policyMask = r.u8();
    if (m.policyMask >> lists().policy.length) throw new Error('policy');
    m.pay = r.u8();
    if (m.pay >= lists().pay.length) throw new Error('pay');
    m.payVal = m.pay === 1 || m.pay === 2 ? r.vint() : 0;
    if ((m.pay === 1 || m.pay === 2) && (m.payVal < 1 || (m.pay === 2 && m.payVal > 100))) throw new Error('payVal');
    m.gov = r.u8(); m.area = m.gov ? r.u8() : 0;
    if (m.gov) { var g = pick(lists().govs, m.gov); if (m.area) pick(g.areas, m.area); }
    m.street = r.str();
    var mp = r.u8(); m.map = '';
    if (mp) { var rest = r.str(); if (mp > MAPS.length || !mapRestOk(mp - 1, rest)) throw new Error('map'); m.map = MAPS[mp - 1] + rest; }
    m.color = 0; /* خانة اختيارية في الآخر */
    if (r.i < bytes.length) { m.color = r.u8(); if (m.color < 1 || m.color >= COLORS) throw new Error('color'); }
    if (r.i !== bytes.length || m.step < 1) throw new Error('extra');
    return m;
  }

  /* data = حروف D من الرابط. بيرمي لو مش مفهومة. */
  function decodeData(data, phone) {
    var n = bytesFor(data.length);
    var comp = n === null ? null : decode62(data, n);
    if (!comp) throw new Error('b62');
    var raw = fflate().inflateSync(comp, { dictionary: Uint8Array.from(encodeChars(root.BL_DICT_V1)) });
    return parsePayload(raw, phone);
  }

  function labelText(m) { return m.label ? (lists().labels[m.label - 1] || '') : ''; }
  function policyText(m) {
    if (!m.pay && !m.policyMask) return '';
    /* [fix104c بند 7] العربون الثابت بيقف عند الإجمالي، والجملة بتقول كده (القوايم المتجمّدة زي ما هي) */
    var pay = lists().pay[m.pay];
    if (m.pay === 1) pay = pay.replace('{x} ج.م', '{x} ج.م (أو إجمالي الحجز لو أقل)');
    var out = [pay.split('{x}').join(String(m.payVal))];
    lists().policy.forEach(function (p, i) { if ((m.policyMask >> i) & 1) out.push(p.text); });
    return out.join(' ');
  }
  /* المطلوب دفعه مقدّمًا بالقروش (أعداد صحيحة بس). null = المحل هو اللي يحدده (خدمة من غير سعر).
     النسبة بتتقرّب لفوق لأقرب جنيه، وما بتزيدش عن الإجمالي. */
  function due(m, picked) {
    if (!m.pay || !picked.length) return 0;
    var total = totals(m, picked).price, unpriced = unpricedCount(m, picked) > 0;
    /* [fix104b بند 3] العربون الثابت مايزيدش عن الإجمالي (لو الإجمالي كامل، يعني مفيش خدمة سعرها عند المحل) */
    if (m.pay === 1) return unpriced ? m.payVal * 100 : Math.min(total, m.payVal * 100);
    if (unpriced) return null;
    if (m.pay === 3) return total;
    var x = total * m.payVal; /* قروش × 100 */
    var pounds = Math.floor(x / 10000) + (x % 10000 ? 1 : 0);
    return Math.min(total, pounds * 100);
  }
  function dueText(m, picked) {
    if (!m.pay || !picked.length) return '';
    var d = due(m, picked);
    return 'المطلوب دفعه: ' + (d === null ? 'المحل هيحدده' : money(d) + ' ج.م');
  }
  /* النشاط (للأيقونة) من أرقام الخدمات الجاهزة: الأكتر تكرارًا. -1 = مفيش */
  function activityOf(m) {
    var count = [], best = -1;
    m.services.forEach(function (s) {
      if (!s.r) return;
      var i = 0, from = s.r - 1, a = lists().activities;
      while (i < a.length && from >= a[i].services.length) { from -= a[i].services.length; i++; }
      if (i === a.length) { var e = (lists().extra || [])[from]; if (!e) return; i = e.activity; }
      count[i] = (count[i] || 0) + 1;
      if (best < 0 || count[i] > count[best]) best = i;
    });
    return best;
  }
  function addressText(m) {
    var g = m.gov ? lists().govs[m.gov - 1] : null;
    return [m.street, g && m.area ? g.areas[m.area - 1] : '', g ? g.name : ''].filter(Boolean).join('، ');
  }

  /* ---------- فلتر النصوص الحرة (نفس منطق BlFilter في التطبيق، ونفس ملف الاختبارات) ---------- */
  var HIDDEN = /[\u064B-\u065F\u0670\u0640\u200B-\u200F\u202A-\u202E\u2060-\u2069\uFEFF]/g;
  var ODD = /[\u0370-\u052F\uFB50-\uFDFF\uFE70-\uFEFC\uFF01-\uFF5E\u{1D400}-\u{1D7FF}]/u;
  function normalize(s) {
    return String(s).toLowerCase().replace(HIDDEN, '')
      .replace(/[\u0660-\u0669]/g, function (d) { return String(d.charCodeAt(0) - 0x660); })
      .replace(/[\u06F0-\u06F9]/g, function (d) { return String(d.charCodeAt(0) - 0x6F0); })
      .replace(/[\u0623\u0625\u0622\u0671]/g, '\u0627').replace(/[\u0649\u06CC\u0626]/g, '\u064A')
      .replace(/\u0629/g, '\u0647').replace(/\u0624/g, '\u0648').replace(/\u06A9/g, '\u0643');
  }
  function tokens(n) {
    var out = [], run = '';
    n.split(/[^a-z0-9\u0621-\u064A]+/).forEach(function (raw) {
      if (!raw) return;
      var t = raw.replace(/(.)\1{2,}/g, '$1');
      if (t.length === 1) { run += t; return; }
      if (run) out.push(run);
      run = '';
      out.push(t);
    });
    if (run) out.push(run);
    return out;
  }
  function forms(t) {
    var out = [t];
    ['وال', 'ال', 'و'].forEach(function (p) { if (t.indexOf(p) === 0 && t.length - p.length >= 2) out.push(t.slice(p.length)); });
    return out;
  }
  /* null = مقبول، وإلا السبب. words = من rules.json؛ الروابط والتليفونات مبنية هنا دايمًا. */
  function filter(text, words) {
    if (ODD.test(text)) return 'حروف غريبة';
    var n = normalize(text);
    if (/https?:|www\.|:\/\//.test(n) || /[a-z0-9\-]\s*(\.|\(dot\)|\[dot\]| dot )\s*(com|net|org|info|xyz|online|site|shop|store|link|top|app|me|io|co|eg|ly|gl|tv|cc|ru|cn|tk)(?![a-z0-9])/.test(n) || /دوت\s*(كوم|نت)/.test(n) || /@[a-z0-9_.]{3,}/.test(n)) return 'فيه رابط';
    if (/\d{7,}/.test(n.replace(/(\d)[\s\-._()\/+*،,]+(?=\d)/g, '$1'))) return 'فيه رقم تليفون';
    var t = tokens(n);
    for (var k = 0; k < (words || []).length; k++) {
      var parts = tokens(normalize(words[k]));
      if (!parts.length) continue;
      for (var i = 0; i + parts.length <= t.length; i++) {
        if (parts.every(function (p, j) { return forms(t[i + j]).indexOf(p) >= 0; })) return 'فيه كلمة مش مقبولة';
      }
    }
    return null;
  }
  /* true = الرابط فيه نص مرفوض أو أطول من الحد: الصفحة ترفضه كله */
  function rejected(m, words) {
    var all = [[m.shop, MAX.shop], [m.street, MAX.street]];
    m.services.forEach(function (s) { if (!s.r) all.push([s.n, MAX.name]); });
    m.providers.forEach(function (p) { all.push([p, MAX.name]); });
    m.questions.forEach(function (q) { if (!q.ref) all.push([q.q, MAX.question]); });
    return all.some(function (x) { return Array.from(x[0]).length > x[1] || filter(x[0], words) !== null; });
  }

  /* ---------- الأوقات ---------- */
  function dayNum(date) { return Date.UTC(date.getFullYear(), date.getMonth(), date.getDate()) / 864e5 - EPOCH; }
  function dayKey(n) { return new Date((n + EPOCH) * 864e5).toISOString().slice(0, 10); }
  function weekday(n) { return (n + 3) % 7; }
  function hm(m) { return ('0' + Math.floor(m / 60)).slice(-2) + ':' + ('0' + m % 60).slice(-2); }
  /* المواعيد المتاحة في يوم: من الفتح بالخطوة، الحجز كله يخلص قبل القفل، وبعد المهلة */
  function times(m, day, dur, now) {
    var h = m.hours[weekday(day)];
    if (!h || m.holidays.indexOf(day) >= 0 || dur <= 0) return [];
    var today = dayNum(now);
    if (day < today || day > today + m.maxDays) return [];
    var earliest = today * 1440 + now.getHours() * 60 + now.getMinutes() + m.lead * 60;
    var out = [];
    for (var s = h[0]; s + dur <= h[1] && s < 1440; s += m.step) if (day * 1440 + s >= earliest) out.push(s);
    return out;
  }
  function days(m, dur, now) {
    var today = dayNum(now), out = [];
    for (var d = today; d <= today + Math.min(m.maxDays, 365); d++) if (times(m, d, dur, now).length) out.push(d);
    return out;
  }
  /* مقدمي الخدمة اللي بيقدموا كل الخدمات المختارة (أرقامهم) */
  function providersFor(m, picked) {
    var out = [];
    for (var i = 0; i < m.providers.length; i++) {
      if (picked.every(function (s) { var mask = m.services[s].m; return !mask || Math.floor(mask / Math.pow(2, i)) % 2 === 1; })) out.push(i);
    }
    return out;
  }
  function totals(m, picked) {
    var t = { dur: 0, price: 0 };
    picked.forEach(function (i) { t.dur += m.services[i].d; t.price += m.services[i].p; });
    return t;
  }
  function money(p) { return (p / 100).toFixed(p % 100 ? 2 : 0); }
  /* [fix104b بند 4] الخدمة من غير سعر مش «0 ج.م» */
  var AT_SHOP = 'السعر عند المحل', NOT_ALL = 'غير شامل خدمات سعرها عند المحل';
  function unpricedCount(m, picked) { return picked.filter(function (i) { return m.services[i].p <= 0; }).length; }
  function priceText(p) { return p > 0 ? money(p) + ' ج.م' : AT_SHOP; }
  function totalText(m, picked, t) { return picked.length && unpricedCount(m, picked) === picked.length ? AT_SHOP : money(t.price) + ' ج.م'; }
  function totalNote(m, picked) { var n = unpricedCount(m, picked); return n && n < picked.length ? NOT_ALL : ''; }

  /* ---------- كود الطلب #FLB2- ---------- */
  function writeCode(c) {
    var b = [1].concat(c.linkId, [c.mode]);
    var str = function (s) { var x = encodeChars(s || ''); varPush(b, x.length); b = b.concat(x); };
    var u16 = function (v) { b.push((v >> 8) & 255, v & 255); };
    str(c.name); str(c.phone); str(c.phone2);
    u16(c.day); u16(c.time); u16(c.dur);
    varPush(b, c.price % 100 === 0 ? (c.price / 100) * 2 : c.price * 2 + 1);
    varPush(b, c.services.length); c.services.forEach(str);
    str(c.provider); u16(c.altDay || 0); u16(c.altTime || 0);
    str(c.extraLabel); str(c.extra);
    varPush(b, c.answers.length); c.answers.forEach(function (a) { str(a[0]); str(a[1]); });
    var z = fflate().deflateSync(Uint8Array.from(b), { level: 9 });
    var body = fixed(z.length, 2) + encode62(z);
    return '#FLB2-' + body + root.BookVerify.crc62(body); /* نفس CRC الرابط */
  }

  function extraLabel(m) { return m.mode === 3 ? 'العنوان / المنطقة' : m.mode === 4 ? labelText(m) : ''; }

  /* c = {picked:[], provider:-1, day, time, altDay, altTime, extra, answers:[نص لكل سؤال], name, phone, phone2} */
  function order(m, c) {
    var t = totals(m, c.picked);
    var names = c.picked.map(function (i) { return m.services[i].n; });
    var provider = c.provider >= 0 ? m.providers[c.provider] : '';
    var answers = [];
    m.questions.forEach(function (q, i) { var a = (c.answers[i] || '').trim(); if (a) answers.push([q.q, a]); });
    var when = function (d, s) { return DAYS[weekday(d)] + ' ' + dayKey(d) + ' الساعة ' + hm(s); };
    var lines = ['طلب حجز من ' + m.shop, 'الخدمات: ' + names.join(' + '), 'المدة ' + t.dur + ' دقيقة، الإجمالي ' + totalText(m, c.picked, t) + (totalNote(m, c.picked) ? ' (' + NOT_ALL + ')' : '')]; // [fix104b بند 4]
    if (m.providers.length) lines.push((m.mode === 2 ? 'المكان: ' : 'مع: ') + (provider || 'أي حد'));
    if (m.pay) lines.push(dueText(m, c.picked));
    lines.push('اليوم: ' + when(c.day, c.time));
    if (c.altDay) lines.push('ميعاد بديل: ' + when(c.altDay, c.altTime));
    if (extraLabel(m)) lines.push(extraLabel(m) + ': ' + c.extra);
    answers.forEach(function (a) { lines.push(a[0] + ' ' + a[1]); });
    lines.push('الاسم: ' + c.name, 'التليفون: ' + c.phone + (c.phone2 ? ' / ' + c.phone2 : ''));
    if (m.pay || m.policyMask) lines.push('موافق على سياسة المحل');
    var code = writeCode({
      linkId: m.linkId, mode: m.mode, name: c.name, phone: c.phone, phone2: c.phone2, day: c.day, time: c.time, dur: Math.min(t.dur, 1440), price: t.price,
      services: names, provider: provider, altDay: c.altDay, altTime: c.altTime, extraLabel: extraLabel(m), extra: c.extra, answers: answers
    });
    lines.push('', code);
    return { text: lines.join('\n'), code: code, url: 'https://wa.me/' + m.phone + '?text=' + encodeURIComponent(lines.join('\n')) };
  }

  function latinDigits(s) { return s.replace(/[٠-٩]/g, function (d) { return d.charCodeAt(0) - 0x660; }).replace(/[۰-۹]/g, function (d) { return d.charCodeAt(0) - 0x6F0; }); }
  function phoneOk(s) { var d = latinDigits(s).replace(/[\s\-()+]/g, ''); return /^\d{8,15}$/.test(d) ? d : ''; }
  /* آخر نسخة من ملف JSON على نفس الدومين: مهلة 4 ثواني، ولو فشل النسخة المحفوظة، ولو مفيش null */
  function loadRules(url) {
    var LS = 'flowx-book-rules';
    var cached = function () { try { return JSON.parse(root.localStorage.getItem(LS)); } catch (e) { return null; } };
    var net = new Promise(function (ok, no) {
      root.fetch(url, { cache: 'no-cache', credentials: 'omit' }).then(function (r) {
        if (!r.ok) throw new Error('http');
        return r.json();
      }).then(function (j) {
        try { root.localStorage.setItem(LS, JSON.stringify(j)); } catch (e) {}
        ok(j);
      }).catch(no);
      setTimeout(function () { no(new Error('timeout')); }, 4000);
    });
    return net.catch(cached).then(function (j) {
      return j && Array.isArray(j.words) ? j.words.filter(function (w) { return typeof w === 'string'; }) : [];
    });
  }

  var BL = { decodeData: decodeData, parsePayload: parsePayload, filter: filter, rejected: rejected, normalize: normalize, times: times, days: days, providersFor: providersFor, totals: totals, order: order, writeCode: writeCode,
    due: due, dueText: dueText, activityOf: activityOf, labelText: labelText, policyText: policyText, addressText: addressText, dayNum: dayNum, dayKey: dayKey, weekday: weekday, hm: hm, bytesFor: bytesFor, chars: chars, encode62: encode62, decode62: decode62, encodeChars: encodeChars, phoneOk: phoneOk };
  root.BL = BL;

  /* ---------- الواجهة ---------- */
  function builder(doc) {
    return function (tag, text, cls, parent) {
      var e = doc.createElement(tag);
      if (text !== undefined && text !== null) e.textContent = text;
      if (cls) e.className = cls;
      if (parent) parent.appendChild(e);
      return e;
    };
  }

  /* أيقونة من BL_ICONS (رسم داخل الصفحة، مفيش ملفات ولا صور) */
  function icon(doc, index, parent) {
    var icons = root.BL_ICONS || [];
    var d = icons[index >= 0 && index < icons.length - 1 ? index : icons.length - 1];
    if (!d) return;
    var NS = 'http://www.w3.org/2000/svg';
    var svg = doc.createElementNS(NS, 'svg');
    svg.setAttribute('viewBox', '0 0 24 24');
    svg.setAttribute('class', 'activity');
    svg.setAttribute('aria-hidden', 'true');
    var path = doc.createElementNS(NS, 'path');
    path.setAttribute('d', d);
    svg.appendChild(path);
    parent.appendChild(svg);
  }

  /* مدة المحل خلصت (الرابط نفسه سليم وموقّع): اسم المحل وزرار طلب الرابط الجديد على الرقم الموقّع. من غير خدمات ولا حجز. */
  function ended(doc, app, m) {
    var el = builder(doc);
    app.textContent = '';
    doc.body.className = 'c' + m.color;
    el('h1', m.shop, '', app).id = 'shop';
    var s = el('section', null, '', app);
    el('p', 'الرابط ده قديم، المحل نزّل رابط أحدث. ارجع لصفحة المحل وهتلاقيه', '', s).id = 'link-old';
    var a = el('a', 'اطلب الرابط الجديد من المحل', 'btn', s);
    a.id = 'ask-new'; a.rel = 'noreferrer';
    a.href = 'https://wa.me/' + m.phone + '?text=' + encodeURIComponent('عايز رابط الحجز الجديد');
    el('small', 'لو تاريخ جهازك غلط ممكن الرسالة دي تظهر بالغلط', '', s).id = 'date-note';
  }

  /* أي رابط مش سليم: رسالة بس. من غير زرار واتساب ولا رقم (الرقم ساعتها مش متأكدين منه). */
  function failure(doc, app, text, unsupported) {
    var el = builder(doc);
    app.textContent = '';
    doc.body.className = '';
    var s = el('section', null, '', app);
    el('p', text, 'err', s).id = 'link-error';
    if (unsupported) {
      var b = el('button', 'انسخ الرابط', '', s); b.id = 'copy';
      var t = el('textarea', null, 'ltr', s); t.value = root.location.href; t.readOnly = true; t.rows = 3; t.id = 'copy-text';
      b.addEventListener('click', function () {
        t.select();
        var done = function () { b.textContent = 'اتنسخ'; };
        if (root.navigator.clipboard) root.navigator.clipboard.writeText(t.value).then(done, function () {});
        else if (doc.execCommand('copy')) done();
      });
    }
  }

  var run = 0;
  /* بيتحقق من الرابط وبعدها بس يعرض. بيرجّع Promise بيخلص لما الصفحة تترسم. */
  function start(doc, now) {
    var app = doc.getElementById('app');
    var mine = ++run;
    app.textContent = 'بيتأكد من الرابط…';
    return root.BookVerify.verify(root.location.hash).then(function (res) {
      if (mine !== run) return;
      if (!res.ok) return failure(doc, app, root.BookVerify.MSG[res.err], res.err === 'unsupported');
      return loadRules('rules.json').then(function (words) {
        if (mine !== run) return;
        var m;
        try { m = decodeData(res.data, res.phone); } catch (e) { return failure(doc, app, root.BookVerify.MSG.damaged); }
        if (rejected(m, words)) return failure(doc, app, REJECTED);
        if (m.life && dayNum(now()) > m.published + m.life) return ended(doc, app, m);
        render(doc, app, m, now);
      });
    });
  }

  function render(doc, app, m, now) {
    app.textContent = '';
    var el = builder(doc);
    var section = function (title) { var s = el('section', null, '', app); if (title) el('h2', title, '', s); return s; };
    doc.title = 'حجز معاد — ' + m.shop;
    doc.body.className = 'c' + m.color;
    var head = el('header', null, '', app);
    el('div', Array.from(m.shop.trim())[0] || '', 'avatar', head).setAttribute('aria-hidden', 'true');
    el('h1', m.shop, '', head).id = 'shop';
    icon(doc, activityOf(m), head);
    el('div', 'الأسعار بتاريخ ' + dayKey(m.published), 'muted', app).id = 'published';
    if (addressText(m)) el('div', addressText(m), 'muted pre', app).id = 'address';
    if (m.map) { var ml = el('a', m.map, 'muted ltr', el('div', null, 'pre', app)); ml.id = 'map'; ml.href = m.map; ml.rel = 'noreferrer noopener'; ml.target = '_blank'; }

    var state = { picked: [], provider: -1 };

    var sv = section('اختار الخدمة');
    m.services.forEach(function (x, i) {
      var l = el('label', null, 'row', sv);
      var cb = el('input', null, '', l);
      cb.type = 'checkbox'; cb.id = 'svc-' + i;
      el('span', x.n, '', l);
      el('small', priceText(x.p) + ' · ' + x.d + ' د', '', l); // [fix104b بند 4]
      cb.addEventListener('change', function () {
        state.picked = m.services.map(function (_, k) { return k; }).filter(function (k) { return doc.getElementById('svc-' + k).checked; });
        refresh();
      });
    });
    var total = el('div', '', 'total', sv); total.id = 'total';
    var note = el('div', '', 'muted', sv); note.id = 'total-note'; // [fix104b بند 4]
    var pay = el('div', '', 'due', sv); pay.id = 'due';

    var field = function (parent, label, id, tag, type) {
      el('label', label, '', parent).htmlFor = id;
      var e = el(tag || 'input', null, '', parent);
      e.id = id;
      if (!tag) e.type = type || 'text';
      return e;
    };
    var option = function (sel, value, text) { el('option', text, '', sel).value = value; };
    var fill = function (sel, items, keep) {
      sel.textContent = '';
      items.forEach(function (x) { option(sel, x[0], x[1]); });
      if (items.some(function (x) { return String(x[0]) === keep; })) sel.value = keep;
    };

    var wh = section('الميعاد');
    var prov = null;
    if (m.providers.length) {
      prov = field(wh, m.mode === 2 ? 'الملعب / المكان' : 'مين هيقدّم الخدمة', 'provider', 'select');
      prov.addEventListener('change', function () { state.provider = +prov.value; });
    }
    var none = el('p', '', 'err', wh); none.id = 'none';
    var day = field(wh, 'اليوم', 'day', 'select');
    var time = field(wh, 'الساعة', 'time', 'select');
    var altDay = field(wh, 'ميعاد بديل (اختياري)', 'alt-day', 'select');
    var altTime = field(wh, 'ساعة البديل', 'alt-time', 'select');
    day.addEventListener('change', refresh);
    altDay.addEventListener('change', refresh);

    var det = section('بياناتك');
    var extra = extraLabel(m) ? field(det, extraLabel(m) + ' *', 'extra') : null;
    m.questions.forEach(function (q, i) { field(det, q.q + (q.r ? ' *' : ''), 'q-' + i); });
    var name = field(det, 'الاسم *', 'name');
    var phone = field(det, 'رقم التليفون *', 'phone', null, 'tel');
    var phone2 = field(det, 'تليفون تاني (اختياري)', 'phone2', null, 'tel');

    var agree = null;
    if (m.pay || m.policyMask) {
      var pol = section('سياسة الدفع والإلغاء');
      el('div', policyText(m), 'pre', pol).id = 'policy';
      var al = el('label', null, 'row', pol);
      agree = el('input', null, '', al); agree.type = 'checkbox'; agree.id = 'agree';
      el('span', 'قريت السياسة وموافق عليها *', '', al);
    }

    var send = section();
    var to = el('div', 'الطلب رايح على واتساب المحل رقم ', 'muted', send); to.id = 'to';
    el('span', '+' + m.phone, 'ltr', to);
    el('div', 'مفيش أي دفع في الصفحة دي. الحجز مش مؤكد غير لما المحل يرد عليك.', 'muted', send);
    var err = el('p', '', 'err', send); err.id = 'form-error';
    var btn = el('button', 'ابعت الحجز على واتساب', '', send); btn.id = 'send';
    var after = el('div', null, '', send); after.hidden = true; after.id = 'after';
    el('div', 'لو واتساب ما فتحش: انسخ الرسالة وابعتها للرقم اللي فوق.', 'muted', after);
    var out = el('textarea', null, '', after); out.id = 'out'; out.rows = 6; out.readOnly = true;
    var open = el('a', 'افتح واتساب', 'btn', after); open.id = 'open-wa'; open.rel = 'noreferrer';
    el('div', 'بيانات الحجز بتتبعت مباشرة على واتساب المحل ومابتتخزنش عندنا. وقت توليد الرابط بس، تطبيق المحل بيبعت لسيرفرنا: بصمة الرابط، وكود الجهاز، واسم المحل، ونوع الجهاز، ورقم نسخة التطبيق، ومفتاح التفعيل (لو موجود).', 'muted', app).id = 'privacy';
    var support = String((root.BOOK_CONFIG || {}).support || '').replace(/\D/g, '');
    if (support) {
      var rep = el('a', 'بلّغ عن الصفحة', 'report', app);
      rep.id = 'report'; rep.rel = 'noreferrer';
      rep.href = 'https://wa.me/' + support + '?text=' + encodeURIComponent('عايز أبلّغ عن صفحة الحجز دي:\n' + root.location.href);
    }

    function refresh() {
      var t = totals(m, state.picked);
      pay.textContent = dueText(m, state.picked);
      total.textContent = state.picked.length ? 'الإجمالي: ' + totalText(m, state.picked, t) + ' · ' + t.dur + ' دقيقة' : ''; // [fix104b بند 4]
      note.textContent = totalNote(m, state.picked);
      var eligible = state.picked.length ? providersFor(m, state.picked) : m.providers.map(function (_, i) { return i; });
      var blocked = state.picked.length > 0 && m.providers.length > 0 && eligible.length === 0;
      if (prov) {
        fill(prov, [[-1, 'أي حد']].concat(eligible.map(function (i) { return [i, m.providers[i]]; })), prov.value);
        state.provider = +prov.value;
      }
      var list = state.picked.length && !blocked ? days(m, t.dur, now()) : [];
      none.textContent = blocked ? 'مفيش حد بيقدّم كل الخدمات دي مع بعض، اختار أقل.' : (state.picked.length && !list.length ? 'مفيش مواعيد تكفي المدة دي، قلّل الخدمات أو كلّم المحل.' : (state.picked.length ? '' : 'اختار الخدمة الأول.'));
      var dayItems = list.map(function (d) { return [d, DAYS[weekday(d)] + ' ' + dayKey(d)]; });
      fill(day, dayItems, day.value);
      fill(altDay, [['', 'من غير بديل']].concat(dayItems), altDay.value);
      var slots = function (d) { return d === '' ? [] : times(m, +d, t.dur, now()).map(function (x) { return [x, hm(x)]; }); };
      fill(time, slots(day.value), time.value);
      fill(altTime, slots(altDay.value), altTime.value);
      altTime.disabled = altDay.value === '';
    }

    btn.addEventListener('click', function () {
      refresh();
      var fail = function (t) { err.textContent = t; };
      after.hidden = true;
      if (!state.picked.length) return fail('اختار خدمة على الأقل.');
      if (day.value === '' || time.value === '') return fail('اختار اليوم والساعة.');
      var answers = m.questions.map(function (_, i) { return doc.getElementById('q-' + i).value.trim().slice(0, 300); });
      if (extra && !extra.value.trim()) return fail('اكتب ' + extraLabel(m) + '.');
      for (var i = 0; i < m.questions.length; i++) if (m.questions[i].r && !answers[i]) return fail('جاوب على: ' + m.questions[i].q);
      if (!name.value.trim()) return fail('اكتب اسمك.');
      var p = phoneOk(phone.value);
      if (!p) return fail('اكتب رقم تليفون صح.');
      var p2 = phone2.value.trim() ? phoneOk(phone2.value) : '';
      if (phone2.value.trim() && !p2) return fail('التليفون التاني مش صح.');
      if (agree && !agree.checked) return fail('لازم توافق على السياسة.');
      err.textContent = '';
      var o = order(m, {
        picked: state.picked, provider: state.provider, day: +day.value, time: +time.value,
        altDay: altDay.value === '' ? 0 : +altDay.value, altTime: altDay.value === '' ? 0 : +altTime.value,
        extra: extra ? extra.value.trim().slice(0, 300) : '', answers: answers, name: name.value.trim().slice(0, 80), phone: p, phone2: p2
      });
      out.value = o.text;
      open.href = o.url;
      after.hidden = false;
      (root.BL_GO || function (u) { root.location.href = u; })(o.url);
    });
    refresh();
  }

  BL.start = start;
  BL.render = render;
  if (root.document && root.document.getElementById('app') && !root.BL_NO_AUTOSTART) {
    var go = function () { start(root.document, function () { return new Date(); }); };
    go();
    root.addEventListener('hashchange', go);
  }
})(typeof window !== 'undefined' ? window : globalThis);
