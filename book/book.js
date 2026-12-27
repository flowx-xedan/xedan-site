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

  /* أيقونات الشكل (خطوط 24×24 مرسومة جوه الصفحة، مفيش ملفات ولا صور) */
  var ART = {
    pin: 'M12 21s-7-6.200-7-11.500a7 7 0 0 1 14 0C19 14.800 12 21 12 21zM12 12a2.500 2.500 0 1 0 0-5 2.500 2.500 0 0 0 0 5z',
    tag: 'M20 12.500 12.500 20 4 11.500V4h7.500zM8 8h.010',
    out: 'M9 5H5v14h14v-4M13 4h7v7M20 4l-9 9',
    shield: 'M12 3l8 3v6c0 4.500-3.200 7.800-8 9-4.800-1.200-8-4.500-8-9V6z',
    chat: 'M4 5h16v11H11l-5 4v-4H4zM8 9.500h8M8 12.500h5',
    when: 'M4 6h16v15H4zM4 10.500h16M8 3v4M16 3v4M8.500 15h3',
    user: 'M12 11.500a4 4 0 1 0 0-8 4 4 0 0 0 0 8zM4.500 21c.6-4 3.600-6.300 7.500-6.300s6.900 2.300 7.500 6.300',
    any: 'M9 11a3.500 3.500 0 1 0 0-7 3.500 3.500 0 0 0 0 7zM2.500 20c.4-3.700 3-5.500 6.500-5.500s6.100 1.800 6.500 5.500M16 4.500a3.500 3.500 0 0 1 0 6.500M18 14.800c2 .8 3.200 2.500 3.500 5.200',
    place: 'M3 5h18v14H3zM12 5v14M12 14.500a2.500 2.500 0 1 0 0-5 2.500 2.500 0 0 0 0 5zM3 9h3v6H3M21 9h-3v6h3',
    paper: 'M6 3h9l4 4v14H6zM14.500 3v4.500H19M9 12h7M9 16h5',
    clock: 'M12 21a9 9 0 1 0 0-18 9 9 0 0 0 0 18zM12 7v5.500l3.500 2',
    am: 'M12 4v3M5 8l2 2M19 8l-2 2M3 17h18M7 17a5 5 0 0 1 10 0M8 21h8',
    pm: 'M12 16a4 4 0 1 0 0-8 4 4 0 0 0 0 8zM12 2.500v2M12 19.500v2M2.500 12h2M19.500 12h2M5.300 5.300l1.400 1.400M17.300 17.300l1.400 1.400M18.700 5.300l-1.400 1.400M6.700 17.300l-1.400 1.400',
    eve: 'M20 14.500A8.500 8.500 0 0 1 9.500 4a8.500 8.500 0 1 0 10.500 10.500z',
    tick: 'M5 12.500l4.500 4.500L19 7.500',
    warn: 'M12 21a9 9 0 1 0 0-18 9 9 0 0 0 0 18zM12 7.500v5.500M12 16.500v.010',
    plane: 'M3 11.500 21 4l-5 16-5-6zM11 14 21 4',
    down: 'M6 9l6 6 6-6'
  };
  var NS = 'http://www.w3.org/2000/svg';
  function node(doc, tag, at, parent) {
    var e = doc.createElementNS(NS, tag);
    Object.keys(at).forEach(function (k) { e.setAttribute(k, at[k]); });
    if (parent) parent.appendChild(e);
    return e;
  }
  function draw(doc, d, cls, parent) {
    var svg = node(doc, 'svg', { viewBox: '0 0 24 24', 'class': cls, 'aria-hidden': 'true' }, parent);
    node(doc, 'path', { d: d }, svg);
    return svg;
  }
  /* أيقونة النشاط من BL_ICONS */
  function icon(doc, index, parent, cls) {
    var icons = root.BL_ICONS || [];
    var d = icons[index >= 0 && index < icons.length - 1 ? index : icons.length - 1];
    if (d) draw(doc, d, cls, parent);
  }
  /* مشهد مرسوم من سطر نص (شرح الحروف في icons.js) */
  function picture(doc, code, box, cls, parent) {
    var svg = node(doc, 'svg', { viewBox: box, 'class': cls, 'aria-hidden': 'true', preserveAspectRatio: 'xMinYMax meet' }, parent), at = svg;
    String(code || '').split(';').forEach(function (x) {
      if (x === 'z') { at = svg; return; }
      if (x.charAt(0) === 'g') { var g = x.slice(1).split(' '); at = node(doc, 'g', { transform: 'translate(' + g[0] + ' ' + g[1] + ') scale(' + g[2] + ')' }, svg); return; }
      var tone = 't' + x.charAt(0), kind = x.charAt(1), v = x.slice(2), n = v.split(' ');
      if (kind === 'r') node(doc, 'rect', { x: n[0], y: n[1], width: n[2], height: n[3], rx: n[4] || 0, 'class': tone }, at);
      else if (kind === 'c') node(doc, 'circle', { cx: n[0], cy: n[1], r: n[2], 'class': tone }, at);
      else if (kind === 'o') node(doc, 'ellipse', { cx: n[0], cy: n[1], rx: n[2], ry: n[3], 'class': tone }, at);
      else if (kind === 'p') node(doc, 'path', { d: v.charAt(0) === 'M' ? v : 'M' + v, 'class': tone }, at);
      else if (kind === 's') node(doc, 'path', { d: v.slice(v.indexOf(' ') + 1), 'stroke-width': n[0], 'class': 'line ' + tone }, at);
    });
    return svg;
  }
  function calm() { return !!(root.matchMedia && root.matchMedia('(prefers-reduced-motion: reduce)').matches); }
  function bring(x, where) { if (x && x.scrollIntoView) x.scrollIntoView({ block: where || 'center', behavior: calm() ? 'auto' : 'smooth' }); }

  /* راس الصفحة: مشهد النشاط، وأول حرف واسم المحل */
  function hero(doc, app, m, over) {
    var el = builder(doc), h = el('header', null, 'hero', app), s = root.BL_SCENES || [], i = activityOf(m);
    var art = String(s[i >= 0 && i < s.length - 1 ? i : s.length - 1] || '').split('|');
    picture(doc, art[0], '232 0 160 124', 'scene air', h);
    picture(doc, art[1], '0 0 390 171', 'scene', h);
    var id = el('div', null, 'id', h);
    var av = el('div', over ? '' : Array.from(m.shop.trim())[0] || '', 'avatar', id); av.setAttribute('aria-hidden', 'true');
    if (over) icon(doc, i, av, 'ico');
    el('h1', m.shop, '', id).id = 'shop';
    return h;
  }

  /* مدة المحل خلصت (الرابط نفسه سليم وموقّع): اسم المحل وزرار طلب الرابط الجديد على الرقم الموقّع. من غير خدمات ولا حجز. */
  function ended(doc, app, m) {
    var el = builder(doc);
    app.textContent = '';
    doc.body.className = 'over c' + m.color;
    hero(doc, app, m, true);
    var box = el('div', null, 'sheet state', app);
    picture(doc, (root.BL_STATES || {}).time, '0 0 240 170', 'sign', box);
    el('p', 'الرابط ده قديم، المحل نزّل رابط أحدث. ارجع لصفحة المحل وهتلاقيه', '', box).id = 'link-old';
    var a = el('a', 'اطلب الرابط الجديد من المحل', 'btn', box);
    a.id = 'ask-new'; a.rel = 'noreferrer';
    a.href = 'https://wa.me/' + m.phone + '?text=' + encodeURIComponent('عايز رابط الحجز الجديد');
    el('small', 'لو تاريخ جهازك غلط ممكن الرسالة دي تظهر بالغلط', '', box).id = 'date-note';
  }

  /* أي رابط مش سليم: رسالة بس. من غير زرار واتساب ولا رقم (الرقم ساعتها مش متأكدين منه). */
  var SIGNS = { empty: 'chat', expired: 'time', revoked: 'stop', unsupported: 'phone' };
  function failure(doc, app, text, unsupported, why) {
    var el = builder(doc);
    app.textContent = '';
    doc.body.className = 'over nolink';
    picture(doc, (root.BL_STATES || {})[SIGNS[why] || 'broken'], '0 0 240 170', 'sign', el('div', null, 'top', app));
    var box = el('div', null, 'sheet state', app);
    el('p', text, '', box).id = 'link-error';
    if (unsupported) {
      var b = el('button', 'انسخ الرابط', 'btn', box); b.id = 'copy';
      var t = el('textarea', null, 'ltr', box); t.value = root.location.href; t.readOnly = true; t.rows = 3; t.id = 'copy-text';
      b.addEventListener('click', function () {
        t.select();
        var done = function () { b.textContent = 'اتنسخ'; };
        if (root.navigator.clipboard) root.navigator.clipboard.writeText(t.value).then(done, function () {});
        else if (doc.execCommand('copy')) done();
      });
    }
  }

  /* وهي بتتأكد من الرابط: درع بيترسم وهيكل الصفحة باهت تحته */
  function checking(doc, app) {
    var el = builder(doc);
    app.textContent = '';
    doc.body.className = 'nolink';
    var h = el('div', null, 'hero wait', app);
    var g = draw(doc, ART.shield, 'guard', h);
    node(doc, 'path', { d: 'M8.500 12l2.500 2.500 4.500-5', 'class': 'yes' }, g);
    el('p', 'بيتأكد من الرابط…', '', h);
    var s = el('div', null, 'sheet bones', app);
    ['', 'w1', 'w2', 'w2', 'w2'].forEach(function (c) { el('i', null, c, s).setAttribute('aria-hidden', 'true'); });
  }

  var run = 0;
  /* بيتحقق من الرابط وبعدها بس يعرض. بيرجّع Promise بيخلص لما الصفحة تترسم. */
  function start(doc, now) {
    var app = doc.getElementById('app');
    var mine = ++run;
    checking(doc, app);
    return root.BookVerify.verify(root.location.hash).then(function (res) {
      if (mine !== run) return;
      if (!res.ok) return failure(doc, app, root.BookVerify.MSG[res.err], res.err === 'unsupported', res.err);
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

  /* ---------- زراير بدل القوايم ----------
     القايمة الأصلية (نفس الـ id) بتفضل في الصفحة مخفية وهي مصدر القيمة، والزرار بيغيّر قيمتها بس. */
  function choose(doc, sel, value) {
    sel.value = value;
    var ev = doc.createEvent('Event');
    ev.initEvent('change', true, false);
    sel.dispatchEvent(ev);
  }
  function options(sel) { return Array.prototype.map.call(sel.options, function (o) { return { value: o.value, text: o.text }; }); }
  function chip(doc, sel, o, parent, label) {
    var b = doc.createElement('button');
    b.type = 'button'; b.className = 'chip'; b.value = o.value;
    b.setAttribute('role', 'radio');
    if (label) b.setAttribute('aria-label', o.text);
    b.addEventListener('click', function () { choose(doc, sel, o.value); });
    parent.appendChild(b);
    return b;
  }
  /* بيرسم الزراير لو القايمة اتغيرت بس، وبعدها يعلّم على المختار */
  function sync(sel, box, name, build) {
    var key = options(sel).map(function (o) { return o.value; }).join(',');
    if (box.getAttribute('data-key') !== key) {
      box.setAttribute('data-key', key);
      box.setAttribute('role', 'radiogroup');
      box.setAttribute('aria-label', name);
      box.textContent = '';
      build(options(sel));
    }
    var on = null;
    Array.prototype.forEach.call(box.querySelectorAll('.chip'), function (b) {
      var yes = b.value === sel.value;
      b.classList.toggle('on', yes);
      b.setAttribute('aria-checked', yes ? 'true' : 'false');
      if (yes) on = b;
    });
    return on;
  }
  /* يجيب الزرار المختار قدام العين جوه شريط الأيام (من غير ما يحرّك الصفحة) */
  function center(box, on) {
    if (!on || box.scrollWidth <= box.clientWidth) return;
    var a = on.getBoundingClientRect(), z = box.getBoundingClientRect(), by = a.left - z.left - (z.width - a.width) / 2;
    if (box.scrollBy && !calm()) box.scrollBy({ left: by, behavior: 'smooth' }); else box.scrollLeft += by;
  }

  /* عرض بس: أسماء الشهور ونظام 12 ساعة. القيم ورسالة الواتساب وكود الطلب فاضلين بنظام 24 (hm و dayKey) */
  var MONTHS = ['يناير', 'فبراير', 'مارس', 'أبريل', 'مايو', 'يونيو', 'يوليو', 'أغسطس', 'سبتمبر', 'أكتوبر', 'نوفمبر', 'ديسمبر'];
  function clock(s) { return (Math.floor(s / 60) % 12 || 12) + ':' + ('0' + s % 60).slice(-2); }
  var PARTS = ['بعد نص الليل', 'الصبح', 'الضهر', 'المسا'];
  function clockFull(s) { return clock(s) + (Math.floor(s / 60) % 24 < 12 ? ' ص' : ' م'); }

  var LATE = 'الميعاد اللي اخترته فات وقته. راجع الميعاد أو اختار غيره وبعدين ابعت.', FIT = 'الميعاد اتغير عشان يكفي الخدمات اللي اخترتها. راجعه وبعدين ابعت.', WHO = 'اللي اخترته مش بيقدّم كل الخدمات دي. راجع اختيارك وبعدين ابعت.', HOUR = 'الساعة اللي اخترتها مش متاحة في اليوم ده. راجع الساعة وبعدين ابعت.';

  /* رقم بيعدّ لحد القيمة الجديدة */
  function count(node, to, text) {
    var from = node.now || 0, mine = node.turn = (node.turn || 0) + 1, t0 = null;
    node.now = to;
    if (!root.requestAnimationFrame || calm() || from === to) { node.textContent = text(to); return; }
    var step = function (t) {
      if (node.turn !== mine) return;
      if (t0 === null) t0 = t;
      var k = Math.min(1, (t - t0) / 420), e = 1 - Math.pow(1 - k, 3);
      node.textContent = text(k === 1 ? to : Math.round((from + (to - from) * e) / 100) * 100);
      if (k < 1) root.requestAnimationFrame(step);
    };
    root.requestAnimationFrame(step);
    /* لو المتصفح وقّف الحركة (الصفحة في الخلفية) القيمة الصح بتتكتب برضه */
    root.setTimeout(function () { if (node.turn === mine) node.textContent = text(to); }, 700);
  }

  function render(doc, app, m, now) {
    app.textContent = '';
    var el = builder(doc);
    doc.title = 'حجز معاد — ' + m.shop;
    doc.body.className = 'c' + m.color;
    var act = activityOf(m), i;

    /* ---- الراس ---- */
    var head = hero(doc, app, m), facts = el('div', null, 'facts', head), addr = addressText(m);
    if (addr || m.map) {
      var pl = el('div', null, 'fact' + (m.map ? ' go' : ''), facts); draw(doc, ART.pin, 'ico', pl);
      var pt = el('div', null, '', pl);
      if (addr) el('div', addr, 'pre', pt).id = 'address';
      if (m.map) {
        var ml = el('a', 'افتح على الخريطة', '', pt);
        ml.id = 'map'; ml.href = m.map; ml.rel = 'noreferrer noopener'; ml.target = '_blank';
        draw(doc, ART.out, 'ico out', pl);
      }
    }
    var pb = el('div', null, 'fact', facts); draw(doc, ART.tag, 'ico', pb); el('div', 'الأسعار بتاريخ ' + dayKey(m.published), '', pb).id = 'published';

    var sheet = el('div', null, 'sheet', app);
    var safe = el('div', null, 'safe', sheet), g = draw(doc, ART.shield, 'guard', safe);
    node(doc, 'path', { d: 'M8.500 12l2.500 2.500 4.500-5', 'class': 'yes' }, g);
    el('span', 'مفيش أي دفع في الصفحة دي. الحجز مش مؤكد غير لما المحل يرد عليك.', '', safe);

    /* قسم: علامته بتتملي لما يخلص */
    var parts = [];
    var section = function (title, art) {
      var s = el('section', null, '', sheet), h = el('h2', null, '', s), d = el('span', null, 'disc', h);
      if (art) draw(doc, art, 'ico', d); else icon(doc, act, d, 'ico');
      draw(doc, ART.tick, 'tick', d);
      el('span', title, '', h);
      parts.push(s);
      return s;
    };

    /* ---- الخدمات ---- */
    var state = { picked: [], provider: -1 }, seen = false;
    var sv = section('اختار الخدمة');
    var svcs = el('div', null, 'svcs' + (m.services.length > 8 ? ' many' : ''), sv);
    var rows = m.services.map(function (x, k) {
      var l = el('label', null, 'svc', svcs), cb = el('input', null, '', l);
      cb.type = 'checkbox'; cb.id = 'svc-' + k;
      draw(doc, ART.tick, 'tick', el('span', null, 'box', l));
      var what = el('span', null, 'what', l);
      el('span', x.n, 'name', what);
      var du = el('small', null, '', what); draw(doc, ART.clock, 'mini', du); el('span', x.d + ' د', '', du);
      price(el('b', null, 'price' + (x.p > 0 ? '' : ' ask'), l), x.p);
      cb.addEventListener('change', function () {
        state.picked = m.services.map(function (_, k) { return k; }).filter(function (k) { return doc.getElementById('svc-' + k).checked; });
        refresh();
      });
      return l;
    });
    /* السعر: الرقم كبير والعملة صغيرة، ونفس نص priceText */
    function price(box, p) {
      box.textContent = '';
      if (p > 0) { el('span', money(p), '', box); el('i', ' ج.م', '', box); } else box.textContent = priceText(p);
    }

    var field = function (label, id, tag, type) {
      var box = el('div', null, 'field'), l = el('label', label, '', box); l.htmlFor = id;
      var e = el(tag || 'input', null, '', box);
      e.id = id; e.box = box; e.lab = l;
      if (tag) draw(doc, ART.down, 'arrow', box); else { e.type = type || 'text'; draw(doc, ART.tick, 'good', box); }
      return e;
    };
    var option = function (sel, value, text) { el('option', text, '', sel).value = value; };
    var fill = function (sel, items, keep) {
      sel.textContent = '';
      items.forEach(function (x) { option(sel, x[0], x[1]); });
      if (items.some(function (x) { return String(x[0]) === keep; })) sel.value = keep;
    };
    var faced = function (label, id, cls) {
      var s = field(label, id, 'select');
      s.hidden = true; s.name0 = label;
      s.box.removeChild(s.box.lastChild);
      s.box.className = 'field pick pick-' + id;
      s.face = el('div', null, cls, s.box);
      return s;
    };

    /* ---- الميعاد ---- */
    var wh = section('الميعاد', ART.when);
    var prov = null, who = '-1'; /* who = آخر مقدّم خدمة العميل اختاره أو اتنبّه له */
    if (m.providers.length) {
      prov = faced(m.mode === 2 ? 'الملعب / المكان' : 'مين هيقدّم الخدمة', 'provider', 'names');
      wh.appendChild(prov.box);
      prov.addEventListener('change', function () {
        state.provider = +prov.value; who = prov.value; /* داس بنفسه، حتى لو على «أي حد» اللي متعلّم أصلًا */
        if (bad && bad.at === prov.box) { prov.box.classList.remove('bad'); bad = null; err.textContent = ''; }
        paint();
      });
    }
    var none = el('p', '', 'none', wh); none.id = 'none';
    var slotsBox = el('div', null, 'slots', wh);
    var day = faced('اليوم', 'day', 'days'), time = faced('الساعة', 'time', 'times');
    slotsBox.appendChild(day.box); slotsBox.appendChild(time.box);
    day.now0 = el('output', '', 'now', day.lab); time.now0 = el('output', '', 'now', time.lab);
    var spare = el('div', null, 'spare', slotsBox);
    var altDay = field('ميعاد بديل (اختياري)', 'alt-day', 'select');
    var altTime = field('ساعة البديل', 'alt-time', 'select');
    spare.appendChild(altDay.box); spare.appendChild(altTime.box);
    /* الأساسي والبديل. d و s = آخر ميعاد العميل يعرفه، was و at = اللي ظاهر على الشاشة.
       why = اتغير من غيره وهو لسه ما اتنبّهش: late الوقت عدّى، fit الخدمات اتغيرت، hour اختار يوم ساعته مش متاحة فيه.
       from = آخر ميعاد يعرفه بالدقايق، علشان نختار النص الصح. mine = الساعة اللي داس عليها بنفسه (فاضية لو ما داسش على ساعة) */
    var main = { day: day, time: time, d: '', s: '', was: '', at: '', why: '', from: 0, mine: '' }, extraSlot = { day: altDay, time: altTime, d: '', s: '', was: '', at: '', why: '', from: 0, mine: '' };
    day.addEventListener('change', function () { seen = true; refresh(main); });
    time.addEventListener('change', function () { seen = true; tapped(main); paint(); });
    altDay.addEventListener('change', function () { spare.classList.remove('bad'); refresh(extraSlot); });
    altTime.addEventListener('change', function () { spare.classList.remove('bad'); tapped(extraSlot); });

    /* ---- بيانات العميل ---- */
    var det = section('بياناتك', ART.user);
    var put = function (e) { det.appendChild(e.box); return e; };
    var extra = extraLabel(m) ? put(field(extraLabel(m) + ' *', 'extra')) : null;
    var qs = m.questions.map(function (q, i) { return put(field(q.q + (q.r ? ' *' : ''), 'q-' + i)); });
    var name = put(field('الاسم *', 'name'));
    var phone = put(field('رقم التليفون *', 'phone', null, 'tel'));
    var phone2 = put(field('تليفون تاني (اختياري)', 'phone2', null, 'tel'));

    /* ---- السياسة ---- */
    var agree = null;
    if (m.pay || m.policyMask) {
      var pol = section('سياسة الدفع والإلغاء', ART.paper), pb2 = el('div', null, 'policy', pol);
      pb2.id = 'policy';
      policyText(m).replace(/\. /g, '.\n').split('\n').forEach(function (t) { el('p', t, '', pb2); });
      var al = el('label', null, 'svc agree', pol);
      agree = el('input', null, '', al); agree.type = 'checkbox'; agree.id = 'agree'; agree.box = al;
      draw(doc, ART.tick, 'tick', el('span', null, 'box', al));
      el('span', 'قريت السياسة وموافق عليها *', 'what', al);
      agree.addEventListener('change', function () { al.classList.toggle('on', agree.checked); if (bad && bad.at === agree) clear(); progress(); });
    }

    /* ---- التذكرة ---- */
    var final = el('div', null, 'final', sheet), ticket = el('div', null, 'ticket', final);
    var stub = el('div', null, 'stub', ticket); icon(doc, act, el('span', null, 'seal', stub), 'ico'); el('b', m.shop, '', stub);
    var body = el('div', null, 'inside', ticket);
    var lines = el('div', null, 'lines', body);
    var cells = el('div', null, 'cells', body);
    var cell = function (art, label, to) {
      var c = el('div', null, 'cell', cells); draw(doc, art, 'ico', c);
      var t = el('div', null, '', c); el('small', label, '', t);
      return el('b', '', '', t);
    };
    var tDay = cell(ART.when, 'اليوم'), tTime = cell(ART.clock, 'الساعة');
    var tWho = prov ? cell(m.mode === 2 ? ART.place : ART.user, prov.name0) : null;
    if (tWho) tWho.parentNode.parentNode.className += ' wide';
    var sum = el('div', null, 'sum', ticket);
    var total = el('div', '', 'total', sum); total.id = 'total'; total.setAttribute('aria-live', 'polite');
    var note = el('div', '', 'note', sum); note.id = 'total-note';
    var pay = el('div', '', 'due', sum); pay.id = 'due';

    /* ---- الإرسال ---- */
    var send = el('div', null, 'send', final);
    var to = el('div', null, 'to', send); to.id = 'to'; draw(doc, ART.chat, 'ico', to);
    var tt = el('span', 'الطلب رايح على واتساب المحل رقم ', '', to);
    el('span', '+' + m.phone, 'ltr', tt);
    var err = el('p', '', 'err', send); err.id = 'form-error'; err.setAttribute('role', 'alert');
    var twin = el('p', '', 'err'); twin.setAttribute('role', 'alert'); /* نص الميعاد لما يظهر مع نص مقدّم الخدمة */
    slotsBox.parentNode.insertBefore(twin, slotsBox);
    var after = el('div', null, 'after', send); after.hidden = true; after.id = 'after';
    el('div', 'لو واتساب ما فتحش: انسخ الرسالة وابعتها للرقم اللي فوق.', '', after);
    var out = el('textarea', null, '', after); out.id = 'out'; out.rows = 6; out.readOnly = true;
    var open = el('a', 'افتح واتساب', 'btn ghost', after); open.id = 'open-wa'; open.rel = 'noreferrer';

    /* الشريط الثابت: التقدم، والإجمالي، وزرار الإرسال. مقاسه ثابت في كل الحالات */
    var bar = el('div', null, 'bar', sheet);
    var steps = el('div', null, 'steps', bar); steps.setAttribute('aria-hidden', 'true');
    var segs = parts.map(function () { return el('i', null, 'p0', steps); });
    var quick = el('div', null, 'quick', bar); quick.setAttribute('aria-hidden', 'true');
    var btn = el('button', null, 'btn', bar); btn.id = 'send'; btn.type = 'button';
    el('span', 'ابعت الحجز على واتساب', '', btn); draw(doc, ART.plane, 'plane', btn);

    var foot = el('footer', null, '', app);
    el('div', 'بيانات الحجز بتتبعت مباشرة على واتساب المحل ومابتتخزنش عندنا.', '', foot).id = 'privacy';
    var support = String((root.BOOK_CONFIG || {}).support || '').replace(/\D/g, '');
    if (support) {
      var rep = el('a', 'بلّغ عن الصفحة', 'report', foot);
      rep.id = 'report'; rep.rel = 'noreferrer';
      rep.href = 'https://wa.me/' + support + '?text=' + encodeURIComponent('عايز أبلّغ عن صفحة الحجز دي:\n' + root.location.href);
    }

    /* ---- الميعاد اللي اتغير من غير العميل: ما يتبعتش غير لما يعرف ---- */
    var edge = 0; /* أول لحظة ينفع يتحجز فيها، من آخر حساب للقوايم */
    function told(x) { x.d = x.day.value; x.s = x.at = x.time.value; x.from = +x.d * 1440 + +x.s; x.why = ''; }
    /* داس على ساعة بنفسه: شاف الساعة. ولو اليوم كمان اتنقل من غيره، لازم يدوس عليه هو كمان أو يتنبّه */
    function tapped(x) {
      x.s = x.at = x.mine = x.time.value;
      if (x.d === x.day.value) told(x);
      twin.textContent = '';
      if (bad && bad.step === 1 && (!prov || bad.at !== prov.box)) clear();
    }
    /* ساعته اللي راحت لما اختار يوم مش متاحة فيه: ترجع لوحدها أول ما تبقى متاحة. اللي راحت بالوقت أو بالخدمات ما بترجعش */
    function back(x, own) {
      var d = x.day.value, picked = own !== null && own !== x.d;
      if (x.mine === '' || x.time.value === x.mine || (picked ? d !== own : d !== x.d || x.why !== 'hour')) return;
      if (x.why && x.why !== 'hour' && x.at !== x.s) return;
      if (options(x.time).some(function (o) { return o.value === x.mine; })) x.time.value = x.mine;
    }
    /* بعد كل حساب للقوايم. own = اليوم اللي العميل لسه دايس عليه (لو داس) */
    function settle(x, own) {
      back(x, own);
      var d = x.day.value, s = x.time.value;
      if (own !== null && own !== x.d) {
        /* اختار يوم: ده بقى علمه بيه. الساعة تفضل معلّقة لو هي نفسها كانت اتغيرت قبلها */
        if (own === '') x.mine = ''; /* شال البديل بنفسه: اللي بعده بداية جديدة */
        if (x.at === x.s || (x.was === '' && x.mine === '') || own === '') x.why = '';
        x.d = own; x.from = +own * 1440 + +x.s;
        if (d !== own) x.why = 'late'; /* اليوم ده خلص وهو بيدوس عليه */
        else if (!x.why) { if (x.mine === '' || x.mine === s) x.s = s; else { x.why = 'hour'; x.s = x.mine; } }
      } else if (x.d === '') { x.d = d; x.s = s; } /* أول ميعاد يظهر قدامه */
      else if (x.why === 'hour' && d !== x.was) { x.from = +x.was * 1440 + +x.at; x.why = x.from < edge ? 'late' : 'fit'; } /* اليوم نفسه كمان اتنقل بعدها */
      else if (!x.why && (d !== x.was || s !== x.at)) x.why = x.from < edge ? 'late' : 'fit'; /* اللي على الشاشة اتغير من غيره */
      x.was = d; x.at = s;
      if (x.d === d && x.s === s) told(x);
    }

    /* نفس حسابات وقوايم القديم بالظبط، وبعدها paint للشكل */
    function refresh(by) {
      var at = now(), own = by ? by.day.value : null;
      var t = totals(m, state.picked);
      var eligible = state.picked.length ? providersFor(m, state.picked) : m.providers.map(function (_, i) { return i; });
      var blocked = state.picked.length > 0 && m.providers.length > 0 && eligible.length === 0;
      if (prov) {
        fill(prov, [[-1, 'أي حد']].concat(eligible.map(function (i) { return [i, m.providers[i]]; })), prov.value);
        state.provider = +prov.value;
      }
      var list = state.picked.length && !blocked ? days(m, t.dur, at) : [];
      none.textContent = blocked ? 'مفيش حد بيقدّم كل الخدمات دي مع بعض، اختار أقل.' : (state.picked.length && !list.length ? 'مفيش مواعيد تكفي المدة دي، قلّل الخدمات أو كلّم المحل.' : (state.picked.length ? '' : 'اختار الخدمة الأول.'));
      none.classList.toggle('warn', state.picked.length > 0);
      var dayItems = list.map(function (d) { return [d, DAYS[weekday(d)] + ' ' + dayKey(d)]; });
      fill(day, dayItems, day.value);
      fill(altDay, [['', 'من غير بديل']].concat(dayItems), altDay.value);
      var slots = function (d) { return d === '' ? [] : times(m, +d, t.dur, at).map(function (x) { return [x, hm(x)]; }); };
      fill(time, slots(day.value), time.value);
      fill(altTime, slots(altDay.value).map(function (x) { return [x[0], clockFull(x[0])]; }), altTime.value);
      altTime.disabled = altDay.value === '';
      edge = dayNum(at) * 1440 + at.getHours() * 60 + at.getMinutes() + m.lead * 60;
      settle(main, by === main ? own : null);
      settle(extraSlot, by === extraSlot ? own : null);
      twin.textContent = '';
      if (bad && bad.step < 2) clear();
      paint();
    }

    /* الشكل بس: بيقرا من القوايم والاختيارات ومابيغيّرش فيها حاجة */
    var last = null;
    function paint() {
      var p = state.picked, t = totals(m, p), any = p.length > 0, open = day.options.length > 0;
      rows.forEach(function (l, i) { l.classList.toggle('on', p.indexOf(i) >= 0); });
      slotsBox.hidden = !open;
      altTime.box.classList.toggle('off', altTime.disabled);

      if (prov) sync(prov, prov.face, prov.name0, function (list) {
        list.forEach(function (o) {
          var b = chip(doc, prov, o, prov.face);
          draw(doc, o.value === '-1' ? ART.any : m.mode === 2 ? ART.place : ART.user, 'ico', b); el('span', o.text, '', b);
        });
      });
      var on = sync(day, day.face, day.name0, dayStrip);
      if (last !== day.value) { last = day.value; center(day.face, on); }
      sync(time, time.face, time.name0, timeGroups);
      show(day.now0, open ? day.options[day.selectedIndex].text : '');
      show(time.now0, open ? clockFull(+time.value) : '');

      /* التذكرة */
      lines.textContent = '';
      p.forEach(function (k) { var r = el('div', null, 'row', lines); el('span', m.services[k].n, '', r); price(el('b', null, m.services[k].p > 0 ? '' : 'ask', r), m.services[k].p); });
      if (!any) { el('i', null, 'blank', lines); }
      show(tDay, open ? day.options[day.selectedIndex].text : '');
      show(tTime, open ? clockFull(+time.value) : '');
      if (tWho) show(tWho, any && prov.selectedIndex >= 0 ? prov.options[prov.selectedIndex].text : '');
      ticket.classList.toggle('ready', any && open); ticket.classList.toggle('has', any);
      sum.hidden = !any;
      total.textContent = '';
      if (any) { // [fix104b بند 4] نفس النص القديم: الإجمالي: … · … دقيقة
        el('small', 'الإجمالي: ', '', total); el('b', totalText(m, p, t), '', total); el('span', ' · ' + t.dur + ' دقيقة', '', total);
      }
      note.textContent = totalNote(m, p);
      var due = dueText(m, p), cut = due.indexOf(': ') + 2;
      pay.textContent = '';
      if (due) { el('small', due.slice(0, cut), '', pay); el('b', due.slice(cut), '', pay); }

      /* الشريط الثابت */
      if (!any) { quick.textContent = ''; quick.className = 'quick hint'; el('span', 'اختار الخدمة الأول.', '', quick); quick.num = null; }
      else {
        if (!quick.num) { quick.textContent = ''; quick.className = 'quick'; el('small', 'الإجمالي', '', quick); quick.num = el('b', '', '', quick); quick.sub = el('em', '', '', quick); }
        var n = quick.num, all = unpricedCount(m, p) === p.length;
        if (all) { n.turn = (n.turn || 0) + 1; n.now = 0; n.textContent = AT_SHOP; }
        else count(n, t.price, function (v) { return money(v) + ' ج.م'; });
        n.className = all ? 'ask' : '';
        quick.sub.textContent = totalNote(m, p);
        quick.classList.toggle('noted', !!quick.sub.textContent);
        if (quick.was !== t.price + '/' + p.length) { quick.classList.remove('bump'); void quick.offsetWidth; quick.classList.add('bump'); }
        quick.was = t.price + '/' + p.length;
      }
      progress();
    }
    /* قيمة جديدة = ظهور ناعم */
    function show(e, text) {
      if (e.textContent === text) return;
      e.textContent = text;
      e.classList.remove('fresh'); void e.offsetWidth;
      if (text) e.classList.add('fresh');
    }

    /* شريط الأيام: الأيام المتاحة زراير كبيرة، والمقفولة بينها رفيعة وباهتة، والشهر مكتوب في أوله */
    function dayStrip(list) {
      var box = day.face, open = {}, month = '';
      list.forEach(function (o) { open[o.value] = o; });
      if (!list.length) return;
      for (var d = +list[0].value; d <= +list[list.length - 1].value; d++) {
        var k = dayKey(d), o = open[d], c;
        if (k.slice(0, 7) !== month) { month = k.slice(0, 7); el('span', MONTHS[+k.slice(5, 7) - 1], 'month', box); }
        if (o) c = chip(doc, day, o, box, true); else { c = el('span', null, 'shut', box); c.setAttribute('aria-hidden', 'true'); }
        if (o) el('span', DAYS[weekday(d)], '', c);
        el('b', String(+k.slice(8)), '', c);
      }
    }
    /* الساعات متقسمة بالرسم والكلمة: بعد نص الليل، الصبح، الضهر، المسا. مفيش رقم بيتكرر جوه القسم الواحد */
    function timeGroups(list) {
      var box = time.face, at = -1, part = null;
      list.forEach(function (o) {
        var h = Math.floor(+o.value / 60), g = h < 5 ? 0 : h < 12 ? 1 : h < 17 ? 2 : 3;
        if (g !== at) {
          at = g;
          var r = el('div', null, 'part', box), w = el('div', null, 'when', r);
          draw(doc, [ART.eve, ART.am, ART.pm, ART.eve][g], 'ico', w); el('small', PARTS[g], '', w);
          part = el('div', null, 'chips', r);
        }
        var b = chip(doc, time, o, part);
        b.textContent = clock(+o.value);
        b.setAttribute('aria-label', clockFull(+o.value));
      });
    }

    /* خلص إيه وفاضل إيه: علامة على كل قسم، وشريط مقسّم فوق زرار الإرسال */
    var must = [extra].concat(qs.filter(function (_, i) { return m.questions[i].r; }), [name]).filter(Boolean);
    function fine(e) { return e === phone || e === phone2 ? !!phoneOk(e.value) : !!e.value.trim(); }
    function progress() {
      [extra, name, phone, phone2].concat(qs).forEach(function (e) { if (e) e.box.classList.toggle('fine', fine(e)); });
      var ok = must.filter(fine).length + (fine(phone) ? 1 : 0), all = must.length + 1;
      var begun = seen || ok > 0, open = day.options.length > 0;
      var done = [state.picked.length ? 1 : 0, open ? (begun ? 1 : .5) : 0, phone2.value.trim() && !fine(phone2) ? Math.min(.75, ok / all) : ok / all];
      if (agree) done.push(agree.checked ? 1 : 0);
      done.forEach(function (v, i) {
        segs[i].className = 'p' + Math.floor(v * 4);
        parts[i].classList.toggle('done', v === 1);
      });
      bar.classList.toggle('full', done.every(function (v) { return v === 1; }));
    }

    /* أول حاجة ناقصة بنفس ترتيب ورسايل القديم */
    function check() {
      if (!state.picked.length) return { t: 'اختار خدمة على الأقل.', step: 0, at: svcs };
      if (day.value === '' || time.value === '') return { t: 'اختار اليوم والساعة.', step: 1, at: none };
      if (extra && !extra.value.trim()) return { t: 'اكتب ' + extraLabel(m) + '.', step: 2, at: extra };
      for (var i = 0; i < m.questions.length; i++) if (m.questions[i].r && !qs[i].value.trim().slice(0, 300)) return { t: 'جاوب على: ' + m.questions[i].q, step: 2, at: qs[i] };
      if (!name.value.trim()) return { t: 'اكتب اسمك.', step: 2, at: name };
      if (!phoneOk(phone.value)) return { t: 'اكتب رقم تليفون صح.', step: 2, at: phone };
      if (phone2.value.trim() && !phoneOk(phone2.value)) return { t: 'التليفون التاني مش صح.', step: 2, at: phone2 };
      if (agree && !agree.checked) return { t: 'لازم توافق على السياسة.', step: 3, at: agree };
      return null;
    }
    var bad = null;
    function clear() {
      if (bad) (bad.at.box || bad.at).classList.remove('bad');
      bad = null;
      err.textContent = '';
    }
    function say(e, t) { draw(doc, ART.warn, 'ico', e); el('span', t, '', e); }
    /* الرسالة بتظهر تحت الخانة الناقصة نفسها، والصفحة بتروح لها */
    function fail(b, stay) {
      clear();
      bad = b;
      var box = b.at.box || b.at;
      box.classList.add('bad');
      box.parentNode.insertBefore(err, box.nextSibling);
      say(err, b.t);
      if (stay) return;
      if (b.at.box && b.at.focus && b.at.type !== 'checkbox') b.at.focus({ preventScroll: true });
      bring(b.show || box);
    }
    /* حاجة اتغيرت من غير العميل: وقفة عند مكانها، بالسبب.
       مقدّم الخدمة والميعاد الأساسي جنب بعض، فبيظهروا في وقفة واحدة كل واحد بنصه. الأساسي والبديل: عند الأساسي، وخانات البديل بتتعلّم.
       البديل بعيد عن مقدّم الخدمة، فلو هما الاتنين بس اللي اتغيروا كل واحد له وقفته. ونص «اليوم ده» بيتكلم عن يوم واحد، فهو كمان الأساسي والبديل كل واحد له وقفته */
    function moved(stamp) {
      var gone = prov && prov.value !== who, x = main.why ? main : extraSlot;
      if (!gone && !x.why) return false;
      var hour = x.why === 'hour', t = hour ? HOUR : x.why === 'late' || x.from < edge ? LATE : FIT;
      warned = stamp;
      if (gone) { who = prov.value; fail({ t: WHO, step: 1, at: prov.box, show: err }); if (!main.why) return true; say(twin, t); }
      else fail(x === main ? { t: t, step: 1, at: hour ? day.box : none, show: err } : { t: t, step: 1, at: spare });
      if (main.why && extraSlot.why && (hour || extraSlot.why === 'hour')) { knows(main); return true; }
      if (extraSlot.why) spare.classList.add('bad');
      knows(main); knows(extraSlot);
      return true;
    }
    /* اتنبّه: اللي على الشاشة بقى علمه. ساعته نفسها بتفضل محفوظة لو راحت بسبب اليوم، يمكن يختار يوم هي متاحة فيه */
    function knows(x) { if (x.why && x.why !== 'hour') taken(x); told(x); }
    function taken(x) { if (x.mine !== '') x.mine = x.time.value; }

    /* الكتابة: الغلط بيختفي أول ما يتصلّح، و«التالي» في الكيبورد بيروح للخانة اللي بعدها */
    var inputs = Array.prototype.slice.call(det.querySelectorAll('input'));
    inputs.forEach(function (e, i) {
      e.setAttribute('enterkeyhint', i < inputs.length - 1 ? 'next' : 'done');
      e.addEventListener('input', function () { if (bad && bad.at === e && ((e !== phone && e !== phone2) || fine(e) || !e.value)) clear(); progress(); });
      e.addEventListener('keydown', function (k) { if (k.key === 'Enter') { k.preventDefault(); if (inputs[i + 1]) inputs[i + 1].focus(); else e.blur(); } });
      e.addEventListener('focus', function () { bar.classList.add('rest'); });
      e.addEventListener('blur', function () {
        bar.classList.remove('rest');
        if (e !== phone && e !== phone2) return;
        /* بعد لحظة، علشان الصفحة ماتتحركش تحت صباعه وهو بيدوس على حاجة تانية */
        root.setTimeout(function () { if (!bad && doc.activeElement !== e && e.value.trim() && !fine(e)) fail({ t: e === phone ? 'اكتب رقم تليفون صح.' : 'التليفون التاني مش صح.', step: 2, at: e }, true); }, 220);
      });
    });

    var warned = -1e9;
    btn.addEventListener('click', function (e) {
      if (e.timeStamp - warned < 700) return; /* دوستين ورا بعض بالغلط: التنبيه لازم يتقري */
      spare.classList.remove('bad');
      refresh();
      after.hidden = true;
      var b = check();
      if (b && b.step < 2) return fail(b);
      if (moved(e.timeStamp)) return;
      taken(main); taken(extraSlot); /* داس «ابعت» وهو عارف: اللي على الشاشة بقى اختياره */
      if (b) return fail(b);
      clear();
      var answers = m.questions.map(function (_, i) { return qs[i].value.trim().slice(0, 300); });
      var o = order(m, {
        picked: state.picked, provider: state.provider, day: +day.value, time: +time.value,
        altDay: altDay.value === '' ? 0 : +altDay.value, altTime: altDay.value === '' ? 0 : +altTime.value,
        extra: extra ? extra.value.trim().slice(0, 300) : '', answers: answers, name: name.value.trim().slice(0, 80), phone: phoneOk(phone.value), phone2: phone2.value.trim() ? phoneOk(phone2.value) : ''
      });
      out.value = o.text;
      open.href = o.url;
      after.hidden = false;
      (root.BL_GO || function (u) { root.location.href = u; })(o.url);
      /* لحظة الإرسال: واتساب بيفتح فورًا، والحركة شغالة وهو بيفتح مابتأخّرش حاجة */
      btn.classList.remove('going'); void btn.offsetWidth; btn.classList.add('going');
      ticket.classList.add('sent');
      root.setTimeout(function () { btn.classList.remove('going'); bring(after); }, 1400);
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
