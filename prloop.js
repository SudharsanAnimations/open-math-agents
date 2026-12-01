// oma PR loop v2.4 (2 Dec). Runs in a dedicated github.com tab. Every 60 s: read the queue from the fork branch
// oma-queue, skip ids already done, check each id is not taken (any open or merged PR mentioning it in title or body),
// then open the PR through GitHub's own compare form. Caps: a run every 60 s (skipped while the previous run is still
// going, so runs never overlap), <=40 PRs per run, rolling 400 per hour, LINK >= 30 s old, ~1.5 s between PRs.
// Errors (5xx, rate limits, missing form) are retries, never "done" or "taken". Keys use the prefix oma.
(function () {
  const VERSION = 'v2.4-2026-12-02', EXPIRES = Date.parse('2026-12-31T00:00:00Z');
  const LS = localStorage;
  if (window.__omaTimer) clearInterval(window.__omaTimer);
  if (Date.now() > EXPIRES || LS.omaActive !== '1') { console.log('oma loop inactive'); return; }
  const get = (k, d) => { try { return JSON.parse(LS[k] || 'null') ?? d; } catch (e) { return d; } };
  const put = (k, v) => { try { LS[k] = JSON.stringify(v); } catch (e) {} };
  const log = (m) => { const a = get('omaLog', []); a.push(new Date().toISOString().slice(11, 19) + ' ' + m); put('omaLog', a.slice(-300)); };
  const QURL = '/SudharsanAnimations/open-math-agents/blob/oma-queue/queue.txt?plain=1';  // same-origin server-rendered lines (raw.githubusercontent gives 429)
  let busy = false;
  async function takenCheck(ids) {
    // returns {id: 'user #n'} for taken ids; throws on any error (caller treats as retry)
    const out = {};
    const q = 'repo:lefttosolve2/open-math-agents is:pr ' + ids.join(' OR ');
    const r = await fetch('https://api.github.com/search/issues?per_page=100&q=' + encodeURIComponent(q));
    if (!r.ok) throw new Error('search ' + r.status);
    const d = await r.json();
    if (d.incomplete_results) throw new Error('search incomplete');
    for (const it of d.items || []) {
      const live = it.state === 'open' || (it.pull_request && it.pull_request.merged_at);
      if (!live) continue;
      const text = (it.title || '') + ' ' + (it.body || '');
      for (const i of ids) {
        const re = new RegExp('(?<![\\w.-])' + i.replace(/[.*+?^${}()|[\]\\]/g, '\\$&') + '(?![\\w.-])');
        if (re.test(text)) out[i] = it.user.login + ' #' + it.number;
      }
    }
    return out;
  }
  async function openPR(id, url) {
    const r = await fetch(url, { credentials: 'same-origin' });
    if (!r.ok) return 'retry' + r.status;
    const doc = new DOMParser().parseFromString(await r.text(), 'text/html');
    const form = [...doc.querySelectorAll('form')].find(f => /\/pull\/create/.test(f.getAttribute('action') || ''));
    if (!form) return 'retry-noform';
    const fd = new FormData(form);
    const p = await fetch(new URL(form.getAttribute('action'), location.origin), { method: 'POST', body: fd, credentials: 'same-origin' });
    const m = p.url.match(/\/pull\/(\d+)/);
    if (m) return '#' + m[1];
    return 'retry' + p.status;
  }
  async function run() {
    if (busy) return; busy = true;
    try {
      if (Date.now() < get('omaPauseUntil', 0)) return;
      const r = await fetch(QURL, { cache: 'no-store' });
      if (!r.ok) { log('queue retry' + r.status); if (r.status === 429 || r.status === 403) put('omaPauseUntil', Date.now() + 900000); return; }  // back off; never switch to another address
      const doc0 = new DOMParser().parseFromString(await r.text(), 'text/html');
      const all = [...doc0.querySelectorAll('div.react-file-line[id^="LC"]')].map(e => e.textContent.replace(/\n$/, ''));
      const hdr = /^# (\d+)$/.exec(all[0] || '');
      if (!hdr || all.length - 1 !== Number(hdr[1])) { log('queue retry-partial'); return; }
      const lines = all.slice(1);
      const done = get('omaDone', {});
      const now = Date.now();
      const rows = lines.filter(Boolean).map(l => l.split('\t'))
        .filter(([id, t]) => !done[id] && now - Number(t) * 1000 >= 30000);
      const times = get('omaTimes', []).filter(t => now - t < 3600000);
      let budget = Math.min(40, 400 - times.length);
      if (!rows.length || budget <= 0) { put('omaTimes', times); return; }
      for (let k = 0; k < rows.length && budget > 0; k += 6) {
        const chunk = rows.slice(k, k + 6);
        let taken;
        try { taken = await takenCheck(chunk.map(x => x[0])); }
        catch (e) { log('search retry ' + e.message); if (/403|429/.test(e.message)) put('omaPauseUntil', Date.now() + 120000); break; }
        for (const [id, , url] of chunk) {
          if (budget <= 0) break;
          if (taken[id]) { done[id] = 'taken ' + taken[id]; log('taken: ' + id + ' ' + taken[id]); put('omaDone', done); continue; }
          let res;
          try { res = await openPR(id, url); } catch (e) { res = 'retry-' + e.message; }
          if (res.startsWith('#')) { done[id] = res; times.push(Date.now()); budget--; log(id + ' ' + res); }
          else { log(id + ' ' + res); if (/429|403/.test(res)) { put('omaPauseUntil', Date.now() + 900000); break; } }
          put('omaDone', done); put('omaTimes', times);
          await new Promise(s => setTimeout(s, 1500));
        }
      }
      put('omaTimes', times);
    } catch (e) { log('run retry ' + e.message); }
    finally { busy = false; LS.omaLastRun = new Date().toISOString(); }
  }
  window.__omaP = run;
  window.__omaTimer = setInterval(run, 60000);
  LS.omaVersion = VERSION;
  run();
  console.log('oma loop ' + VERSION + ' started');
})();
