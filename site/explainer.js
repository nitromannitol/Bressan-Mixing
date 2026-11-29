/* The interactive figures of index.html.  Every endpoint drawn is an exact
   state computed by construction.js; the motion between two endpoints is an
   illustrative interpolation (a strip slides, a square turns rigidly while
   shrinking so that it stays inside its place, two strips slide past each
   other).  The flow of Figure 1, the baker's map of Figure 4 and the flow of
   Lemma 4 in Figure 11 are drawn exactly at every time. */
(function () {
  'use strict';
  const C = Construction.make();
  const SC = Scenes.build(C);
  const N = C.N, B = C.B, H = C.H, TAU = C.TAU;
  const F = (cells) => SC.frac(cells);
  const reduceMotion = window.matchMedia && matchMedia('(prefers-reduced-motion: reduce)').matches;

  // ------------------------------------------------------------------ theme
  const theme = {};
  const TOKENS = ['bg', 'surface', 'ink', 'muted', 'rule', 'set', 'unset', 'accent', 'gutter', 'shade', 'veil'];
  function hexToRgb(c) {
    const m = /^#?([0-9a-f]{6})$/i.exec(c.trim());
    if (m) { const v = parseInt(m[1], 16); return [(v >> 16) & 255, (v >> 8) & 255, v & 255]; }
    const r = /rgba?\(([^)]+)\)/.exec(c);
    return r ? r[1].split(',').slice(0, 3).map((x) => parseFloat(x)) : [0, 0, 0];
  }
  function readTheme() {
    const cs = getComputedStyle(document.documentElement);
    for (const t of TOKENS) theme[t] = cs.getPropertyValue('--' + t).trim() || '#888888';
    const pack = (c) => { const [r, g, b] = hexToRgb(c); return (255 << 24) | (b << 16) | (g << 8) | r; };
    theme.packSet = pack(theme.set) >>> 0;
    theme.packUnset = pack(theme.unset) >>> 0;
  }
  readTheme();

  function tex(el, s) {
    if (!el) return;
    if (window.katex) { try { katex.render(s, el, { throwOnError: false }); return; } catch (e) { /* fall through */ } }
    el.textContent = s;
  }

  // ------------------------------------------------------------------ rasters
  // An N x N canvas whose pixel (i, N-1-j) shows cell (i, j).
  class Raster {
    constructor(n) {
      this.n = n || N;
      this.canvas = document.createElement('canvas');
      this.canvas.width = this.canvas.height = this.n;
      this.ctx = this.canvas.getContext('2d');
      this.img = this.ctx.createImageData(this.n, this.n);
      this.px = new Uint32Array(this.img.data.buffer);
      this.state = null;
    }
    put(state) {
      const n = this.n, px = this.px, a = theme.packSet, b = theme.packUnset;
      for (let j = 0; j < n; j++) {
        const r = (n - 1 - j) * n, s = j * n;
        for (let i = 0; i < n; i++) px[r + i] = state[s + i] ? a : b;
      }
      this.ctx.putImageData(this.img, 0, 0);
      this.state = state;
    }
  }

  // ------------------------------------------------------------------ geometry
  // A view shows the cells x0 <= x < x1, all heights, in a rectangle.
  function makeView(x0, x1, left, top, width) {
    const s = width / (x1 - x0);
    return { x0, x1, left, top, s, width, height: N * s,
      sx: (x) => left + (x - x0) * s, sy: (y) => top + (N - y) * s };
  }

  // Draws the raster of the state before step k, moved by fraction a of step k.
  function drawWorld(ctx, view, raster, step, a, dpr) {
    ctx.save();
    ctx.beginPath();
    ctx.rect(view.left, view.top, view.width, view.height);
    ctx.clip();
    ctx.setTransform(dpr * view.s, 0, 0, dpr * view.s, dpr * (view.left - view.x0 * view.s), dpr * view.top);
    ctx.imageSmoothingEnabled = view.s < 1;
    const src = raster.canvas;
    ctx.drawImage(src, 0, 0);
    if (step && a > 0) motion(ctx, src, step, a);
    ctx.restore();
  }

  // The illustrative motion, in the coordinates of the raster (y downward).
  function motion(ctx, src, st, a) {
    const m = st.m, dir = st.dir;
    const strips = C.strips(m);
    if (strips) {
      for (const [x0, x1, d] of strips) {
        const dy = -dir * d * a;
        ctx.drawImage(src, x0, 0, x1 - x0, N, x0, dy, x1 - x0, N);
        ctx.drawImage(src, x0, 0, x1 - x0, N, x0, dy + (dy > 0 ? -N : N), x1 - x0, N);
      }
    } else if (m.kind === 'Q') {
      ctx.fillStyle = theme.gutter;
      for (const c of m.cols) ctx.fillRect(c.x0, 0, c.l, N);
      for (const c of m.cols) {
        const n = c.l;
        for (let bottom = 0; bottom < N; bottom += n) {
          const cw = c.cw(bottom) !== (dir < 0);
          const th = (cw ? 1 : -1) * a * Math.PI / 2;
          const f = 1 / (Math.abs(Math.cos(th)) + Math.abs(Math.sin(th)));
          const cx = c.x0 + n / 2, cy = N - bottom - n / 2;
          ctx.save();
          ctx.translate(cx, cy);
          ctx.rotate(th);
          ctx.scale(f, f);
          ctx.drawImage(src, c.x0, N - bottom - n, n, n, -n / 2, -n / 2, n, n);
          ctx.restore();
        }
      }
    } else if (m.kind === 'E') {
      const d = (m.p0 - m.r0) * a;
      ctx.fillStyle = theme.gutter;
      ctx.fillRect(m.r0, 0, m.w, N);
      ctx.fillRect(m.p0, 0, m.w, N);
      ctx.save();
      ctx.shadowColor = 'rgba(0,0,0,0.35)';
      ctx.shadowBlur = 6;
      ctx.drawImage(src, m.r0, 0, m.w, N, m.r0 + d, 0, m.w, N);
      ctx.drawImage(src, m.p0, 0, m.w, N, m.p0 - d, 0, m.w, N);
      ctx.restore();
    }
  }

  // The same motion for a point (x, y) in cell units, y upward.
  function movePoint(p, st, a) {
    const m = st.m, dir = st.dir;
    let x = p[0], y = p[1];
    const strips = C.strips(m);
    if (strips) {
      for (const [x0, x1, d] of strips) if (x >= x0 && x < x1) { y += dir * d * a; break; }
    } else if (m.kind === 'Q') {
      for (const c of m.cols) {
        if (x < c.x0 || x >= c.x0 + c.l) continue;
        const n = c.l, bottom = Math.floor(y / n) * n;
        const cw = c.cw(bottom) !== (dir < 0);
        const th = -(cw ? 1 : -1) * a * Math.PI / 2;    // counterclockwise positive
        const f = 1 / (Math.abs(Math.cos(th)) + Math.abs(Math.sin(th)));
        const cx = c.x0 + n / 2, cy = bottom + n / 2, dx = x - cx, dy = y - cy;
        x = cx + f * (Math.cos(th) * dx - Math.sin(th) * dy);
        y = cy + f * (Math.sin(th) * dx + Math.cos(th) * dy);
        break;
      }
    } else if (m.kind === 'E') {
      const d = (m.p0 - m.r0) * a;
      if (x >= m.r0 && x < m.r0 + m.w) x += d; else if (x >= m.p0 && x < m.p0 + m.w) x -= d;
    }
    return [x, C.mod(y, N)];
  }

  // ------------------------------------------------------------------ drawing helpers
  function line(ctx, x0, y0, x1, y1, color, width, dash) {
    ctx.save();
    ctx.strokeStyle = color; ctx.lineWidth = width || 1;
    if (dash) ctx.setLineDash(dash);
    ctx.beginPath(); ctx.moveTo(x0, y0); ctx.lineTo(x1, y1); ctx.stroke();
    ctx.restore();
  }
  // A page can set window.QUIET_LABELS = true to draw the figures without text labels.
  const QUIET = typeof window !== 'undefined' && !!window.QUIET_LABELS;
  // On a page that sets FORWARD_TIME, the sweep scenes run forward in time:
  // the same exact states in the reverse order, each map undone.
  const FWD = typeof window !== 'undefined' && !!window.FORWARD_TIME;
  const reverseSteps = (steps) => steps.slice().reverse()
    .map((st) => Object.assign({}, st, { dir: -st.dir, tex: SC.describe(st.m, -st.dir) }));
  const endState = (init, steps) => { let s = init(); for (const st of steps) s = C.apply(s, st.m, st.dir); return s; };
  const endPoint = (p, steps) => { for (const st of steps) p = C.mapPoint(p, st.m, st.dir); return p; };
  function label(ctx, text, x, y, opt) {
    // Text with optional subscript: label(ctx, ['R', 'I'], ...).
    if (QUIET) return;
    opt = opt || {};
    ctx.save();
    ctx.fillStyle = opt.color || theme.ink;
    const size = opt.size || 13;
    ctx.font = 'italic ' + size + 'px KaTeX_Math, "Times New Roman", serif';
    ctx.textBaseline = 'alphabetic';
    const main = Array.isArray(text) ? text[0] : text, sub = Array.isArray(text) ? text[1] : null;
    const w1 = ctx.measureText(main).width;
    ctx.font = (opt.subItalic === false ? '' : 'italic ') + Math.round(size * 0.72) + 'px KaTeX_Math, "Times New Roman", serif';
    const w2 = sub ? ctx.measureText(sub).width : 0;
    let x0 = x;
    if (opt.align === 'center') x0 = x - (w1 + w2) / 2; else if (opt.align === 'right') x0 = x - w1 - w2;
    ctx.font = 'italic ' + size + 'px KaTeX_Math, "Times New Roman", serif';
    ctx.fillText(main, x0, y);
    if (sub) {
      ctx.font = (opt.subItalic === false ? '' : 'italic ') + Math.round(size * 0.72) + 'px KaTeX_Math, "Times New Roman", serif';
      ctx.fillText(sub, x0 + w1 + 0.5, y + size * 0.28);
    }
    ctx.restore();
  }
  function bracket(ctx, x0, x1, y, up, name, color) {
    const d = up ? -5 : 5;
    ctx.save();
    ctx.strokeStyle = color || theme.ink; ctx.lineWidth = 1;
    ctx.beginPath(); ctx.moveTo(x0 + 0.5, y); ctx.lineTo(x0 + 0.5, y + d); ctx.lineTo(x1 - 0.5, y + d); ctx.lineTo(x1 - 0.5, y); ctx.stroke();
    ctx.restore();
    if (name) label(ctx, name, (x0 + x1) / 2, up ? y + d - 4 : y + d + 14, { align: 'center', color: color });
  }
  function marker(ctx, x, y, shape, color) {
    ctx.save();
    ctx.lineWidth = 2;
    ctx.strokeStyle = theme.surface;
    ctx.fillStyle = color;
    ctx.beginPath();
    if (shape === 'square') ctx.rect(x - 5, y - 5, 10, 10);
    else if (shape === 'triangle') { ctx.moveTo(x, y - 6.5); ctx.lineTo(x + 6, y + 4.5); ctx.lineTo(x - 6, y + 4.5); ctx.closePath(); }
    else ctx.arc(x, y, 5.5, 0, 2 * Math.PI);
    ctx.fill(); ctx.stroke();
    ctx.restore();
  }
  // A curved arrow showing the direction of a quarter turn about (x, y).
  function turnArrow(ctx, x, y, r, clockwise, color) {
    // Screen coordinates have y downward, so a clockwise arc has increasing angle.
    const a0 = clockwise ? -2.6 : 2.6, a1 = clockwise ? 1.1 : -1.1;
    ctx.save();
    ctx.lineWidth = 3.4; ctx.strokeStyle = theme.surface;
    ctx.beginPath(); ctx.arc(x, y, r, a0, a1, !clockwise); ctx.stroke();
    ctx.lineWidth = 1.5; ctx.strokeStyle = color || theme.ink;
    ctx.beginPath(); ctx.arc(x, y, r, a0, a1, !clockwise); ctx.stroke();
    const ex = x + r * Math.cos(a1), ey = y + r * Math.sin(a1);
    const tang = a1 + (clockwise ? Math.PI / 2 : -Math.PI / 2);
    ctx.fillStyle = color || theme.ink;
    ctx.beginPath();
    ctx.moveTo(ex + 5 * Math.cos(tang), ey + 5 * Math.sin(tang));
    ctx.lineTo(ex + 4 * Math.cos(tang + 2.3), ey + 4 * Math.sin(tang + 2.3));
    ctx.lineTo(ex + 4 * Math.cos(tang - 2.3), ey + 4 * Math.sin(tang - 2.3));
    ctx.closePath(); ctx.fill();
    ctx.restore();
  }
  const fmt = (v, d) => (Math.round(v * Math.pow(10, d)) / Math.pow(10, d)).toFixed(d);

  // ------------------------------------------------------------------ icons
  const ICON = {
    restart: '<svg viewBox="0 0 16 16" aria-hidden="true"><path d="M3 3h2v10H3zM13 3v10L6 8z"/></svg>',
    back: '<svg viewBox="0 0 16 16" aria-hidden="true"><path d="M11 3v10L4 8z"/><path d="M12 3h2v10h-2z"/></svg>',
    play: '<svg viewBox="0 0 16 16" aria-hidden="true"><path d="M4 2.5v11L13.5 8z"/></svg>',
    pause: '<svg viewBox="0 0 16 16" aria-hidden="true"><path d="M3.5 2.5h3v11h-3zM9.5 2.5h3v11h-3z"/></svg>',
    fwd: '<svg viewBox="0 0 16 16" aria-hidden="true"><path d="M5 3v10l7-5z"/><path d="M2 3h2v10H2z"/></svg>',
  };

  // ------------------------------------------------------------------ the player
  const players = [];
  let activePlayer = null;

  class Player {
    constructor(fig, scene) {
      this.fig = fig;
      this.scene = scene;
      this.steps = scene.steps || [];
      this.n = this.steps.length;
      this.pos = 0;
      this.target = null;
      this.playing = false;
      this.speed = 1;
      this.touched = false;
      this.showMarkers = scene.markersOn !== false;
      this.cache = new Map();
      this.last = { k: -1, state: null };
      this.markerCache = [];
      this.markers = (scene.markers || []).map((m) => Object.assign({}, m));
      this.raster = scene.raster === false ? null : new Raster();
      this.rasterK = -1;
      this.build();
      players.push(this);
    }

    build() {
      const fig = this.fig;
      this.stage = fig.querySelector('.stage');
      this.canvas = document.createElement('canvas');
      this.canvas.setAttribute('role', 'img');
      this.canvas.setAttribute('aria-label', this.scene.alt || 'Animation');
      this.stage.appendChild(this.canvas);
      this.ctx = this.canvas.getContext('2d');
      this.nowEl = fig.querySelector('.now');
      this.readEl = fig.querySelector('.readout');
      const bar = fig.querySelector('.controls');
      const id = fig.id || ('p' + players.length);
      bar.innerHTML =
        '<div class="buttons">' +
        '<button type="button" class="icon" data-act="restart" aria-label="Back to the start" title="Back to the start (Home)">' + ICON.restart + '</button>' +
        '<button type="button" class="icon" data-act="back" aria-label="Step back one map" title="Step back (left arrow)">' + ICON.back + '</button>' +
        '<button type="button" class="icon play" data-act="play" aria-label="Play" title="Play or pause (space)">' + ICON.play + '</button>' +
        '<button type="button" class="icon" data-act="fwd" aria-label="Step forward one map" title="Step forward (right arrow)">' + ICON.fwd + '</button>' +
        '</div>' +
        '<input type="range" class="scrub" id="' + id + '-scrub" min="0" max="' + Math.max(1, this.n) + '" step="0.001" value="0" aria-label="Position in the sequence of maps">' +
        '<div class="opts">' +
        '<label class="speed">Speed <select id="' + id + '-speed" aria-label="Speed">' +
        ['0.25', '0.5', '1', '2', '4'].map((v) => '<option value="' + v + '"' + (v === '1' ? ' selected' : '') + '>' + v + '×</option>').join('') +
        '</select></label>' +
        (this.scene.noMarkers ? '' : '<label class="marks"><input type="checkbox" id="' + id + '-marks"' + (this.showMarkers ? ' checked' : '') + '> Markers</label>') +
        (this.scene.extraControls || '') +
        '</div>';
      this.playBtn = bar.querySelector('[data-act=play]');
      this.scrub = bar.querySelector('.scrub');
      bar.addEventListener('click', (ev) => {
        const b = ev.target.closest('button[data-act]');
        if (!b) return;
        this.touch();
        const act = b.dataset.act;
        if (act === 'play') this.toggle();
        else if (act === 'fwd') this.stepBy(1);
        else if (act === 'back') this.stepBy(-1);
        else if (act === 'restart') { this.pause(); this.seek(0); }
      });
      this.scrub.addEventListener('input', () => { this.touch(); this.pause(); this.seek(parseFloat(this.scrub.value)); });
      bar.querySelector('select').addEventListener('change', (ev) => { this.speed = parseFloat(ev.target.value); });
      const mk = bar.querySelector('.marks input');
      if (mk) mk.addEventListener('change', () => { this.showMarkers = mk.checked; this.draw(); });
      fig.addEventListener('pointerdown', () => { activePlayer = this; });
      fig.addEventListener('focusin', () => { activePlayer = this; });
      if (this.scene.onClick) {
        this.canvas.addEventListener('click', (ev) => {
          const r = this.canvas.getBoundingClientRect();
          this.scene.onClick(this, ev.clientX - r.left, ev.clientY - r.top);
        });
      }
      if (this.scene.setup) this.scene.setup(this, bar);
      new ResizeObserver(() => this.resize()).observe(this.stage);
      this.resize();
    }

    touch() { this.touched = true; activePlayer = this; stopTour(this); }

    resize() {
      const w = Math.max(200, this.stage.clientWidth);
      const lay = this.scene.layout(w, this);
      this.lay = lay;
      const dpr = Math.min(2, window.devicePixelRatio || 1);
      this.dpr = dpr;
      this.canvas.style.width = lay.width + 'px';
      this.canvas.style.height = lay.height + 'px';
      this.canvas.width = Math.round(lay.width * dpr);
      this.canvas.height = Math.round(lay.height * dpr);
      this.draw();
    }

    // The exact state after k steps.
    state(k) {
      if (this.last.k === k) return this.last.state;
      let s, from;
      if (this.last.k >= 0 && this.last.k <= k && k - this.last.k < 64) { s = this.last.state; from = this.last.k; }
      else {
        from = 0; s = null;
        for (const [kk, st] of this.cache) if (kk <= k && kk >= from) { from = kk; s = st; }
        if (!s) { s = this.scene.init(); from = 0; this.cache.set(0, s); }
      }
      for (let i = from; i < k; i++) {
        s = C.apply(s, this.steps[i].m, this.steps[i].dir);
        if ((i + 1) % 24 === 0 && !this.cache.has(i + 1)) this.cache.set(i + 1, s);
      }
      this.last = { k: k, state: s };
      return s;
    }

    markerAt(mk, k) {
      if (!mk.path) mk.path = [mk.p0];
      for (let i = mk.path.length - 1; i < k; i++) mk.path.push(C.mapPoint(mk.path[i], this.steps[i].m, this.steps[i].dir));
      return mk.path[k];
    }
    // The position of a marker at the fractional position pos.
    markerPos(mk, k, a) {
      const p = this.markerAt(mk, k);
      return a > 0 && k < this.n ? movePoint(p, this.steps[k], a) : p;
    }
    // A marker added at the current position k: map it back to step 0.
    addMarker(x, y, shape, color) {
      const k = Math.round(this.pos);
      let p = [Math.floor(x) + 0.5, Math.floor(y) + 0.5];
      for (let i = k - 1; i >= 0; i--) p = C.mapPoint(p, this.steps[i].m, -this.steps[i].dir);
      this.markers.push({ p0: p, shape: shape, color: color, user: true });
      this.showMarkers = true;
      const mk = this.fig.querySelector('.marks input');
      if (mk) mk.checked = true;
      this.draw();
    }

    // The step index and the fraction of its motion shown at pos.
    split() {
      const k = Math.min(this.n, Math.floor(this.pos + 1e-9));
      let a = k >= this.n ? 0 : this.pos - k;
      a = Math.min(1, a / 0.82);                   // move during 82% of the step, then hold
      a = a < 1 ? 0.5 - 0.5 * Math.cos(Math.PI * a) : 1;
      return a >= 1 ? { k: k + 1, a: 0 } : { k: k, a: a };
    }

    draw() {
      if (!this.lay) return;
      const ctx = this.ctx, dpr = this.dpr;
      ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
      ctx.clearRect(0, 0, this.lay.width, this.lay.height);
      const { k, a } = this.split();
      if (this.raster && (this.rasterK !== k || this.raster.state !== this.state(k))) {
        this.raster.put(this.state(k));
        this.rasterK = k;
      }
      this.scene.draw(this, ctx, k, a);
      if (this.scrub && document.activeElement !== this.scrub) this.scrub.value = this.pos;
      else if (this.scrub) this.scrub.value = this.pos;
      const kk = Math.min(this.n - 1, Math.floor(this.pos + 1e-9));
      const shown = this.pos >= this.n ? this.n - 1 : kk;
      if (this.nowEl && this.n && shown !== this.nowShown) {
        this.nowShown = shown;
        const st = this.steps[shown];
        const head = this.scene.stepWord ? this.scene.stepWord(shown, this) : 'Map ' + (shown + 1) + ' of ' + this.n + ': ';
        this.nowEl.innerHTML = '<span class="count"></span> <span class="tex"></span>';
        this.nowEl.querySelector('.count').textContent = head;
        if (st && st.tex) tex(this.nowEl.querySelector('.tex'), st.tex);
      }
      if (this.scene.readout && this.readEl) this.scene.readout(this, this.readEl, k, a);
    }

    seek(pos) {
      this.pos = Math.max(0, Math.min(this.n, pos));
      this.draw();
    }
    duration(k) {
      const st = this.steps[Math.max(0, Math.min(this.n - 1, k))];
      return (this.scene.dur ? this.scene.dur(st, k, this) : 1.2) / this.speed;
    }
    play() {
      if (this.pos >= this.n - 1e-9) this.seek(0);
      this.target = null;
      this.setPlaying(true);
    }
    pause() { this.target = null; this.setPlaying(false); }
    toggle() { if (this.playing) this.pause(); else this.play(); }
    stepBy(d) {
      const base = d > 0 ? Math.floor(this.pos + 1e-9) + 1 : Math.ceil(this.pos - 1e-9) - 1;
      const t = Math.max(0, Math.min(this.n, base));
      if (t === this.pos) return;
      this.target = t;
      this.setPlaying(true, true);
    }
    setPlaying(on, stepping) {
      this.playing = on;
      this.playBtn.innerHTML = on && !stepping ? ICON.pause : ICON.play;
      this.playBtn.setAttribute('aria-label', on && !stepping ? 'Pause' : 'Play');
      if (on) ensureLoop();
    }
    advance(dt) {
      if (!this.playing) return;
      if (this.target !== null) {
        const dirn = Math.sign(this.target - this.pos);
        const k = dirn > 0 ? Math.floor(this.pos + 1e-9) : Math.ceil(this.pos - 1e-9) - 1;
        let p = this.pos + dirn * dt / this.duration(Math.max(0, k));
        if ((dirn > 0 && p >= this.target) || (dirn < 0 && p <= this.target)) { p = this.target; this.target = null; this.setPlaying(false); }
        this.pos = p;
      } else {
        const k = Math.floor(this.pos + 1e-9);
        let p = this.pos + dt / this.duration(k);
        if (p >= this.n) { p = this.n; this.setPlaying(false); if (this.onEnd) this.onEnd(); }
        this.pos = p;
      }
      this.draw();
    }
  }

  let looping = false, lastT = 0;
  function ensureLoop() {
    if (looping) return;
    looping = true; lastT = performance.now();
    requestAnimationFrame(loop);
  }
  function loop(t) {
    // The time stamp of the first frame can precede the time at which the loop was started.
    const dt = Math.max(0, Math.min(0.1, (t - lastT) / 1000));
    lastT = t;
    let any = false;
    for (const p of players) if (p.playing) { p.advance(dt); any = true; }
    if (any) requestAnimationFrame(loop); else looping = false;
  }

  // Keyboard: the figure last touched, or else the one most in view.
  document.addEventListener('keydown', (ev) => {
    const tag = (document.activeElement && document.activeElement.tagName) || '';
    if (['INPUT', 'SELECT', 'TEXTAREA'].includes(tag) && document.activeElement.type !== 'range') return;
    if (ev.metaKey || ev.ctrlKey || ev.altKey) return;
    const p = (activePlayer && inView(activePlayer.fig)) ? activePlayer : mostVisible();
    if (!p) return;
    const k = ev.key;
    if (k === ' ' && tag !== 'BUTTON') { ev.preventDefault(); p.touch(); p.toggle(); }
    else if (k === 'ArrowRight') { ev.preventDefault(); p.touch(); p.stepBy(1); }
    else if (k === 'ArrowLeft') { ev.preventDefault(); p.touch(); p.stepBy(-1); }
    else if (k === 'Home') { ev.preventDefault(); p.touch(); p.pause(); p.seek(0); }
    else if (k === 'End') { ev.preventDefault(); p.touch(); p.pause(); p.seek(p.n); }
    else if (k === 'm' || k === 'M') {
      const box = p.fig.querySelector('.marks input');
      if (box) { box.checked = !box.checked; p.showMarkers = box.checked; p.draw(); }
    }
  });
  function inView(el) { const r = el.getBoundingClientRect(); return r.bottom > 0 && r.top < innerHeight; }
  function mostVisible() {
    let best = null, area = 0;
    for (const p of players) {
      const r = p.fig.getBoundingClientRect();
      const v = Math.max(0, Math.min(innerHeight, r.bottom) - Math.max(0, r.top));
      if (v > area) { area = v; best = p; }
    }
    return best;
  }

  // Each figure plays once by itself when it first comes into view.
  const seen = new IntersectionObserver((entries) => {
    for (const e of entries) {
      const p = players.find((q) => q.fig === e.target);
      if (!p) continue;
      if (e.isIntersecting && e.intersectionRatio > 0.55 && !p.autoplayed && !p.touched && !reduceMotion && !tour) {
        p.autoplayed = true;
        p.play();
      } else if (!e.isIntersecting && p.playing && !p.touched && !tour) p.pause();
    }
  }, { threshold: [0, 0.55] });

  // "Play all animations of this section": each figure of the disproof in turn.
  let tour = null;
  function stopTour(except) {
    if (!tour) return;
    const t = tour; tour = null;
    for (const p of t.list) if (p !== except) { p.onEnd = null; }
    const btn = document.getElementById('tour');
    if (btn) btn.textContent = 'Play all animations of this section';
  }
  function startTour() {
    const list = players.filter((p) => p.fig.dataset.tour === 'yes');
    tour = { list: list, i: 0 };
    const btn = document.getElementById('tour');
    if (btn) btn.textContent = 'Stop';
    const next = () => {
      if (!tour) return;
      if (tour.i >= list.length) { stopTour(); return; }
      const p = list[tour.i++];
      p.fig.scrollIntoView({ behavior: reduceMotion ? 'auto' : 'smooth', block: 'center' });
      p.seek(0);
      p.onEnd = () => { p.onEnd = null; setTimeout(next, 1400); };
      setTimeout(() => { if (tour) p.play(); }, 700);
    };
    next();
  }

  // ------------------------------------------------------------------ the figures of the disproof
  const stepsOf = (sc) => sc.steps;

  // The torus, as one square view with optional margins.
  function torusLayout(w, top, bottom, maxSide) {
    const side = Math.min(w, maxSide || 520);
    const left = Math.round((w - side) / 2);
    return { width: w, height: side + (top || 0) + (bottom || 0), view: makeView(0, N, left, top || 0, side) };
  }
  function frame(ctx, v) {
    ctx.save(); ctx.strokeStyle = theme.rule; ctx.lineWidth = 1;
    ctx.strokeRect(v.left - 0.5, v.top - 0.5, v.width + 1, v.height + 1); ctx.restore();
  }
  function drawMarkers(P, ctx, view, k, a) {
    if (!P.showMarkers) return;
    for (const mk of P.markers) {
      const [x, y] = P.markerPos(mk, k, a);
      if (x < view.x0 || x > view.x1) continue;
      marker(ctx, view.sx(x), view.sy(y), mk.shape, mk.color === 'ink' ? theme.ink : theme.accent);
    }
  }
  function squareGrid(ctx, v, x0, x1, n, color) {
    ctx.save(); ctx.strokeStyle = color; ctx.lineWidth = 1;
    ctx.beginPath();
    for (let y = n; y < N; y += n) { ctx.moveTo(v.sx(x0), Math.round(v.sy(y)) + 0.5); ctx.lineTo(v.sx(x1), Math.round(v.sy(y)) + 0.5); }
    for (let x = x0; x <= x1; x += n) { ctx.moveTo(Math.round(v.sx(x)) + 0.5, v.top); ctx.lineTo(Math.round(v.sx(x)) + 0.5, v.top + v.height); }
    ctx.stroke(); ctx.restore();
  }
  function tallyHTML(rows) {
    return '<dl class="tally">' + rows.map((r) => '<div class="' + (r.cls || '') + '"><dt>' + r.name + '</dt><dd>' + r.value + '</dd></div>').join('') + '</dl>';
  }
  function setHTML(el, html) { if (el._html !== html) { el.innerHTML = html; el._html = html; } }
  // The cost of the completed steps and of the fraction a of step k.
  function tally(steps, k, a, upto) {
    let sh = 0, tu = 0;
    const lim = upto === undefined ? steps.length : upto;
    for (let i = 0; i < Math.min(k, lim); i++) { const c = steps[i].cost || (steps[i].cost = C.cost(steps[i].m)); sh += c.shear; tu += c.turn; }
    if (a > 0 && k < lim) { const c = steps[k].cost || (steps[k].cost = C.cost(steps[k].m)); sh += a * c.shear; tu += a * c.turn; }
    return { sh: sh, tu: tu };
  }

  // Figure 5: two refinements.
  const scenes = {};
  scenes.goal = {
    steps: stepsOf(SC.scenes.goal), init: SC.scenes.goal.init, noMarkers: true, markersOn: false,
    alt: 'The lower half of the torus, carried to the stripes of period 1/8 and then to the stripes of period 1/64.',
    layout: (w) => torusLayout(w, 0, 0, 460),
    dur: (st) => (st.part === 'T' ? 1.6 : 2.2),
    draw(P, ctx, k, a) {
      const v = P.lay.view;
      drawWorld(ctx, v, P.raster, P.steps[k], a, P.dpr);
      const st = P.steps[Math.min(k, P.n - 1)];
      if (st && st.width === 64 && (k < 2 || (k === 2 && a === 0))) squareGrid(ctx, v, 0, N, 64, theme.veil);
      frame(ctx, v);
    },
    stepWord: (i) => (i < 2 ? 'Width 1/8, ' : 'Width 1/64, ') + (i % 2 === 0 ? 'translations: ' : 'quarter turns: '),
    readout(P, el, k) {
      const t = ['The lower half A<sub>1</sub>.',
        'The right half of every column of width 1/8 has been translated by 1/2: one half of every square of side 1/8 is blue.',
        'The stripes A<sub>1/8</sub>.',
        'The right half of every column of width 1/64 has been translated by 1/16: one half of every square of side 1/64 is blue.',
        'The stripes A<sub>1/64</sub>.'][k];
      setHTML(el, '<p>' + t + '</p>');
    },
  };

  // Figure 6: one column.
  {
    const sc = SC.scenes.column, e = sc.e, l = sc.l;
    const targets = [[e - 10.5, N / 2 - 160.5], [e - 22.5, N / 2 + 96.5], [17.5, 60.5]];
    scenes.column = {
      steps: stepsOf(sc), init: sc.init,
      markers: [{ p0: targets[0], shape: 'circle' }, { p0: targets[1], shape: 'square', color: 'ink' }, { p0: targets[2], shape: 'triangle' }],
      alt: 'One column of width 1/8: its right half translated by half a period, then each square turned a quarter turn.',
      layout(w) {
        // Show the column and as much of the torus to its right as fits in the stage.
        const height = Math.min(440, Math.max(400, 1.3 * w)), s = height / N;
        const x1 = Math.min(N, Math.floor(w / s / 8) * 8);
        const v = makeView(0, x1, Math.round((w - x1 * s) / 2), 26, x1 * s);
        return { width: w, height: height + 54, view: v };   // 26 above for the bracket of R_I, 28 below for that of I
      },
      dur: (st) => (st.part === 'T' ? 2.2 : 2.8),
      draw(P, ctx, k, a) {
        const v = P.lay.view;
        drawWorld(ctx, v, P.raster, P.steps[k], a, P.dpr);
        ctx.save(); ctx.fillStyle = theme.veil; ctx.globalAlpha = 0.78;
        ctx.fillRect(v.sx(e), v.top, v.sx(v.x1) - v.sx(e), v.height); ctx.restore();
        squareGrid(ctx, v, 0, e, l, theme.surface);
        line(ctx, v.sx(e - l / 2) + 0.5, v.top, v.sx(e - l / 2) + 0.5, v.top + v.height, theme.surface, 1, [3, 3]);
        bracket(ctx, v.sx(e - l / 2), v.sx(e), v.top - 4, true, ['R', 'I']);
        bracket(ctx, v.sx(0), v.sx(e), v.top + v.height + 2, false, null);
        // Before and during the turns, show their directions (those of Q_I^{-1}).
        if ((k === 1 && a > 0) || (k === 1 && a === 0)) {
          for (let b = 0; b < N; b += l) {
            const cw = !C.inA(b, l);              // Q_I^{-1}: counterclockwise in the squares of A_{Bl}
            turnArrow(ctx, v.sx(e - l / 2), v.sy(b + l / 2), Math.max(7, v.s * l * 0.24), cw, theme.ink);
          }
        }
        drawMarkers(P, ctx, v, k, a);
        frame(ctx, v);
        label(ctx, 'I', v.sx(e / 2), v.top + v.height + 22, { align: 'center' });
      },
      stepWord: (i) => (i === 0 ? 'Map 1 of 2, translation of the right half: ' : 'Map 2 of 2, quarter turns of the squares: '),
      readout(P, el, k) {
        const t = ['In the column the blue set is A<sub>Bℓ</sub>: each square is blue or white.',
          'In the lower four squares the left half is blue, and in the upper four the right half.',
          'The lower half of each square is blue: in the column the blue set is A<sub>ℓ</sub>.'][k];
        setHTML(el, '<p>' + t + '</p>');
      },
    };
  }

  // Figure 7: a separate shear at each width, and its cost.
  scenes.direct = {
    steps: stepsOf(SC.scenes.direct), init: SC.scenes.direct.init, noMarkers: true, markersOn: false,
    alt: 'The two refinements, with the profile of each shear below the torus and the cost of the maps applied so far.',
    layout(w) { const L = torusLayout(w, 0, 112, 440); L.profileTop = L.view.top + L.view.height + 14; return L; },
    dur: (st) => (st.part === 'T' ? 2.0 : 2.0),
    draw(P, ctx, k, a) {
      const v = P.lay.view;
      drawWorld(ctx, v, P.raster, P.steps[k], a, P.dpr);
      frame(ctx, v);
      // The displacement profile s(x) of the latest translation.
      const ti = (k < P.n && P.steps[k].part === 'T' && a > 0) ? k : (k > 0 && P.steps[k - 1].part === 'T' ? k - 1 : -1);
      const top = P.lay.profileTop, h = 60, base = top + 8;
      ctx.save();
      line(ctx, v.left, base + 0.5, v.left + v.width, base + 0.5, theme.rule, 1);
      if (ti >= 0) {
        const st = P.steps[ti], d = -st.m.strips[0][2] * st.dir;   // a positive number: Delta
        const yv = (x) => { for (const [x0, x1] of st.m.strips) if (x >= x0 && x < x1) return base + h * (d / (N / 2)) * 0.9; return base; };
        ctx.strokeStyle = theme.accent; ctx.lineWidth = 2; ctx.beginPath();
        let prev = yv(0); ctx.moveTo(v.sx(0), prev);
        for (let x = 1; x <= N; x++) { const y = x < N ? yv(x) : yv(0); if (y !== prev) { ctx.lineTo(v.sx(x), prev); ctx.lineTo(v.sx(x), y); prev = y; } }
        ctx.lineTo(v.sx(N), prev); ctx.stroke();
        ctx.fillStyle = theme.muted; ctx.font = '12px system-ui, sans-serif';
        const jumps = 2 * st.m.strips.length, delta = F(d);
        if (!QUIET) ctx.fillText(jumps + ' jumps of size ' + delta.replace(/\\tfrac\{(\d+)\}\{(\d+)\}/, '$1/$2') + ', total variation ' + fmt(jumps * d / N, 0), v.left, base + h + 18);
      } else {
        ctx.fillStyle = theme.muted; ctx.font = '12px system-ui, sans-serif';
        if (!QUIET) ctx.fillText('Profile of the shear (this map is not a shear)', v.left, base + h + 18);
      }
      ctx.restore();
    },
    stepWord: (i) => (i < 2 ? 'Width 1/8, ' : 'Width 1/64, ') + (i % 2 === 0 ? 'translations: ' : 'quarter turns: '),
    readout(P, el, k, a) {
      const t = tally(P.steps, k, a);
      setHTML(el, tallyHTML([
        { name: 'Cost of the shears', value: fmt(t.sh, 2) },
        { name: 'Cost of the turns, at most', value: fmt(t.tu, 2) + ' <span class="unit">× C</span>' },
        { name: 'Cost of the shears at both widths', value: 'BJ = 16', cls: 'note' },
      ]));
    },
  };

  // Figures 8 and 9: one column, enlarged, with the diagram of positions against labels.
  function sweepScene(sc, nested, fwd) {
    const e = sc.e, l = sc.l, t1 = sc.t1, t2 = sc.t2, x1 = sc.window[1];
    let steps = stepsOf(sc);
    const qIndex = steps.findIndex((st) => st.m.kind === 'Q' && st.m.e === e && st.m.l === l);
    // Markers: material that is in R_I (circles) and in P_I (squares) just after Q_I.
    const marks = [];
    const ys = [64.5, 192.5, 320.5, 448.5];
    for (const y of ys) {
      marks.push({ at: [e - l / 4 + 0.5, y], shape: 'circle' });
      marks.push({ at: [e + 5 * l / 4 + 0.5, y + 32], shape: 'square', color: 'ink' });
    }
    if (nested) marks.push({ at: [e + 3 * H - 1.5, 260.5], shape: 'triangle', fine: e + 3 * H });
    for (const mk of marks) {
      let p = mk.at;
      const upto = mk.fine ? steps.findIndex((st) => st.m.kind === 'Q' && st.m.e === mk.fine && st.m.l === H) + 1 : qIndex + 1;
      for (let i = upto - 1; i >= 0; i--) p = C.mapPoint(p, steps[i].m, -steps[i].dir);
      mk.p0 = p;
    }
    const fineEx = [];
    if (nested) for (const st of steps) if (st.m.kind === 'E' && st.m.l === H && st.m.role === 'out') {
      const back = steps.find((s2) => s2.m.kind === 'E' && s2.m.e === st.m.e && s2.m.l === H && s2.m.role === 'back');
      if (back) fineEx.push({ m: st.m, s1: st.m.label, s2: back.m.label });
    }
    let init = sc.init;
    if (fwd) {
      const back = steps;
      for (const mk of marks) mk.p0 = endPoint(mk.p0, back);
      let fin = null;
      init = () => fin || (fin = endState(sc.init, back));
      steps = reverseSteps(back);
    }
    const labelOf = (P, k, a) => {           // the label of the map being applied
      if (k >= P.n) return steps[P.n - 1].m.label;
      if (a > 0) return steps[k].m.label;
      return k > 0 ? steps[k - 1].m.label : (fwd ? steps[0].m.label : e);
    };
    return {
      steps: steps, init: init, markers: marks,
      alt: nested ? 'One column of width 1/8 with every map whose label lies between its right edge and its second label, and the diagram of positions against labels.'
        : 'One column of width 1/8: the line x = t, the exchange of the right half of the column with a strip to the right of the line, the translation by the shears, and the second exchange.',
      layout(w) {
        const side = Math.min(210, w);
        const left = Math.round((w - side) / 2), top = 24;
        const v = makeView(0, x1, left, top, side);
        const dTop = top + v.height + 40, dH = 64 * v.s * 1.6;
        return { width: w, height: dTop + dH + 22, view: v, dTop: dTop, dH: dH };
      },
      dur(st) {
        if (st.m.kind === 'S') return st.lift ? 0.55 : 0.32;
        if (st.m.l === H) return 0.9;
        return st.m.kind === 'Q' ? 2.4 : 2.6;
      },
      draw(P, ctx, k, a) {
        const v = P.lay.view;
        drawWorld(ctx, v, P.raster, P.steps[k], a, P.dpr);
        const t = labelOf(P, k, a);
        // Strips R_I and P_I, and the column I.
        line(ctx, v.sx(e - l / 2) + 0.5, v.top, v.sx(e - l / 2) + 0.5, v.top + v.height, theme.surface, 1, [3, 3]);
        for (const x of [e - l / 2, e, e + l, e + 3 * l / 2]) line(ctx, Math.round(v.sx(x)) + 0.5, v.top, Math.round(v.sx(x)) + 0.5, v.top + v.height, theme.ink, 1, [2, 3]);
        bracket(ctx, v.sx(e - l / 2), v.sx(e), v.top - 4, true, ['R', 'I']);
        bracket(ctx, v.sx(e + l), v.sx(e + 3 * l / 2), v.top - 4, true, ['P', 'I']);
        // The line {x = t}.
        if (t <= x1) {
          const xs = v.sx(t);
          line(ctx, xs, v.top - 2, xs, v.top + v.height + 2, theme.accent, 2.5);
          ctx.save(); ctx.fillStyle = theme.accent; ctx.beginPath(); ctx.moveTo(xs, v.top + v.height + 2); ctx.lineTo(xs + 6, v.top + v.height + 10); ctx.lineTo(xs - 6, v.top + v.height + 10); ctx.fill(); ctx.restore();
        }
        drawMarkers(P, ctx, v, k, a);
        frame(ctx, v);
        bracket(ctx, v.sx(0), v.sx(e), v.top + v.height + 14, false, 'I');
        // The space-time diagram: position x across, label t upward, from e to e + l.
        const top = P.lay.dTop, dh = P.lay.dH, ty = (tt) => top + dh * (1 - (tt - e) / l);
        ctx.save();
        ctx.fillStyle = theme.shade;
        ctx.beginPath(); ctx.moveTo(v.sx(e), ty(e)); ctx.lineTo(v.sx(x1), ty(e)); ctx.lineTo(v.sx(x1), ty(e + l)); ctx.lineTo(v.sx(e + l), ty(e + l)); ctx.closePath(); ctx.fill();
        ctx.strokeStyle = theme.surface; ctx.lineWidth = 1;
        for (let s = e + TAU / 2; s < e + l; s += TAU) { ctx.beginPath(); ctx.moveTo(v.sx(s), ty(s) + 0.5); ctx.lineTo(v.sx(x1), ty(s) + 0.5); ctx.stroke(); }
        const block = (x0, xa, ta, tb, color) => { ctx.fillStyle = color; ctx.fillRect(v.sx(x0), ty(tb), v.sx(xa) - v.sx(x0), ty(ta) - ty(tb)); };
        block(e - l / 2, e, e, t1, theme.set); block(e + l, e + 3 * l / 2, t1, t2, theme.set); block(e - l / 2, e, t2, e + l, theme.set);
        block(e + l, e + 3 * l / 2, e, t1, theme.muted); block(e - l / 2, e, t1, t2, theme.muted); block(e + l, e + 3 * l / 2, t2, e + l, theme.muted);
        for (const fx of fineEx) {
          block(fx.m.p0, fx.m.p0 + fx.m.w, fx.s1, fx.s2, theme.set);
          block(fx.m.r0, fx.m.r0 + fx.m.w, fx.s1, fx.s2, theme.muted);
        }
        line(ctx, v.sx(e), ty(e), v.sx(e + l), ty(e + l), theme.ink, 1);
        // Positions of the line not reached yet: above t, or below t forward in time.
        ctx.globalAlpha = 0.62; ctx.fillStyle = theme.bg;
        if (!fwd) ctx.fillRect(v.left - 1, ty(e + l) - 1, v.width + 2, Math.max(0, ty(Math.min(e + l, t)) - ty(e + l)) + 1);
        else { const tt = Math.max(e, Math.min(e + l, t)); ctx.fillRect(v.left - 1, ty(tt), v.width + 2, Math.max(0, ty(e) - ty(tt)) + 1); }
        ctx.globalAlpha = 1;
        line(ctx, v.left - 6, ty(Math.min(t, e + l)), v.left + v.width, ty(Math.min(t, e + l)), theme.accent, 2);
        ctx.strokeStyle = theme.rule; ctx.strokeRect(v.left - 0.5, top - 0.5, v.width + 1, dh + 1);
        ctx.restore();
        label(ctx, ['t', '1'], v.left - 8, ty(t1) + 4, { align: 'right' });
        label(ctx, ['t', '2'], v.left - 8, ty(t2) + 4, { align: 'right' });
        label(ctx, 't', v.left - 8, ty(e + l) + 10, { align: 'right', color: theme.muted });
        label(ctx, 'x', v.left + v.width + 5, top + dh + 4, { color: theme.muted });
      },
      stepWord: (i) => 'Map ' + (i + 1) + ' of ' + steps.length + ': ',
      readout(P, el, k, a) {
        let lifts = 0;
        for (let i = 0; i < Math.min(k, P.n); i++) if (steps[i].lift) lifts++;
        const partial = k < P.n && steps[k].lift ? a : 0;
        const lift = (lifts + partial) / 32;
        const t = tally(steps, k, a);
        const pct = Math.min(100, lift / 0.5 * 100);
        let html = '<div class="lift"><div class="lift-head"><span>Translation of the content of <i>R<sub>I</sub></i> by the shears</span><b>' +
          (lifts + (partial > 0 ? 1 : 0)) + ' × Bτ = ' + fmt(lift, 3) + '</b></div>' +
          '<div class="meter" role="meter" aria-valuemin="0" aria-valuemax="0.5" aria-valuenow="' + fmt(lift, 3) + '"><i style="width:' + pct.toFixed(1) + '%"></i></div>' +
          '<div class="lift-foot"><span>0</span><span>Δ = Bℓ/2 = 1/2</span></div></div>';
        html += tallyHTML([
          { name: 'Cost of the shears so far', value: fmt(t.sh, 3) },
          { name: 'Cost of the turns so far, at most', value: fmt(t.tu, 3) + ' <span class="unit">× C</span>' },
          { name: nested ? 'Cost of separate shears for the same right halves' : 'Cost of a separate shear for <i>R<sub>I</sub></i>', value: nested ? '1 + 6 × 1/8 = 1.75' : '2Δ = 1', cls: 'note' },
        ]);
        setHTML(el, html);
      },
    };
  }
  scenes.sweep = sweepScene(SC.scenes.sweep, false, FWD);
  scenes.nested = sweepScene(SC.scenes.nested, true, FWD);

  // Figure 10: the whole torus.
  {
    const sc = SC.scenes.whole;
    let fw = sc.forward;
    const marks = [];
    // Material of R_I and P_I of the column [1/8, 1/4) at its label t_1.
    let steps = stepsOf(sc);
    const q = steps.findIndex((st) => st.m.kind === 'Q' && st.m.e === 128 && st.m.l === 64);
    for (const [x, y, shape, color] of [[112.5, 100.5, 'circle'], [112.5, 356.5, 'circle'], [208.5, 140.5, 'square', 'ink'], [208.5, 396.5, 'square', 'ink']]) {
      let p = [x, y];
      for (let i = q; i >= 0; i--) p = C.mapPoint(p, steps[i].m, -steps[i].dir);
      marks.push({ p0: p, shape: shape, color: color });
    }
    let init = sc.init;
    if (FWD) {
      const back = steps.slice(0, fw);
      for (const mk of marks) mk.p0 = endPoint(mk.p0, back);
      let fin = null;
      init = () => fin || (fin = endState(sc.init, back));
      steps = steps.slice(fw);
      fw = 0;
    }
    scenes.whole = {
      steps: steps, init: init, markers: marks,
      alt: 'The maps of W on the torus in increasing order of their labels, followed by their inverses in the reverse order.',
      layout: (w) => torusLayout(w, 16, 22, 560),
      dur(st, k) {
        const back = FWD ? 0.6 : (k >= fw ? 0.45 : 1);
        if (st.m.kind === 'S') return 0.07 * back;
        if (st.m.kind === 'T') return 0.8 * back;
        return (st.m.l >= 64 ? 1.0 : 0.11) * back;
      },
      draw(P, ctx, k, a) {
        const v = P.lay.view;
        drawWorld(ctx, v, P.raster, P.steps[k], a, P.dpr);
        const kk = a > 0 ? k : Math.max(0, k - 1);
        const st = P.steps[Math.min(kk, P.n - 1)];
        if (st && st.m.label !== undefined && st.m.label <= N && (k > 0 || a > 0) && k < P.n + 1) {
          const xs = v.sx(st.m.label);
          line(ctx, xs, v.top - 4, xs, v.top + v.height + 4, theme.accent, 2);
        }
        if (st && a > 0 && (st.m.kind === 'E')) {
          ctx.save(); ctx.strokeStyle = theme.accent; ctx.lineWidth = 1.5;
          ctx.strokeRect(v.sx(st.m.r0), v.top, v.s * st.m.w, v.height);
          ctx.strokeRect(v.sx(st.m.p0), v.top, v.s * st.m.w, v.height); ctx.restore();
        }
        drawMarkers(P, ctx, v, k, a);
        frame(ctx, v);
        ctx.save(); ctx.fillStyle = theme.muted; ctx.font = '12px system-ui, sans-serif';
        const lab = st && st.m.label !== undefined ? 't = ' + (st.m.label / N).toFixed(4) : '';
        if (!QUIET) ctx.fillText((k < fw || (k === fw && a === 0) ? 'W' : 'W⁻¹') + (k > 0 || a > 0 ? '   ' + lab : ''), v.left, v.top + v.height + 17);
        ctx.restore();
      },
      onClick(P, x, y) {
        const v = P.lay.view;
        const cx = v.x0 + (x - v.left) / v.s, cy = N - (y - v.top) / v.s;
        if (cx < 0 || cx >= N || cy < 0 || cy >= N) return;
        P.addMarker(cx, cy, 'triangle');
      },
      stepWord: (i) => (i < fw ? 'W, map ' + (i + 1) + ' of ' + fw + ': ' : 'W⁻¹, map ' + (i - fw + 1) + ' of ' + fw + ': '),
      readout(P, el, k, a) {
        const t = tally(P.steps, k, a, fw);
        setHTML(el, tallyHTML([
          { name: 'Cost of the shears and translations of W', value: fmt(t.sh, 2) },
          { name: 'Cost of the turns of W, at most', value: fmt(t.tu, 2) + ' <span class="unit">× C</span>' },
          { name: 'Cost of a separate shear at each width', value: 'BJ = 16', cls: 'note' },
        ]) + '<p class="hint">A click on the picture adds a marker, which the maps then move.</p>');
      },
    };
  }

  // Figure 11: Lemma 4.
  {
    let p = 4, tf = Construction.turnFlow(4), costs = {};
    const R = 220;
    const img = document.createElement('canvas'); img.width = img.height = R;
    const ictx = img.getContext('2d'), idata = ictx.createImageData(R, R), ipx = new Uint32Array(idata.data.buffer);
    const levels = [0.2, 0.375, 0.55, 0.725, 0.9];
    const costOf = (pp) => costs[pp] || (costs[pp] = (() => { const r = Construction.turnFieldCost(pp, 300); return r.integral * r.period / 4; })());
    scenes.lemma4 = {
      steps: [{ tex: '\\text{the flow of } w=\\chi(H)\\nabla^\\perp H \\text{ for a quarter of the period } 2|G|' }],
      init: () => null, raster: false, noMarkers: false, markersOn: true,
      alt: 'The level curves of H in the square, and the image of the left half of the square under the flow of w.',
      extraControls: '<label class="pick">p <select id="lemma4-p" aria-label="The exponent p">' + [1, 2, 4, 8, 16].map((v) => '<option' + (v === 4 ? ' selected' : '') + '>' + v + '</option>').join('') + '</select></label>',
      setup(P, bar) {
        bar.querySelector('#lemma4-p').addEventListener('change', (ev) => { p = +ev.target.value; tf = Construction.turnFlow(p); P.draw(); });
      },
      layout(w) { const side = Math.min(w, 360); return { width: w, height: side, side: side, left: Math.round((w - side) / 2) }; },
      dur: () => 4.5,
      draw(P, ctx, k, a) {
        const side = P.lay.side, left = P.lay.left;
        const s = (k >= 1 ? 1 : a) * tf.period / 4;
        const [sr, sg, sb] = hexToRgb(theme.set), [ur, ug, ub] = hexToRgb(theme.unset);
        const blue = (255 << 24) | (sb << 16) | (sg << 8) | sr, pale = (255 << 24) | (ub << 16) | (ug << 8) | ur;
        for (let j = 0; j < R; j++) for (let i = 0; i < R; i++) {
          const x = -1 + (2 * i + 1) / R, y = 1 - (2 * j + 1) / R;
          const q = s > 0 ? tf.flow(x, y, -s) : [x, y];
          ipx[j * R + i] = q[0] < 0 ? blue : pale;
        }
        ictx.putImageData(idata, 0, 0);
        ctx.save(); ctx.imageSmoothingEnabled = true; ctx.drawImage(img, left, 0, side, side); ctx.restore();
        const X = (x) => left + (x + 1) / 2 * side, Y = (y) => (1 - y) / 2 * side;
        // The set where the flow differs from the quarter turn: {H < alpha} and {H > beta}.
        ctx.save();
        ctx.fillStyle = theme.veil; ctx.globalAlpha = 0.55;
        ctx.beginPath(); ctx.rect(left, 0, side, side);
        const curve = (c, rev) => {
          const pts = [];
          for (let i = 0; i <= 240; i++) { const ph = 2 * Math.PI * i / 240 * (rev ? -1 : 1); const r = c * tf.radius(ph); pts.push([X(r * Math.cos(ph)), Y(r * Math.sin(ph))]); }
          return pts;
        };
        const cb = Math.sqrt(2 * tf.beta), ca = Math.sqrt(2 * tf.alpha);
        let pts = curve(cb, true); ctx.moveTo(pts[0][0], pts[0][1]); for (const q of pts) ctx.lineTo(q[0], q[1]); ctx.closePath();
        pts = curve(ca, false); ctx.moveTo(pts[0][0], pts[0][1]); for (const q of pts) ctx.lineTo(q[0], q[1]); ctx.closePath();
        ctx.fill('evenodd');
        ctx.restore();
        // Level curves of H and the boundary of G.
        for (const c of levels.concat([1])) {
          ctx.save(); ctx.strokeStyle = theme.ink; ctx.lineWidth = c === 1 ? 1 : 0.8; if (c === 1) ctx.setLineDash([2, 3]);
          ctx.globalAlpha = c === 1 ? 0.8 : 0.55;
          const pp = curve(c, false); ctx.beginPath(); ctx.moveTo(pp[0][0], pp[0][1]); for (const q of pp) ctx.lineTo(q[0], q[1]); ctx.stroke(); ctx.restore();
        }
        // Points on the level curves, all moved by the same time.
        if (P.showMarkers) {
          for (const c of levels.slice(1)) {
            for (let j = 0; j < 4; j++) {
              const phi0 = Math.PI / 4 + j * Math.PI / 2, r0 = c * tf.radius(phi0);
              const q = tf.flow(r0 * Math.cos(phi0), r0 * Math.sin(phi0), s);
              marker(ctx, X(q[0]), Y(q[1]), 'circle', theme.accent);
            }
          }
        }
        ctx.save(); ctx.strokeStyle = theme.rule; ctx.strokeRect(left - 0.5, -0.5 + 0.5, side + 1, side); ctx.restore();
      },
      stepWord: () => 'Time 0 to 2|G|/4: ',
      readout(P, el, k, a) {
        const s = (k >= 1 ? 1 : a) * tf.period / 4;
        setHTML(el, tallyHTML([
          { name: 'p', value: String(p) },
          { name: 'Period 2|G| on every level curve', value: fmt(tf.period, 4) },
          { name: 'Time', value: fmt(s, 3) + ' of ' + fmt(tf.period / 4, 3) },
          { name: 'Cost of the quarter turn of (−1,1)²', value: fmt(costOf(p), 1) },
          { name: 'Cost of the quarter turn of a square of side s', value: fmt(costOf(p) / 4, 1) + ' s²', cls: 'note' },
        ]));
      },
    };
  }

  // Figure 12: the cost of the shears.
  {
    const ns = []; for (let n = 8; n <= 64; n += 4) ns.push(n);
    const row = (n) => {
      let sum = 0; for (let j = 1; j <= n; j++) sum += Math.pow(n, j - 1 - n);
      const L = n * Math.log(n);
      return { n: n, L: L, direct: n * n, sweep: 2 * n + 2 * n * sum, turns: n + 14 * (n - 2 * sum) };
    };
    const rows = ns.map(row);
    let hover = null;
    scenes.bill = {
      steps: ns.map((n) => ({ tex: 'B=J=' + n + ',\\quad h=' + n + '^{-' + n + '}' })),
      init: () => null, raster: false, noMarkers: true,
      alt: 'The cost of the shears divided by log(1/h), with a separate shear at each width and with one family of shears, as n grows.',
      layout(w) { return { width: w, height: Math.min(300, Math.max(220, w * 0.55)) }; },
      dur: () => 0.9,
      setup(P) {
        P.canvas.addEventListener('pointermove', (ev) => {
          const r = P.canvas.getBoundingClientRect(), g = P.geom;
          if (!g) return;
          const n = Math.round(g.ix(ev.clientX - r.left) / 4) * 4;
          hover = n >= 8 && n <= 64 ? n : null; P.draw();
        });
        P.canvas.addEventListener('pointerleave', () => { hover = null; P.draw(); });
      },
      draw(P, ctx, k, a) {
        const W = P.lay.width, Ht = P.lay.height;
        const padL = 44, padR = 112, padT = 30, padB = 34;
        const xmin = 8, xmax = 64, ymax = 16;
        const X = (n) => padL + (n - xmin) / (xmax - xmin) * (W - padL - padR);
        const Y = (v) => padT + (1 - v / ymax) * (Ht - padT - padB);
        P.geom = { ix: (px) => xmin + (px - padL) / (W - padL - padR) * (xmax - xmin) };
        ctx.save();
        ctx.font = '12px system-ui, sans-serif'; ctx.fillStyle = theme.muted;
        for (let v = 0; v <= ymax; v += 2) {
          line(ctx, padL, Math.round(Y(v)) + 0.5, W - padR, Math.round(Y(v)) + 0.5, theme.rule, 1);
          ctx.textAlign = 'right'; ctx.fillText(String(v), padL - 6, Y(v) + 4);
        }
        ctx.textAlign = 'center';
        for (let n = 8; n <= 64; n += 8) ctx.fillText(String(n), X(n), Ht - padB + 16);
        if (!QUIET) ctx.fillText('n = B = J', (padL + W - padR) / 2, Ht - 4);
        ctx.textAlign = 'left'; if (!QUIET) ctx.fillText('Cost of the shears divided by log(1/h)', padL - 30, 12);
        const series = [
          { key: 'direct', color: theme.ink, name: 'separate shears' },
          { key: 'sweep', color: theme.accent, name: 'one family' },
        ];
        const shown = Math.min(rows.length, k + 1 + (a > 0 ? 1 : 0));
        for (const s of series) {
          ctx.strokeStyle = s.color; ctx.lineWidth = 2; ctx.lineJoin = 'round'; ctx.beginPath();
          rows.slice(0, shown).forEach((r, i) => { const v = Math.min(ymax, r[s.key] / r.L); if (i === 0) ctx.moveTo(X(r.n), Y(v)); else ctx.lineTo(X(r.n), Y(v)); });
          ctx.stroke();
          const r = rows[shown - 1], v = Math.min(ymax, r[s.key] / r.L);
          marker(ctx, X(r.n), Y(v), 'circle', s.color);
          ctx.fillStyle = theme.ink; ctx.textAlign = 'left';
          ctx.fillText(s.name, X(r.n) + 9, Y(v) + 4);
        }
        if (hover) {
          line(ctx, X(hover), padT, X(hover), Ht - padB, theme.muted, 1);
        }
        ctx.restore();
      },
      stepWord: () => '',
      readout(P, el, k) {
        const r = rows[Math.min(rows.length - 1, hover ? (hover - 8) / 4 : k)];
        setHTML(el, tallyHTML([
          { name: 'n = B = J', value: String(r.n) },
          { name: 'log(1/h) = n log n', value: fmt(r.L, 1) },
          { name: 'A separate shear at each width: BJ', value: String(r.direct) },
          { name: 'One family of shears', value: fmt(r.sweep, 2) },
          { name: 'Turns and exchanges, at most', value: fmt(r.turns, 0) + ' <span class="unit">× C</span>' },
        ]));
      },
    };
  }

  // ------------------------------------------------------------------ the flow of Figure 1
  // Six sine shears, alternately vertical and horizontal, each acting for a
  // time 1/6; the flow and its inverse are explicit, so the blue set is computed
  // exactly at every time.  The first shear is vertical: a horizontal shear
  // would leave the lower half of the torus unchanged.
  const STIR = { phases: [0.1, 0.37, 0.71, 0.23, 0.9, 0.55], amp: 0.22 };
  function stirPreimage(x, y, k, a) {     // X_t^{-1}(x, y) at t = (k + a)/6
    for (let i = k - (a > 0 ? 0 : 1); i >= 0; i--) {
      const f = i === k ? a : 1;
      if (i % 2 === 1) x -= f * STIR.amp * Math.sin(2 * Math.PI * (y + STIR.phases[i]));
      else y -= f * STIR.amp * Math.sin(2 * Math.PI * (x + STIR.phases[i]));
    }
    return [((x % 1) + 1) % 1, ((y % 1) + 1) % 1];
  }
  // A set sampled at the centers of an R x R grid; row 0 at the bottom.
  function sampleSet(R, inside) {
    const f = new Uint8Array(R * R);
    for (let j = 0; j < R; j++) for (let i = 0; i < R; i++) f[j * R + i] = inside((i + 0.5) / R, (j + 0.5) / R) ? 1 : 0;
    return f;
  }
  function fieldPainter(R) {
    const img = document.createElement('canvas'); img.width = img.height = R;
    const ictx = img.getContext('2d'), idata = ictx.createImageData(R, R), ipx = new Uint32Array(idata.data.buffer);
    return function paint(ctx, field, left, top, side) {
      const a = theme.packSet, b = theme.packUnset;
      for (let j = 0; j < R; j++) for (let i = 0; i < R; i++) ipx[(R - 1 - j) * R + i] = field[j * R + i] ? a : b;
      ictx.putImageData(idata, 0, 0);
      ctx.save(); ctx.imageSmoothingEnabled = side < R; ctx.drawImage(img, left, top, side, side); ctx.restore();
      ctx.save(); ctx.strokeStyle = theme.rule; ctx.strokeRect(left - 0.5, top - 0.5, side + 1, side + 1); ctx.restore();
    };
  }
  {
    const R = 256, paint = fieldPainter(R);
    let field = null;
    scenes.stir = {
      steps: STIR.phases.map(() => ({})),
      init: () => null, raster: false, noMarkers: true,
      alt: 'The image of the lower half of the torus under a flow made of six shears with sinusoidal profiles.',
      layout(w) { const side = Math.min(w, 320); return { width: w, height: side + 2, side: side, left: Math.round((w - side) / 2) }; },
      dur: () => 1.4,
      draw(P, ctx, k, a) {
        field = sampleSet(R, (x, y) => stirPreimage(x, y, k, a)[1] < 0.5);
        paint(ctx, field, P.lay.left, 1, P.lay.side);
      },
      stepWord: (i) => 'Shear ' + (i + 1) + ' of 6, ' + (i % 2 === 0 ? 'vertical' : 'horizontal'),
      readout(P, el, k, a) {
        let blue = 0;
        for (let i = 0; i < field.length; i++) blue += field[i];
        setHTML(el, tallyHTML([
          { name: 'Time t', value: fmt((k + a) / 6, 2) },
          { name: 'Area of the blue set, on a grid', value: fmt(blue / field.length, 3) },
          { name: 'Cost up to time t', value: fmt(4 * STIR.amp * (k + a), 2) },
        ]));
      },
    };
  }

  // ------------------------------------------------------------------ a disk of radius epsilon (Figure 2)
  function diskWidget(fig) {
    const R = 256, paint = fieldPainter(R);
    const sets = {
      a1: { name: 'lower half', make: () => sampleSet(R, (x, y) => y < 0.5) },
      a8: { name: 'stripes of height 1/16', make: () => sampleSet(R, (x, y) => (y * 8) % 1 < 0.5) },
      a64: { name: 'stripes of height 1/128', make: () => sampleSet(R, (x, y) => (y * 64) % 1 < 0.5) },
      stir: { name: 'final set of Figure 1', make: () => sampleSet(R, (x, y) => stirPreimage(x, y, 6, 0)[1] < 0.5) },
    };
    let key = 'stir', field = sets[key].make(), eps = 1 / 16, disk = [0.45, 0.4], drag = false, range = null;
    const stage = fig.querySelector('.stage'), canvas = document.createElement('canvas');
    canvas.setAttribute('role', 'img');
    canvas.setAttribute('aria-label', 'A set on the torus with a movable disk of radius epsilon.');
    canvas.style.cursor = 'crosshair'; canvas.style.touchAction = 'none';
    stage.appendChild(canvas);
    const ctx = canvas.getContext('2d');
    const bar = fig.querySelector('.controls'), out = fig.querySelector('.readout');
    bar.innerHTML = '<div class="opts"><label class="pick">E <select id="disk-set">' +
      Object.keys(sets).map((k) => '<option value="' + k + '"' + (k === key ? ' selected' : '') + '>' + sets[k].name + '</option>').join('') +
      '</select></label><label class="pick">ε <select id="disk-eps">' +
      [['1/8', 0.125], ['1/16', 0.0625], ['1/32', 0.03125]].map(([s, v]) => '<option value="' + v + '"' + (s === '1/16' ? ' selected' : '') + '>' + s + '</option>').join('') +
      '</select></label></div>';
    let lay = null;
    function fraction(cx, cy) {
      let inside = 0, blue = 0;
      const rr = eps * R, c0x = cx * R, c0y = cy * R, m = Math.ceil(rr);
      for (let dj = -m; dj <= m; dj++) for (let di = -m; di <= m; di++) {
        const px = Math.floor(c0x) + di + 0.5 - c0x, py = Math.floor(c0y) + dj + 0.5 - c0y;
        if (px * px + py * py > rr * rr) continue;
        const i = ((Math.floor(c0x) + di) % R + R) % R, j = ((Math.floor(c0y) + dj) % R + R) % R;
        inside++; blue += field[j * R + i];
      }
      return blue / inside;
    }
    function computeRange() {
      let lo = 1, hi = 0;
      for (let a = 0; a < 48; a++) for (let b = 0; b < 48; b++) { const f = fraction((a + 0.5) / 48, (b + 0.5) / 48); lo = Math.min(lo, f); hi = Math.max(hi, f); }
      range = [lo, hi];
    }
    function draw() {
      if (!lay) return;
      ctx.setTransform(lay.dpr, 0, 0, lay.dpr, 0, 0);
      ctx.clearRect(0, 0, lay.width, lay.height);
      paint(ctx, field, lay.left, 1, lay.side);
      for (const ox of [-1, 0, 1]) for (const oy of [-1, 0, 1]) {
        const cx = lay.left + (disk[0] + ox) * lay.side, cy = 1 + (1 - disk[1] - oy) * lay.side;
        ctx.save(); ctx.beginPath(); ctx.rect(lay.left, 1, lay.side, lay.side); ctx.clip();
        ctx.lineWidth = 3.5; ctx.strokeStyle = theme.surface; ctx.beginPath(); ctx.arc(cx, cy, eps * lay.side, 0, 2 * Math.PI); ctx.stroke();
        ctx.lineWidth = 2; ctx.strokeStyle = theme.accent; ctx.stroke(); ctx.restore();
      }
      const f = fraction(disk[0], disk[1]);
      const kappa = Math.min(range[0], 1 - range[1]);
      setHTML(out, tallyHTML([
        { name: 'Fraction of K in E', value: fmt(f, 3) },
        { name: 'Range over a grid of centers', value: fmt(range[0], 3) + ' to ' + fmt(range[1], 3) },
        { name: 'E is κ-mixed at scale ε', value: kappa > 0.0005 ? 'for κ up to about ' + fmt(kappa, 3) : 'for no κ > 0', cls: 'note' },
      ]));
    }
    function resize() {
      const w = Math.max(200, stage.clientWidth), side = Math.min(w, 320), dpr = Math.min(2, window.devicePixelRatio || 1);
      lay = { width: w, height: side + 2, side: side, left: Math.round((w - side) / 2), dpr: dpr };
      canvas.style.width = w + 'px'; canvas.style.height = lay.height + 'px';
      canvas.width = Math.round(w * dpr); canvas.height = Math.round(lay.height * dpr);
      draw();
    }
    const move = (ev) => {
      const r = canvas.getBoundingClientRect();
      const x = (ev.clientX - r.left - lay.left) / lay.side, y = 1 - (ev.clientY - r.top - 1) / lay.side;
      if (x >= 0 && x <= 1 && y >= 0 && y <= 1) { disk = [x, y]; draw(); }
    };
    canvas.addEventListener('pointerdown', (ev) => { drag = true; canvas.setPointerCapture(ev.pointerId); move(ev); });
    canvas.addEventListener('pointermove', (ev) => { if (drag) move(ev); });
    canvas.addEventListener('pointerup', () => { drag = false; });
    bar.querySelector('#disk-set').addEventListener('change', (ev) => { key = ev.target.value; field = sets[key].make(); computeRange(); draw(); });
    bar.querySelector('#disk-eps').addEventListener('change', (ev) => { eps = +ev.target.value; computeRange(); draw(); });
    computeRange();
    new ResizeObserver(resize).observe(stage);
    return { redraw: draw };
  }

  // ------------------------------------------------------------------ the baker's map (Figure 4)
  {
    const R = 256, img = document.createElement('canvas'); img.width = img.height = R;
    const ictx = img.getContext('2d'), idata = ictx.createImageData(R, R), ipx = new Uint32Array(idata.data.buffer);
    let shown = -1;
    scenes.baker = {
      steps: [0, 1, 2, 3, 4, 5].map((k) => ({ tex: 'A_{' + (k ? '2^{-' + k + '}' : '1') + '}\\mapsto A_{2^{-' + (k + 1) + '}}' })),
      init: () => null, raster: false, noMarkers: true,
      alt: "The baker's map halving the period of horizontal stripes, six times.",
      layout(w) { const side = Math.min(160, Math.floor((w - 12) / 2)); return { width: w, height: side + 2, side: side, left: Math.round((w - 2 * side) / 2) }; },
      dur: () => 2.2,
      draw(P, ctx, k, a) {
        const side = P.lay.side, left = P.lay.left, top = 1;
        if (shown !== k) {                 // the exact stripes of period 2^{-k}
          const d = R >> k, A = theme.packSet, Bc = theme.packUnset;
          for (let j = 0; j < R; j++) { const c = (j % d) < d / 2 ? A : Bc; for (let i = 0; i < R; i++) ipx[(R - 1 - j) * R + i] = c; }
          ictx.putImageData(idata, 0, 0);
          shown = k;
        }
        ctx.save();
        ctx.imageSmoothingEnabled = true;
        ctx.strokeStyle = theme.rule; ctx.setLineDash([3, 3]);
        ctx.strokeRect(left - 0.5, top - 0.5, side + 1, side + 1);
        ctx.setLineDash([]);
        if (a === 0) ctx.drawImage(img, left, top, side, side);
        else if (a < 0.5) {                 // stretch by 1 + s horizontally and squash by 1/(1 + s)
          const s = 2 * a, wd = side * (1 + s), ht = side / (1 + s);
          ctx.drawImage(img, left, top + side - ht, wd, ht);
        } else {                            // cut the right half and lay it on top of the left half
          const s = 2 * a - 1;
          ctx.drawImage(img, 0, 0, R / 2, R, left, top + side / 2, side, side / 2);
          ctx.shadowColor = 'rgba(0,0,0,0.3)'; ctx.shadowBlur = 5;
          ctx.drawImage(img, R / 2, 0, R / 2, R, left + side * (1 - s), top + side / 2 * (1 - s), side, side / 2);
        }
        ctx.restore();
      },
      stepWord: (i) => 'Application ' + (i + 1) + ' of 6: ',
      readout(P, el, k) { setHTML(el, '<p>' + (k === 0 ? 'The lower half A<sub>1</sub>.' : 'The stripes of period 1/' + Math.pow(2, k) + '.') + '</p>'); },
    };
  }

  // ------------------------------------------------------------------ still pictures
  function drawStill(cv) {
    const kind = cv.dataset.still, w = cv.clientWidth || 200, dpr = Math.min(2, window.devicePixelRatio || 1);
    cv.width = Math.round(w * dpr); cv.height = Math.round(w * dpr); cv.style.height = w + 'px';
    if (!cv._state) {
      if (kind === 'stripes') cv._state = C.stripes(N / +cv.dataset.period);
      else {                                // the image of A_h under the maps of W with labels at most t
        let s = C.stripes(H);
        for (const m of SC.W) if (m.label <= +cv.dataset.label) s = C.apply(s, m, 1);
        cv._state = s;
      }
    }
    const r = new Raster(); r.put(cv._state);
    const ctx = cv.getContext('2d');
    ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
    ctx.imageSmoothingEnabled = w < N;
    ctx.drawImage(r.canvas, 0, 0, w, w);
    if (kind === 'flow') line(ctx, w * +cv.dataset.label / N, 0, w * +cv.dataset.label / N, w, theme.ink, 1);
  }

  // ------------------------------------------------------------------ start
  function start() {
    for (const fig of document.querySelectorAll('figure[data-scene]')) {
      const sc = scenes[fig.dataset.scene];
      if (!sc) continue;
      const P = new Player(fig, sc);
      seen.observe(fig);
      void P;
    }
    window.bressanPlayers = players;   // for checking the figures from a script
    const widgets = [];
    for (const fig of document.querySelectorAll('figure[data-widget=disk]')) widgets.push(diskWidget(fig));
    const stills = [...document.querySelectorAll('canvas[data-still]')];
    const drawStills = () => stills.forEach(drawStill);
    stills.forEach((cv) => new ResizeObserver(() => drawStill(cv)).observe(cv));
    const btn = document.getElementById('tour');
    if (btn) btn.addEventListener('click', () => { if (tour) stopTour(); else startTour(); });
    const redraw = () => { readTheme(); for (const p of players) { p.rasterK = -1; p.draw(); } widgets.forEach((w) => w.redraw()); drawStills(); };
    if (window.matchMedia) matchMedia('(prefers-color-scheme: dark)').addEventListener('change', redraw);
    new MutationObserver(redraw).observe(document.documentElement, { attributes: true, attributeFilter: ['data-theme', 'class'] });
    // Check, in this browser, that W carries A_h exactly onto A_1 and back.
    const run = () => {
      const t0 = performance.now();
      let s = C.stripes(H);
      for (const m of SC.W) s = C.apply(s, m, 1);
      const a1 = C.stripes(N);
      let okForward = true;
      for (let k = 0; k < s.length; k++) if (s[k] !== a1[k]) { okForward = false; break; }
      for (let i = SC.W.length - 1; i >= 0; i--) s = C.apply(s, SC.W[i], -1);
      const ah = C.stripes(H);
      let okBack = true;
      for (let k = 0; k < s.length; k++) if (s[k] !== ah[k]) { okBack = false; break; }
      const el = document.getElementById('selfcheck');
      if (el) el.innerHTML = (okForward && okBack)
        ? 'Check of identity (2) in this browser: the ' + SC.W.length + ' maps of <i>W</i> carry <i>A</i><sub>1/64</sub> onto <i>A</i><sub>1</sub>, and their inverses carry <i>A</i><sub>1</sub> onto <i>A</i><sub>1/64</sub>, on all ' + (N * N).toLocaleString('en-US') + ' cells of the grid (' + Math.round(performance.now() - t0) + ' ms).'
        : 'The check of identity (2) in this browser failed: the maps of <i>W</i> do not carry <i>A</i><sub>1/64</sub> onto <i>A</i><sub>1</sub>.';
    };
    (window.requestIdleCallback || ((f) => setTimeout(f, 600)))(run);
  }
  if (document.readyState === 'loading') document.addEventListener('DOMContentLoaded', start); else start();
})();
