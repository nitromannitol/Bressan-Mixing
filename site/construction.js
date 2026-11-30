/* The maps of Sections 2 and 3 of "A counterexample to Bressan's mixing
   conjecture", computed exactly as permutations of the cells of a grid.

   For B = 8 and J = 2, every position, label and translation of Section 3 is a
   multiple of 1/512, and the squares of the quarter turns are unions of cells
   of the grid of mesh 1/512 (as in proofs/figures/construction.py and in
   William Cooperman's film).  A set is an array with one entry per cell, and a
   map moves entries.  Lengths and labels below are in units of one cell.

   Cell (i, j) is [i/N, (i+1)/N) x [j/N, (j+1)/N); its index is j*N + i, so
   that row j = 0 is the bottom of the torus.

   This file is used by index.html and by check.js; make() takes the
   parameters, and make({broken: ...}) breaks the construction on purpose. */
(function (root) {
  'use strict';

  function make(options) {
    const opt = Object.assign({ B: 8, J: 2, N: 512, broken: null }, options || {});
    const B = opt.B, J = opt.J, N = opt.N;
    const H = N / Math.pow(B, J);          // h, the period of the finest stripes
    const TAU = H / 4;                     // tau = h/4, the mesh of the shear labels
    const SH = B * TAU;                    // each shear translates by B tau
    const WIDTHS = [];                     // l_1 = h, ..., l_J = 1/B
    for (let j = 1; j <= J; j++) WIDTHS.push(H * Math.pow(B, j - 1));
    if (!Number.isInteger(H) || !Number.isInteger(TAU / 2) || B % 4 !== 0) {
      throw new Error('the grid must resolve tau/2 and B must be a multiple of four');
    }

    const mod = (a, n) => ((a % n) + n) % n;

    // ------------------------------------------------------------------
    // Sets.
    function stripes(d) {                  // A_d = {0 <= y mod d < d/2}, d in cells
      const s = new Uint8Array(N * N);
      for (let j = 0; j < N; j++) if (j % d < d / 2) s.fill(1, j * N, j * N + N);
      return s;
    }
    function ids() {                       // each cell carries its own index
      const s = new Int32Array(N * N);
      for (let k = 0; k < N * N; k++) s[k] = k;
      return s;
    }

    // ------------------------------------------------------------------
    // The maps, as descriptors.  Kinds:
    //   S  the shear S_t: translates the cells with x > t upward by B tau
    //   T  the translation T_{R_I}(Delta) of the right half of a column
    //   V  vertical translations of several strips [a, b) by d
    //   Q  quarter turns of the squares of side l of one column [x0, x0+l)
    //   E  the exchange E_I of R_I = [e - l/2, e) and P_I = [e + l, e + 3l/2)
    // Every map is applied with a direction dir = +1 or -1 (the inverse).
    const inA = (bottom, l) => mod(bottom, B * l) < B * l / 2;   // square in A_{Bl}
    const clockwiseQ = (l) => (bottom) => inA(bottom, l) !== (opt.broken === 'turn');

    function S(t) { return { kind: 'S', t: t, label: t }; }
    function Q(e, l, label) {              // Q_I for the column I = [e - l, e)
      return { kind: 'Q', cols: [{ x0: e - l, l: l, cw: clockwiseQ(l) }], e: e, l: l, label: label };
    }
    function Qall(l) {                     // the maps Q_I of all the columns of width l
      const cols = [];
      for (let e = l; e <= N; e += l) cols.push({ x0: e - l, l: l, cw: clockwiseQ(l) });
      return { kind: 'Q', cols: cols, l: l };
    }
    function Qcols(cols) { return { kind: 'Q', cols: cols }; }
    function E(e, l, label, role) {
      const gap = opt.broken === 'exchange' ? l / 2 : l;      // P_I lies at distance l
      return { kind: 'E', e: e, l: l, r0: e - l / 2, p0: e + gap, w: l / 2, label: label, role: role };
    }
    function T(e, l, label) { return { kind: 'T', e: e, l: l, a: e - l / 2, b: e, d: B * l / 2, label: label }; }
    function V(strips) { return { kind: 'V', strips: strips }; }

    function strips(m) {                   // vertical translations as [a, b, d]
      if (m.kind === 'S') return [[m.t, N, SH]];
      if (m.kind === 'T') return [[m.a, m.b, m.d]];
      if (m.kind === 'V') return m.strips;
      return null;
    }
    // ------------------------------------------------------------------
    // Applying a map to an array of cells (Uint8Array or Int32Array).
    function apply(src, m, dir) {
      dir = dir || 1;
      const out = src.slice();
      const st = strips(m);
      if (st) {
        for (const [a, b, d0] of st) {
          const d = mod(dir * d0, N);
          for (let j = 0; j < N; j++) {
            const r = j * N, rr = ((j + d) % N) * N;
            for (let i = a; i < b; i++) out[rr + i] = src[r + i];
          }
        }
      } else if (m.kind === 'Q') {
        for (const c of m.cols) {
          const n = c.l, x0 = c.x0;
          for (let bottom = 0; bottom < N; bottom += n) {
            const cw = c.cw(bottom) !== (dir < 0);
            for (let yl = 0; yl < n; yl++) {
              const r = (bottom + yl) * N + x0;
              for (let xl = 0; xl < n; xl++) {
                // A clockwise quarter turn sends the cell (xl, yl) of the square
                // to (yl, n-1-xl), a counterclockwise one to (n-1-yl, xl).
                const X = cw ? yl : n - 1 - yl, Y = cw ? n - 1 - xl : xl;
                out[(bottom + Y) * N + x0 + X] = src[r + xl];
              }
            }
          }
        }
      } else if (m.kind === 'E') {
        const d = m.p0 - m.r0;
        for (let j = 0; j < N; j++) {
          const r = j * N;
          for (let i = m.r0; i < m.r0 + m.w; i++) {
            out[r + i + d] = src[r + i];
            out[r + i] = src[r + i + d];
          }
        }
      } else throw new Error('unknown map ' + m.kind);
      return out;
    }

    // The same map acting on a point (x, y), in cell units.  At the center of a
    // cell it gives the center of the image cell (checked in check.js).
    function mapPoint(p, m, dir) {
      dir = dir || 1;
      let x = p[0], y = p[1];
      const st = strips(m);
      if (st) {
        for (const [a, b, d] of st) if (x >= a && x < b) { y = mod(y + dir * d, N); break; }
      } else if (m.kind === 'Q') {
        for (const c of m.cols) {
          if (x >= c.x0 && x < c.x0 + c.l) {
            const n = c.l, bottom = Math.floor(y / n) * n, u = x - c.x0, v = y - bottom;
            const cw = c.cw(bottom) !== (dir < 0);
            x = c.x0 + (cw ? v : n - v);
            y = bottom + (cw ? n - u : u);
            break;
          }
        }
      } else if (m.kind === 'E') {
        const d = m.p0 - m.r0;
        if (x >= m.r0 && x < m.r0 + m.w) x += d;
        else if (x >= m.p0 && x < m.p0 + m.w) x -= d;
      }
      return [x, y];
    }

    // ------------------------------------------------------------------
    // Costs, in the units of the torus.  A vertical shear costs the total
    // variation of its displacement; a turn of a square or rectangle costs at
    // most C (longer side)^2 by Lemma 4, and we record the sum of the squares
    // of the longer sides (so that the cost of the turns is at most C times it).
    function cost(m) {
      const st = strips(m);
      if (st) {
        const prof = new Float64Array(N);
        for (const [a, b, d] of st) for (let i = a; i < b; i++) prof[i] = d;
        let tv = 0;
        for (let i = 0; i < N; i++) tv += Math.abs(prof[i] - prof[(i + N - 1) % N]);
        return { shear: tv / N, turn: 0 };
      }
      if (m.kind === 'Q') {
        let turn = 0;
        for (const c of m.cols) turn += (N / c.l) * (c.l / N) * (c.l / N);
        return { shear: 0, turn: turn };
      }
      // A swap, as in the paper: half turns of the squares of side 2l that
      // contain R, P and the gap, then of the squares of side l/2 in R and P
      // and of side l in the gap. A half turn is two quarter turns, so the
      // swap costs 4l + 2l + 2l = 8l in the units of the torus.
      if (m.kind === 'E') return { shear: 0, turn: 8 * (m.l / N) };
      return { shear: 0, turn: 0 };
    }

    // ------------------------------------------------------------------
    // The list f_1, ..., f_N of Section 3, in increasing order of labels.
    // Maps of equal label keep the order of introduction: Q_I before E_I or T.
    function eventsW() {
      const ev = [];
      for (let k = 0; k < N / TAU; k++) ev.push(S((k + 0.5) * TAU));
      // The bottom-up recursion of Section 2: inside each column of width B l,
      // the columns of width l are refined from right to left; the k-th of
      // them, counted from the left inside its parent, swaps its right half
      // with the left half of the column two places to its right if k <= B - 2,
      // and otherwise shifts its right half directly when the line enters it.
      for (const l of WIDTHS) {
        for (let e = l; e <= N; e += l) {
          const t1 = e + l / 4, t2 = opt.broken === 'labels' ? e + l / 2 : e + 3 * l / 4;
          const k = ((e / l - 1) % B) + 1;
          if (k <= B - 2) {
            ev.push(Q(e, l, t1));
            ev.push(E(e, l, t1, 'out'));
            ev.push(E(e, l, t2, 'back'));
          } else {
            ev.push(Q(e, l, e));
            ev.push(T(e, l, e));
          }
        }
      }
      ev.forEach((m, i) => { m.order = i; });
      ev.sort((a, b) => a.label - b.label || a.order - b.order);
      return ev;
    }

    // F_I = T_{R_I}(Delta) o Q_I, as two maps applied in this order.
    function F(e, l) { return [Q(e, l, 0), T(e, l, 0)]; }

    // All right halves of the columns of width l translated by s.
    function rightHalves(l, s) {
      const st = [];
      for (let e = l; e <= N; e += l) st.push([e - l / 2, e, s]);
      return V(st);
    }

    return {
      B, J, N, H, TAU, SH, WIDTHS, mod,
      stripes, ids, S, Q, Qall, Qcols, E, T, V, F, rightHalves, inA, clockwiseQ,
      apply, mapPoint, cost, eventsW, strips,
    };
  }

  // ------------------------------------------------------------------
  // Lemma 4: the Hamiltonian H(z) = |z|_{2p}^2 / 2 on the square (-1, 1)^2.
  // Its gradient is homogeneous of degree one, so the time that the flow of
  // grad^perp H takes along an arc of a level curve does not depend on the
  // level.  We tabulate this time along the unit curve {|z|_{2p} = 1} as a
  // function of the polar angle; the flow then moves every point along its
  // level curve by the same amount of tabulated time.
  function turnFlow(p, M) {
    M = M || 8192;
    const q = 2 * p;
    const radius = (phi) => Math.pow(Math.pow(Math.abs(Math.cos(phi)), q) + Math.pow(Math.abs(Math.sin(phi)), q), -1 / q);
    const point = (phi) => { const r = radius(phi); return [r * Math.cos(phi), r * Math.sin(phi)]; };
    const gradNorm = (x, y) => {           // |grad H| = |(x^{q-1}, y^{q-1})| / |z|_q^{q-2}
      const n = Math.pow(Math.pow(Math.abs(x), q) + Math.pow(Math.abs(y), q), 1 / q);
      return Math.hypot(Math.pow(Math.abs(x), q - 1), Math.pow(Math.abs(y), q - 1)) / Math.pow(n, q - 2);
    };
    const T = new Float64Array(M + 1);     // T[k] = time from angle 0 to angle 2 pi k / M
    let area = 0;                          // |G| = (1/2) int r(phi)^2 dphi
    let prev = point(0);
    for (let k = 1; k <= M; k++) {
      const phi = 2 * Math.PI * k / M, cur = point(phi), mid = point(phi - Math.PI / M);
      T[k] = T[k - 1] + Math.hypot(cur[0] - prev[0], cur[1] - prev[1]) / gradNorm(mid[0], mid[1]);
      area += 0.5 * Math.pow(radius(phi - Math.PI / M), 2) * (2 * Math.PI / M);
      prev = cur;
    }
    const period = T[M];
    function timeAt(phi) {                 // tabulated time at the polar angle phi
      phi = ((phi % (2 * Math.PI)) + 2 * Math.PI) % (2 * Math.PI);
      const u = phi / (2 * Math.PI) * M, k = Math.min(M - 1, Math.floor(u));
      return T[k] + (T[k + 1] - T[k]) * (u - k);
    }
    function angleAt(time) {               // inverse of timeAt
      time = ((time % period) + period) % period;
      let lo = 0, hi = M;
      while (hi - lo > 1) { const mid = (lo + hi) >> 1; if (T[mid] <= time) lo = mid; else hi = mid; }
      return 2 * Math.PI * (lo + (time - T[lo]) / (T[lo + 1] - T[lo])) / M;
    }
    const norm = (x, y) => Math.pow(Math.pow(Math.abs(x), q) + Math.pow(Math.abs(y), q), 1 / q);
    // The cutoff chi of Lemma 4: zero near 0 and 1/2, one on [alpha, beta].
    const alpha = 1 / 50, beta = 81 / 200, a0 = 1 / 200, b1 = 12 / 25;
    const smooth = (u) => u <= 0 ? 0 : u >= 1 ? 1 : u * u * (3 - 2 * u);
    const chi = (lam) => lam < alpha ? smooth((lam - a0) / (alpha - a0)) : lam <= beta ? 1 : smooth((b1 - lam) / (b1 - beta));
    // The flow of w = chi(H) grad^perp H for the time s, and its inverse (s < 0).
    function flow(x, y, s) {
      const c = norm(x, y);
      if (c === 0) return [x, y];
      const k = chi(c * c / 2);
      if (k === 0) return [x, y];
      const phi = angleAt(timeAt(Math.atan2(y, x)) + k * s);
      return [c * radius(phi) * Math.cos(phi), c * radius(phi) * Math.sin(phi)];
    }
    return { p: p, period: period, areaG: area, timeAt: timeAt, angleAt: angleAt, flow: flow, chi: chi,
      norm: norm, radius: radius, alpha: alpha, beta: beta };
  }

  // The cost int |D w| over (-1, 1)^2 of the field w = chi(H) grad^perp H,
  // by the midpoint rule on an m x m grid, with D w computed exactly.
  function turnFieldCost(p, m) {
    const tf = turnFlow(p, 256), q = 2 * p;
    let total = 0;
    const dchi = (lam) => (tf.chi(lam + 1e-7) - tf.chi(lam - 1e-7)) / 2e-7;
    for (let a = 0; a < m; a++) for (let b = 0; b < m; b++) {
      const x = -1 + (2 * a + 1) / m, y = -1 + (2 * b + 1) / m;
      const r = tf.norm(x, y), lam = r * r / 2, k = tf.chi(lam), dk = dchi(lam);
      if (k === 0 && dk === 0) continue;
      const hx = Math.sign(x) * Math.pow(Math.abs(x), q - 1) * Math.pow(r, 2 - q);
      const hy = Math.sign(y) * Math.pow(Math.abs(y), q - 1) * Math.pow(r, 2 - q);
      const hxx = (q - 1) * Math.pow(Math.abs(x), q - 2) * Math.pow(r, 2 - q) - (q - 2) * Math.pow(Math.abs(x), 2 * q - 2) * Math.pow(r, 2 - 2 * q);
      const hyy = (q - 1) * Math.pow(Math.abs(y), q - 2) * Math.pow(r, 2 - q) - (q - 2) * Math.pow(Math.abs(y), 2 * q - 2) * Math.pow(r, 2 - 2 * q);
      const hxy = -(q - 2) * Math.sign(x * y) * Math.pow(Math.abs(x * y), q - 1) * Math.pow(r, 2 - 2 * q);
      // w = k (-hy, hx); D w = k (-D hy ; D hx) + dk (-hy ; hx) (hx, hy)
      const w11 = -k * hxy - dk * hy * hx, w12 = -k * hyy - dk * hy * hy;
      const w21 = k * hxx + dk * hx * hx, w22 = k * hxy + dk * hx * hy;
      total += Math.sqrt(w11 * w11 + w12 * w12 + w21 * w21 + w22 * w22);
    }
    return { integral: total * (4 / (m * m)), period: tf.period };
  }

  const api = { make: make, turnFlow: turnFlow, turnFieldCost: turnFieldCost };
  if (typeof module !== 'undefined' && module.exports) module.exports = api;
  else root.Construction = api;
})(typeof self !== 'undefined' ? self : this);
