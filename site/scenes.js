/* The sequences of maps shown in Figures 5 to 10 of index.html, built from the
   exact maps of construction.js.  Shared by index.html and check.js, so that
   the checks run on exactly the sequences the page draws. */
(function (root) {
  'use strict';

  function gcd(a, b) { a = Math.abs(a); b = Math.abs(b); while (b) [a, b] = [b, a % b]; return a; }
  // A length or label in cells, written as a fraction of the side of the torus.
  function frac(cells, N) {
    if (cells === 0) return '0';
    const g = gcd(cells, N), p = cells / g, q = N / g;
    return q === 1 ? String(p) : (p < 0 ? '-' : '') + '\\tfrac{' + Math.abs(p) + '}{' + q + '}';
  }

  function build(C) {
    const N = C.N, B = C.B, H = C.H;
    const coarse = H * B;                  // the width 1/8 when J = 2
    const fine = H;                        // the width h = 1/64
    const f = (c) => frac(c, N);
    const interval = (a, b) => '[' + f(a) + ',' + f(b) + ')';
    const step = (m, dir, tex, extra) => Object.assign({ m: m, dir: dir || 1, tex: tex }, extra || {});

    // A name for each map of W, in the paper's notation.
    function describe(m, dir) {
      const inv = dir < 0 ? '^{-1}' : '';
      if (m.kind === 'S') return 'S_t' + inv + ',\\ t=' + f(m.t);
      if (m.kind === 'Q') return 'Q_I' + inv + ',\\ I=' + interval(m.e - m.l, m.e) + '\\times(\\mathbb R/\\mathbb Z)';
      if (m.kind === 'E') return 'E_I,\\ I=' + interval(m.e - m.l, m.e) + '\\times(\\mathbb R/\\mathbb Z)' +
        (m.role === 'out' ? ',\\ \\text{label } t_1' : ',\\ \\text{label } t_2');
      if (m.kind === 'T') return 'T_{R_I}(\\Delta)' + inv + ',\\ I=' + interval(m.e - m.l, m.e) + '\\times(\\mathbb R/\\mathbb Z)';
      return '';
    }

    const W = C.eventsW();
    const sc = {};

    // Figures 5 and 7: the refinements of Section 2 of the paper at the widths 1/8 and
    // 1/64, in the direction of the flow, with the translations made directly.
    const refine = [
      step(C.rightHalves(coarse, -B * coarse / 2), 1,
        'T_{R_I}(\\Delta)^{-1}\\text{ in every column of width }\\ell=' + f(coarse), { width: coarse, part: 'T' }),
      step(C.Qall(coarse), -1, 'Q_I^{-1}\\text{ in every column of width }\\ell=' + f(coarse), { width: coarse, part: 'Q' }),
      step(C.rightHalves(fine, -B * fine / 2), 1,
        'T_{R_I}(\\Delta)^{-1}\\text{ in every column of width }\\ell=' + f(fine), { width: fine, part: 'T' }),
      step(C.Qall(fine), -1, 'Q_I^{-1}\\text{ in every column of width }\\ell=' + f(fine), { width: fine, part: 'Q' }),
    ];
    sc.goal = { init: () => C.stripes(N), steps: refine, after: [N, coarse, coarse, fine, fine] };
    sc.direct = { init: () => C.stripes(N), steps: refine };

    // Figure 6: one column I = [0, 1/8), by itself, in the direction of the flow.
    sc.column = {
      e: coarse, l: coarse,
      init: () => C.stripes(N),
      steps: [
        step(C.T(coarse, coarse, 0), -1, 'T_{R_I}(\\Delta)^{-1}', { part: 'T' }),
        step(C.Q(coarse, coarse, 0), -1, 'Q_I^{-1}', { part: 'Q' }),
      ],
    };

    // Figure 8: one column I = [0, 1/8) of width l = 1/8 and the shears, in
    // the order of W, without the maps of the finer width.  Column I holds A_l,
    // the rest of the torus A_h.
    const e = coarse, l = coarse, t1 = e + l / 4, t2 = e + 3 * l / 4;
    const coarseQ = W.find((m) => m.kind === 'Q' && m.e === e && m.l === l);
    const coarseOut = W.find((m) => m.kind === 'E' && m.e === e && m.l === l && m.role === 'out');
    const coarseBack = W.find((m) => m.kind === 'E' && m.e === e && m.l === l && m.role === 'back');
    const shearsBetween = (a, b) => W.filter((m) => m.kind === 'S' && m.t > a && m.t < b);
    sc.sweep = {
      e: e, l: l, t1: t1, t2: t2, window: [0, 3 * l],
      init: () => {
        const s = C.stripes(H), a = C.stripes(l);
        for (let j = 0; j < N; j++) for (let i = e - l; i < e; i++) s[j * N + i] = a[j * N + i];
        return s;
      },
      steps: [].concat(
        shearsBetween(e, t1).map((m) => step(m, 1, describe(m, 1))),
        [step(coarseQ, 1, describe(coarseQ, 1)), step(coarseOut, 1, describe(coarseOut, 1))],
        shearsBetween(t1, t2).map((m) => step(m, 1, describe(m, 1), { lift: true })),
        [step(coarseBack, 1, describe(coarseBack, 1))]),
    };

    // Figure 9: the same column, now with every map of W whose label lies
    // in (e, t2], starting from the image of A_h under the maps with labels
    // at most e.
    sc.nested = {
      e: e, l: l, t1: t1, t2: t2, window: [0, 3 * l],
      init: () => {
        let s = C.stripes(H);
        for (const m of W) if (m.label <= e) s = C.apply(s, m, 1);
        return s;
      },
      steps: W.filter((m) => m.label > e && m.label <= t2)
        .map((m) => step(m, 1, describe(m, 1), { lift: m.kind === 'S' && m.t > t1 && m.t < t2 })),
    };

    // Figure 10: W in the paper's order, then W^{-1}.
    sc.whole = {
      init: () => C.stripes(H),
      forward: W.length,
      steps: W.map((m) => step(m, 1, describe(m, 1)))
        .concat(W.slice().reverse().map((m) => step(m, -1, describe(m, -1)))),
    };

    return { scenes: sc, W: W, describe: describe, frac: f };
  }

  const api = { build: build, frac: frac };
  if (typeof module !== 'undefined' && module.exports) module.exports = api;
  else root.Scenes = api;
})(typeof self !== 'undefined' ? self : this);
