#!/usr/bin/env node
/* Checks of the construction drawn by index.html, run on the same code
   (construction.js and scenes.js).  Run from this folder:

     node check.js                   all checks; exits with status 1 on a failure
     node check.js --break=turn      turn every square the wrong way
     node check.js --break=exchange  put P_I at distance l/2 instead of l
     node check.js --break=labels    give the second exchange the label e + l/2

   With --break the construction is wrong on purpose and the checks must fail.
   If python3 with numpy is available, the map W is also compared, cell by
   cell, with the independent implementation in proofs/figures/construction.py. */
'use strict';
const path = require('path');
const fs = require('fs');
const os = require('os');
const { execFileSync } = require('child_process');
const { make, turnFlow, turnFieldCost } = require('./construction.js');
const { build } = require('./scenes.js');

const broken = (process.argv.find((a) => a.startsWith('--break=')) || '').slice(8) || null;
const C = make({ broken: broken });
const { N, B, H, TAU, SH, WIDTHS } = C;
const { scenes, W } = build(C);
let failures = 0;
function check(ok, message) {
  console.log((ok ? 'ok    ' : 'FAIL  ') + message);
  if (!ok) failures++;
}
const equal = (a, b) => a.length === b.length && a.every((v, k) => v === b[k]);
const runAll = (s, maps, dir) => { for (const m of maps) s = C.apply(s, m, dir || 1); return s; };
const runSteps = (s, steps) => { for (const st of steps) s = C.apply(s, st.m, st.dir); return s; };
// For an array of cell identities after some maps, where each original cell went.
function positions(arr) { const pos = new Int32Array(N * N); for (let k = 0; k < N * N; k++) pos[arr[k]] = k; return pos; }
const column = (k) => k % N, row = (k) => Math.floor(k / N);

console.log('B = ' + B + ', J = ' + C.J + ', grid ' + N + ' x ' + N + (broken ? ', BROKEN ON PURPOSE: ' + broken : ''));

// The list of maps.
const count = (kind) => W.filter((m) => m.kind === kind).length;
check(count('S') === N / TAU && count('Q') === WIDTHS.reduce((s, l) => s + N / l, 0) &&
  count('T') === 2 * C.J && count('E') === WIDTHS.reduce((s, l) => s + 2 * (N / l - 2), 0),
  'W has ' + W.length + ' maps: ' + count('S') + ' shears, ' + count('Q') + ' Q_I, ' + count('E') + ' E_I, ' + count('T') + ' T_{R_I}(Delta)');
const columnLabels = W.filter((m) => m.kind === 'Q' || (m.kind === 'E' && m.role === 'back')).map((m) => m.label);
const shearLabels = new Set(W.filter((m) => m.kind === 'S').map((m) => m.label));
check(new Set(columnLabels).size === columnLabels.length && columnLabels.every((t) => t % TAU === 0 && !shearLabels.has(t)),
  'the labels of the columns are distinct multiples of tau, different from the labels of the shears');

const ID = C.ids();
check(W.every((m) => new Set(C.apply(ID, m, 1)).size === N * N), 'each map of W permutes the cells');

// Identity (1): 1_{A_{Bl}}(F_I(z)) = 1_{A_l}(z) for z in I, and F_I fixes the other cells.
let ok1 = true;
for (const l of WIDTHS) {
  const coarse = C.stripes(B * l), finer = C.stripes(l);
  for (let e = l; e <= N; e += l) {
    const pos = positions(runAll(ID, C.F(e, l)));
    for (let k = 0; k < N * N; k++) {
      const inside = column(k) >= e - l && column(k) < e;
      if (inside ? coarse[pos[k]] !== finer[k] : pos[k] !== k) { ok1 = false; break; }
    }
  }
}
check(ok1, 'identity (1) holds in every column of every width');

// Lemma 3: W = F_{l_J} o ... o F_{l_1} o V with V(x, y) = (x, y + m(x) h).
const posW = positions(runAll(ID, W));
let G = ID;
for (const l of WIDTHS) for (let e = l; e <= N; e += l) G = runAll(G, C.F(e, l));
const posG = positions(G);
const Ginv = new Int32Array(N * N);
for (let k = 0; k < N * N; k++) Ginv[posG[k]] = k;
let ok3 = true;
const shift = new Int32Array(N).fill(-1);
for (let k = 0; k < N * N; k++) {
  const v = Ginv[posW[k]];                 // V(k)
  const s = C.mod(row(v) - row(k), N);
  if (column(v) !== column(k) || s % H !== 0 || (shift[column(k)] >= 0 && shift[column(k)] !== s)) { ok3 = false; break; }
  shift[column(k)] = s;
}
check(ok3, 'Lemma 3: W = F_{l_J} o ... o F_{l_1} o V, where V translates each vertical line by a multiple of h');

// Identity (2) and its inverse.
const Ah = C.stripes(H), A1 = C.stripes(N);
check(equal(runAll(Ah, W), A1), 'identity (2): W(A_h) = A_1, cell by cell');
check(equal(runAll(A1, W.slice().reverse(), -1), Ah), 'W^{-1}(A_1) = A_h, cell by cell');

// Step 1 of the proof of Lemma 3, and the lift by Delta in every exchange.
let ok4 = true, ok5 = true, between = 0;
for (const l of WIDTHS) for (let e = l; e <= N - 2 * l; e += l) {
  const t1 = e + l / 4, t2 = e + 3 * l / 4;
  const ex = W.find((m) => m.kind === 'E' && m.e === e && m.l === l && m.role === 'out');
  for (const m of W) {
    if (m.kind === 'S' || !(m.label > t1 && m.label < t2)) continue;
    between++;
    const moved = C.apply(ID, m, 1);
    for (let k = 0; k < N * N; k++) if (moved[k] !== k && (column(k) < e || column(k) >= e + l)) { ok4 = false; break; }
    if (!equal(C.apply(C.apply(ID, m, 1), ex, 1), C.apply(C.apply(ID, ex, 1), m, 1))) ok4 = false;
  }
  const window = W.filter((m) => m.label >= t1 && m.label <= t2 && !(m.kind === 'Q' && m.e === e && m.l === l));
  const inner = window.filter((m) => !(m.kind === 'E' && m.e === e && m.l === l));
  const posWin = positions(runAll(ID, window)), posInner = positions(runAll(ID, inner));
  const D = B * l / 2;
  for (let k = 0; k < N * N; k++) {
    const x = column(k);
    const inR = x >= e - l / 2 && x < e, inP = x >= e + l && x < e + 3 * l / 2;
    if (!inR && !inP) continue;
    const up = (k + D * N) % (N * N);
    if (inR && (posWin[k] !== up || posInner[k] !== k)) ok5 = false;
    if (inP && (posWin[k] !== k || posInner[k] !== up)) ok5 = false;
  }
}
check(ok4 && between > 0, 'Step 1 of Lemma 3: the ' + between + ' maps other than shears with labels between t_1 and t_2 of a column I lie in [e, e+l) x T and commute with E_I');
check(ok5, 'in every column with an exchange, the maps with labels from t_1 to t_2 translate R_I by Delta and fix P_I; without the exchanges they fix R_I and translate P_I by Delta');

// The point maps used for the markers agree with the cell maps at the centers of all cells.
let ok6 = true, cases = 0;
const kinds = new Set();
for (const m of W) {
  const key = m.kind + (m.l || 0);
  if (kinds.has(key) && m.kind !== 'T') continue;
  kinds.add(key);
  for (const dir of [1, -1]) {
    cases++;
    const pos = positions(C.apply(ID, m, dir));
    for (let k = 0; k < N * N; k++) {
      const p = C.mapPoint([column(k) + 0.5, row(k) + 0.5], m, dir);
      if (p[0] !== column(pos[k]) + 0.5 || p[1] !== row(pos[k]) + 0.5) { ok6 = false; break; }
    }
  }
}
check(ok6, 'the point maps of the markers agree with the cell maps at all ' + N * N + ' cell centers, in ' + cases + ' cases (each kind and width, both directions)');

// The chapters.
const at = (sc, k) => runSteps(sc.init(), sc.steps.slice(0, k));
check(equal(at(scenes.goal, 2), C.stripes(H * B)) && equal(at(scenes.goal, 4), Ah),
  'chapters 1 and 3: direct translations and quarter turns give A_{1/8}, then A_{1/64}');
{
  const sc = scenes.column, s = at(sc, 2), al = C.stripes(sc.l);
  let ok = true;
  for (let k = 0; k < N * N; k++) if (s[k] !== (column(k) < sc.e ? al[k] : A1[k])) ok = false;
  check(ok, 'chapter 2: T_{R_I}(Delta)^{-1} and then Q_I^{-1} carry A_{Bl} to A_l in the column I and fix the rest');
}
for (const name of ['sweep', 'nested']) {
  const sc = scenes[name], D = B * sc.l / 2;
  const lifts = sc.steps.filter((st) => st.lift).length;
  const s = at(sc, sc.steps.length);
  let okI = true;
  for (let k = 0; k < N * N; k++) if (column(k) < sc.e && s[k] !== A1[k]) okI = false;
  // Follow cell identities through the chapter, from the state just after Q_I.
  const k0 = sc.steps.findIndex((st) => st.m.kind === 'Q' && st.m.e === sc.e && st.m.l === sc.l) + 1;
  const posA = positions(runSteps(ID, sc.steps.slice(0, k0)));
  const pos = positions(runSteps(ID, sc.steps));
  let okR = true, okP = true;
  for (let k = 0; k < N * N; k++) {
    const a = posA[k], x = column(a);
    if (x >= sc.e - sc.l / 2 && x < sc.e && pos[k] !== (a + D * N) % (N * N)) okR = false;
    if (x >= sc.e + sc.l && x < sc.e + 3 * sc.l / 2 && pos[k] !== a) okP = false;
  }
  check(lifts * SH === D && okI && okR && okP, 'chapter ' + (name === 'sweep' ? 4 : 5) + ': ' + lifts +
    ' shears between t_1 and t_2 give ' + lifts + ' B tau = Delta; the content of R_I just after Q_I ends translated by Delta, the content of P_I at that moment ends where it was, and I holds A_1');
  if (name === 'nested') {
    const inner = sc.steps.filter((st) => st.m.kind !== 'S' && st.m.label > sc.t1 && st.m.label < sc.t2);
    let okGap = true;
    for (const st of inner) {
      const moved = C.apply(ID, st.m, 1);
      for (let k = 0; k < N * N; k++) if (moved[k] !== k && (column(k) < sc.e || column(k) >= sc.e + sc.l)) okGap = false;
    }
    check(okGap && inner.length === 12, 'chapter 5: the ' + inner.length + ' finer maps between t_1 and t_2 lie in the gap [e, e+l) x T');
  }
}
{
  const sc = scenes.whole;
  check(equal(at(sc, sc.forward), A1) && equal(at(sc, sc.steps.length), Ah), 'chapter 6: W carries A_h to A_1, and W^{-1} carries A_1 back to A_h');
}
check(equal(at(scenes.slow, 2), C.stripes(N / 8)), 'Conjecture 2: translating the halves of the columns by 1/4 and -1/4 and turning the squares gives A_{1/8}');
{
  let ok = true;
  for (let y = 0.5; y < N && ok; y += 37) for (let x = 0.5; x < N; x += 13) {
    if ((y % H) >= H / 2) continue;
    let z = [x, y], w = [x, y + H / 2];
    for (const m of W) { z = C.mapPoint(z, m, 1); w = C.mapPoint(w, m, 1); }
    if (!(z[1] < N / 2 && w[1] >= N / 2)) { ok = false; break; }
  }
  check(ok, 'Conjecture 2: W sends points z of A_h to the lower half and z + (0, h/2) to the upper half');
}

// Lemma 4: equal periods and the quarter turn.
for (const p of [1, 2, 4, 8]) {
  const tf = turnFlow(p);
  let worst = 0;
  for (let k = 0; k < 64; k++) {
    const phi = 2 * Math.PI * k / 64;
    worst = Math.max(worst, Math.abs(tf.timeAt(phi + Math.PI / 2) - tf.timeAt(phi) - tf.period / 4 + (phi + Math.PI / 2 >= 2 * Math.PI ? tf.period : 0)));
  }
  check(Math.abs(tf.period - 2 * tf.areaG) < 1e-5 && worst < 1e-5,
    'Lemma 4, p = ' + p + ': the period 2|G| = ' + tf.period.toFixed(5) + ' is the same on every level curve, and a quarter of it turns by pi/2');
}
{
  const vals = [1, 2, 4, 8, 16].map((p) => { const r = turnFieldCost(p, 600); return r.integral * r.period / 4; });
  check(vals.every((v) => v < 40), 'Lemma 4: the quarter turn of (-1,1)^2 by w costs ' + vals.map((v) => v.toFixed(2)).join(', ') + ' for p = 1, 2, 4, 8, 16');
}

// An independent implementation: proofs/figures/construction.py.
const figures = path.join(__dirname, '..', 'proofs', 'figures');
try {
  const out = path.join(fs.mkdtempSync(path.join(os.tmpdir(), 'w-')), 'w.bin');
  execFileSync('python3', ['-B', '-c', [
    'import sys; sys.path.insert(0, sys.argv[1])',
    'import numpy as np, construction as c',
    'X, Y = c.apply(c.construction(), *c.grid())',
    'np.stack([X, Y]).astype(np.int32).tofile(sys.argv[2])',
  ].join('\n'), figures, out], { stdio: ['ignore', 'ignore', 'pipe'] });
  const buf = fs.readFileSync(out);
  const py = new Int32Array(buf.buffer, buf.byteOffset, buf.length / 4);
  let ok = py.length === 2 * N * N;
  // construction.py stores X[i, j], Y[i, j] for the cell with corner (i, j).
  for (let i = 0; i < N && ok; i++) for (let j = 0; j < N; j++) {
    const k = j * N + i, target = posW[k];
    if (py[i * N + j] !== column(target) || py[N * N + i * N + j] !== row(target)) { ok = false; break; }
  }
  check(ok, 'W agrees, cell by cell, with the implementation in proofs/figures/construction.py');
} catch (err) {
  console.log('skip  comparison with proofs/figures/construction.py (' + String(err.message).split('\n')[0] + ')');
}

console.log(failures ? failures + ' check(s) FAILED' : 'all checks passed');
process.exit(failures ? 1 : 0);
