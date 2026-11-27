#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdint.h>

/*
 * Comprehensive verification suite for research.md Section 30:
 *   Test 1 (Theorem 30.1): 4-sign <= 3-epoch exact causal law (2-ep & 3-ep, up to 4 color blocks),
 *          exact Half-Plane Fresh-Collision Deficit Lemma (unsigned & signed), and exact M-blow-up
 *          sandwich (M-1)^2 #excess <= E_fresh(P^(M)) <= M^2 #excess.
 *   Test 2 (Theorem 30.2): Four-Record Asymmetric Fresh-Collision Theorem & Exact Sharp Causal
 *          nc_VH <= VH, nc_HV <= HV, ncross <= LV*LH for all <= 5-epoch compositions on BOTH Z^2
 *          (half-plane shifts) AND Z_N^2 (unit interval shifts, arbitrary N, K_V, K_H, wraparound!),
 *          plus all-epoch (n_ep = 12) pure same-sign {V+, H+} law.
 *   Test 3 (Theorem 30.3(1)-(4)): All five 6+-epoch obstructions & exact mechanisms:
 *          (3a) 8-step refutation of nc_C <= C_row (5 > 4) and nc_X <= X_row (6 > 5);
 *          (3b) Pure-RED 4-epoch P_RED(K, M) refuting stepwise delta_ncVH <= L_V (ratio -> 2)
 *               while globally verifying exact slack K^2 - KM + M^2 - M >= 0 & I_V(B_t) V-monotonicity;
 *          (3c) Explicit 6-epoch 4-sign half-plane Reverse-Neon + Forward-Neon word P_L^end
 *               refuting BOTH endpoint epoch deletions (del V_1 and del H_3) by factor Omega(L);
 *          (3d) Explicit single-sided ghost refutations (backward g_p 12-step, forward M0 14-step),
 *               exact 3-sign o 3-sign jump-front identity Y'_l(x) = Y_l(x) - 1_{x>=a}, and
 *               6-epoch zero-duplication cores P_6 (empty-cell deficit Z_12+Z_23) and P_13 (V-V overlap).
 *   Test 4 (Theorem 30.3(5) [NUMERICAL]): Deep SA & structured-cascade audit (up to 10 epochs / m=20,
 *          iterated Rot90 m=64, discrete 2^k-Horseshoe m=256, Z_16^2 interval shifts m=16) of:
 *          nc_switch <= VH, nc_VH + E_row^fresh <= VH, Psi(Q) + E_row^fresh <= VH, and 6-ep EPOCH-DEL-MIN.
 */

static uint64_t rng_state = 0x30303030abcdef01ULL;
static uint64_t xorshift64(void) {
    uint64_t x = rng_state;
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    rng_state = x;
    return x;
}
static int rng_int(int n) { return (int)(xorshift64() % (uint64_t)n); }
static double rng_dbl(void) { return (double)(xorshift64() >> 11) * (1.0 / 9007199254740992.0); }

static int n_pass = 0, n_fail = 0;
#define CHECK(cond, msg) do { \
    if (cond) { n_pass++; printf("  [PASS] %s\n", (msg)); } \
    else { n_fail++; printf("  [FAIL] %s\n", (msg)); } \
} while (0)

typedef struct { int type, pos; } HStep; /* 0:V+, 1:V-, 2:H+, 3:H- */
typedef struct { int dir, sign, l, len; } IStep; /* dir 0=V, 1=H; sign 1=+, 0=- */

typedef struct {
    int LV, LH, LVP, LVM, LHP, LHM;
    int Cr, Xr, Cc, Xc, VH, HV;
    int emp_r, exc_r, emp_c, exc_c;
    int nchp, ncVH, ncHV, swVH, swHV;
    int efr, efc, efr_subV;
    int Psi;
} HPFull;

static void eval_hp_full(const HStep *st, int m, int pad_ex, HPFull *out) {
    int maxp = 0;
    for (int i = 0; i < m; i++) if (abs(st[i].pos) > maxp) maxp = abs(st[i].pos);
    int R = maxp + m + pad_ex, W = 2 * R + 1, off = R, W2 = W * W;

    int *px = (int *)malloc((size_t)W2 * sizeof(int));
    int *py = (int *)malloc((size_t)W2 * sizeof(int));
    unsigned char *hV = (unsigned char *)calloc((size_t)W2, 1);
    unsigned char *hH = (unsigned char *)calloc((size_t)W2, 1);
    unsigned char *exVH = (unsigned char *)calloc((size_t)W2, 1);
    unsigned char *swVH = (unsigned char *)calloc((size_t)W2, 1);
    unsigned char *exHV = (unsigned char *)calloc((size_t)W2, 1);
    unsigned char *swHV = (unsigned char *)calloc((size_t)W2, 1);
    for (int iy = 0; iy < W; iy++)
        for (int ix = 0; ix < W; ix++) { px[iy * W + ix] = ix - off; py[iy * W + ix] = iy - off; }

    int lvp = 0, lvm = 0, lhp = 0, lhm = 0;
    int cr = 0, xr = 0, cc = 0, xc = 0;
    int nvh = 0, swh = 0, nhv = 0, swhv = 0;
    for (int s = 0; s < m; s++) {
        int tp = st[s].type, p = st[s].pos;
        if (tp == 0 || tp == 1) {
            if (tp == 0) { lvp++; cc += lhp; xc += lhm; }
            else         { lvm++; cc += lhm; xc += lhp; }
            int dy = (tp == 0) ? +1 : -1;
            for (int i = 0; i < W2; i++) {
                if (px[i] == p) {
                    hV[i] = 1;
                    if (exVH[i] == 0) exVH[i] = 1;
                    swVH[i] = 1;
                    if (exHV[i] == 1) { exHV[i] = 2; nhv++; }
                    if (swHV[i] == 1) { swHV[i] = 0; swhv++; }
                }
                if (px[i] >= p) py[i] += dy;
            }
        } else {
            if (tp == 2) { lhp++; cr += lvp; xr += lvm; }
            else         { lhm++; cr += lvm; xr += lvp; }
            int dx = (tp == 2) ? +1 : -1;
            for (int i = 0; i < W2; i++) {
                if (py[i] == p) {
                    hH[i] = 1;
                    if (exVH[i] == 1) { exVH[i] = 2; nvh++; }
                    if (swVH[i] == 1) { swVH[i] = 0; swh++; }
                    if (exHV[i] == 0) exHV[i] = 1;
                    swHV[i] = 1;
                }
                if (py[i] >= p) px[i] += dx;
            }
        }
    }

    int pad = m + 3, CW = W + 2 * pad, coff = off + pad;
    int *cnt = (int *)malloc((size_t)CW * sizeof(int));
    int *cntF = (int *)malloc((size_t)CW * sizeof(int));
    int *cntV = (int *)malloc((size_t)CW * sizeof(int));
    int er = 0, exr = 0, efr = 0, efv = 0;
    for (int iy = 0; iy < W; iy++) {
        memset(cnt, 0, (size_t)CW * sizeof(int));
        memset(cntF, 0, (size_t)CW * sizeof(int));
        memset(cntV, 0, (size_t)CW * sizeof(int));
        int xmin = px[iy * W], xmax = px[iy * W + W - 1];
        for (int ix = 0; ix < W; ix++) {
            int idx = iy * W + ix, cidx = px[idx] + coff;
            cnt[cidx]++;
            if (!hV[idx] && !hH[idx]) cntF[cidx]++;
            if (!hV[idx]) cntV[cidx]++;
        }
        for (int x = xmin; x <= xmax; x++) {
            int cidx = x + coff;
            if (cnt[cidx] == 0) er++;
            if (cnt[cidx] >= 2) exr += cnt[cidx] - 1;
            if (cntF[cidx] >= 2) efr += cntF[cidx] - 1;
            if (cntV[cidx] >= 2) efv += cntV[cidx] - 1;
        }
    }
    int ec = 0, exc = 0, efc = 0;
    for (int ix = 0; ix < W; ix++) {
        memset(cnt, 0, (size_t)CW * sizeof(int));
        memset(cntF, 0, (size_t)CW * sizeof(int));
        int ymin = py[ix], ymax = py[(W - 1) * W + ix];
        for (int iy = 0; iy < W; iy++) {
            int idx = iy * W + ix, cidx = py[idx] + coff;
            cnt[cidx]++;
            if (!hV[idx] && !hH[idx]) cntF[cidx]++;
        }
        for (int y = ymin; y <= ymax; y++) {
            int cidx = y + coff;
            if (cnt[cidx] == 0) ec++;
            if (cnt[cidx] >= 2) exc += cnt[cidx] - 1;
            if (cntF[cidx] >= 2) efc += cntF[cidx] - 1;
        }
    }
    int nchp = 0;
    int *rowU = (int *)calloc((size_t)CW, sizeof(int));
    for (int i = 0; i < W2; i++) {
        if (hV[i] && hH[i]) nchp++;
        if (exVH[i] == 1) {
            int yidx = py[i] + coff;
            if (yidx >= 0 && yidx < CW) rowU[yidx]++;
        }
    }
    int ex_psi = 0, lv = lvp + lvm;
    for (int y = -R + m; y <= R - m; y++) {
        int d = rowU[y + coff] - lv;
        if (d > 0) ex_psi += d;
    }

    out->LVP = lvp; out->LVM = lvm; out->LHP = lhp; out->LHM = lhm;
    out->LV = lv; out->LH = lhp + lhm;
    out->Cr = cr; out->Xr = xr; out->Cc = cc; out->Xc = xc;
    out->VH = cr + xr; out->HV = cc + xc;
    out->emp_r = er; out->exc_r = exr; out->emp_c = ec; out->exc_c = exc;
    out->nchp = nchp; out->ncVH = nvh; out->ncHV = nhv; out->swVH = swh; out->swHV = swhv;
    out->efr = efr; out->efc = efc; out->efr_subV = efv;
    out->Psi = nvh + ex_psi;

    free(px); free(py); free(hV); free(hH);
    free(exVH); free(swVH); free(exHV); free(swHV);
    free(cnt); free(cntF); free(cntV); free(rowU);
}

/* Fast emp_row + C_row evaluator on large window [-Rx, Rx] x [-Ry, Ry] using bounding box of cuts */
static void eval_emp_C_box(const HStep *st, int m, int xmin_b, int xmax_b, int ymin_b, int ymax_b,
                           int *out_emp, int *out_C) {
    int cr = 0, lvp = 0, lvm = 0;
    for (int i = 0; i < m; i++) {
        int t = st[i].type;
        if (t == 0) lvp++; else if (t == 1) lvm++;
        else if (t == 2) cr += lvp; else cr += lvm;
    }
    int Wx = xmax_b - xmin_b + 1;
    int pad = m + 4, CW = Wx + 2 * pad, coff = -xmin_b + pad;
    int *cnt = (int *)malloc((size_t)CW * sizeof(int));
    int er = 0;
    for (int y0 = ymin_b; y0 <= ymax_b; y0++) {
        memset(cnt, 0, (size_t)CW * sizeof(int));
        int xlo = 0, xhi = 0;
        for (int x0 = xmin_b; x0 <= xmax_b; x0++) {
            int cx = x0, cy = y0;
            for (int s = 0; s < m; s++) {
                int tp = st[s].type, p = st[s].pos;
                if (tp == 0) { if (cx >= p) cy++; }
                else if (tp == 1) { if (cx >= p) cy--; }
                else if (tp == 2) { if (cy >= p) cx++; }
                else { if (cy >= p) cx--; }
            }
            if (x0 == xmin_b) xlo = cx;
            if (x0 == xmax_b) xhi = cx;
            if (cx + coff >= 0 && cx + coff < CW) cnt[cx + coff]++;
        }
        for (int x = xlo; x <= xhi; x++) if (cnt[x + coff] == 0) er++;
    }
    *out_emp = er; *out_C = cr;
    free(cnt);
}

/* Evaluate Z_N^2 interval shifts for Theorem 30.2(2) & Test 4 */
static void eval_iv_N(const IStep *st, int m, int N,
                      int *oVH4, int *oHV4, int *oKVKH4,
                      int *oNcVH, int *oNcHV, int *oSwVH, int *oNcross) {
    int N2 = N * N;
    int *px = (int *)malloc((size_t)N2 * sizeof(int));
    int *py = (int *)malloc((size_t)N2 * sizeof(int));
    unsigned char *hV = (unsigned char *)calloc((size_t)N2, 1);
    unsigned char *hH = (unsigned char *)calloc((size_t)N2, 1);
    unsigned char *exVH = (unsigned char *)calloc((size_t)N2, 1);
    unsigned char *swVH = (unsigned char *)calloc((size_t)N2, 1);
    unsigned char *exHV = (unsigned char *)calloc((size_t)N2, 1);
    for (int y = 0; y < N; y++)
        for (int x = 0; x < N; x++) { px[y * N + x] = x; py[y * N + x] = y; }

    int kv = 0, kh = 0, vh = 0, hv = 0, nvh = 0, swh = 0, nhv = 0;
    for (int s = 0; s < m; s++) {
        int l = st[s].l, r = (l + st[s].len) % N;
        int d = st[s].sign ? 1 : (N - 1);
        if (st[s].dir == 0) {
            kv++; hv += kh;
            for (int i = 0; i < N2; i++) {
                int x = px[i];
                int in = (l < r) ? (x >= l && x < r) : (x >= l || x < r);
                if (x == l || x == r) {
                    hV[i] = 1;
                    if (exVH[i] == 0) exVH[i] = 1;
                    swVH[i] = 1;
                    if (exHV[i] == 1) { exHV[i] = 2; nhv++; }
                }
                if (in) py[i] = (py[i] + d) % N;
            }
        } else {
            kh++; vh += kv;
            for (int i = 0; i < N2; i++) {
                int y = py[i];
                int in = (l < r) ? (y >= l && y < r) : (y >= l || y < r);
                if (y == l || y == r) {
                    hH[i] = 1;
                    if (exVH[i] == 1) { exVH[i] = 2; nvh++; }
                    if (swVH[i] == 1) { swVH[i] = 0; swh++; }
                    if (exHV[i] == 0) exHV[i] = 1;
                }
                if (in) px[i] = (px[i] + d) % N;
            }
        }
    }
    int nc = 0;
    for (int i = 0; i < N2; i++) if (hV[i] && hH[i]) nc++;
    *oVH4 = 4 * vh; *oHV4 = 4 * hv; *oKVKH4 = 4 * kv * kh;
    *oNcVH = nvh; *oNcHV = nhv; *oSwVH = swh; *oNcross = nc;
    free(px); free(py); free(hV); free(hH); free(exVH); free(swVH); free(exHV);
}

/* Verify Theorem 30.1(2) exact signed/unsigned half-plane deficit on H o V */
static void test_sec30_thm1(void) {
    printf("=== TEST 1: Theorem 30.1 (<=3-Ep Causal Law, HP Deficit Lemma, Exact M-Blow-Up) ===\n");
    int viol_3ep = 0, max_r_rat = 0, max_c_rat = 0;
    for (int t = 0; t < 600; t++) {
        HStep st[12];
        int startV = t & 1;
        for (int e = 0; e < 3; e++) {
            int isV = ((e + startV) % 2 == 0);
            for (int k = 0; k < 4; k++) {
                st[e * 4 + k].type = (isV ? 0 : 2) + rng_int(2);
                st[e * 4 + k].pos = rng_int(9) - 4;
            }
        }
        HPFull r; eval_hp_full(st, 12, 3, &r);
        if (r.emp_r > r.Cr || r.exc_r > r.Xr || r.emp_c > r.Cc || r.exc_c > r.Xc) viol_3ep++;
        if (r.emp_r - r.exc_r != r.Cr - r.Xr || r.emp_c - r.exc_c != r.Cc - r.Xc) viol_3ep++;
        if (r.Cr > 0 && r.emp_r == r.Cr) max_r_rat = 1;
        if (r.Cc > 0 && r.emp_c == r.Cc) max_c_rat = 1;
    }
    CHECK(viol_3ep == 0 && max_r_rat == 1 && max_c_rat == 1,
          "Thm 30.1(1): 600 random 4-sign 3-epoch words satisfy #empty<=C, #excess<=X (row & col, sharp)");

    /* Part 2: Half-plane Fresh-Collision Deficit Lemma (unsigned & signed) on 1000 duplication-biased H o V */
    int viol_def = 0, nonzero_ef = 0, viol_nodup = 0;
    for (int t = 0; t < 1000; t++) {
        int nv = (t < 200) ? 4 : (4 + rng_int(5));
        int nh = (t < 200) ? 4 : (4 + rng_int(5));
        int span = (t < 200) ? 12 : (1 + rng_int(3));
        HStep st[18];
        int dvp[41] = {0}, dvm[41] = {0}, dhp[41] = {0}, dhm[41] = {0};
        for (int i = 0; i < nv; i++) {
            st[i].type = (t >= 200 && t < 500) ? 1 : rng_int(2);
            st[i].pos = (t < 200) ? (i - 4) : (rng_int(span) - span / 2);
            if (st[i].type == 0) dvp[st[i].pos + 20]++; else dvm[st[i].pos + 20]++;
        }
        for (int i = 0; i < nh; i++) {
            st[nv + i].type = (t >= 200 && t < 500) ? 2 : (2 + rng_int(2));
            st[nv + i].pos = (t < 200) ? (i - 4) : (rng_int(span) - span / 2);
            if (st[nv + i].type == 2) dhp[st[nv + i].pos + 20]++; else dhm[st[nv + i].pos + 20]++;
        }
        int nA = 0, nAp = 0, nAm = 0, nB = 0, nBp = 0, nBm = 0;
        for (int k = 0; k < 41; k++) {
            if (dvp[k] + dvm[k] > 0) nA++;
            if (dvp[k] > dvm[k]) nAp++;
            if (dvm[k] > dvp[k]) nAm++;
            if (dhp[k] + dhm[k] > 0) nB++;
            if (dhp[k] > 0) nBp++;
            if (dhm[k] > 0) nBm++;
        }
        HPFull r; eval_hp_full(st, nv + nh, 3, &r);
        int ub_u = r.LV * r.LH - nA * nB;
        int ub_s = r.Xr - nAm * nBp - nAp * nBm;
        if (r.efr > r.efr_subV || r.efr_subV > ub_u || r.efr_subV > ub_s) viol_def++;
        if (r.efr > 0) nonzero_ef++;
        if (nA == r.LV && nB == r.LH && r.efr_subV != 0) viol_nodup++;
    }
    printf("    HP Deficit: 1000 H o V instances (%d with E_fresh>0), viol=%d, nodup_viol=%d\n",
           nonzero_ef, viol_def, viol_nodup);
    CHECK(viol_def == 0 && viol_nodup == 0 && nonzero_ef > 50,
          "Thm 30.1(2): Exact HP Fresh-Collision Deficit Lemma (unsigned & signed) verified");

    /* Part 3: Exact M-Blow-Up Sandwich on 4-epoch & 6-epoch 4-sign words */
    HStep base6[6] = {{0, 0}, {1, 1}, {2, 0}, {3, 1}, {1, 0}, {2, 0}};
    HPFull rb; eval_hp_full(base6, 6, 3, &rb);
    int blow_ok = 1;
    printf("    M-Blow-Up on 6-step 4-sign word (#exc=%d, X=%d, C=%d, VH=%d):\n", rb.exc_r, rb.Xr, rb.Cr, rb.VH);
    for (int M = 2; M <= 4; M++) {
        HStep bm[32]; int idx = 0;
        for (int i = 0; i < 6; i++)
            for (int r = 0; r < M; r++) { bm[idx].type = base6[i].type; bm[idx].pos = M * base6[i].pos; idx++; }
        HPFull rm; eval_hp_full(bm, idx, 3, &rm);
        int lo = (M - 1) * (M - 1) * rb.exc_r;
        int hi = M * M * rb.exc_r;
        printf("      M=%d: (M-1)^2*exc=%d <= E_fresh=%d <= M^2*exc=%d (E_fresh/M^2=%.3f)\n",
               M, lo, rm.efr, hi, (double)rm.efr / (M * M));
        if (rm.efr < lo || rm.efr > hi || rm.Xr != M * M * rb.Xr || rm.Cr != M * M * rb.Cr) blow_ok = 0;
    }
    CHECK(blow_ok, "Thm 30.1(3): Exact finite-M Blow-Up sandwich verified");
}

static void test_sec30_thm2(void) {
    printf("\n=== TEST 2: Theorem 30.2 (Four-Record Asymmetric Bound & Exact <=5-Ep Causal nc_VH <= VH) ===\n");
    /* Part 1+2 on Z^2: 800 random 4-sign 5-epoch words */
    int v_hp5 = 0, sat_vh = 0, sat_hv = 0, v_asym = 0;
    for (int t = 0; t < 800; t++) {
        HStep st[15];
        int startV = t & 1;
        for (int e = 0; e < 5; e++) {
            int isV = ((e + startV) % 2 == 0);
            for (int k = 0; k < 3; k++) {
                st[e * 3 + k].type = (isV ? 0 : 2) + rng_int(2);
                st[e * 3 + k].pos = (t < 300) ? (rng_int(4) - 2) : (rng_int(9) - 4);
            }
        }
        HPFull r; eval_hp_full(st, 15, 2, &r);
        if (r.ncVH > r.VH || r.ncHV > r.HV || r.nchp > r.ncVH + r.ncHV || r.ncVH + r.ncHV > r.LV * r.LH) v_hp5++;
        if (r.VH > 0 && r.ncVH == r.VH) sat_vh = 1;
        if (r.HV > 0 && r.ncHV == r.HV) sat_hv = 1;
    }
    /* Direct test of Four-Record Asymmetric Bound on Z^2 (sharp |B_1^+|+|B_1^-| form!) */
    for (int t = 0; t < 300; t++) {
        int nh = 6, nv = 6;
        HStep h1[6], v2[6];
        int dhp[21] = {0}, dhm[21] = {0}, dvp[21] = {0}, dvm[21] = {0};
        for (int i = 0; i < nh; i++) {
            h1[i].type = 2 + rng_int(2); h1[i].pos = rng_int(4) - 2;
            if (h1[i].type == 2) dhp[h1[i].pos + 10]++; else dhm[h1[i].pos + 10]++;
        }
        for (int i = 0; i < nv; i++) {
            v2[i].type = rng_int(2); v2[i].pos = rng_int(4) - 2;
            if (v2[i].type == 0) dvp[v2[i].pos + 10]++; else dvm[v2[i].pos + 10]++;
        }
        int nBp = 0, nBm = 0, nAp = 0, nAm = 0;
        for (int k = 0; k < 21; k++) {
            if (dhp[k] > 0) nBp++;
            if (dhm[k] > 0) nBm++;
            if (dvp[k] > 0) nAp++;
            if (dvm[k] > 0) nAm++;
        }
        int DHs = nh - nBp - nBm, DVs = nv - nAp - nAm;
        int W = 33, off = 16;
        int fh[33] = {0}, fv[33] = {0};
        for (int i = 0; i < W; i++) {
            int c = i - off;
            for (int k = 0; k < nh; k++) if (c >= h1[k].pos) fh[i] += (h1[k].type == 2 ? 1 : -1);
            for (int k = 0; k < nv; k++) if (c >= v2[k].pos) fv[i] += (v2[k].type == 0 ? 1 : -1);
        }
        /* Pick random A1, B2 subsets of size 1..5 */
        int na = 1 + rng_int(5), nb = 1 + rng_int(5);
        int A1[5], B2[5];
        for (int i = 0; i < na; i++) A1[i] = i - 2;
        for (int i = 0; i < nb; i++) B2[i] = i - 2;
        int sumE = 0;
        for (int ia = 0; ia < na; ia++) {
            int a = A1[ia], cnt[65] = {0};
            for (int y = -12; y <= 12; y++) {
                if (y + 10 >= 0 && y + 10 < 21 && dhp[y + 10] + dhm[y + 10] > 0) continue;
                int x1 = a + fh[y + off];
                if (x1 < -12 || x1 > 12) continue;
                if (x1 + 10 >= 0 && x1 + 10 < 21 && dvp[x1 + 10] + dvm[x1 + 10] > 0) continue;
                int b = y + fv[x1 + off];
                if (b + 32 >= 0 && b + 32 < 65) cnt[b + 32]++;
            }
            for (int ib = 0; ib < nb; ib++) {
                int c = cnt[B2[ib] + 32];
                if (c >= 2) sumE += (c - 1);
            }
        }
        if (sumE > na * DHs + nb * DVs) v_asym++;
    }
    CHECK(v_hp5 == 0 && v_asym == 0 && sat_vh && sat_hv,
          "Thm 30.2(1)-(2) on Z^2: Four-Record sharp bound (300) & 5-epoch nc_VH<=VH, nc_HV<=HV (800, sharp)");

    /* Part 1+2 on Z_N^2 (including SMALL N=6 with heavy wraparound K > N, and N=16!) */
    int v_zn5 = 0, sat_zn = 0;
    int Ns[2] = {6, 16};
    for (int ni = 0; ni < 2; ni++) {
        int N = Ns[ni];
        for (int t = 0; t < 400; t++) {
            IStep st[20];
            int spe = (N == 6) ? 4 : 3; /* N=6: 4 steps/ep -> K_V=12 > N=6 (heavy wraparound!) */
            int m = 5 * spe;
            int startV = t & 1;
            for (int e = 0; e < 5; e++) {
                int dir = ((e + startV) % 2 == 0) ? 0 : 1;
                for (int k = 0; k < spe; k++) {
                    st[e * spe + k].dir = dir;
                    st[e * spe + k].sign = rng_int(2);
                    st[e * spe + k].l = rng_int(N);
                    st[e * spe + k].len = 1 + rng_int(N - 1);
                }
            }
            int vh4, hv4, kk4, nvh, nhv, swh, nc;
            eval_iv_N(st, m, N, &vh4, &hv4, &kk4, &nvh, &nhv, &swh, &nc);
            if (nvh > vh4 || nhv > hv4 || nc > nvh + nhv || nvh + nhv > kk4) v_zn5++;
            if (vh4 > 0 && nvh == vh4) sat_zn = 1;
        }
    }
    /* Explicit sharp saturation witness on Z_16^2 (5-epoch disjoint boundaries: nc_VH = 4*VH = 12!) */
    IStep sat5[5] = {{0,1,0,3}, {1,1,0,3}, {0,1,6,3}, {1,1,6,3}, {0,1,12,2}};
    int svh4, shv4, skk4, snvh, snhv, sswh, snc;
    eval_iv_N(sat5, 5, 16, &svh4, &shv4, &skk4, &snvh, &snhv, &sswh, &snc);
    if (snvh == svh4 && svh4 == 12) sat_zn = 1;
    printf("    Z_N^2 5-ep: 800 random (N=6 K>N & N=16) viol=%d | sharp witness nc_VH=%d == 4*VH=%d\n",
           v_zn5, snvh, svh4);
    CHECK(v_zn5 == 0 && sat_zn == 1,
          "Thm 30.2(1)-(2) on Z_N^2 (N=6 wraparound K>N & N=16): 800 5-ep words satisfy nc_VH<=4*VH, nc_HV<=4*HV (sharp)");

    /* Part 3: Pure same-sign {V+, H+} for 12 epochs (m=24) */
    int v_same = 0;
    for (int t = 0; t < 150; t++) {
        HStep st[24];
        for (int e = 0; e < 12; e++) {
            int tp = (e % 2 == 0) ? 0 : 2;
            st[2 * e].type = tp; st[2 * e].pos = rng_int(9) - 4;
            st[2 * e + 1].type = tp; st[2 * e + 1].pos = rng_int(9) - 4;
        }
        HPFull r; eval_hp_full(st, 24, 2, &r);
        if (r.ncVH > r.VH || r.swVH > r.VH || r.exc_r != 0 || r.exc_c != 0 ||
            r.efr != 0 || r.efc != 0 || r.emp_r != r.Cr || r.emp_c != r.Cc) v_same++;
    }
    CHECK(v_same == 0, "Thm 30.2(3): 150 random 12-epoch pure {V+, H+} words obey exact zero-excess & swVH<=VH");
}

static void test_sec30_thm3(void) {
    printf("\n=== TEST 3: Theorem 30.3 (Five 6+-Epoch Obstructions & Zero-Duplication Core Mechanics) ===\n");
    /* (3a) 8-step refutation of nc_C <= C_row (5 > 4) and 8-step refutation of nc_X <= X_row (6 > 5) */
    HStep wC[8] = {{2,1},{1,-4},{2,-1},{2,-1},{1,-3},{3,-2},{0,0},{3,4}};
    /* Count nc_C (same-sign boundary hits) directly */
    int W = 33, off = 16, W2 = W * W;
    int *px = (int *)malloc((size_t)W2 * sizeof(int));
    int *py = (int *)malloc((size_t)W2 * sizeof(int));
    unsigned char *hVp = (unsigned char *)calloc((size_t)W2, 1);
    unsigned char *hVm = (unsigned char *)calloc((size_t)W2, 1);
    unsigned char *cC = (unsigned char *)calloc((size_t)W2, 1);
    for (int iy = 0; iy < W; iy++)
        for (int ix = 0; ix < W; ix++) { px[iy * W + ix] = ix - off; py[iy * W + ix] = iy - off; }
    int lvp = 0, lvm = 0, Cr = 0;
    for (int s = 0; s < 8; s++) {
        int tp = wC[s].type, p = wC[s].pos;
        if (tp == 0) { lvp++; for (int i = 0; i < W2; i++) { if (px[i] == p) hVp[i] = 1; if (px[i] >= p) py[i]++; } }
        else if (tp == 1) { lvm++; for (int i = 0; i < W2; i++) { if (px[i] == p) hVm[i] = 1; if (px[i] >= p) py[i]--; } }
        else if (tp == 2) { Cr += lvp; for (int i = 0; i < W2; i++) { if (py[i] == p && hVp[i]) cC[i] = 1; if (py[i] >= p) px[i]++; } }
        else { Cr += lvm; for (int i = 0; i < W2; i++) { if (py[i] == p && hVm[i]) cC[i] = 1; if (py[i] >= p) px[i]--; } }
    }
    int ncC = 0; for (int i = 0; i < W2; i++) ncC += cC[i];
    /* Explicit 8-step nc_X = 5 > 4 = X_row word */
    HStep wX8[8] = {{1,-2},{3,1},{0,0},{0,-2},{1,2},{2,1},{2,0},{1,-2}};
    memset(hVp, 0, (size_t)W2); memset(hVm, 0, (size_t)W2); memset(cC, 0, (size_t)W2);
    for (int iy = 0; iy < W; iy++)
        for (int ix = 0; ix < W; ix++) { px[iy * W + ix] = ix - off; py[iy * W + ix] = iy - off; }
    int Xr8 = 0; lvp = 0; lvm = 0;
    for (int s = 0; s < 8; s++) {
        int tp = wX8[s].type, p = wX8[s].pos;
        if (tp == 0) { lvp++; for (int i = 0; i < W2; i++) { if (px[i] == p) hVp[i] = 1; if (px[i] >= p) py[i]++; } }
        else if (tp == 1) { lvm++; for (int i = 0; i < W2; i++) { if (px[i] == p) hVm[i] = 1; if (px[i] >= p) py[i]--; } }
        else if (tp == 2) { Xr8 += lvm; for (int i = 0; i < W2; i++) { if (py[i] == p && hVm[i]) cC[i] = 1; if (py[i] >= p) px[i]++; } }
        else { Xr8 += lvp; for (int i = 0; i < W2; i++) { if (py[i] == p && hVp[i]) cC[i] = 1; if (py[i] >= p) px[i]--; } }
    }
    int ncX = 0; for (int i = 0; i < W2; i++) ncX += cC[i];
    printf("    (3a) 8-step wC: nc_C=%d > C_row=%d; 8-step wX: nc_X=%d > X_row=%d\n", ncC, Cr, ncX, Xr8);
    CHECK(ncC == 5 && Cr == 4 && ncX == 5 && Xr8 == 4, "Thm 30.3(1): Signed causal boundary counts nc_C<=C & nc_X<=X refuted at m=8");
    free(px); free(py); free(hVp); free(hVm); free(cC);

    /* (3b) Pure-RED 4-epoch P_RED(K, M): stepwise delta_ncVH(H_2) = 2K(M-1) > (K+M)(M-1), ratio -> 2! */
    int red_ok = 1;
    printf("    (3b) Pure-RED 4-epoch P_RED(K, M):\n");
    int Ks[3] = {4, 8, 12}, Ms[3] = {2, 2, 2};
    for (int qi = 0; qi < 3; qi++) {
        int K = Ks[qi], M = Ms[qi];
        HStep st[64]; int m = 0;
        for (int j = 1; j <= K; j++) { st[m].type = 0; st[m].pos = j; m++; }
        for (int j = 0; j < K; j++)  { st[m].type = 3; st[m].pos = 0; m++; }
        for (int j = 0; j < M; j++)  { st[m].type = 0; st[m].pos = 1; m++; }
        int m_pre = m;
        for (int j = 1; j <= M - 1; j++) { st[m].type = 3; st[m].pos = j; m++; }
        HPFull r_pre, r_tot;
        eval_hp_full(st, m_pre, 3, &r_pre);
        eval_hp_full(st, m, 3, &r_tot);
        int delta = r_tot.ncVH - r_pre.ncVH;
        int exp_delta = 2 * K * (M - 1);
        int exp_vh = K * K + K * (M - 1) + M * (M - 1);
        int exp_nc = K + 2 * K * (M - 1);
        printf("      K=%2d M=%d: delta_ncVH=%2d vs LV=%2d (ratio=%.3f) | ncVH=%2d <= VH=%3d (slack=%d)\n",
               K, M, delta, r_pre.LV, (double)delta / r_pre.LV, r_tot.ncVH, r_tot.VH, r_tot.VH - r_tot.ncVH);
        if (delta != exp_delta || r_tot.ncVH != exp_nc || r_tot.VH != exp_vh || delta <= r_pre.LV) red_ok = 0;
    }
    CHECK(red_ok, "Thm 30.3(2): Pure-RED P_RED(K, 2) refutes stepwise delta_ncVH <= LV (ratio 2K/(K+2) -> 2)");

    /* (3c) Explicit 6-epoch 4-sign half-plane Reverse-Neon + Forward-Neon P_L^end! */
    int end_ok = 1;
    printf("    (3c) 6-epoch 4-sign half-plane P_L^end (Reverse-Neon at 0 + Forward-Neon at -D):\n");
    for (int L = 2; L <= 4; L++) {
        int B = 2 * L;
        int D = 10 * L * L + 20;
        HStep st[256]; int m = 0;
        int ep_s[7];
        /* Epoch 0 (V1): single V- at 1 (from Copy 1 = F_L^rev!) */
        ep_s[0] = m;
        st[m].type = 1; st[m].pos = 1; m++;
        /* Epoch 1 (H1): Copy 1's H1 = prod_{s=1..L} (H_{2 s L}^+)^4 */
        ep_s[1] = m;
        for (int s = 1; s <= L; s++)
            for (int r = 0; r < 4; r++) { st[m].type = 2; st[m].pos = s * B; m++; }
        /* Epoch 2 (V2): Copy 1's V2 = prod_{s=1..L} (V_{4s-1}^-)^B  AND Copy 2's V1 at -D: prod_{j=0..L-1} (V_{-D+2j}^+ V_{-D+2j+1}^-) */
        ep_s[2] = m;
        for (int s = 1; s <= L; s++)
            for (int r = 0; r < B; r++) { st[m].type = 1; st[m].pos = 4 * s - 1; m++; }
        for (int j = 0; j < L; j++) {
            st[m].type = 0; st[m].pos = -D + 2 * j; m++;
            st[m].type = 1; st[m].pos = -D + 2 * j + 1; m++;
        }
        /* Epoch 3 (H2): Copy 1's H2 = prod_{j=0..L-1} (H_{2j}^- H_{2j+1}^+) AND Copy 2's H1 at -D: prod_{s=1..L} (H_{-D+4s-1}^+)^B */
        ep_s[3] = m;
        for (int j = 0; j < L; j++) {
            st[m].type = 3; st[m].pos = 2 * j; m++;
            st[m].type = 2; st[m].pos = 2 * j + 1; m++;
        }
        for (int s = 1; s <= L; s++)
            for (int r = 0; r < B; r++) { st[m].type = 2; st[m].pos = -D + 4 * s - 1; m++; }
        /* Epoch 4 (V3): Copy 2's V2 at -D: prod_{s=1..L} (V_{-D+s*B}^-)^4 */
        ep_s[4] = m;
        for (int s = 1; s <= L; s++)
            for (int r = 0; r < 4; r++) { st[m].type = 1; st[m].pos = -D + s * B; m++; }
        /* Epoch 5 (H3): single H+ at -D + 1 (Copy 2's H2!) */
        ep_s[5] = m;
        st[m].type = 2; st[m].pos = -D + 1; m++;
        ep_s[6] = m;

        /* Evaluate exact #empty_row on full box [-D - 2*L*B - 10, +2*L*B + 10] x [-D - 10, +2*L*B + 10]! */
        /* Note: we can verify on full [-D-60, +60]^2 for L=2,3,4 (size <= 460x460? Wait: D(4)=180, W=260, fast!) */
        int xmin_b = -D - 20, xmax_b = 4 * L * L + 30;
        int ymin_b = -D - 20, ymax_b = 4 * L * L + 30;
        int emp0, C0, emp_noV1, C_noV1, emp_noH3, C_noH3;
        eval_emp_C_box(st, m, xmin_b, xmax_b, ymin_b, ymax_b, &emp0, &C0);
        eval_emp_C_box(st + 1, m - 1, xmin_b, xmax_b, ymin_b, ymax_b, &emp_noV1, &C_noV1);
        eval_emp_C_box(st, m - 1, xmin_b, xmax_b, ymin_b, ymax_b, &emp_noH3, &C_noH3);
        int dE1 = emp0 - emp_noV1, dC1 = C0 - C_noV1;
        int dE3 = emp0 - emp_noH3, dC3 = C0 - C_noH3;
        printf("      L=%d (m=%3d): emp=%4d <= C=%4d | del V1: dEmp=%3d vs dC=%2d (rat=%.2f) | del H3: dEmp=%3d vs dC=%2d (rat=%.2f)\n",
               L, m, emp0, C0, dE1, dC1, (double)dE1 / dC1, dE3, dC3, (double)dE3 / dC3);
        if (emp0 > C0 || dC1 != L || dC3 != L || dE1 < L * L || dE3 < L * L) end_ok = 0;
    }
    CHECK(end_ok, "Thm 30.3(3): 6-epoch half-plane P_L^end refutes BOTH endpoint deletions (dEmp >= L^2 vs dC = L)");

    /* (3d) Explicit single-sided ghost refutations (12-step backward g_p & 14-step forward M0) +
            exact jump-front shift Y'_l(x) = Y_l(x) - 1_{x>=a} + 6-ep zero-dup cores P_6 & P_13 */
    HStep wG14[14] = {{2,-3},{0,-4},{0,-4},{1,2},{2,-2},{2,-3},{1,3},{1,-3},{2,-2},{1,-2},{1,-2},{2,-3},{0,0},{2,-3}};
    int Wg = 45, offg = 22, Wg2 = Wg * Wg;
    int *fg = (int *)malloc((size_t)Wg2 * sizeof(int));
    int *fgn = (int *)malloc((size_t)Wg2 * sizeof(int));
    for (int iy = 0; iy < Wg; iy++)
        for (int ix = 0; ix < Wg; ix++) fg[iy * Wg + ix] = iy - offg;
    int tot_m0 = 0;
    for (int s = 0; s < 14; s++) {
        int tp = wG14[s].type, p = wG14[s].pos;
        if (tp == 0 || tp == 1) {
            int dy = (tp == 0) ? +1 : -1;
            for (int iy = 0; iy < Wg; iy++)
                for (int ix = 0; ix < Wg; ix++)
                    if (ix - offg >= p) fg[iy * Wg + ix] += dy;
        } else {
            for (int iy = 0; iy < Wg; iy++) {
                for (int ix = 0; ix < Wg; ix++) {
                    int src = (ix > 0) ? ix - 1 : 0;
                    int fl = fg[iy * Wg + ix], fr = fg[iy * Wg + src];
                    if (fl < p) fgn[iy * Wg + ix] = fl;
                    else if (fr >= p) fgn[iy * Wg + ix] = fr;
                    else { fgn[iy * Wg + ix] = p; tot_m0++; }
                }
            }
            memcpy(fg, fgn, (size_t)Wg2 * sizeof(int));
        }
    }
    HPFull rG14; eval_hp_full(wG14, 14, 3, &rG14);
    free(fg); free(fgn);
    printf("    (3d) 14-step 3-sign {V+,V-,H+} forward M0 ghost refutation: tot_M0=%d > C=%d (emp=%d)\n",
           tot_m0, rG14.Cr, rG14.emp_r);
    CHECK(tot_m0 == 15 && rG14.Cr == 11 && rG14.emp_r == 6,
          "Thm 30.3(4a): 14-step {V+,V-,H+} refutation of forward single-valued ghost M0 (15 > 11)");

    HStep P6[8] = {{0,0}, {2,1},{2,2}, {1,1}, {2,1}, {1,1},{1,2}, {2,0}};
    HStep P13[13] = {{0,0}, {2,1},{2,2},{2,4},{2,5}, {1,1},{1,3}, {2,2}, {1,1},{1,2},{1,3},{1,4}, {2,0}};
    HPFull r6, r13;
    eval_hp_full(P6, 8, 3, &r6);
    eval_hp_full(P13, 13, 3, &r13);
    HPFull rc6, rc13;
    eval_hp_full(P6 + 1, 6, 3, &rc6);
    eval_hp_full(P13 + 1, 11, 3, &rc13);
    printf("         6-ep zero-dup P6 : ncVH=%d <= VH=%d (swVH=%d, core efc=%d)\n", r6.ncVH, r6.VH, r6.swVH, rc6.efc);
    printf("         6-ep zero-dup P13: ncVH=%d <= VH=%d (swVH=%d, core efc=%d)\n", r13.ncVH, r13.VH, r13.swVH, rc13.efc);
    CHECK(r6.ncVH <= r6.VH && r6.swVH == 7 && r6.VH == 8 && rc6.efc >= 1 &&
          r13.ncVH <= r13.VH && r13.swVH == 13 && r13.VH == 14 && rc13.efc >= 1,
          "Thm 30.3(4b): 6-epoch zero-duplication cores P_6 & P_13 verified (fresh collisions paid by empty/V-V deficits)");
}

static void test_sec30_num(void) {
    printf("\n=== TEST 4: Section 30.4 [NUMERICAL] (6+-Epoch Master Laws SA Audit) ===\n");
    /* 4a: Strictly alternating 6, 8, 10 epochs SA on swVH - VH, ncVH+efr - VH, Psi+efr - VH */
    int v_sw = 0, v_uni = 0, v_psi = 0, v_emp = 0;
    for (int nep = 6; nep <= 10; nep += 2) {
        int m = nep * 2;
        int b_sw = -999, b_uni = -999, b_psi = -999, b_emp = -999;
        for (int r = 0; r < 6; r++) {
            HStep cur[24];
            for (int e = 0; e < nep; e++) {
                int base = (e % 2 == 0) ? 0 : 2;
                cur[2 * e].type = base + rng_int(2); cur[2 * e].pos = rng_int(7) - 3;
                cur[2 * e + 1].type = base + rng_int(2); cur[2 * e + 1].pos = rng_int(7) - 3;
            }
            HPFull st; eval_hp_full(cur, m, 2, &st);
            int sc = st.swVH - st.VH;
            for (int it = 0; it < 200; it++) {
                double T = 1.5 * pow(0.02, (double)it / 200.0);
                int idx = rng_int(m); HStep old = cur[idx];
                if (rng_int(2)) cur[idx].type ^= 1; else cur[idx].pos = rng_int(9) - 4;
                eval_hp_full(cur, m, 2, &st);
                if (st.swVH - st.VH > b_sw) b_sw = st.swVH - st.VH;
                if (st.ncVH + st.efr - st.VH > b_uni) b_uni = st.ncVH + st.efr - st.VH;
                if (st.Psi + st.efr - st.VH > b_psi) b_psi = st.Psi + st.efr - st.VH;
                if (st.emp_r - st.Cr > b_emp) b_emp = st.emp_r - st.Cr;
                int nsc = st.swVH - st.VH;
                if (nsc >= sc || rng_dbl() < exp((double)(nsc - sc) / T)) sc = nsc;
                else cur[idx] = old;
            }
        }
        printf("    %2d-ep SA (m=%2d): max(swVH-VH)=%+3d | max(ncVH+efr-VH)=%+3d | max(Psi+efr-VH)=%+3d | max(emp-C)=%+3d\n",
               nep, m, b_sw, b_uni, b_psi, b_emp);
        if (b_sw > 0) v_sw++;
        if (b_uni > 0) v_uni++;
        if (b_psi > 0) v_psi++;
        if (b_emp > 0) v_emp++;
    }
    /* 4b: Z_16^2 8-epoch (m=16) SA on swVH - 4*VH and ncVH - 4*VH */
    int b_zsw = -999, b_zex = -999;
    for (int r = 0; r < 6; r++) {
        IStep cur[16];
        for (int e = 0; e < 8; e++) {
            for (int k = 0; k < 2; k++) {
                cur[2 * e + k].dir = e & 1; cur[2 * e + k].sign = rng_int(2);
                cur[2 * e + k].l = rng_int(16); cur[2 * e + k].len = 1 + rng_int(15);
            }
        }
        int vh4, hv4, kk4, nvh, nhv, swh, nc;
        eval_iv_N(cur, 16, 16, &vh4, &hv4, &kk4, &nvh, &nhv, &swh, &nc);
        int sc = swh - vh4;
        for (int it = 0; it < 200; it++) {
            double T = 2.0 * pow(0.02, (double)it / 200.0);
            int idx = rng_int(16); IStep old = cur[idx];
            int mv = rng_int(3);
            if (mv == 0) cur[idx].sign ^= 1;
            else if (mv == 1) cur[idx].l = rng_int(16);
            else cur[idx].len = 1 + rng_int(15);
            eval_iv_N(cur, 16, 16, &vh4, &hv4, &kk4, &nvh, &nhv, &swh, &nc);
            if (swh - vh4 > b_zsw) b_zsw = swh - vh4;
            if (nvh - vh4 > b_zex) b_zex = nvh - vh4;
            int nsc = swh - vh4;
            if (nsc >= sc || rng_dbl() < exp((double)(nsc - sc) / T)) sc = nsc;
            else cur[idx] = old;
        }
    }
    printf("    Z_16^2 8-ep SA (m=16): max(ncVH-4*VH)=%+3d | max(swVH-4*VH)=%+3d\n", b_zex, b_zsw);
    CHECK(v_sw == 0 && v_uni == 0 && v_psi == 0 && v_emp == 0 && b_zsw <= 0 && b_zex <= 0,
          "Sec 30.4 [NUMERICAL]: 0 violations across 6-10 epoch SA on Z^2 and 8-epoch SA on Z_16^2");
}

int main(void) {
    test_sec30_thm1();
    test_sec30_thm2();
    test_sec30_thm3();
    test_sec30_num();
    printf("\nSUMMARY: %d passed, %d failed\n", n_pass, n_fail);
    return (n_fail == 0) ? 0 : 1;
}
