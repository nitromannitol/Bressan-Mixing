#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>

/*
 * Reproducible verification suite for Section 20 of research.md:
 *   Test 1: Theorem 20.1(1) - Minimal m=6 3-block counterexample P_2 to #empty_row <= C_row
 *           and exhaustive proof over ALL cut tuples in Z^m for m = 4 and m = 5.
 *   Test 2: Theorem 20.1(2)-(3) - Infinite 3-block amplification family P_R (exr/Xr = R -> inf,
 *           er/Cr = 5/4) and 3-block Unstacking Cascade P_{W,R}^{3blk} (Delta/(L1+*K2+) -> inf).
 *   Test 3: Theorem 20.1(4) - Mirrored torus interval family P2_mir(D) refuting
 *           #empty_row + #empty_col <= 2 K_V K_H (exact ratio 19/18) while |M_fold^all| = 34D < 36D,
 *           plus non-amplification / negative mixing check (r-turn spirals & 2-scale nested P_2).
 *   Test 4: Theorem 20.2 - 4-sign backward ghost-point envelope (Var A): exact TV-contraction,
 *           exact conservation G_max - U_max = C_row - X_row, exact per-step bound G_t <= p(1+q),
 *           unconditional cubic bound #empty_row <= C_row + min(sum_V LH+LH-, sum_H LV+LV-),
 *           exact flat-edge identity, and 3-epoch ||M^row - 1||_1 <= L_V L_H.
 *   Test 5: Survivor audit - ||M^row - 1||_1 <= L_V L_H, J_rec^row <= 0.5 L_V L_H,
 *           torus #empty_row <= 2 K_V K_H, and |M_fold^all| <= 4 K_V K_H.
 *
 * Compile: clang -O2 -Wall -Wextra -Werror -lm scripts/verify_sec20.c -o /tmp/v20 && /tmp/v20 && rm -f /tmp/v20
 */

#define MAXM 300
#define WMAX 420

typedef struct { int is_h, a, dir; } HStep;
typedef struct { int is_h, l, len, d; } EInt;

static int total_violations = 0;

static uint64_t rng_s = 202611270940ULL;
static uint64_t xrng(void) {
    uint64_t x = rng_s;
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    return rng_s = x;
}
static int ri(int lo, int hi) { return lo + (int)(xrng() % (uint64_t)(hi - lo + 1)); }

/* Exact half-plane evaluation on Z^2 */
static void eval_hp(const HStep *st, int m,
                    int *er_o, int *exr_o, int *ec_o, int *exc_o,
                    int *Cr_o, int *Xr_o, int *Cc_o, int *Xc_o,
                    int *LV_o, int *LH_o, double *jrec_o) {
    int min_a = 0, max_a = 0, LV = 0, LH = 0;
    int Cr = 0, Xr = 0, Cc = 0, Xc = 0;
    for (int t = 0; t < m; t++) {
        if (st[t].a < min_a) min_a = st[t].a;
        if (st[t].a > max_a) max_a = st[t].a;
        if (st[t].is_h) LH++; else LV++;
        for (int s = t + 1; s < m; s++) {
            if (!st[t].is_h && st[s].is_h) {
                if (st[t].dir == st[s].dir) Cr++; else Xr++;
            } else if (st[t].is_h && !st[s].is_h) {
                if (st[t].dir == st[s].dir) Cc++; else Xc++;
            }
        }
    }
    if (Cr_o) *Cr_o = Cr;
    if (Xr_o) *Xr_o = Xr;
    if (Cc_o) *Cc_o = Cc;
    if (Xc_o) *Xc_o = Xc;
    if (LV_o) *LV_o = LV;
    if (LH_o) *LH_o = LH;

    int lo_x = min_a - LH - 2, hi_x = max_a + LH + 2;
    int lo_y = min_a - LV - 2, hi_y = max_a + LV + 2;
    int nx = hi_x - lo_x + 1, ny = hi_y - lo_y + 1;
    if (nx > WMAX || ny > WMAX) { fprintf(stderr, "WMAX exceeded %d %d\n", nx, ny); exit(1); }

    static int X1[WMAX][WMAX], Y1[WMAX][WMAX];
    for (int iy = 0; iy < ny; iy++) {
        int y0 = lo_y + iy;
        for (int ix = 0; ix < nx; ix++) {
            int x = lo_x + ix, y = y0;
            for (int t = 0; t < m; t++) {
                if (!st[t].is_h) { if (x >= st[t].a) y += st[t].dir; }
                else             { if (y >= st[t].a) x += st[t].dir; }
            }
            X1[iy][ix] = x;
            Y1[iy][ix] = y;
        }
    }
    static int cnt[4 * WMAX];
    int off = 2 * WMAX;
    int er = 0, exr = 0, ec = 0, exc = 0;
    double jrec = 0.0;
    for (int iy = 0; iy < ny; iy++) {
        int minx = 1000000, maxx = -1000000, curM = X1[iy][0];
        for (int ix = 0; ix < nx; ix++) {
            int x = X1[iy][ix];
            if (x < minx) minx = x;
            if (x > maxx) maxx = x;
            if (ix > 0) {
                int newM = (x > curM) ? x : curM;
                int dm = newM - curM - 1;
                jrec += (dm >= 0 ? dm : -dm) * 0.5;
                curM = newM;
            }
        }
        memset(cnt + (minx - lo_x + off), 0, (size_t)(maxx - minx + 1) * sizeof(int));
        for (int ix = 0; ix < nx; ix++) cnt[X1[iy][ix] - lo_x + off]++;
        for (int x = X1[iy][0]; x <= X1[iy][nx - 1]; x++) {
            int c = cnt[x - lo_x + off];
            if (c == 0) er++; else if (c > 1) exr += c - 1;
        }
    }
    if (ec_o || exc_o) {
        for (int ix = 0; ix < nx; ix++) {
            int miny = 1000000, maxy = -1000000;
            for (int iy = 0; iy < ny; iy++) {
                if (Y1[iy][ix] < miny) miny = Y1[iy][ix];
                if (Y1[iy][ix] > maxy) maxy = Y1[iy][ix];
            }
            memset(cnt + (miny - lo_y + off), 0, (size_t)(maxy - miny + 1) * sizeof(int));
            for (int iy = 0; iy < ny; iy++) cnt[Y1[iy][ix] - lo_y + off]++;
            for (int y = Y1[0][ix]; y <= Y1[ny - 1][ix]; y++) {
                int c = cnt[y - lo_y + off];
                if (c == 0) ec++; else if (c > 1) exc += c - 1;
            }
        }
    }
    if (er_o) *er_o = er;
    if (exr_o) *exr_o = exr;
    if (ec_o) *ec_o = ec;
    if (exc_o) *exc_o = exc;
    if (jrec_o) *jrec_o = jrec;
}

/* Fast row-only evaluator for exhaustive m=4,5 proof */
static int eval_er_fast(const HStep *st, int m, int *Cr_o) {
    int min_a = 0, max_a = 0, LV = 0, LH = 0, Cr = 0;
    for (int t = 0; t < m; t++) {
        if (st[t].a < min_a) min_a = st[t].a;
        if (st[t].a > max_a) max_a = st[t].a;
        if (st[t].is_h) LH++; else LV++;
        if (!st[t].is_h) for (int s = t + 1; s < m; s++)
            if (st[s].is_h && st[t].dir == st[s].dir) Cr++;
    }
    *Cr_o = Cr;
    int lo_x = min_a - LH - 2, hi_x = max_a + LH + 2;
    int lo_y = min_a - LV - 2, hi_y = max_a + LV + 2;
    int nx = hi_x - lo_x + 1, ny = hi_y - lo_y + 1;
    static int cnt[4 * WMAX];
    int off = 2 * WMAX, er = 0, xs[WMAX];
    for (int iy = 0; iy < ny; iy++) {
        int y0 = lo_y + iy, minx = 1000000, maxx = -1000000;
        for (int ix = 0; ix < nx; ix++) {
            int x = lo_x + ix, y = y0;
            for (int t = 0; t < m; t++) {
                if (!st[t].is_h) { if (x >= st[t].a) y += st[t].dir; }
                else             { if (y >= st[t].a) x += st[t].dir; }
            }
            xs[ix] = x;
            if (x < minx) minx = x;
            if (x > maxx) maxx = x;
        }
        memset(cnt + (minx - lo_x + off), 0, (size_t)(maxx - minx + 1) * sizeof(int));
        for (int ix = 0; ix < nx; ix++) cnt[xs[ix] - lo_x + off]++;
        for (int x = xs[0]; x <= xs[nx - 1]; x++) if (cnt[x - lo_x + off] == 0) er++;
    }
    return er;
}

/* ==================== TEST 1: Theorem 20.1(1) ==================== */
static void test1_minimal_and_exhaustive_m45(void) {
    printf("=== TEST 1: Theorem 20.1(1) - Minimal m=6 Counterexample P_2 & Exhaustive m <= 5 Proof ===\n");
    HStep P2[6] = {{0, 0, -1}, {1, 0, -1}, {1, 0, -1}, {0, -1, +1}, {0, -1, +1}, {1, 1, +1}};
    int er_pre, exr_pre, Cr_pre, er, exr, ec, exc, Cr, Xr, Cc, Xc, LV, LH;
    double jrec;
    eval_hp(P2, 5, &er_pre, &exr_pre, NULL, NULL, &Cr_pre, NULL, NULL, NULL, NULL, NULL, NULL);
    eval_hp(P2, 6, &er, &exr, &ec, &exc, &Cr, &Xr, &Cc, &Xc, &LV, &LH, &jrec);
    printf("  P_2 (m=6): er_pre=%d, er=%d (Cr=%d, ratio=%.4f), exr=%d (Xr=%d), L1row=%d (V<H=%d), ec=%d exc=%d, totL1=%d (LV*LH=%d), jrec=%.1f\n",
           er_pre, er, Cr, (double)er / Cr, exr, Xr, er + exr, Cr + Xr, ec, exc, er + exr + ec + exc, LV * LH, jrec);
    if (er_pre != 2 || er != 5 || Cr != 4 || exr != 2 || Xr != 1 || ec != 0 || exc != 4 || fabs(jrec - 3.5) > 1e-9) {
        printf("  VIOLATION: P_2 exact values mismatch!\n");
        total_violations++;
    }

    HStep w7[7] = {{0, 2, -1}, {1, 2, -1}, {1, 1, -1}, {0, 1, +1}, {0, 1, +1}, {0, 1, +1}, {1, 3, +1}};
    eval_hp(w7, 7, &er, &exr, &ec, &exc, &Cr, &Xr, &Cc, &Xc, &LV, &LH, &jrec);
    printf("  w_7 (m=7): er=%d (Cr=%d), exr=%d (Xr=%d), totL1=%d (LV*LH=%d)\n",
           er, Cr, exr, Xr, er + exr + ec + exc, LV * LH);
    if (er != 6 || Cr != 5 || er + exr + ec + exc != 14) {
        printf("  VIOLATION: w_7 exact values mismatch!\n");
        total_violations++;
    }

    /* Exhaustive proof over ALL of Z^m for m = 4 and m = 5 using exact decoupling gaps:
     *   - By Theorem 19.2(3), all 4 signs must appear.
     *   - Stripping leading H / trailing V preserves M^row and C_row -> first step V, last step H.
     *   - By global sign flip (x,y)->(-x,-y), WLOG first step is V^-.
     *   - By translation invariance in x and y, WLOG min(V-cuts) = 0 and min(H-cuts) = 0.
     *   - By exact decoupling: adjacent sorted V-cuts with gap > 4*LH + 1 (resp. sorted H-cuts with
     *     gap > 2*LV + 1) reduce gap by 1 without changing #empty_row!
     *   - Therefore iterating over ALL permutations of sorted cuts with gaps in [0, 4*LH + 1] (V)
     *     and [0, 2*LV + 1] (H) is 100% exhaustive over ALL of Z^m! */
    const int is_h[4] = {0, 0, 1, 1};
    const int dir[4]  = {+1, -1, +1, -1};
    const int perms2[2][2] = {{0, 1}, {1, 0}};
    const int perms3[6][3] = {{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}};

    for (int m = 4; m <= 5; m++) {
        int n_pat = 0, n_eval = 0, max_diff = -999;
        int pmax = 1;
        for (int i = 0; i < m - 1; i++) pmax *= 4;
        for (int code = 0; code < pmax; code++) {
            int typ[5];
            typ[0] = 1; /* WLOG V^- first */
            int tmp = code;
            for (int i = 1; i < m; i++) { typ[i] = tmp % 4; tmp /= 4; }
            if (!is_h[typ[m - 1]]) continue;
            int mask = 0;
            for (int i = 0; i < m; i++) mask |= (1 << typ[i]);
            if (mask != 15) continue;
            n_pat++;

            int v_idx[3], h_idx[3], nv = 0, nh = 0;
            for (int i = 0; i < m; i++) {
                if (!is_h[typ[i]]) v_idx[nv++] = i;
                else               h_idx[nh++] = i;
            }
            int vgap_max = 4 * nh + 1;
            int hgap_max = 2 * nv + 1;

            if (nv == 2 && nh == 2) {
                for (int dv = 0; dv <= vgap_max; dv++)
                for (int dh = 0; dh <= hgap_max; dh++) {
                    int vc[2] = {0, dv}, hc[2] = {0, dh};
                    for (int pv = 0; pv < 2; pv++)
                    for (int ph = 0; ph < 2; ph++) {
                        if (dv == 0 && pv > 0) continue;
                        if (dh == 0 && ph > 0) continue;
                        HStep st[5];
                        for (int i = 0; i < m; i++) st[i] = (HStep){is_h[typ[i]], 0, dir[typ[i]]};
                        st[v_idx[0]].a = vc[perms2[pv][0]]; st[v_idx[1]].a = vc[perms2[pv][1]];
                        st[h_idx[0]].a = hc[perms2[ph][0]]; st[h_idx[1]].a = hc[perms2[ph][1]];
                        int Cr, e = eval_er_fast(st, m, &Cr);
                        n_eval++;
                        if (e - Cr > max_diff) max_diff = e - Cr;
                    }
                }
            } else if (nv == 3 && nh == 2) {
                for (int dv1 = 0; dv1 <= vgap_max; dv1++)
                for (int dv2 = 0; dv2 <= vgap_max; dv2++)
                for (int dh = 0; dh <= hgap_max; dh++) {
                    int vc[3] = {0, dv1, dv1 + dv2}, hc[2] = {0, dh};
                    for (int pv = 0; pv < 6; pv++)
                    for (int ph = 0; ph < 2; ph++) {
                        if (dh == 0 && ph > 0) continue;
                        if (dv1 == 0 && dv2 == 0 && pv > 0) continue;
                        HStep st[5];
                        for (int i = 0; i < m; i++) st[i] = (HStep){is_h[typ[i]], 0, dir[typ[i]]};
                        for (int j = 0; j < 3; j++) st[v_idx[j]].a = vc[perms3[pv][j]];
                        for (int j = 0; j < 2; j++) st[h_idx[j]].a = hc[perms2[ph][j]];
                        int Cr, e = eval_er_fast(st, m, &Cr);
                        n_eval++;
                        if (e - Cr > max_diff) max_diff = e - Cr;
                    }
                }
            } else if (nv == 2 && nh == 3) {
                for (int dv = 0; dv <= vgap_max; dv++)
                for (int dh1 = 0; dh1 <= hgap_max; dh1++)
                for (int dh2 = 0; dh2 <= hgap_max; dh2++) {
                    int vc[2] = {0, dv}, hc[3] = {0, dh1, dh1 + dh2};
                    for (int pv = 0; pv < 2; pv++)
                    for (int ph = 0; ph < 6; ph++) {
                        if (dv == 0 && pv > 0) continue;
                        if (dh1 == 0 && dh2 == 0 && ph > 0) continue;
                        HStep st[5];
                        for (int i = 0; i < m; i++) st[i] = (HStep){is_h[typ[i]], 0, dir[typ[i]]};
                        for (int j = 0; j < 2; j++) st[v_idx[j]].a = vc[perms2[pv][j]];
                        for (int j = 0; j < 3; j++) st[h_idx[j]].a = hc[perms3[ph][j]];
                        int Cr, e = eval_er_fast(st, m, &Cr);
                        n_eval++;
                        if (e - Cr > max_diff) max_diff = e - Cr;
                    }
                }
            }
        }
        printf("  Exhaustive Z^%d proof (m=%d): %2d 4-sign patterns, %6d configs -> max(er - Cr) = %+d\n",
               m, m, n_pat, n_eval, max_diff);
        if (max_diff > 0) total_violations++;
    }
}

/* ==================== TEST 2: Theorem 20.1(2)-(3) ==================== */
static void test2_PR_and_3blk_cascade(void) {
    printf("\n=== TEST 2: Theorem 20.1(2)-(3) - Infinite Family P_R & 3-Block Cascade P_{W,R}^{3blk} ===\n");
    int Rs[6] = {2, 3, 4, 5, 8, 10};
    for (int i = 0; i < 6; i++) {
        int R = Rs[i], m = 0;
        HStep st[MAXM];
        st[m++] = (HStep){0, 0, -1};
        for (int s = 1; s <= R - 1; s++) { st[m++] = (HStep){1, 2*s, -1}; st[m++] = (HStep){1, 2*s, -1}; }
        for (int s = 1; s <= R - 1; s++) { st[m++] = (HStep){0, -2*s+1, +1}; st[m++] = (HStep){0, -2*s+1, +1}; }
        st[m++] = (HStep){1, 2*R-1, +1};
        int er, exr, ec, exc, Cr, Xr, Cc, Xc, LV, LH;
        eval_hp(st, m, &er, &exr, &ec, &exc, &Cr, &Xr, &Cc, &Xc, &LV, &LH, NULL);
        int ok = (Cr == 4*(R-1) && Xr == 1 && exr == R && er == 5*(R-1) &&
                  ec == 0 && exc == 4*(R-1)*(R-1) && er + exr + ec + exc == (2*R-1)*(2*R-1) + 2*(R-1));
        printf("  P_R (R=%2d, m=%2d): er=%2d Cr=%2d (%.4f) | exr=%2d Xr=%d | L1row/(V<H)=%.4f | totL1=%3d/%3d | ok=%d\n",
               R, m, er, Cr, (double)er/Cr, exr, Xr, (double)(er+exr)/(Cr+Xr),
               er+exr+ec+exc, LV*LH, ok);
        if (!ok) total_violations++;
    }

    int WRs[6][2] = {{2,2},{3,2},{4,2},{3,3},{4,3},{4,4}};
    for (int i = 0; i < 6; i++) {
        int W = WRs[i][0], R = WRs[i][1], B = 2 * W, m = 0;
        HStep st[MAXM];
        for (int j = 0; j < W; j++) st[m++] = (HStep){0, 2*j+3, -1};
        for (int j = 0; j < W; j++) st[m++] = (HStep){0, 2*j+2, +1};
        for (int s = 1; s <= R - 1; s++) for (int c = 0; c < B; c++) st[m++] = (HStep){1, 2*s+4, -1};
        for (int s = 1; s <= R - 1; s++) {
            int cx = -(s - 1)*B + 2;
            st[m++] = (HStep){0, cx, +1}; st[m++] = (HStep){0, cx, +1};
        }
        int m_pre = m;
        st[m++] = (HStep){1, 2*R+3, +1};
        int er_pre, er_full, Cr_full;
        eval_hp(st, m_pre, &er_pre, NULL, NULL, NULL, NULL, NULL, NULL, NULL, NULL, NULL, NULL);
        eval_hp(st, m, &er_full, NULL, NULL, NULL, &Cr_full, NULL, NULL, NULL, NULL, NULL, NULL);
        int L1p = W + 2*(R - 1);
        int delta = er_full - er_pre;
        int ok = (er_pre == W*(R-1) && er_full == (2*W+2)*(R-1)+W && delta == W*R + 2*(R-1) &&
                  delta - L1p == W*(R-1) && er_full <= Cr_full);
        printf("  3blk(W=%d,R=%d): er_pre=%2d er_full=%2d Delta=%+2d > L1+*K2+=%2d (exc=+%2d) | er_full<=Cr=%3d | ok=%d\n",
               W, R, er_pre, er_full, delta, L1p, delta - L1p, Cr_full, ok);
        if (!ok) total_violations++;
    }
}

/* ==================== TEST 3: Theorem 20.1(4) Torus Refutation & Negative Mixing ==================== */
static void eval_torus_eint(const EInt *ep, int E, int N,
                            int *er_o, int *ec_o, int *mff_o, int *mfe_o, int *mfa_o,
                            int *KV_o, int *KH_o) {
    int KV = 0, KH = 0;
    for (int t = 0; t < E; t++) {
        int ad = abs(ep[t].d);
        if (ep[t].is_h) KH += ad; else KV += ad;
    }
    *KV_o = KV; *KH_o = KH;
    int (*X)[N] = malloc(sizeof(int[N][N]));
    int (*Y)[N] = malloc(sizeof(int[N][N]));
    unsigned char (*fep)[N] = calloc((size_t)N * (size_t)N, 1);
    unsigned char (*fall)[N] = calloc((size_t)N * (size_t)N, 1);
    unsigned char (*ffin)[N] = calloc((size_t)N * (size_t)N, 1);
    int *cnt = calloc((size_t)N, sizeof(int));

    for (int y0 = 0; y0 < N; y0++)
        for (int x0 = 0; x0 < N; x0++) { X[y0][x0] = x0; Y[y0][x0] = y0; }

    for (int t = 0; t < E; t++) {
        int l = ((ep[t].l % N) + N) % N, len = ep[t].len, d = ep[t].d;
        int ad = abs(d), sgn = d > 0 ? +1 : -1;
        for (int u = 0; u < ad; u++) {
            for (int y0 = 0; y0 < N; y0++)
                for (int x0 = 0; x0 < N; x0++) {
                    if (!ep[t].is_h) { if ((X[y0][x0] - l + N) % N < len) Y[y0][x0] = (Y[y0][x0] + sgn + N) % N; }
                    else             { if ((Y[y0][x0] - l + N) % N < len) X[y0][x0] = (X[y0][x0] + sgn + N) % N; }
                }
            for (int y0 = 0; y0 < N; y0++) {
                memset(cnt, 0, (size_t)N * sizeof(int));
                for (int x0 = 0; x0 < N; x0++) cnt[X[y0][x0]]++;
                for (int x0 = 0; x0 < N; x0++) if (cnt[X[y0][x0]] >= 2) fall[y0][x0] = 1;
            }
            for (int x0 = 0; x0 < N; x0++) {
                memset(cnt, 0, (size_t)N * sizeof(int));
                for (int y0 = 0; y0 < N; y0++) cnt[Y[y0][x0]]++;
                for (int y0 = 0; y0 < N; y0++) if (cnt[Y[y0][x0]] >= 2) fall[y0][x0] = 1;
            }
        }
        for (int y0 = 0; y0 < N; y0++) {
            memset(cnt, 0, (size_t)N * sizeof(int));
            for (int x0 = 0; x0 < N; x0++) cnt[X[y0][x0]]++;
            for (int x0 = 0; x0 < N; x0++) if (cnt[X[y0][x0]] >= 2) fep[y0][x0] = 1;
        }
        for (int x0 = 0; x0 < N; x0++) {
            memset(cnt, 0, (size_t)N * sizeof(int));
            for (int y0 = 0; y0 < N; y0++) cnt[Y[y0][x0]]++;
            for (int y0 = 0; y0 < N; y0++) if (cnt[Y[y0][x0]] >= 2) fep[y0][x0] = 1;
        }
    }
    int er = 0, ec = 0, mff = 0, mfe = 0, mfa = 0;
    for (int y0 = 0; y0 < N; y0++) {
        memset(cnt, 0, (size_t)N * sizeof(int));
        for (int x0 = 0; x0 < N; x0++) cnt[X[y0][x0]]++;
        for (int x = 0; x < N; x++) if (cnt[x] == 0) er++;
        for (int x0 = 0; x0 < N; x0++) if (cnt[X[y0][x0]] >= 2) ffin[y0][x0] = 1;
    }
    for (int x0 = 0; x0 < N; x0++) {
        memset(cnt, 0, (size_t)N * sizeof(int));
        for (int y0 = 0; y0 < N; y0++) cnt[Y[y0][x0]]++;
        for (int y = 0; y < N; y++) if (cnt[y] == 0) ec++;
        for (int y0 = 0; y0 < N; y0++) if (cnt[Y[y0][x0]] >= 2) ffin[y0][x0] = 1;
    }
    for (int y0 = 0; y0 < N; y0++)
        for (int x0 = 0; x0 < N; x0++) {
            if (ffin[y0][x0]) mff++;
            if (fep[y0][x0]) mfe++;
            if (fall[y0][x0]) mfa++;
        }
    *er_o = er; *ec_o = ec; *mff_o = mff; *mfe_o = mfe; *mfa_o = mfa;
    free(X); free(Y); free(fep); free(fall); free(ffin); free(cnt);
}

static void test3_torus_and_mixing(void) {
    printf("\n=== TEST 3: Theorem 20.1(4) - Torus Refutation P2_mir(D) & Negative Mixing Test ===\n");
    /* Smallest torus witness on Z_32^2 */
    {
        EInt ep[4] = {{0, 2, 13, -1}, {1, 2, 13, -2}, {0, 1, 15, +2}, {1, 3, 11, +1}};
        int er, ec, mff, mfe, mfa, KV, KH;
        eval_torus_eint(ep, 4, 32, &er, &ec, &mff, &mfe, &mfa, &KV, &KH);
        int ok = (KV == 3 && KH == 3 && er == 11 && ec == 8 && er + ec == 19 && mfa == 34);
        printf("  Smallest Z_32^2: KV=%d KH=%d | er=%d ec=%d sum=%d > 2KVKH=%d (%.5f) | M_fold^all=%d < 4KVKH=%d | ok=%d\n",
               KV, KH, er, ec, er+ec, 2*KV*KH, (double)(er+ec)/(2.0*KV*KH), mfa, 4*KV*KH, ok);
        if (!ok) total_violations++;
    }
    /* Scaling family P2_mir(D) for D = 1..4 */
    for (int D = 1; D <= 4; D++) {
        int W = 10 * D + 16, N = 2 * W;
        int ax1 = 2 * D, ay1 = 2, ax2 = D, ay2 = 3;
        EInt ep[4] = {
            {0, ax1, W + 1 - 2 * ax1, -1},
            {1, ay1, W + 1 - 2 * ay1, -2 * D},
            {0, ax2, W + 1 - 2 * ax2, +2},
            {1, ay2, W + 1 - 2 * ay2, +D}
        };
        int er, ec, mff, mfe, mfa, KV, KH;
        eval_torus_eint(ep, 4, N, &er, &ec, &mff, &mfe, &mfa, &KV, &KH);
        int ok = (KV == 3 && KH == 3*D && er == 11*D && ec == 8*D && er + ec == 19*D &&
                  mff == 34*D && mfe == 34*D && mfa == 34*D);
        printf("  P2_mir(D=%d, Z_%3d^2): er=%2d ec=%2d sum=%2d/%2d (%.5f) | M_fold^all=%3d/%3d (%.5f) | ok=%d\n",
               D, N, er, ec, er+ec, 2*KV*KH, (double)(er+ec)/(2.0*KV*KH), mfa, 4*KV*KH, (double)mfa/(4.0*KV*KH), ok);
        if (!ok) total_violations++;
    }
    /* Non-amplification check: r-turn spirals decay strictly */
    double prev_tot = 2.0;
    for (int r = 1; r <= 5; r++) {
        HStep st[MAXM]; int m = 0;
        for (int k = 0; k < r; k++) {
            st[m++] = (HStep){0, 0, -1};
            st[m++] = (HStep){1, 2, -1}; st[m++] = (HStep){1, 2, -1};
            st[m++] = (HStep){0, -1, +1}; st[m++] = (HStep){0, -1, +1};
            st[m++] = (HStep){1, 3, +1};
        }
        int er, exr, ec, exc, Cr, Xr, Cc, Xc, LV, LH;
        eval_hp(st, m, &er, &exr, &ec, &exc, &Cr, &Xr, &Cc, &Xc, &LV, &LH, NULL);
        double rt = (double)(er + exr + ec + exc) / (LV * LH);
        printf("  Spiral r=%d: totL1/(LV*LH)=%.4f, er/Cr=%.4f\n", r, rt, (double)er / Cr);
        if (rt >= prev_tot) { printf("  VIOLATION: spiral did not decay!\n"); total_violations++; }
        prev_tot = rt;
    }
}

/* ==================== TEST 4: Theorem 20.2 (Var A Ghost Envelope & Cubic Global Bound) ==================== */
static int verify_varA_word(const HStep *st, int m, int *G_o, int *U_o, int *bound_o) {
    int min_a = 0, max_a = 0, LV = 0, LH = 0, Cr = 0, Xr = 0;
    for (int t = 0; t < m; t++) {
        if (st[t].a < min_a) min_a = st[t].a;
        if (st[t].a > max_a) max_a = st[t].a;
        if (st[t].is_h) LH++; else LV++;
        if (!st[t].is_h) for (int s = t + 1; s < m; s++) if (st[s].is_h) {
            if (st[t].dir == st[s].dir) Cr++; else Xr++;
        }
    }
    int er, exr;
    eval_hp(st, m, &er, &exr, NULL, NULL, NULL, NULL, NULL, NULL, NULL, NULL, NULL);

    /* Compute BOTH symmetric cubic sums */
    int sum_V = 0, sum_H = 0;
    for (int t = 0; t < m; t++) if (!st[t].is_h) {
        int lp = 0, lm = 0;
        for (int s = t + 1; s < m; s++) if (st[s].is_h) { if (st[s].dir > 0) lp++; else lm++; }
        sum_V += lp * lm;
    }
    for (int s = 0; s < m; s++) if (st[s].is_h) {
        int vp = 0, vm = 0;
        for (int t = 0; t < s; t++) if (!st[t].is_h) { if (st[t].dir > 0) vp++; else vm++; }
        sum_H += vp * vm;
    }
    int cubic_bnd = Cr + (sum_V < sum_H ? sum_V : sum_H);
    if (bound_o) *bound_o = cubic_bnd;

    int lo_x = min_a - LH - 3, hi_x = max_a + LH + 3;
    int lo_y = min_a - LV - 3, hi_y = max_a + LV + 3;
    int nx = hi_x - lo_x + 1, ny = hi_y - lo_y + 1;
    int pad = LV + 3;
    int ny_g = ny + 2 * pad, y_base = lo_y - pad;
    if (nx > WMAX || ny_g > WMAX) { fprintf(stderr, "WMAX exceeded\n"); exit(1); }

    static int g[WMAX * WMAX], g2[WMAX * WMAX];
    for (int ix = 0; ix < nx; ix++)
        for (int iy = 0; iy < ny_g; iy++) g[ix * ny_g + iy] = lo_x + ix;

    int G = 0, U = 0, LHp = 0, LHm = 0, F_cur = 0, J_cur = 0, vio = 0;
    for (int t = m - 1; t >= 0; t--) {
        if (st[t].is_h) {
            int b = st[t].a, delta = -st[t].dir;
            if (st[t].dir > 0) LHp++; else LHm++;
            int start_iy = b - y_base; if (start_iy < 0) start_iy = 0;
            for (int ix = 0; ix < nx; ix++) {
                int *rg = g + ix * ny_g;
                for (int iy = start_iy; iy < ny_g; iy++) rg[iy] += delta;
            }
        } else {
            int a = st[t].a, shift = st[t].dir, sg = 0, su = 0, c1g = 0, fdel = 0;
            /* Check TV, D, U bounds BEFORE step, and flat-edge bookkeeping */
            for (int ix = 0; ix < nx; ix++) {
                const int *rg = g + ix * ny_g;
                int D = 0, U_v = 0;
                for (int iy = 1; iy < ny_g - 1; iy++) {
                    int d = rg[iy] - rg[iy - 1];
                    if (d > 0) U_v += d; else D -= d;
                }
                if (D > LHp || U_v > LHm) vio++;
            }
            for (int iy = 0; iy < ny_g; iy++) {
                int nb = iy + shift; if (nb < 0) nb = 0; if (nb >= ny_g) nb = ny_g - 1;
                int Xy = nx, Xnb = nx;
                for (int ix = 0; ix < nx; ix++) if (g[ix * ny_g + iy] >= a) { Xy = ix; break; }
                for (int ix = 0; ix < nx; ix++) if (g[ix * ny_g + nb] >= a) { Xnb = ix; break; }
                if (Xy < Xnb) {
                    if (Xnb < nx && g[Xnb * ny_g + nb] > a) c1g++;
                } else if (Xnb < Xy) {
                    for (int ix = Xnb; ix < Xy - 1; ix++)
                        if (g[(ix + 1) * ny_g + iy] == g[ix * ny_g + iy]) fdel++;
                    if (Xnb > 0 && g[Xnb * ny_g + iy] == g[(Xnb - 1) * ny_g + iy]) fdel++;
                }
            }
            for (int ix = 0; ix < nx; ix++) {
                const int *rg = g + ix * ny_g;
                int *og = g2 + ix * ny_g;
                int tv_b = 0, tv_a = 0;
                for (int iy = 1; iy < ny_g - 1; iy++) tv_b += abs(rg[iy] - rg[iy - 1]);
                for (int iy = 0; iy < ny_g; iy++) {
                    int nb = iy + shift; if (nb < 0) nb = 0; if (nb >= ny_g) nb = ny_g - 1;
                    int gp = rg[iy], gq = rg[nb];
                    if (gq >= a) { og[iy] = gq; if (gp < a) su++; }
                    else if (gp >= a) { sg++; og[iy] = a; }
                    else og[iy] = gp;
                }
                for (int iy = 1; iy < ny_g - 1; iy++) tv_a += abs(og[iy] - og[iy - 1]);
                if (tv_a > tv_b) vio++;
            }
            memcpy(g, g2, (size_t)nx * (size_t)ny_g * sizeof(int));
            int F_new = 0, J_new = 0;
            for (int ix = 0; ix < nx - 1; ix++) {
                const int *r0 = g + ix * ny_g, *r1 = g + (ix + 1) * ny_g;
                for (int iy = 0; iy < ny_g; iy++) {
                    int d = r1[iy] - r0[iy];
                    if (d == 0) F_new++; else if (d > 1) J_new += d - 1;
                }
            }
            /* Check exact flat-edge identity and exact per-step bound p*(1+q) */
            if (sg != (F_new - F_cur) + c1g + fdel) vio++;
            int p = (st[t].dir > 0) ? LHp : LHm;
            int q = (st[t].dir > 0) ? LHm : LHp;
            if (sg > p * (1 + q)) vio++;
            F_cur = F_new; J_cur = J_new;
            G += sg; U += su;
        }
    }
    if (G - U != Cr - Xr) vio++;
    if (J_cur - F_cur != Xr - Cr) vio++;
    if (er > G) vio++;
    if (G > Cr + sum_V) vio++;
    if (er > cubic_bnd) vio++;
    if (G_o) *G_o = G;
    if (U_o) *U_o = U;
    return vio;
}

static void test4_varA_and_3epoch(void) {
    printf("\n=== TEST 4: Theorem 20.2 - Var A Envelope, TV-Contraction, Cubic Bound & 3-Epoch L1 ===\n");
    int vio_rand = 0;
    for (int tr = 0; tr < 300; tr++) {
        HStep st[20];
        int m = 16;
        for (int t = 0; t < m; t++) st[t] = (HStep){ri(0, 1), ri(-4, 5), ri(0, 1) ? +1 : -1};
        vio_rand += verify_varA_word(st, m, NULL, NULL, NULL);
    }
    printf("  300 random 4-sign words (m=16): TV-contraction, G-U=Cr-Xr, J-F=Xr-Cr, flat-edge, G_t<=p(1+q), cubic bound -> vio=%d\n",
           vio_rand);
    total_violations += vio_rand;

    /* Check k=2 aligned spike where G_max > LV*LH while remaining <= 2*LV*LH and <= cubic_bnd */
    {
        HStep st[MAXM]; int m = 0, K = 2, R = 6, D = 30;
        for (int j = K - 1; j >= 0; j--) st[m++] = (HStep){0, j, -1};
        for (int s = 1; s <= R - 1; s++) for (int c = 0; c < K; c++) st[m++] = (HStep){1, K*s, -1};
        for (int s = 1; s <= R - 1; s++) for (int c = 0; c < K; c++) st[m++] = (HStep){0, -K*s+1, +1};
        for (int j = 0; j < D; j++) st[m++] = (HStep){1, K*R-1, +1};
        int G, U, bnd, v = verify_varA_word(st, m, &G, &U, &bnd);
        printf("  Aligned spike (K=2,R=6,D=30, LV*LH=480): G=%d (G/LVLH=%.4f), U=%d, cubic_bnd=%d, vio=%d\n",
               G, (double)G / 480.0, U, bnd, v);
        if (v != 0 || G != 620) total_violations++;
    }

    /* Check 3-epoch 4-sign ||M^row - 1||_1 <= LV * LH across 300 random 3-epoch words (H o V o H & V o H o V) */
    int vio_3ep = 0;
    for (int tr = 0; tr < 300; tr++) {
        HStep st[24]; int m = 0;
        int start_h = tr % 2;
        for (int ep = 0; ep < 3; ep++) {
            int ih = (start_h + ep) % 2;
            int cnt = ri(2, 6);
            for (int j = 0; j < cnt; j++) st[m++] = (HStep){ih, ri(-5, 6), ri(0, 1) ? +1 : -1};
        }
        int er, exr, LV, LH;
        eval_hp(st, m, &er, &exr, NULL, NULL, NULL, NULL, NULL, NULL, &LV, &LH, NULL);
        if (er + exr > LV * LH) vio_3ep++;
    }
    printf("  300 random 3-epoch 4-sign words: ||M^row - 1||_1 <= LV*LH -> vio=%d\n", vio_3ep);
    total_violations += vio_3ep;
}

/* ==================== TEST 5: Survivor Audit ==================== */
static void test5_survivor_audit(void) {
    printf("\n=== TEST 5: Survivor Audit (L1row <= LV*LH, J_rec <= 0.5*LV*LH, Torus er <= 2KVKH & |M_fold^all| <= 4KVKH) ===\n");
    double max_L1 = 0.0, max_jrec = 0.0;
    int vio_hp = 0;
    for (int r = 0; r < 20; r++) {
        HStep st[16]; int m = 16;
        for (int t = 0; t < m; t++) st[t] = (HStep){ri(0, 1), ri(-4, 6), ri(0, 1) ? +1 : -1};
        double cur = 0.0;
        for (int s = 0; s < 250; s++) {
            HStep cand[16];
            memcpy(cand, st, sizeof(HStep) * (size_t)m);
            if (s > 0) {
                int k = ri(0, m - 1), kind = ri(0, 2);
                if (kind == 0) cand[k].a = ri(-4, 6);
                else if (kind == 1) cand[k].dir = -cand[k].dir;
                else cand[k].is_h = 1 - cand[k].is_h;
            }
            int er, exr, LV, LH; double jrec;
            eval_hp(cand, m, &er, &exr, NULL, NULL, NULL, NULL, NULL, NULL, &LV, &LH, &jrec);
            if (LV == 0 || LH == 0) continue;
            double r1 = (double)(er + exr) / (LV * LH);
            double r2 = jrec / (0.5 * LV * LH);
            if (r1 > max_L1) max_L1 = r1;
            if (r2 > max_jrec) max_jrec = r2;
            if (er + exr > LV * LH || jrec > 0.5 * LV * LH + 1e-9) vio_hp++;
            if (r1 >= cur || (xrng() % 10 == 0)) { memcpy(st, cand, sizeof(HStep)*(size_t)m); cur = r1; }
        }
    }
    printf("  Half-plane SA (20x250, m=16): max ||M^row-1||_1/(LV*LH)=%.5f, max J_rec/(0.5*LV*LH)=%.5f, vio=%d\n",
           max_L1, max_jrec, vio_hp);
    total_violations += vio_hp;

    double max_er = 0.0, max_mfa = 0.0;
    int vio_tor = 0, N = 32;
    for (int r = 0; r < 15; r++) {
        EInt ep[6];
        ep[0] = (EInt){0, 2, 13, -1}; ep[1] = (EInt){1, 2, 13, -2};
        ep[2] = (EInt){0, 1, 15, +2}; ep[3] = (EInt){1, 3, 11, +1};
        ep[4] = (EInt){0, ri(0, N - 1), ri(2, N - 2), ri(-2, 2)};
        ep[5] = (EInt){1, ri(0, N - 1), ri(2, N - 2), ri(-2, 2)};
        double cur = 0.0;
        for (int s = 0; s < 150; s++) {
            EInt cand[6]; memcpy(cand, ep, sizeof(cand));
            if (s > 0) {
                int k = ri(0, 5), kind = ri(0, 3);
                if (kind == 0) cand[k].l = (cand[k].l + ri(-3, 3) + N) % N;
                else if (kind == 1) { cand[k].len += ri(-3, 3); if (cand[k].len < 1) cand[k].len = 1; if (cand[k].len > N-1) cand[k].len = N-1; }
                else if (kind == 2) cand[k].d = ri(-3, 3);
                else cand[k].is_h = 1 - cand[k].is_h;
            }
            int KV = 0, KH = 0;
            for (int t = 0; t < 6; t++) if (cand[t].is_h) KH += abs(cand[t].d); else KV += abs(cand[t].d);
            if (KV == 0 || KH == 0) continue;
            int er, ec, mff, mfe, mfa;
            eval_torus_eint(cand, 6, N, &er, &ec, &mff, &mfe, &mfa, &KV, &KH);
            double re = (double)er / (2.0 * KV * KH);
            double rm = (double)mfa / (4.0 * KV * KH);
            if (re > max_er) max_er = re;
            if (rm > max_mfa) max_mfa = rm;
            if (er > 2 * KV * KH || mfa > 4 * KV * KH) vio_tor++;
            if (rm >= cur || (xrng() % 10 == 0)) { memcpy(ep, cand, sizeof(cand)); cur = rm; }
        }
    }
    printf("  Torus Z_32^2 SA (15x150, E=6): max er/(2KVKH)=%.5f, max |M_fold^all|/(4KVKH)=%.5f, vio=%d\n",
           max_er, max_mfa, vio_tor);
    total_violations += vio_tor;
}

int main(void) {
    test1_minimal_and_exhaustive_m45();
    test2_PR_and_3blk_cascade();
    test3_torus_and_mixing();
    test4_varA_and_3epoch();
    test5_survivor_audit();
    printf("\nTOTAL VIOLATIONS: %d\n", total_violations);
    return total_violations ? 1 : 0;
}
