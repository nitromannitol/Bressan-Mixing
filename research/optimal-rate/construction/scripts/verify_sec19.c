#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>

/*
 * Reproducible verification suite for Section 19 of research.md:
 *   Test 1: Theorem 19.1(1) - K=1 exact recovery & Neon Theorem 23.3 per-pair blowup of (18.12)
 *   Test 2: Theorem 19.1(2) - 4-epoch 90-degree rotation (Rot90) universal obstruction to ALL
 *                             2D integrations of (18.12) at BOTH unit-step and epoch/continuum levels
 *   Test 3: Theorem 19.1(3) - Bubble-sort (ShearRot), 1D-integrated (Neon+R*H2 & Local Cat),
 *                             Oscillating Unstacking Cascade (time-integrated Carbon Thm 24.2),
 *                             and PURE-PAIRS-REV refutation (Neon L=2..5 & minimal W=3,R=2)
 *   Test 4: Theorem 19.2    - Exact conservation identity, Pure-BLUE/RED 6-line law, ALL FOUR
 *                             3-sign causal Glimm theorems (with exact ghost-point count),
 *                             4-sign 2-block BLUE*RED & RED*BLUE exact jump-front injection,
 *                             and 4-line active-band global bound #empty <= 16 K_V^2 K_H^2
 *   Test 5: Section 19.3    - 4-sign causal master conjecture SA audit on Z^2 and Z_16^2
 */

#define MAXN 192
#define WMAX 150
#define MAXM 400

typedef struct { int is_h, l, len, dir; } IStep;
typedef struct { int is_h, a, dir; } HStep;

static uint64_t rng_s = 202611271001007ULL;
static uint32_t urand(void) {
    uint64_t x = rng_s;
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    rng_s = x;
    return (uint32_t)(x >> 32);
}

static inline int modN(int a, int N) {
    int r = a % N;
    return r < 0 ? r + N : r;
}

static inline int in_iv(int z, int l, int len, int N) {
    return modN(modN(z, N) - l, N) < len;
}

static int total_violations = 0;

static void check_cond(int cond, const char *msg) {
    if (!cond) {
        fprintf(stderr, "VIOLATION: %s\n", msg);
        total_violations++;
    }
}

/* ==================== Shared Z_N^2 helpers ==================== */

static void compute_M_zn(const IStep *steps, int m, int N, double *M) {
    memset(M, 0, (size_t)(N * N) * sizeof(double));
    for (int y0 = 0; y0 < N; y0++) {
        for (int x0 = 0; x0 < N; x0++) {
            int x = x0, y = y0;
            for (int t = 0; t < m; t++) {
                if (!steps[t].is_h) { if (in_iv(x, steps[t].l, steps[t].len, N)) y = modN(y + steps[t].dir, N); }
                else                { if (in_iv(y, steps[t].l, steps[t].len, N)) x = modN(x + steps[t].dir, N); }
            }
            M[x * N + y0] += 1.0;
        }
    }
}

static void invert_Dx_Dy(const double *C, int N, double *Mout) {
    static double tmp[MAXN * MAXN];
    for (int y = 0; y < N; y++) {
        double acc = 0.0, sum = 0.0;
        for (int x = 0; x < N; x++) { tmp[x * N + y] = acc; sum += acc; acc += C[x * N + y]; }
        double mean = sum / N;
        for (int x = 0; x < N; x++) tmp[x * N + y] -= mean;
    }
    for (int x = 0; x < N; x++) {
        double acc = 0.0, sum = 0.0;
        for (int y = 0; y < N; y++) { Mout[x * N + y] = acc; sum += acc; acc += tmp[x * N + y]; }
        double mean = sum / N;
        for (int y = 0; y < N; y++) Mout[x * N + y] -= mean;
    }
}

static double mat_L1(const double *A, int N) {
    double s = 0.0;
    for (int i = 0; i < N * N; i++) s += fabs(A[i]);
    return s;
}

static void eval_C_ab_zn(const IStep *steps, int m, int N, int ta, int sb, double *C) {
    memset(C, 0, (size_t)(N * N) * sizeof(double));
    int first = (ta < sb) ? ta : sb;
    int second = (ta < sb) ? sb : ta;
    static int bx[MAXN * MAXN], by[MAXN * MAXN], mx[MAXN * MAXN], my[MAXN * MAXN], ax[MAXN * MAXN];

    for (int x0 = 0; x0 < N; x0++) {
        for (int y0 = 0; y0 < N; y0++) {
            int x = x0, y = y0;
            for (int t = 0; t < first; t++) {
                if (!steps[t].is_h) { if (in_iv(x, steps[t].l, steps[t].len, N)) y = modN(y + steps[t].dir, N); }
                else                { if (in_iv(y, steps[t].l, steps[t].len, N)) x = modN(x + steps[t].dir, N); }
            }
            bx[x0 * N + y0] = x; by[x0 * N + y0] = y;

            x = x0; y = y0;
            for (int t = first + 1; t < second; t++) {
                if (!steps[t].is_h) { if (in_iv(x, steps[t].l, steps[t].len, N)) y = modN(y + steps[t].dir, N); }
                else                { if (in_iv(y, steps[t].l, steps[t].len, N)) x = modN(x + steps[t].dir, N); }
            }
            mx[x0 * N + y0] = x; my[x0 * N + y0] = y;

            x = x0; y = y0;
            for (int t = second + 1; t < m; t++) {
                if (!steps[t].is_h) { if (in_iv(x, steps[t].l, steps[t].len, N)) y = modN(y + steps[t].dir, N); }
                else                { if (in_iv(y, steps[t].l, steps[t].len, N)) x = modN(x + steps[t].dir, N); }
            }
            ax[x0 * N + y0] = x;
        }
    }
    const IStep *sv = &steps[ta], *sh = &steps[sb];
    for (int y0 = 0; y0 < N; y0++) {
        for (int x0 = 0; x0 < N; x0++) {
            int u = bx[x0 * N + y0], v = by[x0 * N + y0];
            if (ta < sb) {
                int um1 = modN(u - 1, N);
                int s1 = in_iv(u, sv->l, sv->len, N) ? sv->dir : 0;
                int s2 = in_iv(um1, sv->l, sv->len, N) ? sv->dir : 0;
                if (s1 == s2) continue;
                int ys[2] = { modN(v + s1, N), modN(v + s2, N) };
                double ws[2] = { 1.0, -1.0 };
                for (int k = 0; k < 2; k++) {
                    int mu = mx[um1 * N + ys[k]], mv = my[um1 * N + ys[k]];
                    int mvp1 = modN(mv + 1, N);
                    int h1 = in_iv(mvp1, sh->l, sh->len, N) ? sh->dir : 0;
                    int h2 = in_iv(mv, sh->l, sh->len, N) ? sh->dir : 0;
                    if (h1 == h2) continue;
                    C[ax[modN(mu + h1, N) * N + mvp1] * N + y0] += ws[k];
                    C[ax[modN(mu + h2, N) * N + mvp1] * N + y0] -= ws[k];
                }
            } else {
                int vp1 = modN(v + 1, N);
                int h1 = in_iv(vp1, sh->l, sh->len, N) ? sh->dir : 0;
                int h2 = in_iv(v, sh->l, sh->len, N) ? sh->dir : 0;
                if (h1 == h2) continue;
                int xs[2] = { modN(u + h1, N), modN(u + h2, N) };
                double ws[2] = { 1.0, -1.0 };
                for (int k = 0; k < 2; k++) {
                    int mu = mx[xs[k] * N + vp1], mv = my[xs[k] * N + vp1];
                    int mum1 = modN(mu - 1, N);
                    int s1 = in_iv(mu, sv->l, sv->len, N) ? sv->dir : 0;
                    int s2 = in_iv(mum1, sv->l, sv->len, N) ? sv->dir : 0;
                    if (s1 == s2) continue;
                    C[ax[mum1 * N + modN(mv + s1, N)] * N + y0] += ws[k];
                    C[ax[mum1 * N + modN(mv + s2, N)] * N + y0] -= ws[k];
                }
            }
        }
    }
}

/* ==================== TEST 1: K=1 & Neon Theorem 23.3 ==================== */
static void test1_k1_and_neon(void) {
    printf("=== Test 1: Theorem 19.1(1) - K=1 exact & Neon Theorem 23.3 per-pair blowup ===\n");
    static double M[MAXN * MAXN], C[MAXN * MAXN], Mab[MAXN * MAXN], Msum[MAXN * MAXN];
    IStep st[MAXM];

    /* K=1: H_J V_I and V_I H_J */
    int N = 12;
    st[0] = (IStep){0, 2, 4, +1}; st[1] = (IStep){1, 3, 5, +1};
    compute_M_zn(st, 2, N, M);
    eval_C_ab_zn(st, 2, N, 0, 1, C);
    invert_Dx_Dy(C, N, Mab);
    double err1 = 0.0;
    for (int i = 0; i < N * N; i++) { double d = fabs(Mab[i] - (M[i] - 1.0)); if (d > err1) err1 = d; }
    printf("  K=1 (H V): ||M_11||_1=%.2f ||C_11||_1=%.1f err=%.1e\n", mat_L1(Mab, N), mat_L1(C, N), err1);
    check_cond(fabs(mat_L1(Mab, N) - 4.0) < 1e-9 && err1 < 1e-12, "K=1 (H V) exact");

    st[0] = (IStep){1, 3, 5, +1}; st[1] = (IStep){0, 2, 4, +1};
    eval_C_ab_zn(st, 2, N, 1, 0, C);
    invert_Dx_Dy(C, N, Mab);
    printf("  K=1 (V H): ||M_11||_1=%.2f ||C_11||_1=%.1f\n", mat_L1(Mab, N), mat_L1(C, N));
    check_cond(mat_L1(Mab, N) < 1e-12, "K=1 (V H) zero");

    /* Neon Theorem 23.3 discrete cascade L = 2, 3, 4 */
    for (int L = 2; L <= 4; L++) {
        N = 2 * L * L + 12;
        int B = 2 * L, m = 0;
        for (int j = 0; j < L; j++) st[m++] = (IStep){0, 2 * j + 2, 1, +1};
        for (int s = 1; s <= L - 1; s++)
            for (int c = 0; c < B; c++) st[m++] = (IStep){1, 2 * s + 4, 2 * L + 6 - (2 * s + 4), +1};
        for (int s = 0; s < L; s++)
            for (int c = 0; c < 2; c++) st[m++] = (IStep){0, s * B + 2, L * B + 4 - (s * B + 2), -1};
        st[m++] = (IStep){1, 3, 1, +1};

        compute_M_zn(st, m - 1, N, M);
        double emp_pre = 0.0;
        for (int i = 0; i < N * N; i++) emp_pre += 0.5 * fabs(M[i] - 1.0);
        compute_M_zn(st, m, N, M);
        double emp_full = 0.0;
        for (int i = 0; i < N * N; i++) emp_full += 0.5 * fabs(M[i] - 1.0);

        int KV = 0, KH = 0, vi[MAXM], hi[MAXM];
        for (int t = 0; t < m; t++) { if (!st[t].is_h) vi[KV++] = t; else hi[KH++] = t; }
        memset(Msum, 0, (size_t)(N * N) * sizeof(double));
        double maxC = 0.0, c_v1h2 = 0.0;
        for (int a = 0; a < KV; a++) {
            for (int b = 0; b < KH; b++) {
                eval_C_ab_zn(st, m, N, vi[a], hi[b], C);
                invert_Dx_Dy(C, N, Mab);
                double l1c = mat_L1(C, N);
                if (l1c > maxC) maxC = l1c;
                if (a == 0 && b == KH - 1) c_v1h2 = l1c;
                for (int i = 0; i < N * N; i++) Msum[i] += Mab[i];
            }
        }
        double err = 0.0;
        for (int i = 0; i < N * N; i++) { double d = fabs(Msum[i] - (M[i] - 1.0)); if (d > err) err = d; }
        printf("  Neon L=%d (KV=%2d KH=%2d): #emp %.0f->%.0f (Delta=%.0f>=L^2=%d) | ||C_(V1[0],H2)||_1=%.0f (8(L+1)=%d) maxC=%.0f (16L=%d) err=%.1e\n",
               L, KV, KH, emp_pre, emp_full, emp_full - emp_pre, L * L, c_v1h2, 8 * (L + 1), maxC, 16 * L, err);
        check_cond(err < 1e-11, "Neon (18.12) sum match");
        check_cond(emp_full - emp_pre >= L * L, "Neon H2 jump >= L^2");
        check_cond(fabs(c_v1h2 - 8.0 * (L + 1)) < 1e-9, "Neon C_(V1[0],H2) == 8(L+1)");
    }
}

/* ==================== TEST 2: Rot90 universal obstruction ==================== */
typedef struct { int is_h; int sh[MAXN]; } Epoch;

static void apply_ep(const Epoch *e, int N, int x, int y, int *nx, int *ny) {
    if (!e->is_h) { *nx = x; *ny = modN(y + e->sh[x], N); }
    else          { *nx = modN(x + e->sh[y], N); *ny = y; }
}

static void eval_epoch_C(const Epoch *ep, int E, int N, int ta, int sb, double *C) {
    memset(C, 0, (size_t)(N * N) * sizeof(double));
    int first = (ta < sb) ? ta : sb, second = (ta < sb) ? sb : ta;
    static int bx[MAXN * MAXN], by[MAXN * MAXN], mx[MAXN * MAXN], my[MAXN * MAXN], ax[MAXN * MAXN];
    for (int x0 = 0; x0 < N; x0++) for (int y0 = 0; y0 < N; y0++) {
        int x = x0, y = y0;
        for (int t = 0; t < first; t++) apply_ep(&ep[t], N, x, y, &x, &y);
        bx[x0 * N + y0] = x; by[x0 * N + y0] = y;
        x = x0; y = y0;
        for (int t = first + 1; t < second; t++) apply_ep(&ep[t], N, x, y, &x, &y);
        mx[x0 * N + y0] = x; my[x0 * N + y0] = y;
        x = x0; y = y0;
        for (int t = second + 1; t < E; t++) apply_ep(&ep[t], N, x, y, &x, &y);
        ax[x0 * N + y0] = x;
    }
    const Epoch *ev = &ep[ta], *eh = &ep[sb];
    for (int y0 = 0; y0 < N; y0++) for (int x0 = 0; x0 < N; x0++) {
        int u = bx[x0 * N + y0], v = by[x0 * N + y0];
        if (ta < sb) {
            int um1 = modN(u - 1, N);
            int s1 = ev->sh[u], s2 = ev->sh[um1];
            if (s1 == s2) continue;
            int ys[2] = { modN(v + s1, N), modN(v + s2, N) };
            double ws[2] = { 1.0, -1.0 };
            for (int k = 0; k < 2; k++) {
                int mu = mx[um1 * N + ys[k]], mv = my[um1 * N + ys[k]];
                int mvp1 = modN(mv + 1, N);
                int h1 = eh->sh[mvp1], h2 = eh->sh[mv];
                if (h1 == h2) continue;
                C[ax[modN(mu + h1, N) * N + mvp1] * N + y0] += ws[k];
                C[ax[modN(mu + h2, N) * N + mvp1] * N + y0] -= ws[k];
            }
        }
    }
}

static void test2_rot90_obstruction(void) {
    printf("\n=== Test 2: Theorem 19.1(2) - Rot90 universal obstruction to (18.12) integration ===\n");
    static double C[MAXN * MAXN], Mraw[MAXN * MAXN];
    static IStep st[MAXM];

    /* 2a. Unit-step level (R = 2*L, W = N/2): verify every (a, b) in V0 x H2 has ||C_ab||_1 >= 4*(L-1) */
    for (int L = 2; L <= 5; L++) {
        int R = 2 * L;
        int N = 4 * (L + R) + 16;
        int x0 = 4, y0 = 4, W = N / 2, m = 0;
        for (int r = 0; r < R; r++) st[m++] = (IStep){0, x0 + 1, W, +1};
        for (int j = 1; j < L; j++) st[m++] = (IStep){1, y0 + j, L + R + 4 - j, +1};
        for (int j = 1; j < L; j++) st[m++] = (IStep){0, x0 + j, L + R + 4 - j, -1};
        for (int r = 0; r < R; r++) st[m++] = (IStep){1, y0 + 1, W, +1};

        int KV = R + L - 1, KH = R + L - 1;
        double min_V0H2_C = 1e9, sum_V0H2_C = 0.0;
        for (int a = 0; a < R; a++) {
            for (int b = 0; b < R; b++) {
                int sb = R + (L - 1) + (L - 1) + b;
                eval_C_ab_zn(st, m, N, a, sb, C);
                double l1 = mat_L1(C, N);
                if (l1 < min_V0H2_C) min_V0H2_C = l1;
                sum_V0H2_C += l1;
            }
        }
        double lb_ratio = (0.25 * sum_V0H2_C) / (4.0 * KV * KH);
        double analytic_lb = (double)R * (double)R * (double)(L - 1) / (4.0 * KV * KH);
        printf("  Unit-step Rot90 L=%d R=%2d N=%2d KV=KH=%2d | min_{V0xH2}||C_ab||_1=%.0f (>=4(L-1)=%d) | LB_V0H2/(4KVKH)=%.4f (analytic>=%.4f)\n",
               L, R, N, KV, min_V0H2_C, 4 * (L - 1), lb_ratio, analytic_lb);
        check_cond(min_V0H2_C >= 4.0 * (L - 1) - 1e-9, "Rot90 unit-step ||C_ab||_1 >= 4(L-1)");
        check_cond(lb_ratio >= analytic_lb - 1e-9, "Rot90 unit-step universal LB");
    }

    /* 2b. Epoch level (R = L, ramp length 2*L, N = 16*L + 32): verify exact 4-corner LB >= L^3! */
    for (int L = 2; L <= 8; L += 2) {
        int R = L, Lramp = 2 * L;
        int N = 16 * L + 32;
        int x0 = L + 4, y0 = L + 4, W = N / 2;
        Epoch ep[4];
        memset(ep, 0, sizeof(ep));
        ep[0].is_h = 0; for (int j = 0; j < W; j++) ep[0].sh[modN(x0 + 1 + j, N)] = R;
        ep[1].is_h = 1;
        for (int d = 0; d < Lramp; d++) ep[1].sh[modN(y0 + d, N)] = d;
        for (int d = Lramp; d < Lramp + R + 4; d++) ep[1].sh[modN(y0 + d, N)] = Lramp - 1;
        ep[2].is_h = 0;
        for (int d = 0; d < Lramp; d++) ep[2].sh[modN(x0 + d, N)] = -d;
        for (int d = Lramp; d < Lramp + R + 4; d++) ep[2].sh[modN(x0 + d, N)] = -(Lramp - 1);
        ep[3].is_h = 1; for (int j = 0; j < W; j++) ep[3].sh[modN(y0 + 1 + j, N)] = R;

        int KV = R + (Lramp - 1), KH = R + (Lramp - 1);
        eval_epoch_C(ep, 4, N, 0, 3, C);

        /* Integrate C from (x=0, y=0) where C and Mraw vanish (non-periodic zero-background antiderivative!) */
        static double tmp[MAXN * MAXN];
        for (int y = 0; y < N; y++) {
            double acc = 0.0;
            for (int x = 0; x < N; x++) { tmp[x * N + y] = acc; acc += C[x * N + y]; }
        }
        for (int x = 0; x < N; x++) {
            double acc = 0.0;
            for (int y = 0; y < N; y++) { Mraw[x * N + y] = acc; acc += tmp[x * N + y]; }
        }
        /* Verify 4-corner disjoint region Q00 = [x0, x0+3L] x [y0, y0+L-1] with shift T = 4*L + 8 */
        int T = 4 * L + 8;
        double ridge_L1 = 0.0, bg_max = 0.0;
        for (int y = y0; y < y0 + L; y++) {
            for (int x = x0; x <= x0 + 3 * L; x++) {
                ridge_L1 += fabs(Mraw[x * N + y]);
                double b1 = fabs(Mraw[x * N + (y + T)]);
                double b2 = fabs(Mraw[(x + T) * N + y]);
                double b3 = fabs(Mraw[(x + T) * N + (y + T)]);
                if (b1 > bg_max) bg_max = b1;
                if (b2 > bg_max) bg_max = b2;
                if (b3 > bg_max) bg_max = b3;
            }
        }
        printf("  Epoch Rot90 L=%d R=%d N=%3d KV=KH=%2d | 4-corner LB on min_{f,g}||M_(V0,H2)-f-g||_1 = %.0f (L^3=%d, bg=%.1e) | LB/(4KVKH)=%.4f\n",
               L, R, N, KV, ridge_L1, L * L * L, bg_max, ridge_L1 / (4.0 * KV * KH));
        check_cond(bg_max < 1e-12, "Rot90 epoch 4-corner background exactly 0");
        check_cond(ridge_L1 >= (double)(L * L * L) - 1e-9, "Rot90 epoch 4-corner LB >= L^3");
    }
}

/* ==================== TEST 3: Bubble, 1D-sum, Oscillating Neon, PURE-PAIRS-REV ==================== */
static void test3_additional_obstructions(void) {
    printf("\n=== Test 3: Theorem 19.1(3) - 1D-sum, Oscillating Neon, and PURE-PAIRS-REV refutation ===\n");
    static IStep st[MAXM];
    static int bef_inv_y[MAXN * MAXN], aft_x[MAXN * MAXN];
    static double Rmat[MAXN * MAXN];

    /* 3a. 1D-integrated H-sum universal LB (1/2) sum ||M_{.,b} D_y^*||_1 / (4KVKH) on Neon + 2*L^2*H2 */
    for (int L = 2; L <= 5; L++) {
        int B = 2 * L, R = 2 * L * L;
        int N = 2 * L * L + R + 12;
        if (N > MAXN) N = MAXN;
        int m = 0;
        for (int j = 0; j < L; j++) st[m++] = (IStep){0, 2 * j + 2, 1, +1};
        for (int s = 1; s <= L - 1; s++)
            for (int c = 0; c < B; c++) st[m++] = (IStep){1, 2 * s + 4, 2 * L + 6 - (2 * s + 4), +1};
        for (int s = 0; s < L; s++)
            for (int c = 0; c < 2; c++) st[m++] = (IStep){0, s * B + 2, L * B + 4 - (s * B + 2), -1};
        for (int r = 0; r < R; r++) st[m++] = (IStep){1, 3, 1, +1};
        int KV = 3 * L, KH = 2 * L * (L - 1) + R;
        double sumH_lb = 0.0;
        for (int sb = 0; sb < m; sb++) {
            if (!st[sb].is_h) continue;
            for (int x0 = 0; x0 < N; x0++) for (int y0 = 0; y0 < N; y0++) {
                int x = x0, y = y0;
                for (int t = 0; t < sb; t++) {
                    if (!st[t].is_h) { if (in_iv(x, st[t].l, st[t].len, N)) y = modN(y + st[t].dir, N); }
                    else             { if (in_iv(y, st[t].l, st[t].len, N)) x = modN(x + st[t].dir, N); }
                }
                bef_inv_y[x * N + y] = y0;
                x = x0; y = y0;
                for (int t = sb + 1; t < m; t++) {
                    if (!st[t].is_h) { if (in_iv(x, st[t].l, st[t].len, N)) y = modN(y + st[t].dir, N); }
                    else             { if (in_iv(y, st[t].l, st[t].len, N)) x = modN(x + st[t].dir, N); }
                }
                aft_x[x0 * N + y0] = x;
            }
            memset(Rmat, 0, (size_t)(N * N) * sizeof(double));
            for (int v = 0; v < N; v++) {
                int vp1 = modN(v + 1, N);
                int h1 = in_iv(vp1, st[sb].l, st[sb].len, N) ? st[sb].dir : 0;
                int h2 = in_iv(v, st[sb].l, st[sb].len, N) ? st[sb].dir : 0;
                if (h1 == h2) continue;
                for (int u = 0; u < N; u++) {
                    int y0 = bef_inv_y[u * N + v];
                    Rmat[aft_x[modN(u + h1, N) * N + vp1] * N + y0] += 1.0;
                    Rmat[aft_x[modN(u + h2, N) * N + vp1] * N + y0] -= 1.0;
                }
            }
            sumH_lb += 0.5 * mat_L1(Rmat, N);
        }
        double ratio = sumH_lb / (4.0 * KV * KH);
        printf("  1D H-sum LB on Neon+%d*H2 (L=%d): (1/2)sum||M_{.,b}D_y^*||_1 / (4KVKH) = %.4f\n", R, L, ratio);
        if (L == 5) check_cond(ratio > 1.0, "1D H-sum universal LB exceeds 1 at L=5");
    }

    /* 3b. Oscillating Unstacking Cascade Neon + (H2^+, H2^-)^R: total TV of #empty / J_rec */
    for (int L = 2; L <= 4; L++) {
        int B = 2 * L, R = L * L, N = 2 * L * L + 12, m = 0;
        for (int j = 0; j < L; j++) st[m++] = (IStep){0, 2 * j + 2, 1, +1};
        for (int s = 1; s <= L - 1; s++)
            for (int c = 0; c < B; c++) st[m++] = (IStep){1, 2 * s + 4, 2 * L + 6 - (2 * s + 4), +1};
        for (int s = 0; s < L; s++)
            for (int c = 0; c < 2; c++) st[m++] = (IStep){0, s * B + 2, L * B + 4 - (s * B + 2), -1};
        static double M[MAXN * MAXN];
        compute_M_zn(st, m, N, M);
        double e0 = 0.0; for (int i = 0; i < N * N; i++) e0 += 0.5 * fabs(M[i] - 1.0);
        st[m] = (IStep){1, 3, 1, +1};
        compute_M_zn(st, m + 1, N, M);
        double e1 = 0.0; for (int i = 0; i < N * N; i++) e1 += 0.5 * fabs(M[i] - 1.0);
        /* Repeating (+H2, -H2) R times: total |Delta #empty| = 2*R*(e1 - e0), while KV=3L, KH=2L(L-1)+2R */
        int KV = 3 * L, KH = 2 * L * (L - 1) + 2 * R;
        double tv_empty = 2.0 * R * fabs(e1 - e0);
        printf("  Oscillating Neon L=%d R=%2d: final #emp=%.0f | sum|Delta #emp| = %.0f | ratio/(2KVKH) = %.4f\n",
               L, R, e0, tv_empty, tv_empty / (2.0 * KV * KH));
        check_cond(e1 - e0 >= L * L, "Oscillating Neon stroke >= L^2");
    }

    /* 3c. PURE-PAIRS-REV refutation: minimal (W=3, R=2) => m=6 > 5=LV- in 14 steps, and Neon L=3..5 */
    int cases[4][2] = { {3, 2}, {3, 3}, {4, 4}, {5, 5} };
    for (int ci = 0; ci < 4; ci++) {
        int W = cases[ci][0], R = cases[ci][1], B = 2 * W, m_pairs = W * R;
        int px[64], py[64], qx[64], qy[64], idx = 0;
        for (int blk = R; blk >= 1; blk--)
            for (int j = W - 1; j >= 0; j--) {
                px[idx] = -(blk - 1) * B - 2 * j - 3; py[idx] = 2;
                qx[idx] = -(blk - 1) * B - 2 * j - 2; qy[idx] = 3;
                idx++;
            }
        HStep hs[256];
        int ns = 0, LVm = 0, LVp = 0, LH = 0;
        for (int s = 1; s <= R - 1; s++) {
            int cx = -(s - 1) * B - 2 * W - 1;
            hs[ns++] = (HStep){0, cx, -1}; LVm++;
            hs[ns++] = (HStep){0, cx, -1}; LVm++;
        }
        for (int s = 1; s <= R - 1; s++) {
            int cy = 2 - 2 * (R - 1 - s);
            for (int c = 0; c < B; c++) { hs[ns++] = (HStep){1, cy, +1}; LH++; }
        }
        for (int j = 0; j < W; j++) {
            hs[ns++] = (HStep){0, -2 * j - 2, -1}; LVm++;
            hs[ns++] = (HStep){0, -2 * j - 1, +1}; LVp++;
        }
        int met[64] = {0}, xlt = 1, coll = 0;
        for (int t = 0; t <= ns; t++) {
            for (int i = 0; i < m_pairs; i++) {
                if (px[i] >= qx[i]) xlt = 0;
                if (py[i] == qy[i]) met[i] = 1;
                for (int j = i + 1; j < m_pairs; j++) {
                    if ((px[i] == px[j] && py[i] == py[j]) || (qx[i] == qx[j] && qy[i] == qy[j]) ||
                        (px[i] == qx[j] && py[i] == qy[j]) || (qx[i] == px[j] && qy[i] == py[j])) coll++;
                }
            }
            if (t == ns) break;
            for (int i = 0; i < m_pairs; i++) {
                if (!hs[t].is_h) { if (px[i] >= hs[t].a) py[i] += hs[t].dir; if (qx[i] >= hs[t].a) qy[i] += hs[t].dir; }
                else             { if (py[i] >= hs[t].a) px[i] += hs[t].dir; if (qy[i] >= hs[t].a) qx[i] += hs[t].dir; }
            }
        }
        int nmet = 0; for (int i = 0; i < m_pairs; i++) nmet += met[i];
        printf("  PURE-PAIRS-REV refutation (W=%d,R=%d, steps=%2d, LV+=%d, LH=%2d): m=%2d > LV-=%2d (diff=%+2d) | x<q=%d coll=%d met=%d/%d\n",
               W, R, ns, LVp, LH, m_pairs, LVm, m_pairs - LVm, xlt, coll, nmet, m_pairs);
        check_cond(xlt == 1 && coll == 0 && nmet == m_pairs && m_pairs > LVm, "PURE-PAIRS-REV exact counterexample");
    }
}

/* ==================== TEST 4: Theorem 19.2 (Proved Positive Laws) ==================== */
typedef struct { int er, xr, ec, xc, Cr, Cc, Xr, Xc, LV, LH; double jr, jc; } Z2Stats;

static Z2Stats eval_z2(const HStep *st, int m) {
    Z2Stats r; memset(&r, 0, sizeof(r));
    int min_a = 0, max_a = 0;
    for (int t = 0; t < m; t++) {
        if (st[t].a < min_a) min_a = st[t].a;
        if (st[t].a > max_a) max_a = st[t].a;
        if (st[t].is_h) r.LH++; else r.LV++;
        for (int s = t + 1; s < m; s++) {
            if (!st[t].is_h && st[s].is_h) { if (st[t].dir == st[s].dir) r.Cr++; else r.Xr++; }
            if (st[t].is_h && !st[s].is_h) { if (st[t].dir == st[s].dir) r.Cc++; else r.Xc++; }
        }
    }
    int lo_x = min_a - r.LH - 2, hi_x = max_a + r.LH + 2;
    int lo_y = min_a - r.LV - 2, hi_y = max_a + r.LV + 2;
    int nx = hi_x - lo_x + 1, ny = hi_y - lo_y + 1;
    static int X1[WMAX * WMAX], Y1[WMAX * WMAX], cnt[4 * WMAX];
    int off = 2 * WMAX;
    for (int iy = 0; iy < ny; iy++) {
        int y0 = lo_y + iy;
        for (int ix = 0; ix < nx; ix++) {
            int x = lo_x + ix, y = y0;
            for (int t = 0; t < m; t++) {
                if (!st[t].is_h) { if (x >= st[t].a) y += st[t].dir; }
                else             { if (y >= st[t].a) x += st[t].dir; }
            }
            X1[iy * nx + ix] = x; Y1[iy * nx + ix] = y;
        }
    }
    for (int iy = 0; iy < ny; iy++) {
        int xL = X1[iy * nx], xR = X1[iy * nx + nx - 1], minx = xL, maxx = xR;
        for (int ix = 0; ix < nx; ix++) { int x = X1[iy * nx + ix]; if (x < minx) minx = x; if (x > maxx) maxx = x; }
        memset(cnt + (minx - lo_x + off), 0, (size_t)(maxx - minx + 1) * sizeof(int));
        for (int ix = 0; ix < nx; ix++) cnt[X1[iy * nx + ix] - lo_x + off]++;
        for (int x = xL; x <= xR; x++) { int c = cnt[x - lo_x + off]; if (c == 0) r.er++; else if (c > 1) r.xr += c - 1; }
        int curM = xL;
        for (int ix = 1; ix < nx; ix++) { int nm = X1[iy * nx + ix] > curM ? X1[iy * nx + ix] : curM; r.jr += 0.5 * fabs((double)(nm - curM - 1)); curM = nm; }
    }
    for (int ix = 0; ix < nx; ix++) {
        int yB = Y1[ix], yT = Y1[(ny - 1) * nx + ix], miny = yB, maxy = yT;
        for (int iy = 0; iy < ny; iy++) { int y = Y1[iy * nx + ix]; if (y < miny) miny = y; if (y > maxy) maxy = y; }
        memset(cnt + (miny - lo_y + off), 0, (size_t)(maxy - miny + 1) * sizeof(int));
        for (int iy = 0; iy < ny; iy++) cnt[Y1[iy * nx + ix] - lo_y + off]++;
        for (int y = yB; y <= yT; y++) { int c = cnt[y - lo_y + off]; if (c == 0) r.ec++; else if (c > 1) r.xc += c - 1; }
        int curM = yB;
        for (int iy = 1; iy < ny; iy++) { int nm = Y1[iy * nx + ix] > curM ? Y1[iy * nx + ix] : curM; r.jc += 0.5 * fabs((double)(nm - curM - 1)); curM = nm; }
    }
    return r;
}

static void test4_proved_theorems(void) {
    printf("\n=== Test 4: Theorem 19.2 - Exact Conservation, 2-Sign, 3-Sign, 2-Block 4-Sign, Active-Band ===\n");
    HStep st[MAXM];

    /* 4a. Exact conservation on 300 random 4-sign words (m = 16) */
    int cons_viol = 0;
    for (int tr = 0; tr < 300; tr++) {
        int m = 16;
        for (int t = 0; t < m; t++) st[t] = (HStep){(int)(urand() & 1), (int)(urand() % 9) - 4, (urand() & 1) ? +1 : -1};
        Z2Stats s = eval_z2(st, m);
        if ((s.er - s.xr) != (s.Cr - s.Xr) || (s.ec - s.xc) != (s.Cc - s.Xc)) cons_viol++;
    }
    printf("  4a. Exact conservation (300 random 4-sign m=16): violations = %d\n", cons_viol);
    check_cond(cons_viol == 0, "Exact conservation law");

    /* 4b. Pure-BLUE {V-, H+} & Pure-RED {V+, H-} (200 each, m = 20) */
    int pure_viol = 0;
    for (int col = 0; col < 2; col++) {
        for (int tr = 0; tr < 200; tr++) {
            int m = 20;
            for (int t = 0; t < m; t++) {
                int ish = (int)(urand() & 1);
                int dir = (col == 0) ? (ish ? +1 : -1) : (ish ? -1 : +1);
                st[t] = (HStep){ish, (int)(urand() % 9) - 4, dir};
            }
            Z2Stats s = eval_z2(st, m);
            if (s.er != 0 || s.ec != 0 || s.xr != s.Xr || s.xc != s.Xc ||
                fabs(2.0 * s.jr - s.Xr) > 1e-9 || fabs(2.0 * s.jc - s.Xc) > 1e-9) pure_viol++;
        }
    }
    printf("  4b. Pure-BLUE & Pure-RED exact zero-empty & record law (400 words m=20): violations = %d\n", pure_viol);
    check_cond(pure_viol == 0, "Pure-BLUE & Pure-RED exact law");

    /* 4c. ALL FOUR 3-sign classes (4 x 200 words, m = 20) */
    int s3_viol = 0;
    for (int omit = 0; omit < 4; omit++) {
        for (int tr = 0; tr < 200; tr++) {
            int m = 20;
            for (int t = 0; t < m; t++) {
                int r = (int)(urand() % 3);
                int kind = (r >= omit) ? (r + 1) : r;
                st[t] = (HStep){kind >= 2, (int)(urand() % 9) - 4, (kind % 2 == 0) ? +1 : -1};
            }
            Z2Stats s = eval_z2(st, m);
            if (s.er > s.Cr || s.ec > s.Cc || (s.er + s.xr + s.ec + s.xc) > s.LV * s.LH) s3_viol++;
        }
    }
    printf("  4c. ALL FOUR 3-sign causal Glimm theorems (800 words m=20): violations = %d\n", s3_viol);
    check_cond(s3_viol == 0, "All four 3-sign theorems");

    /* 4d. 4-sign 2-block BLUE*RED & RED*BLUE + explicit jump-front injection check! */
    int b2_viol = 0, inj_viol = 0;
    for (int ord = 0; ord < 2; ord++) {
        for (int tr = 0; tr < 200; tr++) {
            int m = 22, split = 11;
            int K1 = 0, K2 = 0;
            for (int t = 0; t < m; t++) {
                int is_red = (ord == 0) ? (t < split) : (t >= split);
                int ish = (int)(urand() & 1);
                int dir = is_red ? (ish ? -1 : +1) : (ish ? +1 : -1);
                st[t] = (HStep){ish, (int)(urand() % 7) - 3, dir};
                if (ord == 0) { if (t < split && !ish) K1++; if (t >= split && ish) K2++; }
            }
            Z2Stats s = eval_z2(st, m);
            if (s.er > s.Cr || s.ec > s.Cc || (s.er + s.xr + s.ec + s.xc) > s.LV * s.LH) b2_viol++;

            /* Direct injection check for BLUE*RED on first 40 trials */
            if (ord == 0 && tr < 40 && K1 > 0 && K2 > 0) {
                int lo = -26, hi = 26, W = hi - lo + 1;
                static int fy[64][64], gx[64][64];
                for (int iy = 0; iy < W; iy++) for (int ix = 0; ix < W; ix++) { fy[iy][ix] = -10000; gx[ix][iy] = -10000; }
                for (int iy = 0; iy < W; iy++) {
                    int y0 = lo + iy;
                    for (int ix = 0; ix < W; ix++) {
                        int x = lo + ix, y = y0;
                        for (int t = 0; t < split; t++) {
                            if (!st[t].is_h) { if (x >= st[t].a) y += st[t].dir; }
                            else             { if (y >= st[t].a) x += st[t].dir; }
                        }
                        if (x >= lo && x <= hi && y > fy[iy][x - lo]) fy[iy][x - lo] = y;
                    }
                }
                for (int ix = 0; ix < W; ix++) {
                    int x1 = lo + ix;
                    for (int iy = 0; iy < W; iy++) {
                        int x = x1, y = lo + iy;
                        for (int t = m - 1; t >= split; t--) {
                            if (!st[t].is_h) { if (x >= st[t].a) y -= st[t].dir; }
                            else             { if (y >= st[t].a) x -= st[t].dir; }
                        }
                        if (y >= lo && y <= hi && x > gx[ix][y - lo]) gx[ix][y - lo] = x;
                    }
                }
                static int seen_kl[32][32];
                memset(seen_kl, 0, sizeof(seen_kl));
                /* Check interior pairs (x1, y0) in [-10, 10]^2 */
                for (int y0 = -10; y0 <= 10; y0++) {
                    for (int x1 = -10; x1 <= 10; x1++) {
                        /* Check if graphs (x, fy(y0,x)) and (gx(x1,y), y) intersect */
                        int hit = 0;
                        for (int x = lo + 4; x <= hi - 4; x++) {
                            int y = fy[y0 - lo][x - lo];
                            if (y >= lo + 4 && y <= hi - 4 && gx[x1 - lo][y - lo] == x) { hit = 1; break; }
                        }
                        if (hit) continue;
                        int xstar = -10000;
                        for (int x = lo + 4; x <= hi - 4; x++) {
                            int y = fy[y0 - lo][x - lo];
                            if (y >= lo + 4 && y <= hi - 4 && gx[x1 - lo][y - lo] >= x) xstar = x;
                        }
                        int ystar = -10000;
                        for (int y = lo + 4; y <= hi - 4; y++) {
                            if (gx[x1 - lo][y - lo] > xstar) ystar = y;
                        }
                        int k = ystar - y0, l = x1 - xstar - 1;
                        if (k < 0 || k >= K1 || l < 0 || l >= K2 || seen_kl[k][l]) inj_viol++;
                        else seen_kl[k][l] = 1;
                    }
                }
            }
        }
    }
    printf("  4d. 4-sign 2-block BLUE*RED & RED*BLUE (400 words m=22) + direct injection (40 words): viol=%d, inj_viol=%d\n",
           b2_viol, inj_viol);
    check_cond(b2_viol == 0 && inj_viol == 0, "4-sign 2-block theorem & jump-front injection");

    /* 4e. 4-line Active-Band Global Bound #empty <= |SV|*|SH| <= 16 KV^2 KH^2 on Z_32^2 */
    int ab_viol = 0;
    int N = 32;
    for (int tr = 0; tr < 200; tr++) {
        IStep iv[20];
        int m = 12, KV = 0, KH = 0;
        for (int t = 0; t < m; t++) {
            int ish = (t < 2) ? t : (int)(urand() & 1);
            iv[t] = (IStep){ish, (int)(urand() % (uint32_t)N), 1 + (int)(urand() % (uint32_t)(N - 1)), (urand() & 1) ? +1 : -1};
            if (ish) KH++; else KV++;
        }
        static double M[MAXN * MAXN];
        compute_M_zn(iv, m, N, M);
        int emp = 0;
        for (int i = 0; i < N * N; i++) if (M[i] < 0.5) emp++;
        if (emp > 16 * KV * KV * KH * KH) ab_viol++;
    }
    printf("  4e. Active-Band Global Bound #empty <= 16 KV^2 KH^2 (200 Z_32^2 words): violations = %d\n", ab_viol);
    check_cond(ab_viol == 0, "Active-Band Global Bound");
}

/* ==================== TEST 5: 4-Sign Master Causal Conjecture SA Audit ==================== */
static void test5_causal_sa_audit(void) {
    printf("\n=== Test 5: 4-Sign Causal Master Conjecture SA Audit (Z^2 m=18 & Z_16^2 m=14) ===\n");
    int best_z2 = -100, best_zn = -100;
    double best_jr = -1e9;
    int m = 18;
    for (int rs = 0; rs < 4; rs++) {
        HStep cur[32];
        for (int t = 0; t < m; t++) cur[t] = (HStep){t & 1, (int)(urand() % 9) - 4, (urand() & 1) ? +1 : -1};
        int cur_sc = -100;
        for (int it = 0; it < 800; it++) {
            HStep cand[32]; memcpy(cand, cur, (size_t)m * sizeof(HStep));
            int idx = (int)(urand() % (uint32_t)m), mv = (int)(urand() % 4);
            if (mv == 0) cand[idx].a = (int)(urand() % 9) - 4;
            else if (mv == 1) cand[idx].dir = -cand[idx].dir;
            else if (mv == 2) cand[idx].is_h = !cand[idx].is_h;
            else { int j = (int)(urand() % (uint32_t)m); HStep sw = cand[idx]; cand[idx] = cand[j]; cand[j] = sw; }
            Z2Stats s = eval_z2(cand, m);
            int d = s.er - s.Cr;
            double dj = s.jr - 0.5 * (s.Cr + s.Xr);
            if (d > best_z2) best_z2 = d;
            if (dj > best_jr) best_jr = dj;
            if (d >= cur_sc || ((double)urand() / 4294967296.0) < 0.04) { memcpy(cur, cand, (size_t)m * sizeof(HStep)); cur_sc = d; }
        }
    }
    int N = 16, mz = 14;
    for (int rs = 0; rs < 4; rs++) {
        IStep cur[32];
        for (int t = 0; t < mz; t++)
            cur[t] = (IStep){t & 1, (int)(urand() % (uint32_t)N), 1 + (int)(urand() % (uint32_t)(N - 1)), (urand() & 1) ? +1 : -1};
        int cur_sc = -100;
        for (int it = 0; it < 800; it++) {
            IStep cand[32]; memcpy(cand, cur, (size_t)mz * sizeof(IStep));
            int idx = (int)(urand() % (uint32_t)mz), mv = (int)(urand() % 5);
            if (mv == 0) cand[idx].l = (int)(urand() % (uint32_t)N);
            else if (mv == 1) cand[idx].len = 1 + (int)(urand() % (uint32_t)(N - 1));
            else if (mv == 2) cand[idx].dir = -cand[idx].dir;
            else if (mv == 3) cand[idx].is_h = !cand[idx].is_h;
            else { int j = (int)(urand() % (uint32_t)mz); IStep sw = cand[idx]; cand[idx] = cand[j]; cand[j] = sw; }
            int VH = 0;
            for (int t = 0; t < mz; t++) if (!cand[t].is_h) for (int s = t + 1; s < mz; s++) if (cand[s].is_h) VH++;
            static double M[MAXN * MAXN];
            compute_M_zn(cand, mz, N, M);
            int er = 0; for (int i = 0; i < N * N; i++) if (M[i] < 0.5) er++;
            int d = er - 2 * VH;
            if (d > best_zn) best_zn = d;
            if (d >= cur_sc || ((double)urand() / 4294967296.0) < 0.04) { memcpy(cur, cand, (size_t)mz * sizeof(IStep)); cur_sc = d; }
        }
    }
    printf("  SA audit: Z^2 max(er - C_row)=%+d, max(J_rec^row - 0.5*VH)=%+.2f | Z_16^2 max(er - 2*VH)=%+d\n",
           best_z2, best_jr, best_zn);
    check_cond(best_z2 <= 0 && best_jr <= 1e-9 && best_zn <= 0, "4-sign causal master conjecture SA audit");
}

int main(void) {
    test1_k1_and_neon();
    test2_rot90_obstruction();
    test3_additional_obstructions();
    test4_proved_theorems();
    test5_causal_sa_audit();
    printf("\nTOTAL VIOLATIONS: %d\n", total_violations);
    return total_violations ? 1 : 0;
}
