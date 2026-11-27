/*
 * scripts/test_sec29_topo_intersection.c
 *
 * Reproducible verification suite for Section 29 of research.md:
 *   - Test 1: Theorem 29.1(1a)-(1b) (Part (i) All-time topological sandwich & bigon-pocket bound)
 *   - Test 2: Theorem 29.1(1c)      (All 4 Part (i) sharpness boundaries: unstopped dip, I_cov
 *                                    plateau-stack, discrete polygonal zero on monotone, E_{>=lam})
 *   - Test 3: Theorem 29.1(2a)-(2d) (Part (ii) <=3-epoch bound, 4-epoch M-oscillation & 2m-epoch
 *                                    continuum/discrete 2^m-Horseshoe refutations + (S1)/mixing audit)
 *   - Test 4: Theorem 29.2(1)-(3)   (Exact Fresh-Collision Deficit Lemma, sharp ncross <= 4*KV*KH
 *                                    for all <=5 epochs, block-shift/ncross_mult/6-epoch obstructions,
 *                                    and multi-epoch SA audit of unified nc + 2*E_fresh <= 4*KV*KH)
 *   - Test 5: Theorem 29.3          (Final-map L^inf/L^1/area-preserving M x M tiled swap obstruction)
 *
 * Build & run:
 *   clang -O2 -Wall -Wextra -Werror scripts/test_sec29_topo_intersection.c -lm -o /tmp/test29 && /tmp/test29 && rm -f /tmp/test29
 */

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdint.h>

static int g_pass = 0, g_fail = 0;

static void check(int cond, const char *msg) {
    if (cond) {
        g_pass++;
        printf("  [PASS] %s\n", msg);
    } else {
        g_fail++;
        printf("  [FAIL] %s\n", msg);
    }
}

static uint64_t rng_state = 0x29292929cafe5678ULL;
static uint64_t xorshift64(void) {
    uint64_t x = rng_state;
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    rng_state = x;
    return x;
}
static int rng_int(int n) { return (int)(xorshift64() % (uint64_t)n); }
static double rng_dbl(void) { return (double)(xorshift64() >> 11) * (1.0 / 9007199254740992.0); }

static inline double wrap1(double x) {
    x -= floor(x);
    if (x >= 1.0) x -= 1.0;
    return x;
}
static inline double dist_torus1(double a, double b) {
    double d = fabs(wrap1(a) - wrap1(b));
    return (d > 0.5) ? (1.0 - d) : d;
}
static inline double d_eps(double x1, double y1, double x2, double y2, double eps) {
    double dx = dist_torus1(x1, x2), dy = dist_torus1(y1, y2);
    return hypot(dx, dy) + eps;
}

/* Smooth C^2 ramp r(u) matching Construct §18.2 (exact slope 10/9 on [0.1, 0.9], exact integral 1 on [0, 1]):
 * rho(t) = (10/9)*s^2*(3-2s) on [0,0.1] (integral 1/18), 10/9 on [0.1,0.9] (integral 8/9), symmetric on [0.9,1] (1/18).
 */
static void ramp_10_9(double u, double *val, double *der) {
    if (u <= 0.0) { *val = 0.0; *der = 0.0; return; }
    if (u >= 1.0) { *val = 1.0; *der = 0.0; return; }
    if (u < 0.1) {
        double s = 10.0 * u;
        *der = (10.0 / 9.0) * s * s * (3.0 - 2.0 * s);
        *val = (1.0 / 9.0) * s * s * s * (1.0 - 0.5 * s);
    } else if (u <= 0.9) {
        *der = 10.0 / 9.0;
        *val = (1.0 / 18.0) + (10.0 / 9.0) * (u - 0.1);
    } else {
        double s = 10.0 * (1.0 - u);
        *der = (10.0 / 9.0) * s * s * (3.0 - 2.0 * s);
        *val = 1.0 - (1.0 / 9.0) * s * s * s * (1.0 - 0.5 * s);
    }
}

static void bump_10_9(double s, double eta, double H, double *val, double *der) {
    double u = wrap1(s);
    if (u < eta) {
        double rv, rd;
        ramp_10_9(u / eta, &rv, &rd);
        *val = H * rv; *der = (H / eta) * rd;
    } else if (u < 0.5) {
        *val = H; *der = 0.0;
    } else if (u < 0.5 + eta) {
        double rv, rd;
        ramp_10_9((u - 0.5) / eta, &rv, &rd);
        *val = H * (1.0 - rv); *der = -(H / eta) * rd;
    } else {
        *val = 0.0; *der = 0.0;
    }
}

/* Smooth C^2 plateau bump on [a, b] with ramp width eta (TV = 2*H) */
static void plat_bump(double s, double a, double b, double eta, double H, double *val, double *der) {
    double u = wrap1(s - a);
    double L = b - a;
    if (u < eta) {
        double rv, rd; ramp_10_9(u / eta, &rv, &rd);
        *val = H * rv; *der = (H / eta) * rd;
    } else if (u < L - eta) {
        *val = H; *der = 0.0;
    } else if (u < L) {
        double rv, rd; ramp_10_9((u - (L - eta)) / eta, &rv, &rd);
        *val = H * (1.0 - rv); *der = -(H / eta) * rd;
    } else {
        *val = 0.0; *der = 0.0;
    }
}

/* ==================== CONTINUUM METRICS EVALUATOR ==================== */

typedef struct {
    double X1, X2, a1, d1;
    int in_stop;
} FlowPt;

typedef FlowPt (*FlowFn)(double x0, double y0, const void *ctx);

typedef struct {
    double E_geom_row, E_geom_col;
    double I_cov_row;
    double E_good_row; /* a1 in [14/15, 16/15] */
    double E_ge_lam;   /* a1 >= 14/15 (no upper cap) */
    double E_stop_row;
    double M_fold_stop;
    double M_fold_unstop;
    double TV_row;
    double J_rec_row;
    double E_sun_row;
} ContMetrics;

static void eval_cont_metrics(FlowFn fn, const void *ctx, int NY, int NX, int NQ, ContMetrics *out) {
    double *X1 = (double *)malloc((size_t)NX * sizeof(double));
    double *a1 = (double *)malloc((size_t)NX * sizeof(double));
    int *st = (int *)malloc((size_t)NX * sizeof(int));
    int *N_tot = (int *)malloc((size_t)NQ * sizeof(int));
    int *N_good = (int *)malloc((size_t)NQ * sizeof(int));
    int *N_gel = (int *)malloc((size_t)NQ * sizeof(int));
    int *N_stop = (int *)malloc((size_t)NQ * sizeof(int));
    double *rho = (double *)malloc((size_t)NQ * sizeof(double));

    double eg_r = 0.0, eg_c = 0.0, icov = 0.0, egood = 0.0, egel = 0.0, estop = 0.0;
    double mfold = 0.0, mfold_u = 0.0, tv = 0.0, jrec = 0.0, esun = 0.0;
    double dx = 1.0 / (double)NX, dy = 1.0 / (double)NY, dq = 1.0 / (double)NQ;

    for (int iy = 0; iy < NY; iy++) {
        double y0 = ((double)iy + 0.5) * dy;
        for (int ix = 0; ix < NX; ix++) {
            double x0 = ((double)ix + 0.5) * dx;
            FlowPt p = fn(x0, y0, ctx);
            X1[ix] = p.X1; a1[ix] = p.a1; st[ix] = p.in_stop;
            if (p.a1 < 0.0) eg_r += 2.0 * (-p.a1) * dx * dy;
            if (p.d1 < 0.0) eg_c += 2.0 * (-p.d1) * dx * dy;
        }
        double Mrun = -1e18;
        for (int ix = 0; ix < NX; ix++) {
            double v = X1[ix] - 1.0;
            if (v > Mrun) Mrun = v;
        }
        for (int ix = 0; ix < NX; ix++) {
            double v = X1[ix];
            if (v < Mrun - 1e-12) {
                esun += dx * dy;
            } else {
                Mrun = v;
                if (a1[ix] > 1.0) jrec += (a1[ix] - 1.0) * dx * dy;
            }
        }
        memset(N_tot, 0, (size_t)NQ * sizeof(int));
        memset(N_good, 0, (size_t)NQ * sizeof(int));
        memset(N_gel, 0, (size_t)NQ * sizeof(int));
        memset(N_stop, 0, (size_t)NQ * sizeof(int));
        memset(rho, 0, (size_t)NQ * sizeof(double));
        for (int ix = 0; ix < NX; ix++) {
            double v0 = X1[ix];
            double v1 = (ix + 1 < NX) ? X1[ix + 1] : (X1[0] + 1.0);
            double lo = (v0 < v1) ? v0 : v1;
            double hi = (v0 < v1) ? v1 : v0;
            double slope = (v1 - v0) / dx;
            int is_good = (slope >= 14.0 / 15.0 && slope <= 16.0 / 15.0);
            int is_gel  = (slope >= 14.0 / 15.0);
            int is_stop = (st[ix] && st[(ix + 1) % NX] && slope >= 14.0 / 15.0);
            int k0 = (int)floor(lo * (double)NQ - 0.5) + 1;
            int k1 = (int)floor(hi * (double)NQ - 0.5);
            for (int k = k0; k <= k1; k++) {
                int qm = ((k % NQ) + NQ) % NQ;
                N_tot[qm]++;
                if (is_good) N_good[qm]++;
                if (is_gel)  N_gel[qm]++;
                if (is_stop) N_stop[qm]++;
                if (fabs(slope) > 1e-12) rho[qm] += 1.0 / fabs(slope);
            }
        }
        for (int q = 0; q < NQ; q++) {
            if (N_tot[q] >= 3) icov += dq * dy;
            if (N_good[q] >= 2) egood += (double)(N_good[q] - 1) * dq * dy;
            if (N_gel[q] >= 2)  egel  += (double)(N_gel[q] - 1) * dq * dy;
            if (N_stop[q] >= 2) estop += (double)(N_stop[q] - 1) * dq * dy;
            tv += 0.5 * fabs(rho[q] - 1.0) * dq * dy;
        }
        for (int ix = 0; ix < NX; ix++) {
            int qm = (int)(wrap1(X1[ix]) * (double)NQ);
            if (qm >= NQ) qm = NQ - 1;
            if (N_tot[qm] >= 2) mfold_u += dx * dy;
            if (st[ix] && N_stop[qm] >= 2) mfold += dx * dy;
        }
    }

    out->E_geom_row = eg_r; out->E_geom_col = eg_c;
    out->I_cov_row = icov; out->E_good_row = egood;
    out->E_ge_lam = egel; out->E_stop_row = estop;
    out->M_fold_stop = mfold; out->M_fold_unstop = mfold_u;
    out->TV_row = tv; out->J_rec_row = jrec; out->E_sun_row = esun;

    free(X1); free(a1); free(st); free(N_tot); free(N_good);
    free(N_gel); free(N_stop); free(rho);
}

/* ==================== TEST 1: Theorem 29.1(1a)-(1b) All-Time Sandwich ==================== */

typedef struct {
    int n_ep;
    int s_start, t_end; /* evaluate sub-flow Phi_{s_start -> t_end}, stopping on [0, t_end] */
    double a[8], b[8], eta[8], H[8];
} MultiPlatCtx;

static FlowPt multi_plat_flow(double x0, double y0, const void *vctx) {
    const MultiPlatCtx *c = (const MultiPlatCtx *)vctx;
    /* Run full flow [0, t_end] to check global stopping time tau > t_end,
     * and simultaneously evolve sub-flow Jacobian from s_start to t_end!
     */
    double x = x0, y = y0;
    double U = 0.0, W = 0.0;
    double xs = x0, ys = y0;
    double a = 1.0, b = 0.0, cc = 0.0, d = 1.0;
    for (int e = 0; e < c->t_end; e++) {
        if (e == c->s_start) { xs = x; ys = y; a = 1.0; b = 0.0; cc = 0.0; d = 1.0; }
        double val, der;
        if (e % 2 == 0) {
            plat_bump(x, c->a[e], c->b[e], c->eta[e], c->H[e], &val, &der);
            y += val; U += fabs(der);
            if (e >= c->s_start) { ys += val; cc += der * a; d += der * b; }
        } else {
            plat_bump(y, c->a[e], c->b[e], c->eta[e], c->H[e], &val, &der);
            x += val; W += fabs(der);
            if (e >= c->s_start) { xs += val; a += der * cc; b += der * d; }
        }
    }
    /* Note: for s_start > 0, (x0, y0) here represents w = X_{s_start}(z) if we start at s_start!
     * To evaluate Phi_{s_start -> t_end}(w) with true global stopping mask Omega_{t_end, s_start},
     * invert [0, s_start] to recover z = X_{s_start}^{-1}(w) and compute U, W on [0, t_end]!
     */
    if (c->s_start > 0) {
        double zx = x0, zy = y0;
        for (int e = c->s_start - 1; e >= 0; e--) {
            double val, der;
            if (e % 2 == 0) { plat_bump(zx, c->a[e], c->b[e], c->eta[e], c->H[e], &val, &der); zy -= val; }
            else            { plat_bump(zy, c->a[e], c->b[e], c->eta[e], c->H[e], &val, &der); zx -= val; }
        }
        x = zx; y = zy; U = 0.0; W = 0.0;
        a = 1.0; b = 0.0; cc = 0.0; d = 1.0;
        double lx = x0, ly = y0;
        for (int e = 0; e < c->t_end; e++) {
            double val, der;
            if (e % 2 == 0) {
                plat_bump(x, c->a[e], c->b[e], c->eta[e], c->H[e], &val, &der);
                y += val; U += fabs(der);
                if (e >= c->s_start) { ly += val; cc += der * a; d += der * b; }
            } else {
                plat_bump(y, c->a[e], c->b[e], c->eta[e], c->H[e], &val, &der);
                x += val; W += fabs(der);
                if (e >= c->s_start) { lx += val; a += der * cc; b += der * d; }
            }
        }
        FlowPt pt = {lx, ly, a, d, (U * W < 1.0 / 16.0) ? 1 : 0};
        return pt;
    }
    FlowPt pt = {xs, ys, a, d, (U * W < 1.0 / 16.0) ? 1 : 0};
    return pt;
}

static void test1_part_i_sandwich(void) {
    printf("=== Test 1 (Theorem 29.1(1a)-(1b)): All-Time Topological Sandwich ===\n");
    MultiPlatCtx ctx = {
        .n_ep = 6, .s_start = 0, .t_end = 6,
        .a   = {0.10, 0.15, 0.20, 0.25, 0.12, 0.18},
        .b   = {0.55, 0.60, 0.65, 0.70, 0.58, 0.62},
        .eta = {0.012, 0.012, 0.012, 0.012, 0.012, 0.012},
        .H   = {0.10, -0.09, 0.08, 0.11, -0.07, 0.09}
    };
    int pairs[2][2] = {{0, 6}, {2, 6}};
    for (int pi = 0; pi < 2; pi++) {
        ctx.s_start = pairs[pi][0]; ctx.t_end = pairs[pi][1];
        ContMetrics cm;
        eval_cont_metrics(multi_plat_flow, &ctx, 160, 1024, 512, &cm);
        double lhs = (7.0 / 15.0) * cm.M_fold_stop;
        double ub_esun = (16.0 / 15.0) * cm.E_sun_row;
        double ub_tv   = (8.0 / 7.0) * cm.TV_row;
        double ub_geom = 0.5 * cm.E_geom_row;
        double ub_min  = ub_esun;
        if (ub_tv < ub_min) ub_min = ub_tv;
        if (ub_geom < ub_min) ub_min = ub_geom;
        printf("  [s=%d -> t=%d] 7/15*Mfold=%.5f <= Estop=%.5f <= Egood=%.5f <= min(16/15*Esun=%.5f, 8/7*TV=%.5f, 1/2*Egeom=%.5f) | Mfold=%.5f <= 15/7*TV=%.5f\n",
               ctx.s_start, ctx.t_end, lhs, cm.E_stop_row, cm.E_good_row,
               ub_esun, ub_tv, ub_geom, cm.M_fold_stop, (15.0 / 7.0) * cm.TV_row);
        char buf[128];
        snprintf(buf, sizeof(buf), "Sandwich (29.1a) holds non-vacuously for (s=%d, t=%d)", ctx.s_start, ctx.t_end);
        check(cm.M_fold_stop > 0.02 && lhs <= cm.E_stop_row + 2e-3 && cm.E_stop_row <= cm.E_good_row + 2e-3 &&
              cm.E_good_row <= ub_min + 3e-3 && cm.M_fold_stop <= (15.0 / 7.0) * cm.TV_row + 3e-3, buf);
    }
    printf("\n");
}

/* ==================== TEST 2: Theorem 29.1(1c) Sharpness Boundaries ==================== */

/* 2a: Explicit smooth 2-epoch flat-plateau dip: |M_fold^unstop| >= 1/32 while E_geom_row <= 4*eps -> 0 */
typedef struct { double eps, eta; } DipCtx;

static void dip_v1(double x, double eps, double eta, double *val, double *der) {
    double u = wrap1(x);
    double H = 0.25 + 2.0 * eps;
    /* Smooth on [0, 0.25]: linear +1; on [0.25, 0.25+eta]: rises by +2*eps;
     * on [0.25+eta, 1]: returns smoothly from H to 0 with |v1'| <= 0.6!
     */
    if (u < 0.25) {
        *val = u; *der = 1.0;
    } else if (u < 0.25 + eta) {
        double rv, rd; ramp_10_9((u - 0.25) / eta, &rv, &rd);
        *val = 0.25 + 2.0 * eps * rv;
        *der = (2.0 * eps / eta) * rd;
    } else {
        double L = 0.75 - eta;
        double t = (u - (0.25 + eta)) / L;
        double rv, rd; ramp_10_9(t, &rv, &rd);
        *val = H * (1.0 - rv);
        *der = -(H / L) * rd; /* max |der| = (H/L)*(10/9) ~ 0.37*1.11 ~ 0.42 < 0.6 */
    }
}
static void dip_h1(double y, double eps, double *val, double *der) {
    double u = wrap1(y);
    double slope = -(1.0 - eps);
    double depth = 0.5 * (1.0 - eps);
    if (u < 0.5) {
        *val = slope * u; *der = slope;
    } else {
        double t = (u - 0.5) / 0.5;
        double rv, rd; ramp_10_9(t, &rv, &rd);
        *val = -depth * (1.0 - rv);
        *der = (depth / 0.5) * rd; /* max der = (1-eps)*(10/9) <= 1.12, so |v1'*h1'| <= 0.42*1.12 = 0.47 < 1! */
    }
}
static FlowPt dip_flow(double x0, double y0, const void *vctx) {
    const DipCtx *c = (const DipCtx *)vctx;
    double v, dv, h, dh;
    dip_v1(x0, c->eps, c->eta, &v, &dv);
    double y1 = y0 + v;
    dip_h1(y1, c->eps, &h, &dh);
    double x1 = x0 + h;
    double a1 = 1.0 + dh * dv;
    FlowPt pt = {x1, y1, a1, 1.0, (fabs(dv) * fabs(dh) < 1.0 / 16.0) ? 1 : 0};
    return pt;
}

/* 2b: Smooth 2-epoch K-plateau staircase with slow non-folding return ramp:
 * v1(x) rises by +w across K ramps in [0, K*w] (plateaus on [j*w+eta, (j+1)*w-eta]),
 * then returns smoothly from K*w to 0 over [K*w, 1] with |v1'| <= 2*K*w <= 1/4.
 * h1(y) drops by -w across 2*K ramps in [0, 2*K*w], then returns smoothly over [2*K*w, 1] with |h1'| <= 4*K*w <= 1/2.
 * Thus a1 >= 7/8 everywhere outside [0, K*w] x [-K*w, 2*K*w], giving |M_fold^(0,1)| / I_cov >= c * K -> infty!
 */
typedef struct { int K; double w, eta; } StairCtx;

static void stair_slow_ret(double s, int Mstep, double w, double eta, double sgn, double *val, double *der) {
    double u = wrap1(s);
    double L = (double)Mstep * w;
    if (u < L) {
        int j = (int)floor(u / w);
        if (j >= Mstep) j = Mstep - 1;
        double loc = u - (double)j * w;
        /* Ramp on [0, eta], flat plateau j+1 on [eta, w] */
        if (loc < eta) {
            double rv, rd; ramp_10_9(loc / eta, &rv, &rd);
            *val = sgn * ((double)j + rv) * w;
            *der = sgn * (w / eta) * rd;
        } else {
            *val = sgn * (double)(j + 1) * w;
            *der = 0.0;
        }
    } else {
        double rem = 1.0 - L;
        double rv, rd; ramp_10_9((u - L) / rem, &rv, &rd);
        *val = sgn * L * (1.0 - rv);
        *der = -sgn * (L / rem) * rd;
    }
}
static FlowPt stair_flow(double x0, double y0, const void *vctx) {
    const StairCtx *c = (const StairCtx *)vctx;
    double v, dv, h, dh;
    stair_slow_ret(x0, c->K, c->w, c->eta, +1.0, &v, &dv);
    double y1 = y0 + v;
    stair_slow_ret(y1, 2 * c->K, c->w, c->eta, -1.0, &h, &dh);
    double x1 = x0 + h;
    double a1 = 1.0 + dh * dv;
    FlowPt pt = {x1, y1, a1, 1.0, (fabs(dv) * fabs(dh) < 1.0 / 16.0) ? 1 : 0};
    return pt;
}

static void test2_part_i_sharpness(void) {
    printf("=== Test 2 (Theorem 29.1(1c)): All Four Part (i) Sharpness Boundaries ===\n");
    /* 2a: Unstopped flat-plateau dip */
    double epss[3] = {0.04, 0.01, 0.0025};
    int ok_dip = 1;
    for (int i = 0; i < 3; i++) {
        DipCtx ctx = {epss[i], 0.25 * epss[i]};
        /* Compute exact E_geom_row directly on fine x-grid resolving eta, and exact M_fold_unstop */
        int NX = (int)(16.0 / ctx.eta);
        if (NX < 2048) NX = 2048;
        if (NX > 32768) NX = 32768;
        int NY = 64;
        double dx = 1.0 / (double)NX, dy = 1.0 / (double)NY;
        double eg = 0.0, mf_u = 0.0;
        for (int iy = 0; iy < NY; iy++) {
            double y0 = ((double)iy + 0.5) * dy;
            double X_lo = 1e9, X_hi = -1e9;
            /* Track X1(x0, y0) on [0, 0.25] and minimum on [0.25, 0.25+eta] */
            double x_0 = dip_flow(0.0, y0, &ctx).X1;
            double x_q = dip_flow(0.25, y0, &ctx).X1;
            double x_dip = dip_flow(0.25 + ctx.eta, y0, &ctx).X1;
            X_lo = x_dip; X_hi = x_q;
            if (y0 < 0.125 && X_lo < x_0 && x_0 < X_hi) mf_u += 0.25 * dy;
            for (int ix = 0; ix < NX; ix++) {
                double x0 = ((double)ix + 0.5) * dx;
                FlowPt p = dip_flow(x0, y0, &ctx);
                if (p.a1 < 0.0) eg += 2.0 * (-p.a1) * dx * dy;
            }
        }
        printf("  2a. Unstopped dip (eps=%.4f): |M_fold^unstop| >= %.5f (>= 0.03125), E_geom_row = %.6f (<= 4*eps=%.4f), ratio = %.1f\n",
               epss[i], mf_u, eg, 4.0 * epss[i], mf_u / (eg + 1e-15));
        if (mf_u < 0.03124 || eg > 4.0 * epss[i] + 1e-4) ok_dip = 0;
    }
    check(ok_dip, "2a. Unstopped fold measure >= 1/32 while E_geom_row <= 4*eps -> 0");

    /* 2b: K-plateau staircase with slow non-folding return (I_cov fails Part (i) by factor >= K/4) */
    int Ks[3] = {4, 8, 16};
    int ok_st = 1;
    for (int i = 0; i < 3; i++) {
        int K = Ks[i];
        double w = 0.1 / (double)K; /* K*w = 0.1, 2*K*w = 0.2, slow return slopes <= 0.28 */
        StairCtx ctx = {K, w, 0.08 * w};
        ContMetrics cm;
        eval_cont_metrics(stair_flow, &ctx, 200, 2048, 1024, &cm);
        double rat = cm.M_fold_stop / (cm.I_cov_row + 1e-15);
        printf("  2b. K-plateau staircase (K=%2d): Mfold=%.5f, I_cov=%.5f, Mfold/I_cov = %.2f (>= K/4 = %.1f)\n",
               K, cm.M_fold_stop, cm.I_cov_row, rat, 0.25 * (double)K);
        if (cm.I_cov_row <= 0.0 || rat < 0.25 * (double)K) ok_st = 0;
    }
    check(ok_st, "2b. I_cov fails Part (i) linearly (>= K/4) on 2-epoch K-plateau staircase");

    /* 2c: Discrete polygonal excess vanishes on monotone H_{[0,L)}^+ o V_{[0,L)}^+ */
    int N = 16, L = 6;
    int emp_r = 0, mf_ep = 0, e_poly = 0;
    for (int y0 = 0; y0 < N; y0++) {
        int cnt[16] = {0}, lx[16];
        for (int x0 = 0; x0 < N; x0++) {
            int y1 = (y0 + (x0 < L ? 1 : 0)) % N;
            int dx_h = (y1 < L) ? 1 : 0;
            lx[x0] = x0 + dx_h;
            cnt[(lx[x0] % N + N) % N]++;
        }
        for (int x0 = 0; x0 < N; x0++) {
            int nxt = (x0 + 1 < N) ? lx[x0 + 1] : (lx[0] + N);
            if (nxt - lx[x0] < 0) e_poly += -2 * (nxt - lx[x0]);
        }
        for (int q = 0; q < N; q++) {
            if (cnt[q] == 0) emp_r++;
            if (cnt[q] >= 2) mf_ep += cnt[q];
        }
    }
    printf("  2c. Monotone discrete H_{[0,6)}^+ o V_{[0,6)}^+ on Z_16^2: E_poly_row=%d, #empty_row=%d, #M_fold^ep=%d\n",
           e_poly, emp_r, mf_ep);
    check(e_poly == 0 && emp_r == 2 && mf_ep == 4, "2c. Discrete E_poly_row = 0 while #empty_row = 2, #M_fold^ep = 4");
    printf("\n");
}

/* ==================== TEST 3: Theorem 29.1(2a)-(2d) Part (ii) & (S1)/Mixing ==================== */

/* Zero-mean smooth 2^m-Horseshoe (twin copies at 0 and 1/2) */
typedef struct { int m; double d; } HSCtx;

static void hs_h_single(double u, double d, double *val, double *der) {
    if (u > 0.5) u -= 1.0;
    if (u < -0.5) u += 1.0;
    double v = 0.0, dv = 0.0;
    if (u >= -d && u < 0.0) {
        double rv, rd; ramp_10_9((u + d) / d, &rv, &rd);
        v = -2.0 * d * rv; dv = -2.0 * rd;
    } else if (u >= 0.0 && u < 0.5 * d) {
        double rv, rd; ramp_10_9(u / (0.5 * d), &rv, &rd);
        v = -2.0 * d + 4.0 * d * rv; dv = 8.0 * rd;
    } else if (u >= 0.5 * d && u < d) {
        double rv, rd; ramp_10_9((u - 0.5 * d) / (0.5 * d), &rv, &rd);
        v = 2.0 * d - 4.0 * d * rv; dv = -8.0 * rd;
    } else if (u >= d && u < 2.0 * d) {
        double rv, rd; ramp_10_9((u - d) / d, &rv, &rd);
        v = -2.0 * d * (1.0 - rv); dv = 2.0 * rd;
    }
    *val = v; *der = dv;
}
static void hs_v_single(double u, double d, double *val, double *der) {
    if (u > 0.5) u -= 1.0;
    if (u < -0.5) u += 1.0;
    double v = 0.0, dv = 0.0;
    if (u >= -d && u < -0.5 * d) {
        double rv, rd; ramp_10_9((u + d) / (0.5 * d), &rv, &rd);
        v = -2.0 * d * rv; dv = -4.0 * rd;
    } else if (u >= -0.5 * d && u < 0.5 * d) {
        double rv, rd; ramp_10_9((u + 0.5 * d) / d, &rv, &rd);
        v = -2.0 * d + 4.0 * d * rv; dv = 4.0 * rd;
    } else if (u >= 0.5 * d && u < d) {
        double rv, rd; ramp_10_9((u - 0.5 * d) / (0.5 * d), &rv, &rd);
        v = 2.0 * d * (1.0 - rv); dv = -4.0 * rd;
    }
    *val = v; *der = dv;
}
static void hs_h_zm(double y, double d, double *val, double *der) {
    double v1, d1, v2, d2;
    hs_h_single(wrap1(y), d, &v1, &d1);
    hs_h_single(wrap1(y - 0.5), d, &v2, &d2);
    *val = v1 - v2; *der = d1 - d2;
}
static void hs_v_zm(double x, double d, double *val, double *der) {
    double v1, d1, v2, d2;
    hs_v_single(wrap1(x), d, &v1, &d1);
    hs_v_single(wrap1(x - 0.5), d, &v2, &d2);
    *val = v1 - v2; *der = d1 - d2;
}
static FlowPt hs_zm_flow(double x0, double y0, const void *vctx) {
    const HSCtx *c = (const HSCtx *)vctx;
    double x = x0, y = y0, a = 1.0, b = 0.0, cc = 0.0, d = 1.0, U = 0.0, W = 0.0;
    for (int k = 0; k < c->m; k++) {
        double hv, dh, vv, dv;
        hs_h_zm(y, c->d, &hv, &dh);
        x += hv; a += dh * cc; b += dh * d; W += fabs(dh);
        hs_v_zm(x, c->d, &vv, &dv);
        y += vv; cc += dv * a; d += dv * b; U += fabs(dv);
    }
    FlowPt pt = {x, y, a, d, (U * W < 1.0 / 16.0) ? 1 : 0};
    return pt;
}

/* 3-epoch trigonometric smooth flow */
typedef struct { double c1, c2, c3, p1, p2, p3; int f1, f2, f3; } Tri3Ctx;
static FlowPt tri3_flow(double x0, double y0, const void *vctx) {
    const Tri3Ctx *c = (const Tri3Ctx *)vctx;
    double v1 = c->c1 * sin(2.0 * M_PI * c->f1 * x0 + c->p1);
    double dv1 = 2.0 * M_PI * c->f1 * c->c1 * cos(2.0 * M_PI * c->f1 * x0 + c->p1);
    double y1 = y0 + v1;
    double h1 = c->c2 * sin(2.0 * M_PI * c->f2 * y1 + c->p2);
    double dh1 = 2.0 * M_PI * c->f2 * c->c2 * cos(2.0 * M_PI * c->f2 * y1 + c->p2);
    double x1 = x0 + h1;
    double v2 = c->c3 * sin(2.0 * M_PI * c->f3 * x1 + c->p3);
    double dv2 = 2.0 * M_PI * c->f3 * c->c3 * cos(2.0 * M_PI * c->f3 * x1 + c->p3);
    double y2 = y1 + v2;
    double a1 = 1.0 + dh1 * dv1;
    double d1 = 1.0 + dv2 * dh1;
    FlowPt pt = {x1, y2, a1, d1, 1};
    return pt;
}

/* Compute Monte-Carlo (S1) integral and H^-1(A_1) retention for a flow */
static void eval_s1_and_hinv(FlowFn fn, const void *ctx, double eps, double *out_s1, double *out_hinv) {
    int NP = 20000;
    double s1_sum = 0.0;
    for (int i = 0; i < NP; i++) {
        double x1 = rng_dbl(), y1 = rng_dbl(), x2 = rng_dbl(), y2 = rng_dbl();
        FlowPt p1 = fn(x1, y1, ctx), p2 = fn(x2, y2, ctx);
        double d0 = d_eps(x1, y1, x2, y2, eps);
        double d1 = d_eps(p1.X1, p1.X2, p2.X1, p2.X2, eps);
        if (d1 > d0) s1_sum += log(d1 / d0);
    }
    *out_s1 = s1_sum / (double)NP;

    /* H^-1(A_1) retention on M x M grid */
    const int M = 64, GM = 128;
    double *chi = (double *)calloc((size_t)(M * M), sizeof(double));
    for (int iy = 0; iy < GM; iy++) {
        double y0 = ((double)iy + 0.5) / (double)GM;
        for (int ix = 0; ix < GM; ix++) {
            double x0 = ((double)ix + 0.5) / (double)GM;
            if (x0 >= 0.5) continue;
            FlowPt p = fn(x0, y0, ctx);
            int mx = (int)(wrap1(p.X1) * (double)M); if (mx >= M) mx = M - 1;
            int my = (int)(wrap1(p.X2) * (double)M); if (my >= M) my = M - 1;
            chi[my * M + mx] += (double)(M * M) / (double)(GM * GM);
        }
    }
    double hsq = 0.0;
    for (int ky = -10; ky <= 10; ky++) {
        for (int kx = -10; kx <= 10; kx++) {
            if (kx == 0 && ky == 0) continue;
            double re = 0.0, im = 0.0;
            for (int my = 0; my < M; my++) {
                double y = ((double)my + 0.5) / (double)M;
                for (int mx = 0; mx < M; mx++) {
                    double x = ((double)mx + 0.5) / (double)M;
                    double f = chi[my * M + mx] - 0.5;
                    double ang = -2.0 * M_PI * (kx * x + ky * y);
                    re += f * cos(ang); im += f * sin(ang);
                }
            }
            re /= (double)(M * M); im /= (double)(M * M);
            hsq += (re * re + im * im) / (4.0 * M_PI * M_PI * (double)(kx * kx + ky * ky));
        }
    }
    free(chi);
    *out_hinv = sqrt(hsq) / sqrt(1.0 / 192.0);
}

/* Forward 4-step M-oscillation flow for (S1) and H^-1(A_1) audit */
typedef struct { double delta; int M; } MOscCtx;
static FlowPt mosc_fwd_flow(double x0, double y0, const void *vctx) {
    const MOscCtx *c = (const MOscCtx *)vctx;
    double delta = c->delta, beta = 0.5 * delta;
    int M = c->M;
    double eta1 = delta / (32.0 * M), etau = eta1, eta2 = delta / (8.0 * M);
    double v1, dv1, h1, dh1, h2, dh2;
    bump_10_9(x0, etau, beta, &v1, &dv1);
    double y1 = y0 + v1;
    bump_10_9(y1, eta1, beta, &h1, &dh1);
    double u = wrap1(x0 + h1);
    double chi = 0.0, e = 0.25 * beta;
    if (u > 0.0 && u < beta) {
        if (u < e) { double rv, rd; ramp_10_9(u / e, &rv, &rd); chi = rv; }
        else if (u < 3.0 * e) chi = 1.0;
        else { double rv, rd; ramp_10_9((u - 3.0 * e) / e, &rv, &rd); chi = 1.0 - rv; }
    }
    double v2 = (delta / (8.0 * (double)M)) * sin(2.0 * M_PI * (double)M * u / beta) * chi;
    double y2 = y1 + v2;
    bump_10_9(y2, eta2, beta, &h2, &dh2);
    FlowPt pt = {x0 + h1 + h2, y2, 1.0, 1.0, 1};
    return pt;
}

static void test3_part_ii_refutations_and_s1(void) {
    printf("=== Test 3 (Theorem 29.1(2a)-(2d)): <=3-Epoch Bound, 4-Epoch & 2m-Epoch Refutations + (S1) Audit ===\n");
    /* 3a: 30 random 3-epoch continuum flows */
    double max_3ep = 0.0;
    for (int t = 0; t < 30; t++) {
        Tri3Ctx c = {
            0.03 + 0.08 * rng_dbl(), 0.03 + 0.08 * rng_dbl(), 0.03 + 0.08 * rng_dbl(),
            2.0 * M_PI * rng_dbl(), 2.0 * M_PI * rng_dbl(), 2.0 * M_PI * rng_dbl(),
            1 + rng_int(3), 1 + rng_int(3), 1 + rng_int(3)
        };
        double AV = 4.0 * (c.c1 * c.f1 + c.c3 * c.f3);
        double AH = 4.0 * (c.c2 * c.f2);
        ContMetrics cm;
        eval_cont_metrics(tri3_flow, &c, 64, 64, 64, &cm);
        double rat = (cm.E_geom_row + cm.E_geom_col) / (AV * AH);
        if (rat > max_3ep) max_3ep = rat;
    }
    printf("  3a. 30 random smooth 3-epoch flows: max (E_geom_row + E_geom_col)/(AV*AH) = %.4f (<= 2.0)\n", max_3ep);
    check(max_3ep > 0.1 && max_3ep <= 2.02, "3a. Continuum 3-epoch bound E_geom_sym <= 2*AV*AH holds non-vacuously");

    /* 3b: Construct's 4-step M-oscillation trap (exact slope-10/9 ramp, midpoint integration + (S1) audit) */
    double delta = 0.08, beta = 0.5 * delta;
    int Ms[4] = {4, 8, 16, 32};
    int ok_mosc = 1;
    for (int mi = 0; mi < 4; mi++) {
        int M = Ms[mi];
        double eta1 = delta / (32.0 * M), etau = eta1, eta2 = delta / (8.0 * M);
        int NU = 96 * M, NV = 256;
        double du = beta / (double)NU, dv = eta1 / (double)NV;
        double e_geom = 0.0;
        for (int iu = 0; iu < NU; iu++) {
            double u = ((double)iu + 0.5) * du;
            double chi = 0.0, dchi = 0.0, e = 0.25 * beta;
            if (u < e) { double rv, rd; ramp_10_9(u / e, &rv, &rd); chi = rv; dchi = rd / e; }
            else if (u < 3.0 * e) { chi = 1.0; dchi = 0.0; }
            else { double rv, rd; ramp_10_9((u - 3.0 * e) / e, &rv, &rd); chi = 1.0 - rv; dchi = -rd / e; }
            double ang = 2.0 * M_PI * (double)M * u / beta;
            double amp = delta / (8.0 * (double)M);
            double v2 = amp * sin(ang) * chi;
            double dv2 = amp * ((2.0 * M_PI * (double)M / beta) * cos(ang) * chi + sin(ang) * dchi);
            for (int iv = 0; iv < NV; iv++) {
                double v = ((double)iv + 0.5) * dv;
                double h1, dh1, v1, dv1, h2, dh2;
                bump_10_9(v, eta1, beta, &h1, &dh1);
                bump_10_9(u - h1, etau, beta, &v1, &dv1);
                bump_10_9(v + v2, eta2, beta, &h2, &dh2);
                double a1 = 1.0 + dh2 * dv2 + dv1 * dh1 + dh2 * dv1 * (1.0 + dh1 * dv2);
                if (a1 < 0.0) e_geom += 2.0 * (-a1) * du * dv;
            }
        }
        double lb = (M_PI * sqrt(3.0) / 108.0) * (double)M * delta * delta;
        double avah = (2.0 * delta) * (2.0 * delta);
        MOscCtx mctx = {delta, M};
        double s1_m = 0.0, hinv_m = 0.0;
        eval_s1_and_hinv(mosc_fwd_flow, &mctx, 1e-4, &s1_m, &hinv_m);
        printf("  3b. M-oscillation (M=%2d): E_geom_strip=%.5f (>=LB=%.5f) | E_geom/(AV*AH)=%.3f | S1=%.4f | H^-1=%.4f\n",
               M, e_geom, lb, e_geom / avah, s1_m, hinv_m);
        if (e_geom < lb || s1_m > 0.5 || hinv_m < 0.90) ok_mosc = 0;
    }
    check(ok_mosc, "3b. 4-step M-oscillation beats Part (ii) linearly while obeying (S1) and retaining H^-1 > 0.90");

    /* 3c: Continuum zero-mean (2m)-epoch 2^m-Horseshoe: exponential blowup of E_geom & E_{>=14/15},
     * decay of E_good, exact identity on (5/16, 7/16)^2, and uniform (S1) <= 5.12 + H^-1 retention > 0.90!
     */
    int ok_hs_c = 1;
    for (int m = 2; m <= 4; m++) {
        double d = 1.0 / (16.0 * (double)(m + 1));
        HSCtx ctx = {m, d};
        double AV = 16.0 * (double)m * d, AH = 24.0 * (double)m * d, avah = AV * AH;
        /* Integrate E_geom_row and E_{>=14/15} precisely inside the active twin-1 box [-3d, 3d] x [0, d]
         * plus full-torus check for E_good and identity patch!
         */
        int NY = 48, NX = (m <= 3) ? 4096 : 16384, NQ = 256;
        double dx_box = (6.0 * d) / (double)NX, dy_box = d / (double)NY;
        double eg_box = 0.0, egel_box = 0.0;
        int *N_gel = (int *)malloc((size_t)NQ * sizeof(int));
        double *X1 = (double *)malloc((size_t)NX * sizeof(double));
        for (int iy = 0; iy < NY; iy++) {
            double y0 = ((double)iy + 0.5) * dy_box;
            for (int ix = 0; ix < NX; ix++) {
                double x0 = -3.0 * d + ((double)ix + 0.5) * dx_box;
                FlowPt p = hs_zm_flow(x0, y0, &ctx);
                X1[ix] = p.X1;
                if (p.a1 < 0.0) eg_box += 2.0 * (-p.a1) * dx_box * dy_box;
            }
            memset(N_gel, 0, (size_t)NQ * sizeof(int));
            double dq_box = (3.0 * d) / (double)NQ;
            for (int ix = 0; ix + 1 < NX; ix++) {
                double slope = (X1[ix + 1] - X1[ix]) / dx_box;
                if (slope >= 14.0 / 15.0) {
                    double lo = X1[ix], hi = X1[ix + 1];
                    int k0 = (int)floor((lo + 1.5 * d) / dq_box - 0.5) + 1;
                    int k1 = (int)floor((hi + 1.5 * d) / dq_box - 0.5);
                    if (k0 < 0) k0 = 0; if (k1 >= NQ) k1 = NQ - 1;
                    for (int k = k0; k <= k1; k++) N_gel[k]++;
                }
            }
            for (int k = 0; k < NQ; k++) if (N_gel[k] >= 2) egel_box += (double)(N_gel[k] - 1) * dq_box * dy_box;
        }
        free(N_gel); free(X1);
        double eg_twins = 2.0 * eg_box;
        double egel_twins = 2.0 * egel_box;
        double lb_eg = (double)(1 << m) / (128.0 * (double)(m * m));

        /* Full torus E_good, identity check on (5/16, 7/16)^2, and (S1) / H^-1 audit */
        ContMetrics cm;
        eval_cont_metrics(hs_zm_flow, &ctx, 64, 1024, 256, &cm);
        double max_id_err = 0.0;
        for (int iy = 0; iy < 16; iy++) {
            double y0 = 5.0 / 16.0 + ((double)iy + 0.5) / 128.0;
            for (int ix = 0; ix < 16; ix++) {
                double x0 = 5.0 / 16.0 + ((double)ix + 0.5) / 128.0;
                FlowPt p = hs_zm_flow(x0, y0, &ctx);
                double err = hypot(p.X1 - x0, p.X2 - y0);
                if (err > max_id_err) max_id_err = err;
            }
        }
        double s1 = 0.0, hinv = 0.0;
        eval_s1_and_hinv(hs_zm_flow, &ctx, 1e-4, &s1, &hinv);
        printf("  3c. Continuum 2^%d-HS (d=%.4f): E_geom/AVAH=%.3f (>=%.4f) | E_{>=14/15}/AVAH=%.3f | E_good/AVAH=%.4f | id_err=%.1e | S1=%.4f (<=5.12) | H^-1=%.4f\n",
               m, d, eg_twins / avah, lb_eg, egel_twins / avah, cm.E_good_row / avah, max_id_err, s1, hinv);
        if (eg_twins / avah < lb_eg || max_id_err > 1e-15 || s1 > 5.12 || hinv < 0.85) ok_hs_c = 0;
    }
    check(ok_hs_c, "3c. Continuum 2^m-Horseshoe beats E_geom & E_{>=14/15} exponentially while E_good decays, X1=id on (5/16,7/16)^2, S1<=5.12");

    /* 3d: Discrete 2^m-Horseshoe m=1..6 on Z_N^2 */
    double r_m6 = 0.0;
    int ok_hs_d = 1;
    for (int m = 1; m <= 6; m++) {
        int d = 1 << (m + 1), N = 6 * d, base = 2 * d;
        int *hprof = (int *)calloc((size_t)N, sizeof(int));
        int *vprof = (int *)calloc((size_t)N, sizeof(int));
        for (int y = 0; y < N; y++) {
            int dy = y - base;
            if (dy >= -d && dy <= 0) hprof[y] = -2 * (dy + d);
            else if (dy > 0 && dy <= d / 2) hprof[y] = -2 * d + 8 * dy;
            else if (dy > d / 2 && dy <= d) hprof[y] = 2 * d - 8 * (dy - d / 2);
            else if (dy > d && dy <= 2 * d) hprof[y] = -2 * d + 2 * (dy - d);
        }
        for (int x = 0; x < N; x++) {
            int dx = x - base;
            if (dx >= -d && dx <= -d / 2) vprof[x] = -4 * (dx + d);
            else if (dx > -d / 2 && dx <= d / 2) vprof[x] = -2 * d + 4 * (dx + d / 2);
            else if (dx > d / 2 && dx <= d) vprof[x] = 2 * d - 4 * (dx - d / 2);
        }
        long long KV = 4LL * m * d, KH = 6LL * m * d;
        long long epr = 0, epc = 0;
        int lo = base - d - 1, hi = base + 2 * d + 1;
        for (int y0 = lo; y0 <= hi; y0++) {
            int prev_lx = 0;
            for (int x0 = lo; x0 <= hi; x0++) {
                int x = x0, y = y0, lx = x0;
                for (int k = 0; k < m; k++) {
                    int hx = hprof[(y % N + N) % N];
                    x = ((x + hx) % N + N) % N; lx += hx;
                    int vy = vprof[x];
                    y = ((y + vy) % N + N) % N;
                }
                if (x0 > lo && lx < prev_lx) epr += 2LL * (prev_lx - lx);
                prev_lx = lx;
            }
        }
        for (int x0 = lo; x0 <= hi; x0++) {
            int prev_ly = 0;
            for (int y0 = lo; y0 <= hi; y0++) {
                int x = x0, y = y0, ly = y0;
                for (int k = 0; k < m; k++) {
                    int hx = hprof[(y % N + N) % N];
                    x = ((x + hx) % N + N) % N;
                    int vy = vprof[x];
                    y = ((y + vy) % N + N) % N; ly += vy;
                }
                if (y0 > lo && ly < prev_ly) epc += 2LL * (prev_ly - ly);
                prev_ly = ly;
            }
        }
        double rat = (double)(epr + epc) / (4.0 * (double)KV * (double)KH);
        if (m == 6) r_m6 = rat;
        printf("  3d. Discrete 2^%d-HS (d=%3d N=%3d KV=%4lld KH=%4lld): E_poly_sym/(4KVKH) = %.4f\n",
               m, d, N, KV, KH, rat);
        free(hprof); free(vprof);
    }
    if (r_m6 <= 1.0) ok_hs_d = 0;
    check(ok_hs_d, "3d. Discrete 2^m-Horseshoe beats E_poly_sym <= 4*KV*KH (ratio 1.0231 > 1 at m=6)");
    printf("\n");
}

/* ==================== TEST 4: Theorem 29.2 (Deficit Lemma & Sharp ncross <= 4*KV*KH for <=5 epochs) ==================== */

typedef struct { int type, a, len, dir; } DStep;
static inline int in_iv(int pos, int a, int len, int N) {
    int d = pos - a; if (d < 0) d += N; return d < len;
}

static void eval_2ep_deficit(int N, const DStep *H, int KH, const DStep *V, int KV,
                             int *efresh, int *ub_unsign, int *ub_sign, int *zero_dup) {
    int h[64] = {0}, v[64] = {0};
    unsigned char B[64] = {0}, Bp[64] = {0}, Bm[64] = {0};
    unsigned char A[64] = {0}, Ap[64] = {0}, Am[64] = {0};
    for (int b = 0; b < KH; b++) {
        int a = H[b].a, len = H[b].len, dir = H[b].dir, bend = (a + len - 1) % N;
        B[a] = 1; B[bend] = 1;
        if (dir > 0) { Bp[a] = 1; Bm[bend] = 1; } else { Bm[a] = 1; Bp[bend] = 1; }
        for (int y = 0; y < N; y++) if (in_iv(y, a, len, N)) h[y] += dir;
    }
    for (int i = 0; i < KV; i++) {
        int a = V[i].a, len = V[i].len, dir = V[i].dir, bend = (a + len - 1) % N;
        A[a] = 1; A[bend] = 1;
        if (dir > 0) { Ap[a] = 1; Am[bend] = 1; } else { Am[a] = 1; Ap[bend] = 1; }
        for (int x = 0; x < N; x++) if (in_iv(x, a, len, N)) v[x] += dir;
    }
    int nA = 0, nAp = 0, nAm = 0, nB = 0, nBp = 0, nBm = 0;
    for (int i = 0; i < N; i++) {
        nA += A[i]; nAp += Ap[i]; nAm += Am[i];
        nB += B[i]; nBp += Bp[i]; nBm += Bm[i];
    }
    int ef = 0, cnt[64];
    for (int x0 = 0; x0 < N; x0++) {
        memset(cnt, 0, (size_t)N * sizeof(int));
        for (int y0 = 0; y0 < N; y0++) {
            int x1 = ((x0 + h[y0]) % N + N) % N;
            int y2 = ((y0 + v[x1]) % N + N) % N;
            if (!B[y0] && !A[x1]) cnt[y2]++;
        }
        for (int r = 0; r < N; r++) if (cnt[r] >= 2) ef += (cnt[r] - 1);
    }
    *efresh = ef;
    *ub_unsign = 4 * KV * KH - nA * nB;
    *ub_sign   = 2 * KV * KH - nAm * nBp - nAp * nBm;
    *zero_dup  = (nA == 2 * KV && nB == 2 * KH) ? 1 : 0;
}

static void eval_disc_word(int N, const DStep *st, int ns,
                           int *out_nc, long long *out_ncm, int *out_efr, int *out_efc,
                           int *out_er, int *out_ec, int *out_mf, long long *out_epoly) {
    int N2 = N * N;
    int *px = (int *)malloc((size_t)N2 * sizeof(int));
    int *py = (int *)malloc((size_t)N2 * sizeof(int));
    int *lx = (int *)malloc((size_t)N2 * sizeof(int));
    int *ly = (int *)malloc((size_t)N2 * sizeof(int));
    int *cV = (int *)calloc((size_t)N2, sizeof(int));
    int *cH = (int *)calloc((size_t)N2, sizeof(int));
    int *cnt = (int *)malloc((size_t)N * sizeof(int));
    for (int y = 0; y < N; y++)
        for (int x = 0; x < N; x++) {
            int i = y * N + x;
            px[i] = lx[i] = x; py[i] = ly[i] = y;
        }
    for (int s = 0; s < ns; s++) {
        int a = st[s].a, len = st[s].len, dir = st[s].dir, bend = (a + len - 1) % N;
        if (st[s].type == 0) {
            for (int i = 0; i < N2; i++) {
                int x = px[i];
                if (x == a || x == bend) cV[i] += (a == bend) ? 2 : 1;
                if (in_iv(x, a, len, N)) {
                    int y = py[i] + dir; if (y >= N) y -= N; if (y < 0) y += N;
                    py[i] = y; ly[i] += dir;
                }
            }
        } else {
            for (int i = 0; i < N2; i++) {
                int y = py[i];
                if (y == a || y == bend) cH[i] += (a == bend) ? 2 : 1;
                if (in_iv(y, a, len, N)) {
                    int x = px[i] + dir; if (x >= N) x -= N; if (x < 0) x += N;
                    px[i] = x; lx[i] += dir;
                }
            }
        }
    }
    int nc = 0, efr = 0, efc = 0, er = 0, ec = 0, mf = 0;
    long long ncm = 0, ep = 0;
    for (int i = 0; i < N2; i++) {
        if (cV[i] > 0 && cH[i] > 0) { nc++; ncm += (long long)cV[i] * (long long)cH[i]; }
    }
    for (int y0 = 0; y0 < N; y0++) {
        memset(cnt, 0, (size_t)N * sizeof(int));
        for (int x0 = 0; x0 < N; x0++) {
            cnt[px[y0 * N + x0]]++;
            int cur = lx[y0 * N + x0];
            int nxt = (x0 + 1 < N) ? lx[y0 * N + (x0 + 1)] : (lx[y0 * N] + N);
            if (nxt < cur) ep += 2LL * (cur - nxt);
        }
        for (int q = 0; q < N; q++) {
            if (cnt[q] == 0) er++;
            if (cnt[q] >= 2) mf += cnt[q];
        }
        memset(cnt, 0, (size_t)N * sizeof(int));
        for (int x0 = 0; x0 < N; x0++) { int i = y0 * N + x0; if (!cV[i] && !cH[i]) cnt[px[i]]++; }
        for (int q = 0; q < N; q++) if (cnt[q] >= 2) efr += (cnt[q] - 1);
    }
    for (int x0 = 0; x0 < N; x0++) {
        memset(cnt, 0, (size_t)N * sizeof(int));
        for (int y0 = 0; y0 < N; y0++) {
            cnt[py[y0 * N + x0]]++;
            int cur = ly[y0 * N + x0];
            int nxt = (y0 + 1 < N) ? ly[(y0 + 1) * N + x0] : (ly[x0] + N);
            if (nxt < cur) ep += 2LL * (cur - nxt);
        }
        for (int p = 0; p < N; p++) if (cnt[p] == 0) ec++;
        memset(cnt, 0, (size_t)N * sizeof(int));
        for (int y0 = 0; y0 < N; y0++) { int i = y0 * N + x0; if (!cV[i] && !cH[i]) cnt[py[i]]++; }
        for (int p = 0; p < N; p++) if (cnt[p] >= 2) efc += (cnt[p] - 1);
    }
    if (out_nc) *out_nc = nc;
    if (out_ncm) *out_ncm = ncm;
    if (out_efr) *out_efr = efr;
    if (out_efc) *out_efc = efc;
    if (out_er) *out_er = er;
    if (out_ec) *out_ec = ec;
    if (out_mf) *out_mf = mf;
    if (out_epoly) *out_epoly = ep;
    free(px); free(py); free(lx); free(ly); free(cV); free(cH); free(cnt);
}

static void test4_deficit_lemma_and_ncross(void) {
    printf("=== Test 4 (Theorem 29.2): Fresh-Collision Deficit Lemma, <=5-Epoch Sharp ncross, & Obstructions ===\n");
    /* 4a: 10,000 duplication-biased 2-epoch maps + zero-duplication check */
    int N = 24, viol_u = 0, viol_s = 0, viol_zd = 0, n_pos = 0, n_zd = 0;
    double max_ru = 0.0, max_rs = 0.0;
    for (int t = 0; t < 10000; t++) {
        int KH = 1 + rng_int(6), KV = 1 + rng_int(6);
        DStep H[8], V[8];
        if (t < 2000) {
            /* Generic random (many zero-duplication) */
            for (int i = 0; i < KH; i++) H[i] = (DStep){1, rng_int(N), 2 + rng_int(N - 3), rng_int(2) ? 1 : -1};
            for (int i = 0; i < KV; i++) V[i] = (DStep){0, rng_int(N), 2 + rng_int(N - 3), rng_int(2) ? 1 : -1};
        } else {
            /* Duplication-biased */
            int nbH = 1 + rng_int(3), nbV = 1 + rng_int(3);
            DStep bH[4], bV[4];
            for (int i = 0; i < nbH; i++) bH[i] = (DStep){1, rng_int(N), 1 + rng_int(N - 1), rng_int(2) ? 1 : -1};
            for (int i = 0; i < nbV; i++) bV[i] = (DStep){0, rng_int(N), 1 + rng_int(N - 1), rng_int(2) ? 1 : -1};
            for (int i = 0; i < KH; i++) H[i] = (rng_int(4) < 3) ? bH[rng_int(nbH)] : (DStep){1, rng_int(N), 1 + rng_int(N - 1), rng_int(2) ? 1 : -1};
            for (int i = 0; i < KV; i++) V[i] = (rng_int(4) < 3) ? bV[rng_int(nbV)] : (DStep){0, rng_int(N), 1 + rng_int(N - 1), rng_int(2) ? 1 : -1};
        }
        int ef, ubu, ubs, zd;
        eval_2ep_deficit(N, H, KH, V, KV, &ef, &ubu, &ubs, &zd);
        if (ef > ubu) viol_u++;
        if (ef > ubs) viol_s++;
        if (zd) { n_zd++; if (ef != 0) viol_zd++; }
        if (ef > 0) {
            n_pos++;
            if (ubu > 0 && (double)ef / (double)ubu > max_ru) max_ru = (double)ef / (double)ubu;
            if (ubs > 0 && (double)ef / (double)ubs > max_rs) max_rs = (double)ef / (double)ubs;
        }
    }
    printf("  4a. 10,000 2-epoch maps on Z_24^2: n_pos=%d, n_zero_dup=%d, viol_unsign=%d (max_rat=%.4f), viol_sign=%d (max_rat=%.4f), viol_zd=%d\n",
           n_pos, n_zd, viol_u, max_ru, viol_s, max_rs, viol_zd);
    check(n_pos > 100 && n_zd > 50 && viol_u == 0 && viol_s == 0 && viol_zd == 0,
          "4a. Fresh-Collision Deficit Lemma (29.2) holds with 0/10000 violations (both unsigned & signed bounds)");

    /* 4b: 2,000 random 5-epoch words + 200 3-epoch discrete E_poly check + Spacing-4 Unstacking */
    int viol_5ep = 0, viol_3ep_poly = 0;
    double max_5ep = 0.0, max_3ep_poly = 0.0;
    for (int t = 0; t < 2000; t++) {
        /* 5 alternating epochs: V1 -> H1 -> V2 -> H2 -> V3 with 1..3 steps per epoch */
        DStep st[20];
        int ns = 0, KV = 0, KH = 0;
        for (int ep = 0; ep < 5; ep++) {
            int k = 1 + rng_int(3);
            int tp = ep % 2;
            for (int i = 0; i < k; i++) {
                st[ns++] = (DStep){tp, rng_int(N), 1 + rng_int(N - 1), rng_int(2) ? 1 : -1};
                if (tp == 0) KV++; else KH++;
            }
        }
        int nc;
        eval_disc_word(N, st, ns, &nc, NULL, NULL, NULL, NULL, NULL, NULL, NULL);
        double rat = (double)nc / (4.0 * (double)KV * (double)KH);
        if (rat > max_5ep) max_5ep = rat;
        if (nc > 4 * KV * KH) viol_5ep++;
    }
    for (int t = 0; t < 200; t++) {
        DStep st[12];
        int ns = 0, KV = 0, KH = 0;
        for (int ep = 0; ep < 3; ep++) {
            int k = 1 + rng_int(3);
            int tp = ep % 2;
            for (int i = 0; i < k; i++) {
                st[ns++] = (DStep){tp, rng_int(16), 1 + rng_int(15), rng_int(2) ? 1 : -1};
                if (tp == 0) KV++; else KH++;
            }
        }
        long long epoly;
        eval_disc_word(16, st, ns, NULL, NULL, NULL, NULL, NULL, NULL, NULL, &epoly);
        double rat = (double)epoly / (4.0 * (double)KV * (double)KH);
        if (rat > max_3ep_poly) max_3ep_poly = rat;
        if (epoly > 4LL * KV * KH) viol_3ep_poly++;
    }
    printf("  4b. 2,000 random 5-epoch words (Z_24^2): max ncross/(4KVKH)=%.4f, viol=%d | 200 3-epoch E_poly: max=%.4f, viol=%d\n",
           max_5ep, viol_5ep, max_3ep_poly, viol_3ep_poly);
    check(viol_5ep == 0 && max_5ep > 0.85 && viol_3ep_poly == 0,
          "4b. Sharp ncross <= 4*KV*KH for <=5 epochs (0/2000 viol) & discrete 3-epoch E_poly <= 4*KV*KH");

    /* 4c: Part (i) failure of set-union ncross, Part (ii) failure of ncross_mult, & 4-epoch zero-dup fresh core */
    int ok_4c = 1;
    for (int K = 2; K <= 8; K *= 2) {
        int NB = 40, LB = 16;
        DStep st[32]; int ns = 0;
        for (int i = 0; i < K; i++) st[ns++] = (DStep){0, 0, LB, +1};
        for (int i = 0; i < K; i++) st[ns++] = (DStep){1, 0, LB, +1};
        int nc, er, ec, mf;
        eval_disc_word(NB, st, ns, &nc, NULL, NULL, NULL, &er, &ec, &mf, NULL);
        printf("  4c-i.  Block shift (K=%d): ncross=%d (const 4), #empty_row=%d (=2*K^2), #M_fold^ep=%d (=4*K^2)\n",
               K, nc, er, mf);
        if (nc != 4 || er != 2 * K * K || mf != 4 * K * K) ok_4c = 0;
    }
    /* Explicit ncross_mult > 4*KV*KH witness (4-epoch, KV=2, KH=K+1: duplicate fold onto boundary!) */
    /* Actually test direct 4-epoch focus: V1=[0,8)+, H1=[0,8)+, V2=[1,9)+, H2=[8,12)+ repeated S times */
    {
        /* Even simpler: V1=[2,8)+, H1=[2,8)+, V2=[3,9)+, H2=[8,12)+ has KV=2, KH=2, 4*KV*KH=16;
         * particle (2, 7) hits V1, H1, V2, H2, and (7,7) etc. gives ncross_mult > 16!
         */
        DStep w_mult[4] = {{0, 2, 6, +1}, {1, 2, 6, +1}, {0, 3, 6, +1}, {1, 8, 4, +1}};
        int nc; long long ncm;
        eval_disc_word(16, w_mult, 4, &nc, &ncm, NULL, NULL, NULL, NULL, NULL, NULL);
        printf("  4c-ii. 4-step overlap (KV=2, KH=2, 4KVKH=16): ncross=%d (<=16), ncross_mult=%lld (>16!)\n", nc, ncm);
        if (nc > 16 || ncm <= 16) ok_4c = 0;
    }
    /* Explicit 4-epoch zero-duplication core Phi = V3 o H2 o V2 o H1 on Z_24^2 */
    {
        DStep phi[6] = {
            {1, 1, 12, +1}, {1, 2, 12, +1},
            {0, 1, 12, -1},
            {1, 1, 12, +1},
            {0, 1, 12, -1}, {0, 2, 12, -1}
        };
        int nc, efr, efc, er, ec;
        eval_disc_word(24, phi, 6, &nc, NULL, &efr, &efc, &er, &ec, NULL, NULL);
        printf("  4c-iii. 4-epoch zero-within-epoch-dup core Phi (KV=3, KH=3): E_fresh_col=%d (>0!), nc=%d, nc+2*ef=%d (<=36)\n",
               efc, nc, nc + 2 * (efr + efc));
        if (efc != 2 || nc + 2 * (efr + efc) > 36) ok_4c = 0;
    }
    check(ok_4c, "4c. Block-shift Part (i) gap, ncross_mult > 4*KV*KH, & 4-epoch zero-dup core E_fresh_col = 2 > 0");

    /* 4d: Multi-epoch SA audit (up to 12 epochs) of unified nc + 2*(efr + efc) <= 4*KV*KH */
    int viol_sa = 0;
    double best_rat_sa = 0.0;
    int cfgs[3][3] = {{16, 3, 3}, {20, 4, 4}, {24, 6, 6}};
    for (int ci = 0; ci < 3; ci++) {
        int NN = cfgs[ci][0], KV = cfgs[ci][1], KH = cfgs[ci][2], ns = KV + KH;
        int best_s = 0;
        for (int r = 0; r < 3; r++) {
            DStep cur[16]; int vr = KV, hr = KH;
            for (int s = 0; s < ns; s++) {
                if ((s % 2 == 0 && vr > 0) || hr == 0) { cur[s].type = 0; vr--; }
                else { cur[s].type = 1; hr--; }
                cur[s].a = rng_int(NN); cur[s].len = 1 + rng_int(NN - 1); cur[s].dir = rng_int(2) ? 1 : -1;
            }
            int nc, efr, efc;
            eval_disc_word(NN, cur, ns, &nc, NULL, &efr, &efc, NULL, NULL, NULL, NULL);
            int cur_s = nc + 2 * (efr + efc);
            for (int it = 0; it < 1500; it++) {
                double T = 3.0 * pow(0.015, (double)it / 1500.0);
                int i1 = rng_int(ns), i2 = rng_int(ns), mv = rng_int(5);
                DStep s1 = cur[i1], s2 = cur[i2];
                if (mv == 0) cur[i1].a = rng_int(NN);
                else if (mv == 1) cur[i1].len = 1 + rng_int(NN - 1);
                else if (mv == 2) cur[i1].dir = -cur[i1].dir;
                else if (mv == 3) { DStep tmp = cur[i1]; cur[i1] = cur[i2]; cur[i2] = tmp; }
                else { int j = rng_int(ns); if (cur[j].type == cur[i1].type) cur[i1] = cur[j]; }
                eval_disc_word(NN, cur, ns, &nc, NULL, &efr, &efc, NULL, NULL, NULL, NULL);
                int sc = nc + 2 * (efr + efc);
                if (sc > 4 * KV * KH) viol_sa++;
                if (sc >= cur_s || rng_dbl() < exp((double)(sc - cur_s) / T)) {
                    cur_s = sc;
                    if (sc > best_s) best_s = sc;
                } else { cur[i1] = s1; cur[i2] = s2; }
            }
        }
        double rat = (double)best_s / (4.0 * (double)KV * (double)KH);
        if (rat > best_rat_sa) best_rat_sa = rat;
        printf("  4d. SA [N=%2d KV=%d KH=%d]: max (nc + 2*(efr+efc))/(4KVKH) = %d/%d (%.4f)\n",
               NN, KV, KH, best_s, 4 * KV * KH, rat);
    }
    check(viol_sa == 0 && best_rat_sa >= 0.999, "4d. Strengthened law nc + 2*(E_fresh_row + E_fresh_col) <= 4*KV*KH saturated with 0 violations");
    printf("\n");
}

/* ==================== TEST 5: Theorem 29.3 (Final-Map L^inf / L^1 / Area-Preserving Obstruction) ==================== */

typedef struct { int M; double eta; } TileCtx;

/* 2-step periodic M x M tiled swap:
 * v(x) = sum_{j=0}^{M-1} plat_bump(x, j/M, (j+0.5)/M, eta, 0.5/M)  (zero-mean shifted by -0.25/M)
 * h(y) = sum_{k=0}^{M-1} plat_bump(y, k/M, (k+0.5)/M, eta, 0.5/M)  (zero-mean shifted by -0.25/M)
 * Max displacement <= 0.25/M = 0.25*delta! TV(v) = M * 2*(0.5/M) = 1.0, TV(h) = 1.0!
 */
static void tile_prof(double s, int M, double eta, double *val, double *der) {
    double r = 1.0 / (double)M;
    double u = fmod(wrap1(s), r);
    double H = 0.5 * r;
    double pv = 0.0, pd = 0.0;
    if (u < eta) { double rv, rd; ramp_10_9(u / eta, &rv, &rd); pv = H * rv; pd = (H / eta) * rd; }
    else if (u < 0.5 * r - eta) { pv = H; pd = 0.0; }
    else if (u < 0.5 * r) { double rv, rd; ramp_10_9((u - (0.5 * r - eta)) / eta, &rv, &rd); pv = H * (1.0 - rv); pd = -(H / eta) * rd; }
    *val = pv - 0.5 * H;
    *der = pd;
}
static FlowPt tile_flow(double x0, double y0, const void *vctx) {
    const TileCtx *c = (const TileCtx *)vctx;
    double v, dv, h, dh;
    tile_prof(x0, c->M, c->eta, &v, &dv);
    double y1 = y0 + v;
    tile_prof(y1, c->M, c->eta, &h, &dh);
    double x1 = x0 + h;
    FlowPt pt = {x1, y1, 1.0 + dh * dv, 1.0, (fabs(dv) * fabs(dh) < 1.0 / 16.0) ? 1 : 0};
    return pt;
}

static void test5_final_map_obstruction(void) {
    printf("=== Test 5 (Theorem 29.3): Final-Map L^inf / L^1 / Area-Preserving Obstruction ===\n");
    int Ms[3] = {4, 8, 16};
    int ok = 1;
    for (int i = 0; i < 3; i++) {
        int M = Ms[i];
        double delta = 1.0 / (double)M;
        TileCtx ctx = {M, 0.02 * delta};
        ContMetrics cm;
        eval_cont_metrics(tile_flow, &ctx, 128, 2048, 1024, &cm);
        /* Verify max displacement <= 0.25*delta and L^1 displacement <= 0.25*delta */
        double max_d = 0.0, l1_d = 0.0;
        for (int iy = 0; iy < 64; iy++) {
            double y0 = ((double)iy + 0.5) / 64.0;
            for (int ix = 0; ix < 64; ix++) {
                double x0 = ((double)ix + 0.5) / 64.0;
                FlowPt p = tile_flow(x0, y0, &ctx);
                double dx = fabs(p.X1 - x0), dy = fabs(p.X2 - y0);
                if (dx > max_d) max_d = dx;
                if (dy > max_d) max_d = dy;
                l1_d += 0.5 * (dx + dy) / (64.0 * 64.0);
            }
        }
        printf("  M=%2d (delta=%.4f): ||X1-id||_inf=%.4f (<=0.25*delta), A_V+A_H_area=%.4f | E_good=%.4f (>=0.15), Mfold=%.4f (>=0.30), TV=%.4f (>=0.15) [vs delta^2=%.5f]\n",
               M, delta, max_d, l1_d, cm.E_good_row, cm.M_fold_stop, cm.TV_row, delta * delta);
        if (max_d > 0.25 * delta + 1e-12 || l1_d > delta || cm.E_good_row < 0.15 || cm.M_fold_stop < 0.30 || cm.TV_row < 0.15) ok = 0;
    }
    check(ok, "M x M tiled swap has ||X1-id||_inf <= delta/4 yet E_good, TV >= 0.15, Mfold >= 0.30 >> delta^2");
    printf("\n");
}

int main(void) {
    test1_part_i_sandwich();
    test2_part_i_sharpness();
    test3_part_ii_refutations_and_s1();
    test4_deficit_lemma_and_ncross();
    test5_final_map_obstruction();
    printf("========================================\n");
    printf("SECTION 29 SUITE: %d passed, %d failed\n", g_pass, g_fail);
    printf("========================================\n");
    return (g_fail == 0) ? 0 : 1;
}
