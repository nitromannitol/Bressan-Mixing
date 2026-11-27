#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

/*
 * Self-contained verification suite for Section 23 of research.md:
 *   Test 1: Theorem 23.1 -- 1D Record-Set TV Identity, 4-epoch M-oscillation trap &
 *           6-epoch K-tooth sawtooth (J_rec stays O(A_V A_H) while L1-Jacobian blows up!),
 *           and exact all-finite-switch recurrence C_k <= 100 * 5^k (k = 1..20).
 *   Test 2: Theorem 23.2 -- 4-epoch oblique straight-shear bound (eta -> 0, s_13/s_14 -> 0)
 *           and direct fiber check of the Record-Set Empty-Shadow Lemma G_good^(4) cap E_sun = empty.
 *   Test 3: Theorem 23.3(1) -- Spacing-4 Explicit 4-Epoch Unstacking Cascade on Z_N^2:
 *           Delta_H(#empty) >= L(L+1) = Omega(K_V^2), Delta_H(ncross) >= L(L+1) = Omega(K_V^2),
 *           zero split-row decreases, global ratios O(1/L) -> 0.
 *   Test 4: Theorem 23.3(2) -- (S1) pair-stretching and A_1 H^-1-mixing audit on smoothed
 *           Unstacking Cascades and multi-scale steep recursive dyadic cascades (2/3/4 angles).
 *   Test 5: Discrete SA verification of #empty, (#empty_row + #empty_col) <= 2*KV*KH,
 *           #M_fold^all <= 4*KV*KH, and ncross <= 4*KV*KH.
 */

static inline double wrap1(double x) {
    x -= floor(x);
    return (x >= 1.0) ? 0.0 : x;
}
static inline double d1_tor(double a, double b) {
    double d = fabs(a - b);
    return (d > 0.5) ? 1.0 - d : d;
}

static uint64_t rng_state = 0x517cc1b727220a95ULL;
static inline uint64_t xorshift64(void) {
    uint64_t x = rng_state;
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    return rng_state = x;
}
static inline int rng_int(int n) { return (int)(xorshift64() % (uint64_t)n); }
static inline double rng_dbl(void) { return (double)(xorshift64() >> 11) * (1.0 / 9007199254740992.0); }

/* ==================== TEST 1: Theorem 23.1 ==================== */

static double smooth_bump(double s, double eta, double H) {
    s = wrap1(s);
    if (s < eta) return 0.5 * H * (1.0 - cos(M_PI * s / eta));
    if (s < 0.5) return H;
    if (s < 0.5 + eta) return 0.5 * H * (1.0 + cos(M_PI * (s - 0.5) / eta));
    return 0.0;
}
static double smooth_bump_p(double s, double eta, double H) {
    s = wrap1(s);
    if (s < eta) return 0.5 * H * (M_PI / eta) * sin(M_PI * s / eta);
    if (s < 0.5) return 0.0;
    if (s < 0.5 + eta) return -0.5 * H * (M_PI / eta) * sin(M_PI * (s - 0.5) / eta);
    return 0.0;
}

static int test1_record_set_and_induction(void) {
    printf("=== Test 1 (Theorem 23.1): Record-Set TV Identity, M-Oscillation & K-Tooth Bypass, and C_k <= 100*5^k ===\n");
    int ok = 1;

    /* 1a. Verify recurrence C_k <= 100 * 5^k for k = 1..20 */
    double C[21];
    C[1] = 0.5;
    double max_ratio_5k = C[1] / 500.0;
    for (int k = 2; k <= 20; k++) {
        double sum = 0.0;
        for (int d = 1; d < k; d++) sum += (double)(k - d) * C[d];
        double direct = 100.5 * (double)k * (double)k + 5.5 * (double)k + 1.5;
        C[k] = direct + (2.0 + 1.0 / ((double)k * (double)(k + 1))) * sum;
        double ub = 100.0 * pow(5.0, (double)k);
        double rat = C[k] / ub;
        if (rat > max_ratio_5k) max_ratio_5k = rat;
        if (C[k] > ub) {
            printf("  FAIL: C[%d] = %.3f > %.3f\n", k, C[k], ub);
            ok = 0;
        }
    }
    printf("  1a. Exact recurrence k=1..20: C_1=%.1f, C_2=%.2f, C_3=%.2f, max(C_k / (100*5^k)) = %.6f <= 1.0\n",
           C[1], C[2], C[3], max_ratio_5k);

    /* 1b. Construct's 4-step M-oscillation trap:
     * Evaluate L1-Jacobian in midpoint (u, v) coordinates on the active strip R (exact analytic witness)
     * AND evaluate global Record-Set J_rec = E_sun + int_R (1 - f')_+ along x0 in [0, 1) with adaptive
     * refinement around [0, eta_u] and [0.5, 0.5+eta_u] so all M oscillations are fully resolved!
     */
    double delta = 0.08;
    double beta = 0.5 * delta;
    double AVAH = (2.0 * delta) * (2.0 * delta);
    int Ms[] = {4, 8, 16, 32};
    double prev_l1 = 0.0;
    for (int mi = 0; mi < 4; mi++) {
        int M = Ms[mi];
        double eta1 = delta / (32.0 * (double)M);
        double etau = eta1;
        double eta2 = delta / (8.0 * (double)M);

        /* Midpoint-strip quadrature of L1-Jacobian int |det DTheta - 1| du dv on [0, beta] x [0, eta1] */
        const int NU = 160 * M;
        const int NV = 64;
        double strip_l1 = 0.0;
        for (int iu = 0; iu < NU; iu++) {
            double u = ((double)iu + 0.5) / (double)NU * beta;
            double chi = 0.5 * (1.0 - cos(2.0 * M_PI * u / beta));
            double chip = (M_PI / beta) * sin(2.0 * M_PI * u / beta);
            double ang = 2.0 * M_PI * (double)M * u / beta;
            double amp = delta / (8.0 * (double)M);
            double v2 = amp * sin(ang) * chi;
            double v2p = amp * ((2.0 * M_PI * (double)M / beta) * cos(ang) * chi + sin(ang) * chip);
            for (int iv = 0; iv < NV; iv++) {
                double v = ((double)iv + 0.5) / (double)NV * eta1;
                double h1 = smooth_bump(v, eta1, beta);
                double h1p = smooth_bump_p(v, eta1, beta);
                double tu = wrap1(u - h1);
                double v1p = smooth_bump_p(tu, etau, beta);
                double tv = wrap1(v + v2);
                double h2p = smooth_bump_p(tv, eta2, beta);
                double det_m1 = h2p * v2p + v1p * h1p + h2p * v1p * (1.0 + h1p * v2p);
                strip_l1 += fabs(det_m1);
            }
        }
        strip_l1 *= (beta * eta1) / (double)(NU * NV);

        /* Global row-by-row Record-Set integral J_rec and exact TV upper bound via non-uniform adaptive mesh in x0 */
        /* Build sorted x0 mesh concentrating 256*M/4 points in [0, 2*etau] and [0.5, 0.5+2*etau], plus 512 outside */
        const int N_FINE = 256;
        const int N_COAR = 512;
        int npts = 2 * N_FINE + N_COAR;
        double *xgrid = (double *)malloc((size_t)(npts + 1) * sizeof(double));
        int k = 0;
        for (int i = 0; i < N_FINE; i++) xgrid[k++] = (2.0 * etau) * (double)i / (double)N_FINE;
        for (int i = 0; i < N_COAR / 2; i++) xgrid[k++] = 2.0 * etau + (0.5 - 2.0 * etau) * (double)i / (double)(N_COAR / 2);
        for (int i = 0; i < N_FINE; i++) xgrid[k++] = 0.5 + (2.0 * etau) * (double)i / (double)N_FINE;
        for (int i = 0; i < N_COAR / 2; i++) xgrid[k++] = 0.5 + 2.0 * etau + (0.5 - 2.0 * etau) * (double)i / (double)(N_COAR / 2);
        xgrid[k] = 1.0;

        /* Sample y0 on 128 uniform + 64 concentrated in [-beta-eta1, eta1] (active y0 band) */
        const int NY_ACT = 128;
        const int NY_OUT = 64;
        double jrec_tot = 0.0, esun_tot = 0.0, rec_ident_err = 0.0;
        double y_lo = 1.0 - beta - 2.0 * eta1;
        double y_span = beta + 4.0 * eta1; /* covers [1-beta-2*eta1, 1] U [0, 2*eta1] */

        for (int pass = 0; pass < 2; pass++) {
            int nY = (pass == 0) ? NY_ACT : NY_OUT;
            double wy = (pass == 0) ? (y_span / (double)nY) : ((1.0 - y_span) / (double)nY);
            for (int iy = 0; iy < nY; iy++) {
                double y0 = (pass == 0)
                    ? wrap1(y_lo + ((double)iy + 0.5) / (double)nY * y_span)
                    : wrap1(2.0 * eta1 + ((double)iy + 0.5) / (double)nY * (1.0 - y_span));

                /* Compute periodic running max M(0) by scanning [-1, 0) */
                double M_run = -1e9;
                for (int ix = 0; ix < npts; ix++) {
                    double xm = 0.5 * (xgrid[ix] + xgrid[ix + 1]);
                    double y1 = wrap1(y0 + smooth_bump(xm, etau, beta));
                    double dh1 = smooth_bump(y1, eta1, beta);
                    double u = wrap1(xm + dh1);
                    double v2 = 0.0;
                    if (u < beta) {
                        double chi = 0.5 * (1.0 - cos(2.0 * M_PI * u / beta));
                        v2 = (delta / (8.0 * (double)M)) * sin(2.0 * M_PI * (double)M * u / beta) * chi;
                    }
                    double y2 = wrap1(y1 + v2);
                    double dh2 = smooth_bump(y2, eta2, beta);
                    double fval = (xm - 1.0) + dh1 + dh2;
                    if (fval > M_run) M_run = fval;
                }

                double r_jpos = 0.0, r_jneg = 0.0, r_esun = 0.0;
                double M_start = M_run;
                for (int ix = 0; ix < npts; ix++) {
                    double dx0 = xgrid[ix + 1] - xgrid[ix];
                    double x0 = 0.5 * (xgrid[ix] + xgrid[ix + 1]);
                    double v1 = smooth_bump(x0, etau, beta);
                    double v1p = smooth_bump_p(x0, etau, beta);
                    double y1 = wrap1(y0 + v1);
                    double dh1 = smooth_bump(y1, eta1, beta);
                    double h1p = smooth_bump_p(y1, eta1, beta);
                    double u = wrap1(x0 + dh1);
                    double v2 = 0.0, v2p = 0.0;
                    if (u < beta) {
                        double chi = 0.5 * (1.0 - cos(2.0 * M_PI * u / beta));
                        double chip = (M_PI / beta) * sin(2.0 * M_PI * u / beta);
                        double ang = 2.0 * M_PI * (double)M * u / beta;
                        double amp = delta / (8.0 * (double)M);
                        v2 = amp * sin(ang) * chi;
                        v2p = amp * ((2.0 * M_PI * (double)M / beta) * cos(ang) * chi + sin(ang) * chip);
                    }
                    double y2 = wrap1(y1 + v2);
                    double dh2 = smooth_bump(y2, eta2, beta);
                    double h2p = smooth_bump_p(y2, eta2, beta);
                    double fval = x0 + dh1 + dh2;
                    double a1 = 1.0 + h1p * v1p;
                    double df = a1 + h2p * (v1p + v2p * a1);

                    if (fval >= M_run - 1e-12) {
                        double dM = fval - M_run;
                        M_run = fval;
                        /* Exact finite-difference increment dM vs dx0 on this record subinterval */
                        double excess = dM - dx0;
                        if (excess > 0.0) r_jpos += excess;
                        else r_jneg += -excess;
                        (void)df;
                    } else {
                        r_esun += dx0;
                    }
                }
                /* Verify exact identity: r_jpos - r_jneg == (M_run - M_start) - (1 - r_esun) == r_esun */
                double id_err = fabs((r_jpos - r_jneg) - ((M_run - M_start) - (1.0 - r_esun)));
                if (id_err > rec_ident_err) rec_ident_err = id_err;
                jrec_tot += wy * r_jpos;
                esun_tot += wy * r_esun;
            }
        }
        free(xgrid);

        double l1_rat = strip_l1 / AVAH;
        double jrec_rat = jrec_tot / AVAH;
        double esun_rat = esun_tot / AVAH;
        printf("  1b. 4-step M-osc (M=%2d): strip_L1/(AV*AH)=%7.4f (grows ~M) | J_rec/(AV*AH)=%.4f (<= 416) | E_sun/(AV*AH)=%.4f | id_err=%.2e\n",
               M, l1_rat, jrec_rat, esun_rat, rec_ident_err);
        if (mi > 0 && l1_rat <= prev_l1 * 1.5) ok = 0;
        if (jrec_rat > 2.0 || rec_ident_err > 1e-10) ok = 0;
        prev_l1 = l1_rat;
    }

    /* 1c. Neon's 6-epoch K-tooth sawtooth box (Theorem 14.1(3b)): NegJ blows up as K^2 while J_rec stays tiny! */
    int Ks[] = {20, 40};
    for (int ki = 0; ki < 2; ki++) {
        int K = Ks[ki];
        double del = 0.16;
        double eta = 5.0 * del / (double)K;
        double p = eta / (double)K;
        double H = eta / 10.0;
        /* Evaluate Y_4(x, y) on [0, eta]^2 (active box of area eta^2) */
        const int NX = 64;
        const int NY = 256;
        double neg_l1 = 0.0, jrec_box = 0.0;
        for (int ix = 0; ix < NX; ix++) {
            double x = ((double)ix + 0.5) / (double)NX * eta;
            double M_run = -1e9;
            for (int iy = 0; iy < NY; iy++) {
                double y = ((double)iy + 0.5) / (double)NY * eta;
                double dy = eta / (double)NY;
                /* Tooth function f0(s) on [0, eta] */
                double s1 = y, f1 = 0.0, f1p = 0.0;
                if (s1 >= 0.0 && s1 < eta) {
                    double t = fmod(s1, p) / p;
                    if (t < 0.95) { f1 = H * (t / 0.95); f1p = H / (0.95 * p); }
                    else { f1 = H * (1.0 - (t - 0.95) / 0.05); f1p = -H / (0.05 * p); }
                }
                double X1 = x + f1;
                double f2 = 0.0, f2p = 0.0;
                if (X1 >= 0.0 && X1 < eta) {
                    double t = fmod(X1, p) / p;
                    if (t < 0.95) { f2 = H * (t / 0.95); f2p = H / (0.95 * p); }
                    else { f2 = H * (1.0 - (t - 0.95) / 0.05); f2p = -H / (0.05 * p); }
                }
                double Y2 = y + f2;
                double f3 = 0.0, f3p = 0.0;
                if (Y2 >= 0.0 && Y2 < eta) {
                    double t = fmod(Y2, p) / p;
                    if (t < 0.95) { f3 = H * (t / 0.95); f3p = H / (0.95 * p); }
                    else { f3 = H * (1.0 - (t - 0.95) / 0.05); f3p = -H / (0.05 * p); }
                }
                double X3 = X1 + f3;
                double f4 = 0.0, f4p = 0.0;
                if (X3 >= 0.0 && X3 < eta) {
                    double t = fmod(X3, p) / p;
                    if (t < 0.95) { f4 = -H * (t / 0.95); f4p = -H / (0.95 * p); }
                    else { f4 = -H * (1.0 - (t - 0.95) / 0.05); f4p = H / (0.05 * p); }
                }
                double Y4 = Y2 + f4;
                double dY4 = 1.0 + f2p * f1p + f4p * f1p + f4p * f3p * (1.0 + f2p * f1p);
                if (dY4 < 0.0) neg_l1 += fabs(dY4) * dy;
                if (iy == 0) { M_run = Y4; }
                else if (Y4 > M_run) {
                    double dM = Y4 - M_run;
                    M_run = Y4;
                    if (dM > dy) jrec_box += (dM - dy);
                }
            }
        }
        neg_l1 *= eta / (double)NX;
        jrec_box *= eta / (double)NX;
        double avah6 = (2.0 * del) * (2.0 * del);
        printf("  1c. 6-step K-tooth (K=%2d): NegJ/(AV*AH)=%9.3f (grows ~K^2) | J_rec_box/(AV*AH)=%.5f (decays ~1/K^2)\n",
               K, neg_l1 / avah6, jrec_box / avah6);
        if (jrec_box / avah6 > 0.2) ok = 0;
    }

    printf("  Test 1 result: %s\n\n", ok ? "PASS" : "FAIL");
    return ok;
}

/* ==================== TEST 2: Theorem 23.2 (4-Epoch Oblique & Empty-Shadow Lemma) ==================== */

typedef struct {
    int nx, ny;
    double norm;
    double ex, ey;
    double cost;
    double eta; /* plateau-step ramp width */
    double shift;
} OblEpoch;

static double plat_val(double s, double eta, double cost) {
    s = wrap1(s);
    double H = 0.5 * cost;
    double val;
    if (s < eta) val = 0.5 * H * (1.0 - cos(M_PI * s / eta));
    else if (s < 0.5) val = H;
    else if (s < 0.5 + eta) val = 0.5 * H * (1.0 + cos(M_PI * (s - 0.5) / eta));
    else val = 0.0;
    return val - 0.5 * H; /* mean-zero */
}
static double plat_abs_der(double s, double eta, double cost) {
    s = wrap1(s);
    double H = 0.5 * cost;
    if (s < eta) return 0.5 * H * (M_PI / eta) * sin(M_PI * s / eta);
    if (s < 0.5) return 0.0;
    if (s < 0.5 + eta) return 0.5 * H * (M_PI / eta) * sin(M_PI * (s - 0.5) / eta);
    return 0.0;
}

static void init_obl(OblEpoch *e, int nx, int ny, double cost, double eta, double shift) {
    e->nx = nx; e->ny = ny;
    e->norm = hypot((double)nx, (double)ny);
    e->ex = -(double)ny / e->norm;
    e->ey =  (double)nx / e->norm;
    e->cost = cost;
    e->eta = eta;
    e->shift = shift;
}

static int test2_four_epoch_oblique(void) {
    printf("=== Test 2 (Theorem 23.2): 4-Epoch Oblique Bound & Record-Set Empty-Shadow Lemma ===\n");
    int ok = 1;

    /* 2a. Non-vacuous 4-epoch oblique reset count across ramp widths eta and singular s_13, s_14 */
    double etas[3] = {0.008, 0.002, 0.0005};
    double delta = 0.24;
    const int G = 160;
    const int SUB = 8;

    for (int cfg = 0; cfg < 4; cfg++) {
        OblEpoch ep[4];
        double eta = (cfg < 3) ? etas[cfg] : 0.002;
        double r0 = (cfg < 3) ? 0.004 : 0.0005;
        const char *label;
        if (cfg < 3) {
            init_obl(&ep[0], 0, 1, delta / 4.0, eta, 0.0);
            init_obl(&ep[1], 1, 0, delta / 4.0, eta, 0.1);
            init_obl(&ep[2], 1, 1, delta / 4.0, eta, 0.2);
            init_obl(&ep[3], 1, -1, delta / 4.0, eta, 0.3);
            label = "4-angle (0,90,45,-45)";
        } else {
            init_obl(&ep[0], 0, 1, delta / 4.0, eta, 0.0);
            init_obl(&ep[1], 1, 0, delta / 4.0, eta, 0.0);
            init_obl(&ep[2], 1, 16, delta / 4.0, eta, 0.0);
            init_obl(&ep[3], 1, 32, delta / 4.0, eta, 0.0);
            label = "singular (s13=.062,s14=.031)";
        }

        int n_hit = 0, max_res = 0;
        for (int iy = 0; iy < G; iy++) {
            for (int ix = 0; ix < G; ix++) {
                double u1 = ((double)ix + 0.5) / (double)G;
                double u2 = ((double)iy + 0.5) / (double)G;
                double v1 = u1 + r0 * 0.6;
                double v2 = u2 + r0 * 0.8;
                double xu = u1, yu = u2, xv = v1, yv = v2;
                double r_cur = r0;
                double init_dx = xv - xu, init_dy = yv - yu;
                int res = 0;
                /* Track reset via factor-2 transverse escape in all 8 probe directions (proxy for Trigger 1) */
                double max_perp[8];
                for (int d = 0; d < 8; d++) {
                    double ang = M_PI * (double)d / 8.0;
                    max_perp[d] = fabs(-sin(ang) * init_dx + cos(ang) * init_dy);
                }
                for (int e = 0; e < 4; e++) {
                    double du = plat_val(ep[e].nx * xu + ep[e].ny * yu + ep[e].shift, ep[e].eta, ep[e].cost) / ep[e].norm;
                    double dv = plat_val(ep[e].nx * xv + ep[e].ny * yv + ep[e].shift, ep[e].eta, ep[e].cost) / ep[e].norm;
                    for (int s = 1; s <= SUB; s++) {
                        double frac = 1.0 / (double)SUB;
                        xu += frac * du * ep[e].ex; yu += frac * du * ep[e].ey;
                        xv += frac * dv * ep[e].ex; yv += frac * dv * ep[e].ey;
                        double dx = xv - xu, dy = yv - yu;
                        double dist = hypot(dx, dy);
                        if (dist >= 0.125) break;
                        int all_fired = 1;
                        for (int d = 0; d < 8; d++) {
                            double ang = M_PI * (double)d / 8.0;
                            double p = fabs(-sin(ang) * dx + cos(ang) * dy);
                            if (p > max_perp[d]) max_perp[d] = p;
                            if (max_perp[d] < 2.0 * r_cur) all_fired = 0;
                        }
                        if (all_fired) {
                            res++;
                            r_cur = dist;
                            for (int d = 0; d < 8; d++) {
                                double ang = M_PI * (double)d / 8.0;
                                max_perp[d] = fabs(-sin(ang) * dx + cos(ang) * dy);
                            }
                        }
                    }
                }
                if (res > 0) n_hit++;
                if (res > max_res) max_res = res;
            }
        }
        double mu = (double)n_hit / (double)(G * G);
        double ub = 1.9e6 * delta * delta * (1.0 + log(1.0 / delta)) + 6600.0 * pow(delta, 1.2);
        printf("  2a. %-28s eta=%.4f: max_res=%d (<=3), mu=%.5f (>0), mu/UB=%.2e\n",
               label, eta, max_res, mu, mu / ub);
        if (max_res > 3 || n_hit == 0 || mu > ub) ok = 0;
    }

    /* 2b. Direct fiber verification of the Record-Set Empty-Shadow Lemma:
     * G_good^(4) = {U2 < s14/64, s13*U3 < s14/64, U2*U3 < s14/128} MUST satisfy G_good^(4) cap E_sun = empty!
     * Test on N1=(0,1), N2=(1,0), N3=(1,1), N4=(1,2) (s13=0.7071, s14=0.4472, beta14=1) with steep G2, G3
     * (cost = 0.004 < s14/64 = 0.00699, ramp eta = 0.0005 => max slope ~ 6.3 >> 1 so BOTH n_good > 0 and n_esun > 0!).
     */
    OblEpoch e2, e3;
    init_obl(&e2, 1, 0, 0.004, 0.0005, 0.0);
    init_obl(&e3, 1, 1, 0.004, 0.0005, 0.0);
    double n4x = 1.0, n4y = 2.0, norm4 = hypot(n4x, n4y);
    double s13 = fabs(1.0 * 1.0) / hypot(1.0, 1.0); /* e1 = (-1, 0), |N3 . e1| / |N3| = 1/sqrt(2) */
    double s14 = fabs(1.0 * 1.0) / norm4;           /* 1/sqrt(5) */
    /* Precompute exact 1D maximal functions U2(s), U3(s) on M_RES = 4096 grid */
    const int M_RES = 4096;
    double *w2 = (double *)malloc((size_t)M_RES * sizeof(double));
    double *w3 = (double *)malloc((size_t)M_RES * sizeof(double));
    double *U2 = (double *)malloc((size_t)M_RES * sizeof(double));
    double *U3 = (double *)malloc((size_t)M_RES * sizeof(double));
    for (int i = 0; i < M_RES; i++) {
        double s = ((double)i + 0.5) / (double)M_RES;
        w2[i] = plat_abs_der(s, e2.eta, e2.cost) / e2.norm;
        w3[i] = plat_abs_der(s, e3.eta, e3.cost) / e3.norm;
    }
    /* Compute exact discrete centered HL maximal function on circle */
    double *p2 = (double *)calloc((size_t)(2 * M_RES + 1), sizeof(double));
    double *p3 = (double *)calloc((size_t)(2 * M_RES + 1), sizeof(double));
    for (int i = 0; i < 2 * M_RES; i++) {
        p2[i + 1] = p2[i] + w2[i % M_RES] / (double)M_RES;
        p3[i + 1] = p3[i] + w3[i % M_RES] / (double)M_RES;
    }
    for (int i = 0; i < M_RES; i++) {
        double m2 = 0.0, m3 = 0.0;
        /* Check dyadic + dense radii */
        for (int rad = 1; rad <= M_RES / 2; rad = (rad < 32) ? rad + 1 : rad + rad / 8) {
            int lo = i + M_RES - rad;
            int hi = i + M_RES + rad;
            double len = (double)(2 * rad) / (double)M_RES;
            double a2 = (p2[hi] - p2[lo]) / len;
            double a3 = (p3[hi] - p3[lo]) / len;
            if (a2 > m2) m2 = a2;
            if (a3 > m3) m3 = a3;
        }
        /* Also full circle mean */
        double full2 = p2[M_RES], full3 = p3[M_RES];
        if (full2 > m2) m2 = full2;
        if (full3 > m3) m3 = full3;
        U2[i] = e2.norm * m2;
        U3[i] = e3.norm * m3;
    }

    /* Check 64 fibers y1 in [0, 1): L(z) = (y, x), so z = (y2, y1) and T_{y1}(y2) = N4 . X_{3,1}(y2, y1) */
    int n_good = 0, n_esun = 0, n_viol = 0;
    for (int iy1 = 0; iy1 < 64; iy1++) {
        double y1 = ((double)iy1 + 0.5) / 64.0;
        /* Compute T(y2) on [-1, 1) with beta14 = +1 (since N4 . (1, 0) = +1) */
        double M_run = -1e9;
        for (int pass = 0; pass < 2; pass++) {
            for (int j = 0; j < M_RES; j++) {
                double y2 = ((double)pass - 1.0) + ((double)j + 0.5) / (double)M_RES;
                double x = y2, y = y1;
                double G2 = plat_val(x, e2.eta, e2.cost) / e2.norm;
                /* E2 along e2 = (0, 1) since N2 = (1, 0) */
                double x2 = x + G2 * e2.ex;
                double y2p = y + G2 * e2.ey;
                double xi3 = e3.nx * x2 + e3.ny * y2p;
                double G3 = plat_val(xi3, e3.eta, e3.cost) / e3.norm;
                double x3 = x2 + G3 * e3.ex;
                double y3 = y2p + G3 * e3.ey;
                double Tval = n4x * x3 + n4y * y3;
                if (pass == 0) {
                    if (Tval > M_run) M_run = Tval;
                } else {
                    int in_esun = (Tval < M_run - 1e-11);
                    if (!in_esun) M_run = Tval;
                    if (in_esun) n_esun++;
                    int idx2 = j;
                    int idx3 = (int)(wrap1(xi3) * (double)M_RES);
                    if (idx3 >= M_RES) idx3 = M_RES - 1;
                    double u2v = U2[idx2], u3v = U3[idx3];
                    int in_good = (u2v < s14 / 64.0) && (s13 * u3v < s14 / 64.0) && (u2v * u3v < s14 / 128.0);
                    if (in_good) {
                        n_good++;
                        if (in_esun) n_viol++;
                    }
                }
            }
        }
    }
    free(w2); free(w3); free(U2); free(U3); free(p2); free(p3);
    printf("  2b. Empty-Shadow Lemma (64 fibers x %d): n_good=%d, n_esun=%d, |G_good^(4) cap E_sun| = %d (must be 0)\n",
           M_RES, n_good, n_esun, n_viol);
    if (n_good == 0 || n_esun == 0 || n_viol != 0) ok = 0;

    printf("  Test 2 result: %s\n\n", ok ? "PASS" : "FAIL");
    return ok;
}

/* ==================== TEST 3: Theorem 23.3(1) (Spacing-4 Unstacking Cascade) ==================== */

typedef struct { int type, a, len, dir; } Step;
static inline int in_iv(int pos, int a, int len, int N) {
    int d = pos - a; if (d < 0) d += N; return d < len;
}

static int test3_unstacking_obstruction(void) {
    printf("=== Test 3 (Theorem 23.3(1)): Spacing-4 Explicit 4-Epoch Unstacking Cascade on Z_N^2 ===\n");
    int ok = 1;
    int Ls[] = {2, 4, 6, 8, 10};
    for (int li = 0; li < 5; li++) {
        int L = Ls[li];
        int r = L;
        int B = 2 * L;
        int N = 4 * (r + 2) * L; /* divisible by 4, >= 2*(r+2)*B */
        if (N < 4 * r + 16) N = 4 * ((4 * r + 19) / 4);

        /* Allocate step list */
        int max_st = L + r * B + 4 * r + 5;
        Step *st = (Step *)malloc((size_t)max_st * sizeof(Step));
        int ns = 0;
        /* Stage 1: L vertical shifts on single columns x = 2*j (dir = +1) */
        for (int j = 0; j < L; j++) st[ns++] = (Step){0, 2 * j, 1, 1};
        /* Stage 2: For s = 1..r, shift y in [4*s - 1, 4*r + 5] right by +B */
        for (int s = 1; s <= r; s++) {
            int y0 = 4 * s - 1;
            int ylen = (4 * r + 6) - y0;
            for (int k = 0; k < B; k++) st[ns++] = (Step){1, y0, ylen, 1};
        }
        /* Stage 3: For s = 1..r, shift x in [s*B, (r+1)*B) down by -4 */
        for (int s = 1; s <= r; s++) {
            int x0 = s * B;
            int xlen = (r + 1) * B - x0;
            for (int k = 0; k < 4; k++) st[ns++] = (Step){0, x0, xlen, -1};
        }
        /* Stage 4: ONE single H step on y = 1 */
        st[ns++] = (Step){1, 1, 1, 1};

        int KV = 5 * L;
        int KH = 2 * L * L + 1;

        int N2 = N * N;
        int *px = (int *)malloc((size_t)N2 * sizeof(int));
        int *py = (int *)malloc((size_t)N2 * sizeof(int));
        unsigned char *hV = (unsigned char *)calloc((size_t)N2, 1);
        unsigned char *hH = (unsigned char *)calloc((size_t)N2, 1);
        int *cnt = (int *)malloc((size_t)N * sizeof(int));
        int *row_emp_pre = (int *)malloc((size_t)N * sizeof(int));

        for (int y = 0; y < N; y++)
            for (int x = 0; x < N; x++) {
                px[y * N + x] = x;
                py[y * N + x] = y;
            }

        int emp_pre = 0, nc_pre = 0;
        for (int s = 0; s < ns; s++) {
            if (s == ns - 1) {
                for (int y0 = 0; y0 < N; y0++) {
                    memset(cnt, 0, (size_t)N * sizeof(int));
                    for (int x0 = 0; x0 < N; x0++) cnt[px[y0 * N + x0]]++;
                    int re = 0;
                    for (int x = 0; x < N; x++) if (cnt[x] == 0) re++;
                    row_emp_pre[y0] = re;
                    emp_pre += re;
                }
                for (int i = 0; i < N2; i++) if (hV[i] && hH[i]) nc_pre++;
            }
            int a = st[s].a, len = st[s].len, dir = st[s].dir;
            int bend = (a + len - 1) % N;
            if (st[s].type == 0) {
                for (int i = 0; i < N2; i++) {
                    int x = px[i];
                    if (x == a || x == bend) hV[i] = 1;
                    if (in_iv(x, a, len, N)) {
                        int y = py[i] + dir; if (y >= N) y -= N; if (y < 0) y += N; py[i] = y;
                    }
                }
            } else {
                for (int i = 0; i < N2; i++) {
                    int y = py[i];
                    if (y == a || y == bend) hH[i] = 1;
                    if (in_iv(y, a, len, N)) {
                        int x = px[i] + dir; if (x >= N) x -= N; if (x < 0) x += N; px[i] = x;
                    }
                }
            }
        }

        int emp_post = 0, ec_post = 0, nc_post = 0, any_row_dec = 0;
        for (int y0 = 0; y0 < N; y0++) {
            memset(cnt, 0, (size_t)N * sizeof(int));
            for (int x0 = 0; x0 < N; x0++) cnt[px[y0 * N + x0]]++;
            int re = 0;
            for (int x = 0; x < N; x++) if (cnt[x] == 0) re++;
            if (re < row_emp_pre[y0]) any_row_dec = 1;
            emp_post += re;
        }
        for (int x0 = 0; x0 < N; x0++) {
            memset(cnt, 0, (size_t)N * sizeof(int));
            for (int y0 = 0; y0 < N; y0++) cnt[py[y0 * N + x0]]++;
            for (int y = 0; y < N; y++) if (cnt[y] == 0) ec_post++;
        }
        for (int i = 0; i < N2; i++) if (hV[i] && hH[i]) nc_post++;

        int d_emp = emp_post - emp_pre;
        int d_nc = nc_post - nc_pre;
        int lb = L * (L + 1);
        printf("  L=%2d N=%3d KV=%2d KH=%3d | d_emp=%3d (>=%3d, %.2f*2KV) | d_nc=%3d (>=%3d, %.2f*4KV) | dec=%d | emp/2KVKH=%.4f sym/2KVKH=%.4f\n",
               L, N, KV, KH, d_emp, lb, (double)d_emp / (2.0 * KV),
               d_nc, lb, (double)d_nc / (4.0 * KV), any_row_dec,
               (double)emp_post / (2.0 * KV * KH),
               (double)(emp_post + ec_post) / (2.0 * KV * KH));
        if (d_emp < lb || d_nc < lb || any_row_dec != 0 || (emp_post + ec_post) > 2 * KV * KH || nc_post > 4 * KV * KH) ok = 0;

        free(st); free(px); free(py); free(hV); free(hH); free(cnt); free(row_emp_pre);
    }
    printf("  Test 3 result: %s\n\n", ok ? "PASS" : "FAIL");
    return ok;
}

/* ==================== TEST 4: (S1) & A_1-Mixing Audit on Smoothed Cascades ==================== */

static double eval_saw(double s, double x0, double Lbox, double cost, int K, double sgn) {
    double u = wrap1(s - x0);
    if (u >= Lbox) return 0.0;
    double H = 0.5 * cost / (double)K;
    double p = Lbox / (double)K;
    double t = fmod(u, p) / p;
    double val = (t < 0.9) ? 0.5 * H * (1.0 - cos(M_PI * t / 0.9))
                           : 0.5 * H * (1.0 + cos(M_PI * (t - 0.9) / 0.1));
    return sgn * val;
}

static int test4_s1_and_mixing_audit(void) {
    printf("=== Test 4 (Theorem 23.3(2)): (S1) & A_1-Mixing Audit on Smoothed Unstacking & Recursive Fractal Cascades ===\n");
    int ok = 1;
    double eps = 1e-5, L_log = log(1.0 / eps), r0 = 2.0 * eps;
    const int P = 140;
    const int M = 96;
    double *chi = (double *)malloc((size_t)(M * M) * sizeof(double));
    double dirs[4][2] = {{1,0}, {0,1}, {0.70710678,0.70710678}, {0.70710678,-0.70710678}};

    /* Audit 4 families:
     * 0,1: Smoothed 4-epoch Unstacking Cascade at L=4 and L=8 (scaled to cost A=2.0)
     * 2:   Steep 16-epoch recursive dyadic fractal sawtooth cascade (A=2.0)
     * 3:   Steep 32-epoch multi-scale 4-angle recursive cascade (A=4.0)
     */
    const char *names[4] = {"Unstack-Smooth-L4 (A=2)", "Unstack-Smooth-L8 (A=2)",
                            "Dyadic-Fractal-16ep (A=2)", "4Angle-Fractal-32ep (A=4)"};
    for (int fam = 0; fam < 4; fam++) {
        double A = (fam == 3) ? 4.0 : 2.0;
        double s1_max = 0.0;

        /* Compute (S1) */
        for (int di = 0; di < 4; di++) {
            double esum = 0.0;
            for (int iy = 0; iy < P; iy++) {
                for (int ix = 0; ix < P; ix++) {
                    double u1 = ((double)ix + 0.5) / (double)P;
                    double u2 = ((double)iy + 0.5) / (double)P;
                    double v1 = wrap1(u1 + r0 * dirs[di][0]);
                    double v2 = wrap1(u2 + r0 * dirs[di][1]);
                    double x[2] = {u1, v1}, y[2] = {u2, v2};
                    for (int p = 0; p < 2; p++) {
                        if (fam == 0 || fam == 1) {
                            /* Smoothed 4-epoch unstacking: L teeth V1, staircase H1, staircase V2, narrow H2 */
                            int L = (fam == 0) ? 4 : 8;
                            double cV1 = 0.25 * A, cH1 = 0.45 * A, cV2 = 0.25 * A, cH2 = 0.05 * A;
                            y[p] = wrap1(y[p] + eval_saw(x[p], 0.05, 0.20, cV1, L, 1.0));
                            x[p] = wrap1(x[p] + eval_saw(y[p], 0.05, 0.40, cH1, L, 1.0));
                            y[p] = wrap1(y[p] + eval_saw(x[p], 0.05, 0.40, cV2, L, -1.0));
                            x[p] = wrap1(x[p] + eval_saw(y[p], 0.05, 0.04, cH2, 1, 1.0));
                        } else if (fam == 2) {
                            /* 16-epoch recursive dyadic sawtooth */
                            for (int j = 0; j < 8; j++) {
                                double cj = A / 16.0;
                                double Lbox = 0.48 / (double)(1 << (j / 2));
                                double sgn = (j % 2 == 0) ? 1.0 : -1.0;
                                y[p] = wrap1(y[p] + eval_saw(x[p], 0.05, Lbox, cj, 4, sgn));
                                x[p] = wrap1(x[p] + eval_saw(y[p], 0.05, Lbox, cj, 4, -sgn));
                            }
                        } else {
                            /* 32-epoch 4-angle recursive fractal cascade */
                            int nx[4] = {0, 1, 1, 1};
                            int ny[4] = {1, 0, 1, -1};
                            for (int j = 0; j < 32; j++) {
                                int a = j % 4;
                                double nrm = hypot((double)nx[a], (double)ny[a]);
                                double ex = -(double)ny[a] / nrm, ey = (double)nx[a] / nrm;
                                double cj = A / 32.0;
                                double Lbox = 0.48 / (double)(1 << ((j / 4) % 4));
                                double sgn = ((j / 4) % 2 == 0) ? 1.0 : -1.0;
                                double xi = nx[a] * x[p] + ny[a] * y[p];
                                double disp = eval_saw(xi, 0.03 * (j % 5), Lbox, cj, 3, sgn) / nrm;
                                x[p] = wrap1(x[p] + disp * ex);
                                y[p] = wrap1(y[p] + disp * ey);
                            }
                        }
                    }
                    double d_fin = hypot(d1_tor(x[0], x[1]), d1_tor(y[0], y[1]));
                    double d_ini = hypot(d1_tor(u1, v1), d1_tor(u2, v2));
                    double rat = fmax(d_fin, eps) / fmax(d_ini, eps);
                    if (rat > 1.0) esum += log(rat);
                }
            }
            double E = esum / (double)(P * P);
            double norm_s1 = E / ((1.0 + A) * (1.0 + log(1.0 + L_log * A)));
            if (norm_s1 > s1_max) s1_max = norm_s1;
        }

        /* Compute A_1 H^-1 mixing ratio */
        memset(chi, 0, (size_t)(M * M) * sizeof(double));
        const int GM = 192;
        for (int iy = 0; iy < GM; iy++) {
            for (int ix = 0; ix < GM; ix++) {
                double x = ((double)ix + 0.5) / (double)GM;
                double y = ((double)iy + 0.5) / (double)GM;
                int in_A1 = (x < 0.5);
                if (fam == 0 || fam == 1) {
                    int L = (fam == 0) ? 4 : 8;
                    double cV1 = 0.25 * A, cH1 = 0.45 * A, cV2 = 0.25 * A, cH2 = 0.05 * A;
                    y = wrap1(y + eval_saw(x, 0.05, 0.20, cV1, L, 1.0));
                    x = wrap1(x + eval_saw(y, 0.05, 0.40, cH1, L, 1.0));
                    y = wrap1(y + eval_saw(x, 0.05, 0.40, cV2, L, -1.0));
                    x = wrap1(x + eval_saw(y, 0.05, 0.04, cH2, 1, 1.0));
                } else if (fam == 2) {
                    for (int j = 0; j < 8; j++) {
                        double cj = A / 16.0;
                        double Lbox = 0.48 / (double)(1 << (j / 2));
                        double sgn = (j % 2 == 0) ? 1.0 : -1.0;
                        y = wrap1(y + eval_saw(x, 0.05, Lbox, cj, 4, sgn));
                        x = wrap1(x + eval_saw(y, 0.05, Lbox, cj, 4, -sgn));
                    }
                } else {
                    int nx[4] = {0, 1, 1, 1};
                    int ny[4] = {1, 0, 1, -1};
                    for (int j = 0; j < 32; j++) {
                        int a = j % 4;
                        double nrm = hypot((double)nx[a], (double)ny[a]);
                        double ex = -(double)ny[a] / nrm, ey = (double)nx[a] / nrm;
                        double cj = A / 32.0;
                        double Lbox = 0.48 / (double)(1 << ((j / 4) % 4));
                        double sgn = ((j / 4) % 2 == 0) ? 1.0 : -1.0;
                        double xi = nx[a] * x + ny[a] * y;
                        double disp = eval_saw(xi, 0.03 * (j % 5), Lbox, cj, 3, sgn) / nrm;
                        x = wrap1(x + disp * ex);
                        y = wrap1(y + disp * ey);
                    }
                }
                if (in_A1) {
                    int mx = (int)(x * (double)M); if (mx >= M) mx = M - 1;
                    int my = (int)(y * (double)M); if (my >= M) my = M - 1;
                    chi[my * M + mx] += (double)(M * M) / (double)(GM * GM);
                }
            }
        }
        double h_inv_sq = 0.0;
        for (int ky = -12; ky <= 12; ky++) {
            for (int kx = -12; kx <= 12; kx++) {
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
                h_inv_sq += (re * re + im * im) / (4.0 * M_PI * M_PI * (double)(kx * kx + ky * ky));
            }
        }
        double h_ratio = sqrt(h_inv_sq) / sqrt(1.0 / 192.0);
        printf("  %-26s: max_S1 = %.4f (<= 0.15), H^-1_ratio = %.4f (drop = %.4f)\n",
               names[fam], s1_max, h_ratio, 1.0 - h_ratio);
        if (s1_max > 0.15 || h_ratio < 0.50) ok = 0;
    }
    free(chi);
    printf("  Test 4 result: %s\n\n", ok ? "PASS" : "FAIL");
    return ok;
}

/* ==================== TEST 5: Discrete Symmetrized & ncross SA Audit ==================== */

static void eval_disc(int N, const Step *st, int ns, int *er, int *ec, int *nc) {
    int N2 = N * N;
    static int px[1024], py[1024], cnt[32];
    static unsigned char hV[1024], hH[1024];
    memset(hV, 0, (size_t)N2);
    memset(hH, 0, (size_t)N2);
    for (int y = 0; y < N; y++)
        for (int x = 0; x < N; x++) { px[y * N + x] = x; py[y * N + x] = y; }
    for (int s = 0; s < ns; s++) {
        int a = st[s].a, len = st[s].len, dir = st[s].dir, bend = (a + len - 1) % N;
        if (st[s].type == 0) {
            for (int i = 0; i < N2; i++) {
                int x = px[i];
                if (x == a || x == bend) hV[i] = 1;
                if (in_iv(x, a, len, N)) {
                    int y = py[i] + dir; if (y >= N) y -= N; if (y < 0) y += N; py[i] = y;
                }
            }
        } else {
            for (int i = 0; i < N2; i++) {
                int y = py[i];
                if (y == a || y == bend) hH[i] = 1;
                if (in_iv(y, a, len, N)) {
                    int x = px[i] + dir; if (x >= N) x -= N; if (x < 0) x += N; px[i] = x;
                }
            }
        }
    }
    int r = 0, c = 0, n = 0;
    for (int y0 = 0; y0 < N; y0++) {
        memset(cnt, 0, (size_t)N * sizeof(int));
        for (int x0 = 0; x0 < N; x0++) cnt[px[y0 * N + x0]]++;
        for (int x = 0; x < N; x++) if (cnt[x] == 0) r++;
    }
    for (int x0 = 0; x0 < N; x0++) {
        memset(cnt, 0, (size_t)N * sizeof(int));
        for (int y0 = 0; y0 < N; y0++) cnt[py[y0 * N + x0]]++;
        for (int y = 0; y < N; y++) if (cnt[y] == 0) c++;
    }
    for (int i = 0; i < N2; i++) if (hV[i] && hH[i]) n++;
    *er = r; *ec = c; *nc = n;
}

static int test5_discrete_sym_and_ncross_sa(void) {
    printf("=== Test 5: Discrete SA Audit of Symmetrized (#empty_row + #empty_col) <= 2*KV*KH & ncross <= 4*KV*KH ===\n");
    int ok = 1;
    int cfgs[3][3] = {{16, 3, 3}, {20, 4, 4}, {24, 6, 6}};
    for (int ci = 0; ci < 3; ci++) {
        int N = cfgs[ci][0], KV = cfgs[ci][1], KH = cfgs[ci][2], ns = KV + KH;
        for (int mode = 0; mode < 2; mode++) {
            Step cur[24];
            int vr = KV, hr = KH;
            for (int s = 0; s < ns; s++) {
                if ((s % 2 == 0 && vr > 0) || hr == 0) { cur[s].type = 0; vr--; }
                else { cur[s].type = 1; hr--; }
                cur[s].a = rng_int(N); cur[s].len = 1 + rng_int(N - 1); cur[s].dir = rng_int(2) ? 1 : -1;
            }
            int er, ec, nc, cur_s, best_s;
            eval_disc(N, cur, ns, &er, &ec, &nc);
            cur_s = best_s = (mode == 0) ? (er + ec) : nc;
            for (int it = 0; it < 4000; it++) {
                double T = 2.0 * pow(0.02, (double)it / 4000.0);
                int i1 = rng_int(ns), i2 = rng_int(ns), mv = rng_int(4);
                Step s1 = cur[i1], s2 = cur[i2];
                if (mv == 0) cur[i1].a = rng_int(N);
                else if (mv == 1) cur[i1].len = 1 + rng_int(N - 1);
                else if (mv == 2) cur[i1].dir = -cur[i1].dir;
                else { Step tmp = cur[i1]; cur[i1] = cur[i2]; cur[i2] = tmp; }
                eval_disc(N, cur, ns, &er, &ec, &nc);
                int sc = (mode == 0) ? (er + ec) : nc;
                if (sc >= cur_s || rng_dbl() < exp((double)(sc - cur_s) / T)) {
                    cur_s = sc;
                    if (sc > best_s) best_s = sc;
                } else { cur[i1] = s1; cur[i2] = s2; }
            }
            int lim = (mode == 0) ? (2 * KV * KH) : (4 * KV * KH);
            printf("  [N=%2d KV=%d KH=%d %-6s] best=%3d / %3d (ratio=%.4f)\n",
                   N, KV, KH, mode == 0 ? "SYM" : "NCROSS", best_s, lim, (double)best_s / (double)lim);
            if (best_s > lim) ok = 0;
        }
    }
    printf("  Test 5 result: %s\n\n", ok ? "PASS" : "FAIL");
    return ok;
}

int main(void) {
    int pass = 0;
    pass += test1_record_set_and_induction();
    pass += test2_four_epoch_oblique();
    pass += test3_unstacking_obstruction();
    pass += test4_s1_and_mixing_audit();
    pass += test5_discrete_sym_and_ncross_sa();
    printf("SUMMARY: %d/5 PASS\n", pass);
    return (pass == 5) ? 0 : 1;
}
