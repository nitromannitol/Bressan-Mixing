#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>

static uint64_t rng_state = 0x202611270420ULL;
static inline uint64_t xorshift64(void) {
    uint64_t x = rng_state;
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    return rng_state = x;
}
static inline double urand(void) { return (double)(xorshift64() >> 11) * (1.0 / 9007199254740992.0); }
static inline int irand(int n) { return (int)(xorshift64() % (uint64_t)n); }
static inline double wrap01(double x) { x -= floor(x); return x; }

static inline double sig(double z) {
    if (z > 40.0) return 1.0;
    if (z < -40.0) return 0.0;
    return 1.0 / (1.0 + exp(-z));
}
static inline double dsig(double z) {
    if (z > 40.0 || z < -40.0) return 0.0;
    double s = 1.0 / (1.0 + exp(-z));
    return s * (1.0 - s);
}

/* ============================================================================
 * TEST 1: Theorem 18.1 — Monotone all-switches (MONO-BOX), exact conservation,
 *         varying-scale |Omega_Lag cap R0|, unit-cost dyadic sum = 139,
 *         and global log-free |Omega_++| <= 40 A_V A_H via right-continuous x_w(y)!
 * ============================================================================ */
typedef struct {
    int tp; /* 0 = V, 1 = H */
    int n_steps;
    double loc[8];
    double amp[8];
    double beta[8];
} MonoEp;

static void eval_mono_flow(int M, const MonoEp *eps, double x0, double y0,
                           double *out_d1, double *out_d2, double *out_a1, double *out_d1y,
                           double *traj_x, double *traj_y) {
    double x = x0, y = y0;
    double a = 1.0, b = 0.0, c = 0.0, d = 1.0;
    for (int m = 0; m < M; m++) {
        if (traj_x) { traj_x[m] = x; traj_y[m] = y; }
        double val = 0.0, der = 0.0;
        double s = (eps[m].tp == 0) ? x : y;
        for (int k = 0; k < eps[m].n_steps; k++) {
            double z = eps[m].beta[k] * (s - eps[m].loc[k]);
            val += eps[m].amp[k] * sig(z);
            der += eps[m].amp[k] * eps[m].beta[k] * dsig(z);
        }
        if (eps[m].tp == 0) {
            y += val; c += der * a; d += der * b;
        } else {
            x += val; a += der * c; b += der * d;
        }
    }
    *out_d1 = x - x0;
    *out_d2 = y - y0;
    *out_a1 = a;
    *out_d1y = d;
}

static double eval_mono_G(const MonoEp *ep, double s0, double rad) {
    double v1 = 0.0, v2 = 0.0;
    for (int k = 0; k < ep->n_steps; k++) {
        v1 += ep->amp[k] * sig(ep->beta[k] * (s0 + rad - ep->loc[k]));
        v2 += ep->amp[k] * sig(ep->beta[k] * (s0 - rad - ep->loc[k]));
    }
    return v1 - v2;
}

static int test1_monotone_thm18_1(void) {
    int viol = 0;
    printf("=== Test 1: Theorem 18.1 (Monotone all-switches (LRS), (MONO-BOX), Omega_++, C_mono=139) ===\n");

    /* 1a: Verify exact dyadic sum for C_mono = 139 */
    double sum_m5 = 0.0;
    for (int m = 5; m <= 200; m++) sum_m5 += 192.0 * (2.0 * m - 3.0) * ldexp(1.0, -m);
    double total_mono = 31.0 + sum_m5;
    if (fabs(total_mono - 139.0) > 1e-12) viol++;
    printf("  1a. Exact unit-cost dyadic sum: 31 + %.10f = %.10f (exact 139.0)\n", sum_m5, total_mono);

    /* 1b: Test 16-epoch multi-scale monotone flow on R^2 (localized well inside [0, 1]^2) */
    int M = 16;
    MonoEp eps[16];
    double AV = 0.0, AH = 0.0;
    for (int m = 0; m < M; m++) {
        eps[m].tp = m % 2;
        eps[m].n_steps = 3;
        double b = 35.0 * pow(1.35, m / 2);
        for (int k = 0; k < 3; k++) {
            eps[m].loc[k] = 0.30 + 0.40 * urand();
            eps[m].amp[k] = 0.0025; /* total AV = AH = 8 * 3 * 0.0025 = 0.06 */
            eps[m].beta[k] = b;
            if (eps[m].tp == 0) AV += eps[m].amp[k]; else AH += eps[m].amp[k];
        }
    }

    int G = 240;
    double *ad = (double *)malloc((size_t)G * (size_t)G * sizeof(double));
    double *d1 = (double *)malloc((size_t)G * (size_t)G * sizeof(double));
    double *d2 = (double *)malloc((size_t)G * (size_t)G * sizeof(double));
    double sum_ad = 0.0;
    int time_elim_checks = 0, time_elim_viol = 0;

    for (int iy = 0; iy < G; iy++) {
        double y0 = ((double)iy + 0.5) / (double)G;
        for (int ix = 0; ix < G; ix++) {
            double x0 = ((double)ix + 0.5) / (double)G;
            double v_d1, v_d2, v_a1, v_d1y;
            double tx[16], ty[16];
            eval_mono_flow(M, eps, x0, y0, &v_d1, &v_d2, &v_a1, &v_d1y, tx, ty);
            ad[iy * G + ix] = (v_a1 - 1.0) + (v_d1y - 1.0);
            d1[iy * G + ix] = v_d1;
            d2[iy * G + ix] = v_d2;
            sum_ad += (v_a1 - 1.0) + (v_d1y - 1.0);
            /* Spot-check exact time elimination on every 8th point */
            if ((ix % 8 == 0) && (iy % 8 == 0) && ix >= 12 && ix < G - 12 && iy >= 12 && iy < G - 12) {
                double rad = 6.0 / (double)G;
                double gh = 0.0, gv = 0.0;
                for (int m = 0; m < M; m++) {
                    if (eps[m].tp == 1) gh += eval_mono_G(&eps[m], ty[m], rad);
                    else gv += eval_mono_G(&eps[m], tx[m], rad);
                }
                double dd1_p, dd2_p, ta, td, dd1_m, dd2_m;
                eval_mono_flow(M, eps, x0, y0 + rad, &dd1_p, &dd2_p, &ta, &td, NULL, NULL);
                eval_mono_flow(M, eps, x0, y0 - rad, &dd1_m, &dd2_m, &ta, &td, NULL, NULL);
                double diff_d1 = dd1_p - dd1_m;
                eval_mono_flow(M, eps, x0 + rad, y0, &dd1_p, &dd2_p, &ta, &td, NULL, NULL);
                eval_mono_flow(M, eps, x0 - rad, y0, &dd1_m, &dd2_m, &ta, &td, NULL, NULL);
                double diff_d2 = dd2_p - dd2_m;
                if (diff_d1 + 1e-12 < gh || diff_d2 + 1e-12 < gv) time_elim_viol++;
                time_elim_checks++;
            }
        }
    }
    double int_ad = sum_ad / ((double)G * (double)G);
    if (fabs(int_ad / (AV * AH) - 1.0) > 0.01) viol++;
    if (time_elim_viol > 0) viol++;

    /* Prefix sum for (MONO-BOX) checks */
    double *ps = (double *)calloc((size_t)(G + 1) * (size_t)(G + 1), sizeof(double));
    for (int iy = 0; iy < G; iy++)
        for (int ix = 0; ix < G; ix++)
            ps[(iy + 1) * (G + 1) + (ix + 1)] = ad[iy * G + ix] + ps[iy * (G + 1) + (ix + 1)]
                + ps[(iy + 1) * (G + 1) + ix] - ps[iy * (G + 1) + ix];

    double min_box_rat = 1e9;
    int box_checks = 0, box_viol = 0;
    int n_lag = 0, n_pp = 0, n_mm = 0;
    for (int iy = 16; iy < G - 16; iy += 2) {
        for (int ix = 16; ix < G - 16; ix += 2) {
            int hit_lag = 0, hit_pp = 0, hit_mm = 0;
            for (int sr = 1; sr <= 8; sr++) {
                for (int sd = 1; sd <= 8; sd++) {
                    double r = (double)sr / (double)G;
                    double D = (double)sd / (double)G;
                    double dd1 = d1[(iy + sr) * G + ix] - d1[(iy - sr) * G + ix];
                    double dd2 = d2[iy * G + (ix + sd)] - d2[iy * G + (ix - sd)];
                    if (dd1 >= 0.5 * D && dd2 >= 0.5 * r) {
                        hit_lag = 1;
                        int x1 = ix - 2 * sd; if (x1 < 0) x1 = 0;
                        int x2 = ix + 2 * sd + 1; if (x2 > G) x2 = G;
                        int y1 = iy - 2 * sr; if (y1 < 0) y1 = 0;
                        int y2 = iy + 2 * sr + 1; if (y2 > G) y2 = G;
                        double bint = (ps[y2 * (G + 1) + x2] - ps[y1 * (G + 1) + x2]
                                     - ps[y2 * (G + 1) + x1] + ps[y1 * (G + 1) + x1]) / ((double)G * (double)G);
                        double rat = bint / (D * r);
                        if (rat < min_box_rat) min_box_rat = rat;
                        if (rat < 1.0 / 6.0 - 1e-2) box_viol++;
                        box_checks++;
                    }
                    double pp1 = d1[(iy + sr) * G + ix] - d1[iy * G + ix];
                    double pp2 = d2[iy * G + (ix + sd)] - d2[iy * G + ix];
                    if (pp1 >= 0.25 * D && pp2 >= 0.25 * r) hit_pp = 1;
                    double mm1 = d1[iy * G + ix] - d1[(iy - sr) * G + ix];
                    double mm2 = d2[iy * G + ix] - d2[iy * G + (ix - sd)];
                    if (mm1 >= 0.25 * D && mm2 >= 0.25 * r) hit_mm = 1;
                }
            }
            if (hit_lag) n_lag++;
            if (hit_pp) n_pp++;
            if (hit_mm) n_mm++;
        }
    }
    double cell_area = 4.0 / ((double)G * (double)G);
    double area_lag = (double)n_lag * cell_area;
    double area_pp = (double)n_pp * cell_area;
    double area_mm = (double)n_mm * cell_area;
    if (box_viol > 0) viol++;
    if (area_pp + area_mm > 80.0 * AV * AH) viol++;

    printf("  1b. 16-epoch monotone (AV=%.4f, AH=%.4f): int(a+d-2)/(AV*AH)=%.5f\n",
           AV, AH, int_ad / (AV * AH));
    printf("      time-elim checks=%d (viol=%d); (MONO-BOX) checks=%d, min/(Dr)=%.4f >= 0.1667 (viol=%d)\n",
           time_elim_checks, time_elim_viol, box_checks, min_box_rat, box_viol);
    printf("      |Omega_Lag|/(AV*AH)=%.3f, (|Omega_++|+|Omega_--|)/(AV*AH)=%.3f <= 80.0\n",
           area_lag / (AV * AH), (area_pp + area_mm) / (AV * AH));

    free(ad); free(d1); free(d2); free(ps);
    return viol;
}

/* ============================================================================
 * TEST 2: Theorem 18.2(1) — Sharp constant-1 degree-1 TV bound,
 *         3-line image-pushforward lemma, and exact 4-step M-oscillation blowup!
 * ============================================================================ */
/* Smooth C^infty bump on [0, eta] with plateau derivative */
static inline double c_inf_step(double t) {
    /* Smooth transition from 0 to 1 on [0, 1] via exp(-1/t) */
    if (t <= 0.0) return 0.0;
    if (t >= 1.0) return 1.0;
    double a = exp(-1.0 / t), b = exp(-1.0 / (1.0 - t));
    return a / (a + b);
}
static inline double c_inf_step_d(double t) {
    if (t <= 1e-6 || t >= 1.0 - 1e-6) return 0.0;
    double a = exp(-1.0 / t), b = exp(-1.0 / (1.0 - t));
    double da = a / (t * t), db = -b / ((1.0 - t) * (1.0 - t));
    return (da * (a + b) - a * (da + db)) / ((a + b) * (a + b));
}

/* Smooth bump B(s; eta, H) on T: rises from 0 to H on [0, eta] with constant slope on [0.1*eta, 0.9*eta],
 * stays H on [eta, 0.5], drops back to 0 on [0.5, 0.5+eta]. Exact TV = 2*H.
 */
static void eval_flat_bump(double s, double eta, double H, double *val, double *der) {
    s = wrap01(s);
    /* Ramp profile r(u) for u in [0, 1] with r'(u) = c0 on [0.1, 0.9], smooth 0->c0 on [0,0.1], c0->0 on [0.9,1]
     * integral of r'(u) over [0,1] = 0.8 + 2*0.05 = 0.9, so c0 = 1/0.9 = 10/9!
     */
    double u, sgn;
    if (s < eta) { u = s / eta; sgn = 1.0; }
    else if (s < 0.5) { *val = H; *der = 0.0; return; }
    else if (s < 0.5 + eta) { u = (s - 0.5) / eta; sgn = -1.0; }
    else { *val = 0.0; *der = 0.0; return; }

    /* Piecewise-C^infty ramp with C^infty derivative (using exact numerical antiderivative of c_inf_step on [0,0.1])
     * Even simpler: use explicit C^2 polynomial ramp on [0,0.1] and [0.9,1] for fast exact value,
     * OR C^infty via 16-pt Gauss-Legendre on the tiny corner! Wait: on [0.1, 0.9] it is EXACTLY linear!
     * Let's use smooth bump of integral 0.9 via exact C^infty plateau on [0.1, 0.9] with 8-pt quadrature for val on corners.
     */
    const double c0 = 1.0 / 0.9;
    double rv = 0.0, rd = 0.0;
    if (u <= 0.1) {
        /* 16-pt midpoint integral of c0 * c_inf_step(10*t) from 0 to u */
        int K = 16; double du = u / K;
        for (int i = 0; i < K; i++) rv += c0 * c_inf_step(10.0 * (i + 0.5) * du) * du;
        rd = c0 * c_inf_step(10.0 * u);
    } else if (u <= 0.9) {
        rv = 0.05 * c0 + c0 * (u - 0.1);
        rd = c0;
    } else {
        double w = 1.0 - u;
        int K = 16; double dw = w / K;
        double tail = 0.0;
        for (int i = 0; i < K; i++) tail += c0 * c_inf_step(10.0 * (i + 0.5) * dw) * dw;
        rv = 1.0 - tail;
        rd = c0 * c_inf_step(10.0 * w);
    }
    if (sgn > 0.0) { *val = H * rv; *der = (H / eta) * rd; }
    else { *val = H * (1.0 - rv); *der = -(H / eta) * rd; }
}

static int test2_degree1_and_4step_blowup(void) {
    int viol = 0;
    printf("\n=== Test 2: Theorem 18.2(1) (Sharp degree-1 TV, Image-pushforward, 4-step M-oscillation blowup) ===\n");

    /* 2a: Verify sharp constant-1 degree-1 TV bound & image-pushforward lemma on folding 2-step F(u,v)=(u, v - v1(u-h1(v))) */
    int G = 200;
    double a1 = 0.04, b1 = 0.04; /* v1(x) = a1*sin(2pi*3x), h1(y) = b1*sin(2pi*3y), folding since 3*2pi*0.04 ~ 0.75, amp=0.06 gives >1 */
    a1 = 0.06; b1 = 0.06;
    double AV1 = 4.0 * 3.0 * a1, AH1 = 4.0 * 3.0 * b1; /* exact TV */
    /* Compute exact density of F on G x G bins via fine sampling (8x8 subgrid per cell) */
    int *bins = (int *)calloc((size_t)G * (size_t)G, sizeof(int));
    int sub = 6, S = G * sub;
    double int_abs_detm1 = 0.0;
    for (int j = 0; j < S; j++) {
        double v = ((double)j + 0.5) / (double)S;
        double h1 = b1 * sin(6.0 * M_PI * v);
        double dh1 = b1 * 6.0 * M_PI * cos(6.0 * M_PI * v);
        for (int i = 0; i < S; i++) {
            double u = ((double)i + 0.5) / (double)S;
            double ut = u - h1;
            double v1 = a1 * sin(6.0 * M_PI * ut);
            double dv1 = a1 * 6.0 * M_PI * cos(6.0 * M_PI * ut);
            double y0 = wrap01(v - v1);
            int bi = (int)(u * G); if (bi >= G) bi = G - 1;
            int bj = (int)(y0 * G); if (bj >= G) bj = G - 1;
            bins[bj * G + bi]++;
            int_abs_detm1 += fabs(dv1 * dh1);
        }
    }
    int_abs_detm1 /= ((double)S * (double)S);
    double tv_est = 0.0;
    for (int idx = 0; idx < G * G; idx++) {
        double rho = (double)bins[idx] / ((double)sub * (double)sub);
        tv_est += 0.5 * fabs(rho - 1.0) / ((double)G * (double)G);
    }
    /* Check sharp bound TV <= 0.5 * int |det D F - 1| = 0.5 * AV1 * AH1 */
    if (tv_est > 0.5 * AV1 * AH1 + 1e-3) viol++;
    /* Check 3-line image-pushforward lemma on E = [0, 0.25] x [0, 0.25] (|E| = 0.0625) */
    uint8_t *hit_img = (uint8_t *)calloc((size_t)G * (size_t)G, 1);
    for (int j = 0; j < S / 4; j++) {
        double v = ((double)j + 0.5) / (double)S;
        double h1 = b1 * sin(6.0 * M_PI * v);
        for (int i = 0; i < S / 4; i++) {
            double u = ((double)i + 0.5) / (double)S;
            double y0 = wrap01(v - a1 * sin(6.0 * M_PI * (u - h1)));
            int bi = (int)(u * G); if (bi >= G) bi = G - 1;
            int bj = (int)(y0 * G); if (bj >= G) bj = G - 1;
            hit_img[bj * G + bi] = 1;
        }
    }
    int img_cnt = 0;
    for (int idx = 0; idx < G * G; idx++) img_cnt += hit_img[idx];
    double img_area = (double)img_cnt / ((double)G * (double)G);
    if (img_area > 0.0625 + tv_est + 0.015) viol++;
    printf("  2a. Folding 2-step F: TV=%.5f <= 0.5*int|det-1|=%.5f (0.5*AV1*AH1=%.5f); |F(E)|=%.5f <= |E|+TV=%.5f\n",
           tv_est, 0.5 * int_abs_detm1, 0.5 * AV1 * AH1, img_area, 0.0625 + tv_est);
    free(bins); free(hit_img);

    /* 2b: Verify exact 4-step C^infty M-oscillation Jacobian blowup (Theorem 18.2(1c))! */
    double delta = 0.08;
    double beta = 0.5 * delta;
    int Ms[3] = {4, 8, 16};
    printf("  2b. Smooth 4-step M-oscillation blowup (delta=%.2f):\n", delta);
    for (int mi = 0; mi < 3; mi++) {
        int M = Ms[mi];
        double eta1 = delta / (32.0 * M);
        double etau = beta / (16.0 * M);
        double eta2 = delta / (8.0 * M);
        /* Verify TV(v2) < delta via 1D quadrature on [0, beta] */
        int Q1 = 4000;
        double tv_v2 = 0.0;
        for (int i = 0; i < Q1; i++) {
            double u = beta * ((double)i + 0.5) / (double)Q1;
            double chi = 0.0, dchi = 0.0;
            if (u < 0.25 * beta) { chi = c_inf_step(u / (0.25 * beta)); dchi = c_inf_step_d(u / (0.25 * beta)) / (0.25 * beta); }
            else if (u <= 0.75 * beta) { chi = 1.0; dchi = 0.0; }
            else { chi = c_inf_step((beta - u) / (0.25 * beta)); dchi = -c_inf_step_d((beta - u) / (0.25 * beta)) / (0.25 * beta); }
            double phase = 2.0 * M_PI * M * u / beta;
            double dv2 = (delta / (8.0 * M)) * ((2.0 * M_PI * M / beta) * cos(phase) * chi + sin(phase) * dchi);
            tv_v2 += fabs(dv2) * (beta / (double)Q1);
        }
        if (tv_v2 >= delta) viol++;

        /* Integrate |det D Theta - 1| over the active strip u in [0.25*beta, 0.75*beta], v in [0, eta1] */
        /* Note: change inner v-integral to w = u - h1(v) (exact on the linear ramp v in [0.1*eta1, 0.9*eta1]!)
         * Directly integrate in (u, v) on fine 2D grid resolving etau and eta1! */
        int Nu = 160 * M;
        int Nv = 80;
        double int_strip = 0.0;
        for (int iu = 0; iu < Nu; iu++) {
            double u = 0.25 * beta + 0.5 * beta * ((double)iu + 0.5) / (double)Nu;
            double phase = 2.0 * M_PI * M * u / beta;
            double v2 = (delta / (8.0 * M)) * sin(phase);
            double dv2 = (delta / (8.0 * M)) * (2.0 * M_PI * M / beta) * cos(phase);
            /* For fixed u, v where u - h1(v) in [0, etau] is a narrow window of width (eta1/beta)*etau!
             * Find center v_c where h1(v_c) = u: on linear part, h1(v) = beta*(0.05/0.9 + (v/eta1 - 0.1)/0.9) = u */
            double vc = eta1 * (0.1 + 0.9 * (u / beta - 0.05 / 0.9));
            double dv_span = 1.2 * (0.9 * eta1 / beta) * etau;
            double v_lo = fmax(0.0, vc - 0.2 * dv_span);
            double v_hi = fmin(eta1, vc + 1.2 * dv_span);
            double dv = (v_hi - v_lo) / (double)Nv;
            for (int iv = 0; iv < Nv; iv++) {
                double v = v_lo + ((double)iv + 0.5) * dv;
                double h1, dh1, v1, dv1, h2, dh2;
                eval_flat_bump(v, eta1, beta, &h1, &dh1);
                eval_flat_bump(u - h1, etau, 0.5 * delta, &v1, &dv1);
                eval_flat_bump(v + v2, eta2, 0.5 * delta, &h2, &dh2);
                /* Check exact factorization: det D Theta - 1 = dh2*dv2 + dv1*dh1 + dh2*dv1*(1 + dh1*dv2) */
                double detm1 = dh2 * dv2 + dv1 * dh1 + dh2 * dv1 * (1.0 + dh1 * dv2);
                int_strip += fabs(detm1) * (0.5 * beta / (double)Nu) * dv;
            }
        }
        double ratio = int_strip / (M * delta * delta);
        if (ratio < 0.022) viol++;
        printf("      M=%2d: TV(v2)/delta=%.4f < 1.0, int_{strip}|det D Theta - 1| = %.6f = %.4f * M * delta^2 (bound >= 0.022)\n",
               M, tv_v2 / delta, int_strip, ratio);
    }
    return viol;
}

/* ============================================================================
 * TEST 3: Theorem 18.2(2) — Sharp Variational Cone-Tilting Bound,
 *         Discrete Base Cases K_V=1 / K_H=1, Exact Double-Commutator Identity,
 *         and 2-Step L^2-Blowup Witness on Z_N^2!
 * ============================================================================ */
static int test3_cone_tilting_and_discrete(void) {
    int viol = 0;
    printf("\n=== Test 3: Theorem 18.2(2) (Sharp Cone-Tilting, Discrete K=1, Double-Commutator, L^2 Blowup) ===\n");

    /* 3a: Verify exact sharpness & validity of Q(w o V^{-1}) <= ((S + sqrt(S^2+4))/2)^2 Q(w) on 64x64 FFT */
    int N = 32;
    double Ss[4] = {0.5, 1.0, 2.0, 4.0};
    double max_norm_ratio = 0.0;
    for (int si = 0; si < 4; si++) {
        double S = Ss[si];
        double bound = 0.25 * (S + sqrt(S * S + 4.0)) * (S + sqrt(S * S + 4.0));
        double exp_bound = exp(S);
        if (bound > exp_bound + 1e-12) viol++;
        /* Check linear shear sharpness on single Fourier modes (k1, k2) */
        double best_mode_rat = 0.0;
        for (int k2 = 1; k2 <= 20; k2++) {
            for (int k1 = -80; k1 <= 80; k1++) {
                double q0 = (double)(k2 * k2) / (double)(k1 * k1 + k2 * k2);
                double k1p = (double)k1 - S * (double)k2;
                double q1 = (double)(k2 * k2) / (k1p * k1p + (double)(k2 * k2));
                double r = q1 / q0;
                if (r > best_mode_rat) best_mode_rat = r;
                if (r > bound + 1e-12) viol++;
            }
        }
        /* Also test nonlinear shear g_V(x) = (S/(2*pi)) * sin(2*pi*x) on random bandlimited w via exact DFT */
        double *w = (double *)malloc((size_t)N * (size_t)N * sizeof(double));
        double *wv = (double *)malloc((size_t)N * (size_t)N * sizeof(double));
        double modes_re[5][5], modes_im[5][5];
        for (int a = 0; a < 5; a++)
            for (int b = 0; b < 5; b++) { modes_re[a][b] = urand() - 0.5; modes_im[a][b] = urand() - 0.5; }
        for (int ix = 0; ix < N; ix++) {
            double x = (double)ix / (double)N;
            double gv = (S / (2.0 * M_PI)) * sin(2.0 * M_PI * x);
            for (int iy = 0; iy < N; iy++) {
                double y = (double)iy / (double)N;
                double val0 = 0.0, val1 = 0.0;
                for (int a = 0; a < 5; a++) {
                    int k1 = a - 2;
                    for (int b = 0; b < 5; b++) {
                        int k2 = b - 2;
                        if (k1 == 0 && k2 == 0) continue;
                        double ph0 = 2.0 * M_PI * (k1 * x + k2 * y);
                        double ph1 = 2.0 * M_PI * (k1 * x + k2 * (y - gv));
                        val0 += modes_re[a][b] * cos(ph0) - modes_im[a][b] * sin(ph0);
                        val1 += modes_re[a][b] * cos(ph1) - modes_im[a][b] * sin(ph1);
                    }
                }
                w[iy * N + ix] = val0;
                wv[iy * N + ix] = val1;
            }
        }
        /* Compute Q(w) and Q(wv) by exact 2D DFT */
        double Q0 = 0.0, Q1 = 0.0;
        for (int k1 = -N / 2 + 1; k1 <= N / 2; k1++) {
            for (int k2 = -N / 2 + 1; k2 <= N / 2; k2++) {
                if (k1 == 0 && k2 == 0) continue;
                double r0 = 0.0, i0 = 0.0, r1 = 0.0, i1 = 0.0;
                for (int iy = 0; iy < N; iy++) {
                    double y = (double)iy / (double)N;
                    for (int ix = 0; ix < N; ix++) {
                        double x = (double)ix / (double)N;
                        double th = -2.0 * M_PI * (k1 * x + k2 * y);
                        double cs = cos(th), sn = sin(th);
                        r0 += w[iy * N + ix] * cs; i0 += w[iy * N + ix] * sn;
                        r1 += wv[iy * N + ix] * cs; i1 += wv[iy * N + ix] * sn;
                    }
                }
                double wt = (double)(k2 * k2) / (double)(k1 * k1 + k2 * k2);
                Q0 += wt * (r0 * r0 + i0 * i0);
                Q1 += wt * (r1 * r1 + i1 * i1);
            }
        }
        double nr = (Q1 / Q0) / bound;
        if (nr > max_norm_ratio) max_norm_ratio = nr;
        if (Q1 > bound * Q0 + 1e-9) viol++;
        printf("  3a. S=%.1f: bound=%.4f <= exp(S)=%.4f, linear_mode_max=%.4f, nonlinear_Q1/(bound*Q0)=%.4f\n",
               S, bound, exp_bound, best_mode_rat, nr);
        free(w); free(wv);
    }

    /* 3b: Verify discrete base cases KV=1 (KH=20) & KH=1 (KV=20), mfold_ep <= 2*empty,
     *     exact 2-step L^2 blowup witness, and exact double-commutator identity on Z_16^2!
     */
    int Nd = 16;
    int NN = Nd * Nd;
    int max_emp_kv1 = 0, max_emp_kh1 = 0;
    for (int t = 0; t < 100; t++) {
        /* KV=1, KH=12 arbitrary order */
        int cx[256], cy[256], cnt[256];
        for (int y0 = 0; y0 < Nd; y0++)
            for (int x0 = 0; x0 < Nd; x0++) { cx[y0 * Nd + x0] = x0; cy[y0 * Nd + x0] = y0; }
        int vpos = irand(13);
        for (int s = 0; s < 13; s++) {
            int a = irand(Nd), len = 1 + irand(Nd - 1), dir = irand(2) ? 1 : -1;
            if (s == vpos) {
                for (int id = 0; id < NN; id++) { int d = cx[id] - a; if (d < 0) d += Nd; if (d < len) cy[id] = (cy[id] + dir + Nd) % Nd; }
            } else {
                for (int id = 0; id < NN; id++) { int d = cy[id] - a; if (d < 0) d += Nd; if (d < len) cx[id] = (cx[id] + dir + Nd) % Nd; }
            }
        }
        memset(cnt, 0, sizeof(cnt));
        for (int id = 0; id < NN; id++) cnt[(id / Nd) * Nd + cx[id]]++;
        int emp = 0, mf = 0;
        for (int i = 0; i < NN; i++) { if (cnt[i] == 0) emp++; if (cnt[i] >= 2) mf += cnt[i]; }
        if (emp > 24 || mf > 2 * emp) viol++;
        if (emp > max_emp_kv1) max_emp_kv1 = emp;

        /* KH=1, KV=12 arbitrary order */
        for (int y0 = 0; y0 < Nd; y0++)
            for (int x0 = 0; x0 < Nd; x0++) { cx[y0 * Nd + x0] = x0; cy[y0 * Nd + x0] = y0; }
        int hpos = irand(13);
        for (int s = 0; s < 13; s++) {
            int a = irand(Nd), len = 1 + irand(Nd - 1), dir = irand(2) ? 1 : -1;
            if (s == hpos) {
                for (int id = 0; id < NN; id++) { int d = cy[id] - a; if (d < 0) d += Nd; if (d < len) cx[id] = (cx[id] + dir + Nd) % Nd; }
            } else {
                for (int id = 0; id < NN; id++) { int d = cx[id] - a; if (d < 0) d += Nd; if (d < len) cy[id] = (cy[id] + dir + Nd) % Nd; }
            }
        }
        memset(cnt, 0, sizeof(cnt));
        for (int id = 0; id < NN; id++) cnt[(id / Nd) * Nd + cx[id]]++;
        emp = 0; mf = 0;
        for (int i = 0; i < NN; i++) { if (cnt[i] == 0) emp++; if (cnt[i] >= 2) mf += cnt[i]; }
        if (emp > 24 || mf > 2 * emp) viol++;
        if (emp > max_emp_kh1) max_emp_kh1 = emp;
    }

    /* 2-step L^2 blowup witness on Z_32^2 for K = 4, 8, 12 */
    printf("  3b. Discrete base cases (Z_16^2, 100 rand each): KV=1,KH=12 max_emp=%d<=24; KH=1,KV=12 max_emp=%d<=24\n",
           max_emp_kv1, max_emp_kh1);
    int Nl = 32;
    int Ks[3] = {4, 8, 12};
    for (int ki = 0; ki < 3; ki++) {
        int K = Ks[ki];
        int KV = K - 1, KH = 2 * K - 2;
        int *cnt = (int *)calloc((size_t)Nl * (size_t)Nl, sizeof(int));
        for (int y0 = 0; y0 < Nl; y0++) {
            for (int x0 = 0; x0 < Nl; x0++) {
                int y1 = (x0 < K) ? (y0 + x0) % Nl : y0;
                int x1 = (y1 < 2 * K - 1) ? (x0 - y1 + Nl) % Nl : x0;
                cnt[y0 * Nl + x1]++;
            }
        }
        long long frob2 = 0;
        int emp = 0;
        for (int i = 0; i < Nl * Nl; i++) {
            long long d = cnt[i] - 1;
            frob2 += d * d;
            if (cnt[i] == 0) emp++;
        }
        long long lb = (long long)K * (long long)(K - 1) * (long long)(K - 1);
        if (frob2 < lb || emp > 2 * KV * KH) viol++;
        printf("      L^2 witness Z_32^2 K=%2d (KV=%2d, KH=%2d): ||M-J||_F^2=%lld >= %lld (ratio/(KV*KH)=%.2f), #empty=%d <= %d\n",
               K, KV, KH, frob2, lb, (double)frob2 / (double)(KV * KH), emp, 2 * KV * KH);
        free(cnt);
    }

    /* 3c: Verify exact discrete matrix double-commutator identity D_x M D_y^* on Z_8^2 (KV=3, KH=3)! */
    {
        int Nc = 8, NNc = Nc * Nc;
        int tp[6] = {0, 1, 0, 1, 0, 1};
        int a[6]  = {1, 2, 4, 0, 3, 5};
        int l[6]  = {3, 4, 3, 5, 4, 3};
        int dr[6] = {1, -1, 1, 1, -1, -1};
        /* Represent each step as an NNc x NNc permutation p[in] = out */
        int pstep[6][64], ptotal[64];
        for (int id = 0; id < NNc; id++) ptotal[id] = id;
        for (int s = 0; s < 6; s++) {
            for (int y = 0; y < Nc; y++) {
                for (int x = 0; x < Nc; x++) {
                    int id = y * Nc + x;
                    int nx = x, ny = y;
                    if (tp[s] == 0) {
                        int d = (x - a[s] + Nc) % Nc;
                        if (d < l[s]) ny = (y + dr[s] + Nc) % Nc;
                    } else {
                        int d = (y - a[s] + Nc) % Nc;
                        if (d < l[s]) nx = (x + dr[s] + Nc) % Nc;
                    }
                    pstep[s][id] = ny * Nc + nx;
                }
            }
            for (int id = 0; id < NNc; id++) ptotal[id] = pstep[s][ptotal[id]];
        }
        /* Compute exact M[x][y0] and LHS = M[x+1][y+1] - M[x+1][y] - M[x][y+1] + M[x][y] */
        int Mmat[8][8];
        memset(Mmat, 0, sizeof(Mmat));
        for (int id = 0; id < NNc; id++) {
            int y0 = id / Nc;
            int xm = ptotal[id] % Nc;
            Mmat[xm][y0]++;
        }
        int LHS[8][8];
        for (int x = 0; x < Nc; x++)
            for (int y = 0; y < Nc; y++)
                LHS[x][y] = Mmat[(x + 1) % Nc][(y + 1) % Nc] - Mmat[(x + 1) % Nc][y]
                          - Mmat[x][(y + 1) % Nc] + Mmat[x][y];

        /* Compute RHS directly from exact double-commutator sum over all (V_i, H_j) pairs!
         * Recall: (T_x^{-1} - I) P (T_y - I) = sum_{i in V} sum_{j in H, j < i} P_{>i} [T_x^{-1}, V_i] P_{(j,i)} [H_j, T_y] P_{<j}
         *                                   + sum_{i in V} sum_{j in H, j > i} P_{>j} [H_j, T_y] P_{(i,j)} [T_x^{-1}, V_i] P_{<i}
         * Wait: check action of T_x^{-1} and T_y on basis vectors |x, y>:
         *   T_x^{-1} |x, y> = |x - 1, y>, so <x| T_x^{-1} = <x + 1|.
         *   T_y |x, y> = |x, y + 1>, so (T_y - I) |x0, y0> = |x0, y0 + 1> - |x0, y0>.
         *   Thus (<x| otimes <1|) (T_x^{-1} - I) P (T_y - I) (|1> otimes |y>) = M[x+1][y+1] - M[x+1][y] - M[x][y+1] + M[x][y] = LHS[x][y]!
         * Build exact 64x64 integer matrices for the RHS sum and verify entrywise equality!
         */
        double RHS[8][8];
        memset(RHS, 0, sizeof(RHS));
        /* Precompute prefix and suffix permutations */
        int pref[7][64], suff[7][64];
        for (int id = 0; id < NNc; id++) { pref[0][id] = id; suff[6][id] = id; }
        for (int s = 0; s < 6; s++)
            for (int id = 0; id < NNc; id++) pref[s + 1][id] = pstep[s][pref[s][id]];
        for (int s = 5; s >= 0; s--)
            for (int id = 0; id < NNc; id++) suff[s][id] = suff[s + 1][pstep[s][id]];

        /* Helper: apply [T_x^{-1}, V_s] to vector v (length 64) and [H_s, T_y] to vector v */
        for (int i = 0; i < 6; i++) {
            if (tp[i] != 0) continue;
            for (int j = 0; j < 6; j++) {
                if (tp[j] != 1) continue;
                /* For each initial y0, propagate |1> otimes |y0> through the exact pair term! */
                for (int y0 = 0; y0 < Nc; y0++) {
                    double vec[64], tmp[64];
                    memset(vec, 0, sizeof(vec));
                    for (int x0 = 0; x0 < Nc; x0++) vec[y0 * Nc + x0] = 1.0;

                    int first = (i < j) ? i : j;
                    int second = (i < j) ? j : i;
                    /* P_{< first} */
                    memset(tmp, 0, sizeof(tmp));
                    for (int id = 0; id < NNc; id++) tmp[pref[first][id]] += vec[id];
                    memcpy(vec, tmp, sizeof(vec));

                    /* First commutator: if first == i (V): [T_x^{-1}, V_i] = T_x^{-1} V_i - V_i T_x^{-1}
                     *                   if first == j (H): [H_j, T_y] = H_j T_y - T_y H_j */
                    memset(tmp, 0, sizeof(tmp));
                    for (int id = 0; id < NNc; id++) {
                        if (vec[id] == 0.0) continue;
                        int x = id % Nc, y = id / Nc;
                        if (first == i) {
                            /* T_x^{-1} V_i |x, y> - V_i T_x^{-1} |x, y> */
                            int o1 = pstep[i][id];
                            int o1_shift = (o1 / Nc) * Nc + ((o1 % Nc - 1 + Nc) % Nc);
                            int in_shift = y * Nc + ((x - 1 + Nc) % Nc);
                            int o2 = pstep[i][in_shift];
                            tmp[o1_shift] += vec[id];
                            tmp[o2] -= vec[id];
                        } else {
                            /* H_j T_y |x, y> - T_y H_j |x, y> */
                            int in_shift = ((y + 1) % Nc) * Nc + x;
                            int o1 = pstep[j][in_shift];
                            int o2 = pstep[j][id];
                            int o2_shift = (((o2 / Nc) + 1) % Nc) * Nc + (o2 % Nc);
                            tmp[o1] += vec[id];
                            tmp[o2_shift] -= vec[id];
                        }
                    }
                    memcpy(vec, tmp, sizeof(vec));

                    /* Intermediate steps between first+1 and second-1 */
                    for (int s = first + 1; s < second; s++) {
                        memset(tmp, 0, sizeof(tmp));
                        for (int id = 0; id < NNc; id++) tmp[pstep[s][id]] += vec[id];
                        memcpy(vec, tmp, sizeof(vec));
                    }

                    /* Second commutator */
                    memset(tmp, 0, sizeof(tmp));
                    for (int id = 0; id < NNc; id++) {
                        if (vec[id] == 0.0) continue;
                        int x = id % Nc, y = id / Nc;
                        if (second == i) {
                            int o1 = pstep[i][id];
                            int o1_shift = (o1 / Nc) * Nc + ((o1 % Nc - 1 + Nc) % Nc);
                            int in_shift = y * Nc + ((x - 1 + Nc) % Nc);
                            int o2 = pstep[i][in_shift];
                            tmp[o1_shift] += vec[id];
                            tmp[o2] -= vec[id];
                        } else {
                            int in_shift = ((y + 1) % Nc) * Nc + x;
                            int o1 = pstep[j][in_shift];
                            int o2 = pstep[j][id];
                            int o2_shift = (((o2 / Nc) + 1) % Nc) * Nc + (o2 % Nc);
                            tmp[o1] += vec[id];
                            tmp[o2_shift] -= vec[id];
                        }
                    }
                    memcpy(vec, tmp, sizeof(vec));

                    /* P_{> second} */
                    memset(tmp, 0, sizeof(tmp));
                    for (int id = 0; id < NNc; id++) tmp[suff[second + 1][id]] += vec[id];
                    for (int id = 0; id < NNc; id++) RHS[id % Nc][y0] += tmp[id];
                }
            }
        }
        double max_err = 0.0;
        for (int x = 0; x < Nc; x++)
            for (int y = 0; y < Nc; y++) {
                double err = fabs((double)LHS[x][y] - RHS[x][y]);
                if (err > max_err) max_err = err;
            }
        if (max_err > 1e-12) viol++;
        printf("  3c. Exact discrete double-commutator identity (Z_8^2, KV=3, KH=3): max|LHS - RHS| = %.2e\n", max_err);
    }

    return viol;
}

int main(void) {
    int v1 = test1_monotone_thm18_1();
    int v2 = test2_degree1_and_4step_blowup();
    int v3 = test3_cone_tilting_and_discrete();
    int tot = v1 + v2 + v3;
    printf("\nTOTAL VIOLATIONS: %d\n", tot);
    return tot ? 1 : 0;
}
