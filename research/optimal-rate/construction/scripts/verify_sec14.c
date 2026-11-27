#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
#include <string.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

static int g_violations = 0;

static inline double wrap01(double x) {
    x -= floor(x);
    if (x < 0.0) x += 1.0;
    if (x >= 1.0) x -= 1.0;
    return x;
}
static inline double dist1(double a, double b) {
    double d = fabs(a - b);
    return d > 0.5 ? 1.0 - d : d;
}
static inline double dist2(double x1, double y1, double x2, double y2) {
    double dx = dist1(x1, x2), dy = dist1(y1, y2);
    return sqrt(dx*dx + dy*dy);
}
static inline double dist_euc_eps(double x1, double y1, double x2, double y2, double eps) {
    double d = dist2(x1, y1, x2, y2);
    return d > eps ? d : eps;
}

static uint64_t rng_s[4] = {0x243f6a8885a308d3ULL, 0x13198a2e03707344ULL,
                             0xa4093822299f31d0ULL, 0x082efa98ec4e6c89ULL};
static inline uint64_t rotl64(uint64_t x, int k) { return (x << k) | (x >> (64 - k)); }
static uint64_t rng_u64(void) {
    uint64_t res = rotl64(rng_s[1] * 5, 7) * 9;
    uint64_t t = rng_s[1] << 17;
    rng_s[2] ^= rng_s[0]; rng_s[3] ^= rng_s[1];
    rng_s[1] ^= rng_s[2]; rng_s[0] ^= rng_s[3];
    rng_s[2] ^= t; rng_s[3] = rotl64(rng_s[3], 45);
    return res;
}
static double rng_u01(void) { return (rng_u64() >> 11) * (1.0 / 9007199254740992.0); }

/* Smooth C^2 ramp from 0 to 1 on [0, 1] */
static inline double ramp01(double u, double *du) {
    if (u <= 0.0) { if (du) *du = 0.0; return 0.0; }
    if (u >= 1.0) { if (du) *du = 0.0; return 1.0; }
    double v = u*u*u*(10.0 - 15.0*u + 6.0*u*u);
    if (du) *du = 30.0*u*u*(1.0 - u)*(1.0 - u);
    return v;
}

/* =========================================================================
 * TEST 1: Theorem 14.1
 *   1a: Exact IVT level-hitting reset partition (q > 0 equivalence with (S1))
 *   1b: Tiny-cost smooth step shear S_c: E_eps >= (c/10)*log(1/(4c)),
 *       fractional progress >= (c/(4*sqrt(2)))*log(1/(4c)),
 *       completed factor-2 doubling measure <= 8*c (no log(1/c) loss).
 * ========================================================================= */
static double eval_gc(double x, double h, double eta) {
    /* x in [-0.5, 0.5): 0 on [-0.5+eta, -eta], ramp to h on [-eta, eta],
     * h on [eta, 0.5-eta], ramp down on [0.5-eta, 0.5+eta] */
    double u = wrap01(x);
    if (u >= 0.5) u -= 1.0; /* u in [-0.5, 0.5) */
    if (u <= -0.5 + eta) {
        double t = (u + 0.5) / (2.0 * eta) + 0.5; /* in [0.5, 1] -> ramp down */
        return h * (1.0 - ramp01(t, NULL));
    }
    if (u < -eta) return 0.0;
    if (u <= eta) return h * ramp01((u + eta) / (2.0 * eta), NULL);
    if (u <= 0.5 - eta) return h;
    double t = (u - (0.5 - eta)) / (2.0 * eta);
    return h * (1.0 - ramp01(t, NULL));
}

static void test1_thm14_1(void) {
    printf("=== TEST 1: Theorem 14.1 (IVT q>0 Equivalence & c*log(1/c) Shear Barrier) ===\n");

    /* 1a: Verify IVT level-hitting reset partition on 1000 continuous random trajectories */
    int ivt_fail = 0;
    double max_seg_ratio = 0.0;
    const double C1 = 2.0, q = 0.5, L = 20.0;
    const double Lam = C1 * pow(L, q);
    const double eps = exp(-L);
    enum { TSTEPS = 2000 };
    for (int tr = 0; tr < 1000; tr++) {
        double d0 = eps * exp(L * 0.3 * rng_u01());
        /* Build a continuous oscillating/growing positive trajectory d(t) in [eps, 0.5] */
        double d[TSTEPS + 1];
        d[0] = d0;
        double drift = (rng_u01() - 0.2) * L;
        double amp = 3.0 * rng_u01();
        double freq = 2.0 * M_PI * (1.0 + 4.0 * rng_u01());
        for (int s = 1; s <= TSTEPS; s++) {
            double t = (double)s / TSTEPS;
            double val = d0 * exp(drift * t + amp * sin(freq * t));
            if (val < eps) val = eps;
            if (val > 0.5) val = 0.5;
            d[s] = val;
        }
        double S = d[TSTEPS] / d[0];
        int m = (S <= Lam) ? 0 : (int)floor(log(S) / log(Lam));
        /* Find first hitting index of Lam^r * d[0] (interpolated linearly between steps) */
        double tau[64], ftau[64];
        tau[0] = 0.0; ftau[0] = d[0];
        for (int r = 1; r <= m; r++) {
            double target = pow(Lam, r) * d[0];
            int found = 0;
            for (int s = 1; s <= TSTEPS; s++) {
                if (d[s] >= target - 1e-15) {
                    double prev = d[s - 1], cur = d[s];
                    double frac = (cur > prev) ? (target - prev) / (cur - prev) : 0.0;
                    if (frac < 0.0) frac = 0.0;
                    if (frac > 1.0) frac = 1.0;
                    tau[r] = ((s - 1) + frac) / TSTEPS;
                    ftau[r] = target;
                    found = 1;
                    break;
                }
            }
            if (!found) { ivt_fail++; break; }
            if (tau[r] <= tau[r - 1] - 1e-12) ivt_fail++;
        }
        tau[m + 1] = 1.0; ftau[m + 1] = d[TSTEPS];
        for (int r = 0; r <= m; r++) {
            double rat = ftau[r + 1] / ftau[r];
            if (rat > max_seg_ratio) max_seg_ratio = rat;
            if (rat > Lam * (1.0 + 1e-9)) ivt_fail++;
        }
        double logpS = (S > 1.0) ? log(S) : 0.0;
        if ((double)m > logpS / log(Lam) + 1e-12) ivt_fail++;
    }
    printf("  1a: IVT reset partition (1000 trajs, Lam=%.4f): max_ratio=%.6f (<=%.6f), fails=%d\n",
           Lam, max_seg_ratio, Lam, ivt_fail);
    if (ivt_fail > 0) g_violations += ivt_fail;

    /* 1b: Smooth vertical step shear S_c on T(x1,x2)=(-x1, x2-2*x1) */
    const double cs[] = {0.1, 0.01, 0.001, 0.0001};
    for (int ci = 0; ci < 4; ci++) {
        double c = cs[ci];
        double h = 0.5 * c;
        double eta = 0.25 * h;
        double eps_c = 0.1 * c;
        /* Exact 1D quadrature over u1 in [-0.5, 0.5) (integrand is independent of u2!) */
        /* Split into fine bins around 0 and +-0.5 for high precision */
        double E_val = 0.0, frac_val = 0.0, dbl_val = 0.0;
        const int NB = 200000;
        /* Use non-uniform grid: uniform on [-0.5, 0.5] plus refined near 0 and 0.5?
         * Better: map s in [0, 0.5] via piecewise dense sampling: 50000 pts on [0, 4*h],
         * 100000 log-spaced on [4*h, 0.45], 50000 on [0.45, 0.5] (x2 by symmetry +-s). */
        (void)NB;
        double segs[4][3] = {
            {-0.5, -0.5 + 4.0*h, 20000},
            {-0.5 + 4.0*h, -4.0*h, 0}, /* log-like below */
            {-4.0*h, 4.0*h, 40000},
            {4.0*h, 0.5 - 4.0*h, 0}
        };
        (void)segs;
        /* Clean adaptive composite midpoint rule over 7 intervals covering [-0.5, 0.5] */
        double pts[10] = {
            -0.5, -0.5 + 2.0*h, -0.5 + 20.0*h, -20.0*h, -2.0*h,
            2.0*h, 20.0*h, 0.5 - 20.0*h, 0.5 - 2.0*h, 0.5
        };
        /* Ensure sorted (for c = 0.1, 20*h = 1.0 > 0.5, so clamp/use uniform when c >= 0.02) */
        if (c >= 0.02) {
            int M = 200000;
            double dx = 1.0 / M;
            for (int i = 0; i < M; i++) {
                double u1 = -0.5 + (i + 0.5) * dx;
                double v1 = wrap01(-u1);
                double u2 = 0.25, v2 = wrap01(u2 - 2.0 * u1);
                double d0 = dist_euc_eps(wrap01(u1), u2, v1, v2, eps_c);
                double gu = eval_gc(u1, h, eta), gv = eval_gc(v1, h, eta);
                double d1 = dist_euc_eps(wrap01(u1), wrap01(u2 + gu), v1, wrap01(v2 + gv), eps_c);
                double lg = log(d1 / d0);
                if (lg > 0.0) E_val += lg * dx;
                double fp = fabs(gv - gu) / d0;
                if (fp > 1.0) fp = 1.0;
                frac_val += fp * dx;
                if (d1 >= 2.0 * d0) dbl_val += dx;
            }
        } else {
            for (int seg = 0; seg < 9; seg++) {
                double a = pts[seg], b = pts[seg + 1];
                int M = 40000;
                double dx = (b - a) / M;
                for (int i = 0; i < M; i++) {
                    double u1 = a + (i + 0.5) * dx;
                    double v1 = wrap01(-u1);
                    double u2 = 0.25, v2 = wrap01(u2 - 2.0 * u1);
                    double d0 = dist_euc_eps(wrap01(u1), u2, v1, v2, eps_c);
                    double gu = eval_gc(u1, h, eta), gv = eval_gc(v1, h, eta);
                    double d1 = dist_euc_eps(wrap01(u1), wrap01(u2 + gu), v1, wrap01(v2 + gv), eps_c);
                    double lg = log(d1 / d0);
                    if (lg > 0.0) E_val += lg * dx;
                    double fp = fabs(gv - gu) / d0;
                    if (fp > 1.0) fp = 1.0;
                    frac_val += fp * dx;
                    if (d1 >= 2.0 * d0) dbl_val += dx;
                }
            }
        }
        double lb_E = (c / 10.0) * log(1.0 / (4.0 * c));
        double lb_f = (c / (4.0 * sqrt(2.0))) * log(1.0 / (4.0 * c));
        double ub_d = 8.0 * c;
        printf("  1b: c=%6.4f | E/c=%6.3f (LB=%6.3f) | frac/c=%6.3f (LB=%6.3f) | dbl/c=%6.3f (<=8.0)\n",
               c, E_val / c, lb_E / c, frac_val / c, lb_f / c, dbl_val / c);
        if (E_val < lb_E || frac_val < lb_f || dbl_val > ub_d) g_violations++;
    }
}

/* =========================================================================
 * TEST 2: Theorem 14.2 (Exact H_p Determinant Identity & Rank-2 Vanishing)
 * ========================================================================= */
static double eval_chi(double lam, double alpha, double beta, double *dchi) {
    if (lam <= 0.0 || lam >= 0.5) { if (dchi) *dchi = 0.0; return 0.0; }
    if (lam < alpha) {
        double du;
        double v = ramp01(lam / alpha, &du);
        if (dchi) *dchi = du / alpha;
        return v;
    }
    if (lam <= beta) { if (dchi) *dchi = 0.0; return 1.0; }
    double du;
    double v = 1.0 - ramp01((lam - beta) / (0.5 - beta), &du);
    if (dchi) *dchi = -du / (0.5 - beta);
    return v;
}

static void test2_thm14_2(void) {
    printf("\n=== TEST 2: Theorem 14.2 (Exact H_p Determinant Identity & Rank-2 Vanishing) ===\n");
    const int ps[] = {2, 4, 8, 16, 32, 64};
    const double alpha = 0.05, beta = 0.45;
    for (int pi = 0; pi < 6; pi++) {
        int p = ps[pi];
        double max_rel_err_detH = 0.0, max_rel_err_detW = 0.0;
        /* 2a: Pointwise verification on 200 random points in G_p^+ using 0-homogeneous scaling */
        for (int t = 0; t < 200; t++) {
            double rho = 0.02 + 0.96 * rng_u01();
            double th = 0.02 + (0.5 * M_PI - 0.04) * rng_u01();
            double ct = cos(th), st = sin(th);
            double c2 = ct * ct, s2t = st * st;
            double Hp = 0.5 * rho * rho;
            double Hx = rho * pow(ct, 2.0 - 1.0 / p);
            double Hy = rho * pow(st, 2.0 - 1.0 / p);
            double Hxx = pow(ct, 2.0 - 2.0 / p) * (c2 + (2*p - 1) * s2t);
            double Hyy = pow(st, 2.0 - 2.0 / p) * ((2*p - 1) * c2 + s2t);
            double Hxy = (2 - 2*p) * pow(ct, 2.0 - 1.0 / p) * pow(st, 2.0 - 1.0 / p);

            double detH_num = Hxx * Hyy - Hxy * Hxy;
            double detH_exact = (2*p - 1) * pow(ct, 2.0 - 2.0 / p) * pow(st, 2.0 - 2.0 / p);
            double err1 = fabs(detH_num - detH_exact) / (fabs(detH_exact) + 1e-30);
            if (err1 > max_rel_err_detH) max_rel_err_detH = err1;

            /* Cutoff field w_p = chi(Hp) (-Hy, Hx) */
            double dchi;
            double chi = eval_chi(Hp, alpha, beta, &dchi);
            double Pxx = dchi * Hx * Hx + chi * Hxx;
            double Pyy = dchi * Hy * Hy + chi * Hyy;
            double Pxy = dchi * Hx * Hy + chi * Hxy;
            double detW_num = Pxx * Pyy - Pxy * Pxy;
            double detW_exact = (chi * chi + 2.0 * Hp * chi * dchi) * detH_exact;
            double err2 = fabs(detW_num - detW_exact) / (fabs(detW_exact) + fabs(chi*chi*detH_exact) + 1e-18);
            if (err2 > max_rel_err_detW) max_rel_err_detW = err2;
        }
        if (max_rel_err_detH > 1e-11 || max_rel_err_detW > 1e-11) g_violations++;

        /* 2b: Exact 8-fold symmetry quadrature on theta in (0, pi/4] via u = (sin th)^{1/p},
         *     eliminating the (sin th)^{1/p - 1} endpoint singularity completely!
         *     Here sin(th) = u^p, cos(th) = sqrt(1 - u^{2p}) >= 1/sqrt(2), and
         *     (1/p) * (sin th)^{1/p - 1} dth = du / cos(th). */
        const int NR = 300, NU = 2000;
        double dr = 1.0 / NR;
        double umax = pow(0.5, 1.0 / (2.0 * p));
        double du_step = umax / NU;
        double int_sqrt_detH = 0.0, int_sqrt_detW = 0.0, int_s2_H = 0.0, int_Dw_F = 0.0;
        for (int ir = 0; ir < NR; ir++) {
            double rho = (ir + 0.5) * dr;
            double Hp = 0.5 * rho * rho;
            double dchi;
            double chi = eval_chi(Hp, alpha, beta, &dchi);
            double facW = sqrt(fabs(chi * chi + 2.0 * Hp * chi * dchi));
            for (int iu = 0; iu < NU; iu++) {
                double u = (iu + 0.5) * du_step;
                double st = pow(u, (double)p);
                double s2t = st * st;
                double c2 = 1.0 - s2t;
                double ct = sqrt(c2);
                double ct_invp = pow(ct, 1.0 / p);
                /* (rho/p)*(ct)^{1/p-1}*(st)^{1/p-1} dth = rho * (ct)^{1/p - 2} du */
                double dA = 8.0 * rho * (ct_invp / c2) * dr * du_step;
                double ct_2m1p = c2 / ct_invp;      /* ct^{2 - 1/p} */
                double ct_2m2p = c2 / (ct_invp * ct_invp); /* ct^{2 - 2/p} */
                double st_2m1p = s2t / u;           /* st^{2 - 1/p} */
                double st_2m2p = s2t / (u * u);     /* st^{2 - 2/p} */

                double Hx = rho * ct_2m1p;
                double Hy = rho * st_2m1p;
                double Hxx = ct_2m2p * (c2 + (2*p - 1) * s2t);
                double Hyy = st_2m2p * ((2*p - 1) * c2 + s2t);
                double Hxy = (2 - 2*p) * ct_2m1p * st_2m1p;
                double detH = (2*p - 1) * ct_2m2p * st_2m2p;
                double trH = Hxx + Hyy;
                double disc = sqrt(fmax(0.0, trH*trH - 4.0*detH));
                double s2 = 0.5 * (trH - disc);

                double Pxx = dchi * Hx * Hx + chi * Hxx;
                double Pyy = dchi * Hy * Hy + chi * Hyy;
                double Pxy = dchi * Hx * Hy + chi * Hxy;
                double frobW = sqrt(Pxx*Pxx + Pyy*Pyy + 2.0*Pxy*Pxy);

                int_sqrt_detH += sqrt(detH) * dA;
                int_sqrt_detW += facW * sqrt(detH) * dA;
                int_s2_H += s2 * dA;
                int_Dw_F += frobW * dA;
            }
        }
        double exact_detH = M_PI * sqrt((double)(2*p - 1)) / (double)p;
        double bound_detW = 2.0 * M_PI / sqrt((double)p);
        printf("  p=%2d | rel_err=(%.1e, %.1e) | int_sqrt_detH=%.5f (ex=%.5f) | int_sqrt_detW=%.5f (<=%.5f) | int_s2=%.5f | cost|Dw|=%.3f\n",
               p, max_rel_err_detH, max_rel_err_detW, int_sqrt_detH, exact_detH,
               int_sqrt_detW, bound_detW, int_s2_H, int_Dw_F);
        if (!isfinite(int_sqrt_detH) || !isfinite(int_sqrt_detW) || !isfinite(int_s2_H) || !isfinite(int_Dw_F) ||
            fabs(int_sqrt_detH - exact_detH) > 1e-3 || int_sqrt_detW > bound_detW + 1e-6)
            g_violations++;
    }
}

/* =========================================================================
 * TEST 3: Theorem 14.3(1) (Comoving Nested Rigid-Disk Rotations Lower Bound)
 *   J = 1..6 concentric nested disks with alternating signs +-pi/2 and
 *   both thin and fat annuli; compute exact full Frobenius cost int |Db|_F
 *   and symmetric strain cost int |S(Db)|_F vs sqrt(2) * sum |Theta_j| * |D_j|.
 * ========================================================================= */
static void test3_thm14_3_comoving_disks(void) {
    printf("\n=== TEST 3: Theorem 14.3(1) (Comoving Nested Rigid-Disk Symmetric-Strain Bound) ===\n");
    for (int mode = 0; mode < 2; mode++) {
        /* mode 0: thin annuli (eta_j = 0.04 per level); mode 1: fat annuli (r_j / R_j = 0.7) */
        for (int J = 1; J <= 6; J++) {
            double R[8], rcore[8], sgn[8];
            double curR = 0.45;
            for (int j = 0; j < J; j++) {
                R[j] = curR;
                rcore[j] = (mode == 0) ? (curR * 0.94) : (curR * 0.72);
                sgn[j] = (j % 2 == 0) ? +0.5 * M_PI : -0.5 * M_PI;
                curR = rcore[j] * 0.99; /* strictly nested inside previous rigid core! */
            }
            /* Compute exact radial integral of |Db|_F and |S(Db)|_F (concentric => exact radial symmetry!) */
            /* Wait: verify full 2D Jacobian matrix at arbitrary (x, y) on concentric nested disks */
            double cost_full = 0.0, cost_sym = 0.0, lb = 0.0;
            for (int j = 0; j < J; j++) lb += sqrt(2.0) * fabs(sgn[j]) * (M_PI * rcore[j] * rcore[j]);

            /* Integrate radially with 40000 shells across [0, 0.45] at fixed angle phi = 0.7 rad
             * (by rotational invariance of |Db|_F and |S(Db)|_F) */
            const int NR = 40000;
            double dr = 0.45 / NR;
            double cp = cos(0.7), sp = sin(0.7);
            for (int ir = 0; ir < NR; ir++) {
                double rad = (ir + 0.5) * dr;
                double x1 = rad * cp, x2 = rad * sp;
                double bxx = 0.0, bxy = 0.0, byx = 0.0, byy = 0.0;
                for (int j = 0; j < J; j++) {
                    if (rad >= R[j]) continue;
                    double w, dw;
                    if (rad <= rcore[j]) { w = 1.0; dw = 0.0; }
                    else {
                        double du;
                        w = 1.0 - ramp01((rad - rcore[j]) / (R[j] - rcore[j]), &du);
                        dw = -du / (R[j] - rcore[j]);
                    }
                    double g = sgn[j] * w, gp = sgn[j] * dw;
                    bxx += -(gp / rad) * x1 * x2;
                    bxy += -g - (gp / rad) * x2 * x2;
                    byx +=  g + (gp / rad) * x1 * x1;
                    byy +=  (gp / rad) * x1 * x2;
                }
                double frob = sqrt(bxx*bxx + bxy*bxy + byx*byx + byy*byy);
                double s11 = bxx, s22 = byy, s12 = 0.5 * (bxy + byx);
                double sym = sqrt(s11*s11 + s22*s22 + 2.0*s12*s12);
                double dA = 2.0 * M_PI * rad * dr;
                cost_full += frob * dA;
                cost_sym += sym * dA;
            }
            printf("  %s J=%d | cost_full=%.5f | cost_sym=%.5f | LB=%.5f | sym/LB=%.5f | full/LB=%.5f\n",
                   mode == 0 ? "Thin" : "Fat ", J, cost_full, cost_sym, lb,
                   cost_sym / lb, cost_full / lb);
            if (cost_sym < lb * (1.0 - 1e-4) || cost_full < lb * (1.0 - 1e-4))
                g_violations++;
        }
    }
}

/* =========================================================================
 * TEST 4: Theorem 14.3(2) (Exact Cooperman Kernel Bound & 16-Stripe Separation)
 * ========================================================================= */
static void test4_thm14_3_cooperman_16stripes(void) {
    printf("\n=== TEST 4: Theorem 14.3(2) (Cooperman Integral I(w)<=14 & 16-Stripe Separation) ===\n");
    /* 4a: Exact quadrature of 2 + 2*int_{0.5}^{inf} sqrt(2u+1)/u^2 du */
    /* Split [0.5, 1000] via v = 1/u in (0, 2]: 2 * int_0^2 sqrt(2/v + 1) dv */
    const int NQ = 200000;
    double dv = 2.0 / NQ, tail = 0.0;
    for (int i = 0; i < NQ; i++) {
        double v = (i + 0.5) * dv;
        tail += sqrt(2.0 / v + 1.0) * dv;
    }
    double exact_I = 2.0 + 2.0 * tail;
    double bound_I = 2.0 + 8.0 * sqrt(2.0);
    printf("  4a: Cooperman kernel 2 + 2*int_{1/2}^inf sqrt(2u+1)/u^2 du = %.6f <= 2+8sqrt(2) = %.6f < 14\n",
           exact_I, bound_I);
    if (exact_I > bound_I || bound_I >= 14.0) g_violations++;

    /* 4b: Verify 16 shifted stripe sets (8 vertical + 8 horizontal, period P = 2*2^{-k},
     *     shifts m * 2^{-k}/4) separate 100% of pairs with d(z,w) in [2^{-k-1}, 2^{-k})! */
    int missed = 0;
    for (int k = 3; k <= 10; k++) {
        double rk = ldexp(1.0, -k);
        double P = 2.0 * rk;
        for (int t = 0; t < 20000; t++) {
            double zx = rng_u01(), zy = rng_u01();
            double rad = rk * (0.5 + 0.499999 * rng_u01());
            double ang = 2.0 * M_PI * rng_u01();
            double wx = wrap01(zx + rad * cos(ang));
            double wy = wrap01(zy + rad * sin(ang));
            int sep = 0;
            for (int m = 0; m < 8 && !sep; m++) {
                double a = m * 0.25 * rk;
                int cz = (fmod(wrap01(zx - a), P) < 0.5 * P);
                int cw = (fmod(wrap01(wx - a), P) < 0.5 * P);
                if (cz != cw) sep = 1;
                int rz = (fmod(wrap01(zy - a), P) < 0.5 * P);
                int rw = (fmod(wrap01(wy - a), P) < 0.5 * P);
                if (rz != rw) sep = 1;
            }
            if (!sep) missed++;
        }
    }
    printf("  4b: 16-stripe separation across k=3..10 (160,000 random pairs): missed = %d\n", missed);
    if (missed > 0) g_violations += missed;
}

int main(void) {
    test1_thm14_1();
    test2_thm14_2();
    test3_thm14_3_comoving_disks();
    test4_thm14_3_cooperman_16stripes();
    printf("\nTOTAL VIOLATIONS: %d\n", g_violations);
    return g_violations == 0 ? 0 : 1;
}
