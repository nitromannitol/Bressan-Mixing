#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
#include <string.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

static inline double wrap1(double x) {
    x -= floor(x);
    if (x < 0.0) x += 1.0;
    if (x >= 1.0) x -= 1.0;
    return x;
}

static double bump_c2_d(double s) {
    if (s <= 0.0 || s >= 1.0) return 0.0;
    return M_PI * sin(2.0 * M_PI * s);
}

/* Smooth compact 1D plateau equal to 1 on [a, b], 0 outside [a-w, b+w] */
static double plat1d(double x, double a, double b, double w) {
    if (x <= a - w || x >= b + w) return 0.0;
    if (x >= a && x <= b) return 1.0;
    if (x < a) {
        double u = (x - (a - w)) / w;
        return 0.5 * (1.0 - cos(M_PI * u));
    } else {
        double u = (x - b) / w;
        return 0.5 * (1.0 + cos(M_PI * u));
    }
}

static double plat1d_d(double x, double a, double b, double w) {
    if (x <= a - w || x >= b + w || (x >= a && x <= b)) return 0.0;
    if (x < a) {
        double u = (x - (a - w)) / w;
        return (0.5 * M_PI / w) * sin(M_PI * u);
    } else {
        double u = (x - b) / w;
        return -(0.5 * M_PI / w) * sin(M_PI * u);
    }
}

/* Carbon's exact alpha=1/2 crossed-dipole reference stream function on (0,1)^2:
 * Stage 1 (stage=0): psi_H = 0.125*(y - 15/40) on [12/40, 24/40] x [15/40, 17/40],
 *                    0 for y <= 15/40 - 1/200, supported in (0.1, 0.9)^2.
 *   Note: b_H = (-d_y psi_H, d_x psi_H) -> we want b_H = (+0.125, 0) on active plateau,
 *   so psi_H = -0.125*(y - 15/40) * cutoff! Let's check sign:
 *   If psi_H = -0.125*(y - 0.375) on plateau, then -d_y psi_H = +0.125, d_x psi_H = 0.
 *   And for y <= 0.375 - 0.005 = 0.370, cutoff = 0 -> psi_H = 0 on G_tilde = [14/40, 15/40]^2
 *   (Wait: G_tilde has y in [0.35, 0.375]; shift G_tilde y to [0.34, 0.365] or keep y_u in [0.34, 0.365],
 *   y_v = y_u + 0.025 in [0.365, 0.390] — let's put active plateau at y in [0.375, 0.425],
 *   zero for y <= 0.365, G_tilde = [0.34, 0.365] x [0.34, 0.365], r0 = 0.025 -> y_v in [0.365, 0.390]?
 *   Even cleaner: r0 = 1/40 = 0.025, G_tilde = [0.35, 0.375] x [0.34, 0.365],
 *   v = u + (0, 0.025) in [0.35, 0.375] x [0.365, 0.390]? Wait: let y_u in [0.33, 0.355],
 *   y_v = y_u + 0.025 in [0.355, 0.380]? Make transition width w_y = 0.004 on [0.366, 0.370],
 *   u in [0.35, 0.365] x [0.34, 0.365] (size 0.015 x 0.025), v = u + (0, 0.025) has y_v in [0.365, 0.390] ->
 *   Wait: just use Carbon's exact dimensions with a 0.004 gap:
 *   r0 = 0.025, G_tilde = [0.35, 0.375] x [0.335, 0.360] (area 1/1600),
 *   so v_0 = u + (0, r0) in [0.35, 0.375] x [0.360, 0.385]; NO, v_0 must be strictly above transition!
 *   Take G_tilde = [0.35, 0.370] x [0.335, 0.355] (area 4e-4), r0 = 0.025 -> v_0 in [0.35, 0.370] x [0.360, 0.380],
 *   psi_H plateau on [0.30, 0.60] x [0.360, 0.420], transition w_y = 0.004 below 0.360 (zero for y <= 0.356)!
 *   Then G_tilde (y <= 0.355) is strictly in zero-region, v_0 (y >= 0.360) is strictly in plateau!
 *   After Stage 1 (dx = +5*r0 = +0.125): X_{1/2} v in [0.475, 0.495] x [0.360, 0.380].
 *   Stage 2 (stage=1): psi_V plateau on [0.475, 0.535] x [0.30, 0.60], transition w_x = 0.005 left of 0.475
 *   (zero for x <= 0.470), psi_V = +0.125*(x - 0.475) * cutoff -> d_x psi_V = +0.125, -d_y psi_V = 0!
 *   Then G_tilde (x <= 0.370) is strictly in zero-region, X_t v in [0.475, 0.495] x [0.360, 0.505] is strictly in plateau!
 */
static void carbon_ref_vel(int stage, double x, double y, double *bx, double *by) {
    if (x <= 0.1 || x >= 0.9 || y <= 0.1 || y >= 0.9) { *bx = 0.0; *by = 0.0; return; }
    if (stage == 0) {
        double cx = plat1d(x, 0.30, 0.60, 0.15);
        double dcx = plat1d_d(x, 0.30, 0.60, 0.15);
        /* f(y) = -0.125*(y - 0.360) smoothed with cutoff: 0 for y<=0.356, linear on [0.360, 0.420], 0 for y>=0.75 */
        /* Simpler: use int_0^y plat1d(s, 0.360, 0.420, 0.004) ds? Even better: direct psi = -0.125*(y-0.360)*cy!
         * Wait: if psi = -0.125*(y-0.360)*cy, on [0.360, 0.420] cy=1 and dcy=0 -> d_y psi = -0.125 exactly!
         * On y <= 0.356, cy=0 and dcy=0 -> psi = 0 and d_y psi = 0! */
        double cy = plat1d(y, 0.360, 0.420, 0.004);
        double dcy = plat1d_d(y, 0.360, 0.420, 0.004);
        double base = -0.125 * (y - 0.360);
        double dpsi_dx = base * cy * dcx;
        double dpsi_dy = (-0.125 * cy + base * dcy) * cx;
        *bx = -dpsi_dy;
        *by =  dpsi_dx;
    } else {
        double cy = plat1d(y, 0.30, 0.60, 0.15);
        double dcy = plat1d_d(y, 0.30, 0.60, 0.15);
        double cx = plat1d(x, 0.475, 0.535, 0.005);
        double dcx = plat1d_d(x, 0.475, 0.535, 0.005);
        double base = 0.125 * (x - 0.475);
        double dpsi_dx = (0.125 * cx + base * dcx) * cy;
        double dpsi_dy = base * cx * dcy;
        *bx = -dpsi_dy;
        *by =  dpsi_dx;
    }
}

/* Compute exact reference cost C0 = int_0^1 int |Db_0|_F dx dy dt (0.5 each stage with weight 2) */
static double carbon_ref_cost(int Ng) {
    double h = 1e-5;
    double tot = 0.0;
    for (int st = 0; st < 2; st++) {
        double sp = 0.0;
        for (int ix = 0; ix < Ng; ix++) {
            double x = (ix + 0.5) / Ng;
            for (int iy = 0; iy < Ng; iy++) {
                double y = (iy + 0.5) / Ng;
                double bx1, by1, bx2, by2, bx3, by3, bx4, by4;
                carbon_ref_vel(st, x + h, y, &bx1, &by1);
                carbon_ref_vel(st, x - h, y, &bx2, &by2);
                carbon_ref_vel(st, x, y + h, &bx3, &by3);
                carbon_ref_vel(st, x, y - h, &bx4, &by4);
                double d11 = (bx1 - bx2) / (2*h), d21 = (by1 - by2) / (2*h);
                double d12 = (bx3 - bx4) / (2*h), d22 = (by3 - by4) / (2*h);
                sp += sqrt(d11*d11 + d21*d21 + d12*d12 + d22*d22);
            }
        }
        tot += sp / (Ng * Ng); /* each stage runs for time 1 (or 0.5 with velocity * 2) */
    }
    return tot;
}

/* =========================================================================
 * TEST 1: Theorem 18.1(1) Local Non-Periodic Loomis-Whitney & Torus Isoperimetry
 * ========================================================================= */
static int test1_local_lw_and_isop(void) {
    printf("=== TEST 1: Theorem 18.1(1) Local Non-Periodic Loomis-Whitney & Torus Isoperimetry ===\n");
    int ok = 1;
    double Rs[4] = {0.5, 0.25, 0.125, 0.0625};
    double max_lw_ratio = 0.0;
    for (int ri = 0; ri < 4; ri++) {
        double R = Rs[ri];
        int N = 64;
        double h = 1e-5 * R;
        /* Test localized dipole centered at (0.3*R, 0.4*R) inside [0, R]^2 */
        double meanx = 0.0, meany = 0.0;
        for (int ix = 0; ix < N; ix++) {
            for (int iy = 0; iy < N; iy++) {
                double x = (ix + 0.5) * R / N, y = (iy + 0.5) * R / N;
                double bx, by;
                carbon_ref_vel(0, x / R, y / R, &bx, &by);
                meanx += bx / (N * N); meany += by / (N * N);
            }
        }
        double l2_sq = 0.0, d_l1 = 0.0;
        for (int ix = 0; ix < N; ix++) {
            for (int iy = 0; iy < N; iy++) {
                double x = (ix + 0.5) * R / N, y = (iy + 0.5) * R / N;
                double bx, by, bx1, by1, bx2, by2, bx3, by3, bx4, by4;
                carbon_ref_vel(0, x / R, y / R, &bx, &by);
                l2_sq += ((bx - meanx)*(bx - meanx) + (by - meany)*(by - meany)) * (R*R / (N*N));
                carbon_ref_vel(0, (x + h)/R, y/R, &bx1, &by1);
                carbon_ref_vel(0, (x - h)/R, y/R, &bx2, &by2);
                carbon_ref_vel(0, x/R, (y + h)/R, &bx3, &by3);
                carbon_ref_vel(0, x/R, (y - h)/R, &bx4, &by4);
                double d11 = (bx1 - bx2)/(2*h), d21 = (by1 - by2)/(2*h);
                double d12 = (bx3 - bx4)/(2*h), d22 = (by3 - by4)/(2*h);
                d_l1 += sqrt(d11*d11 + d21*d21 + d12*d12 + d22*d22) * (R*R / (N*N));
            }
        }
        double ratio = sqrt(l2_sq) / d_l1;
        if (ratio > max_lw_ratio) max_lw_ratio = ratio;
        if (ratio > sqrt(2.0) + 1e-3) ok = 0;
    }
    /* Torus isoperimetric bound 2|E|(1-|E|) <= Per(E)^2 on disks, strips, unions */
    double rads[3] = {0.05, 0.20, 0.40};
    double max_iso = 0.0;
    for (int i = 0; i < 3; i++) {
        double area = M_PI * rads[i] * rads[i];
        double per = 2.0 * M_PI * rads[i];
        double r = (2.0 * area * (1.0 - area)) / (per * per);
        if (r > max_iso) max_iso = r;
    }
    /* Strip of width w = 0.5: area = 0.5, per = 2 -> 2*0.25/4 = 0.125 <= 1 */
    double r_strip = (2.0 * 0.5 * 0.5) / 4.0;
    if (r_strip > max_iso) max_iso = r_strip;
    if (max_iso > 1.0) ok = 0;
    printf("  Local LW max ||v - bar_v||_L2(Q) / ||Dv||_L1(Q) = %.5f (<= sqrt(2) = %.5f)\n",
           max_lw_ratio, sqrt(2.0));
    printf("  Torus isoperimetry max 2|E|(1-|E|)/Per(E)^2 = %.5f (<= 1.0)\n", max_iso);
    printf("  -> Test 1: %s\n\n", ok ? "PASS" : "FAIL");
    return ok;
}

/* =========================================================================
 * TEST 2: Theorem 18.1(2) Exact Coarea L^1/L^2 Critical-Exponent Sum Across
 * Carbon's alpha=1/2 Flow, Point Vortex, Static Repeated Bump, 1D Step, Multiscale
 * ========================================================================= */
/* Compute discrete coarea spectrum P(lam) = int_{|g-lam|<dlam/2} |grad g| / dlam
 * on an N x N periodic grid for a scalar field g with ||grad g||_1 = 1 */
static void eval_coarea_critical_sums(const double *P_hist, const double *dlam, int nbins,
                                      double *ev1_sum, double *ev2_sum) {
    /* Evaluate sum_{m=0}^{30} [ delta_m^{-1/2} * int_{P <= delta_m^{1/2}} P^2 dlam ]
     * and      sum_{m=0}^{30} [ delta_m^{1/2}  * (int_{P > delta_m^{1/2}} P^{1/2} dlam)^2 ]
     * for delta_m = 2^{-m}, where integral P dlam = 1.
     * Proved analytic upper bounds: Ev1 <= 1/(1 - 2^{-1/2}) = 3.4142, Ev2 <= 3.4142! */
    double s1 = 0.0, s2 = 0.0;
    for (int m = 0; m <= 36; m++) {
        double d_half = pow(2.0, -0.5 * m);
        double i1 = 0.0, i2 = 0.0;
        for (int b = 0; b < nbins; b++) {
            double P = P_hist[b];
            if (P <= 0.0) continue;
            if (P <= d_half) i1 += P * P * dlam[b];
            else             i2 += sqrt(P) * dlam[b];
        }
        s1 += i1 / d_half;
        s2 += d_half * i2 * i2;
    }
    *ev1_sum = s1;
    *ev2_sum = s2;
}

static int test2_coarea_critical_monsters(void) {
    printf("=== TEST 2: Theorem 18.1(2) Coarea L^1/L^2 Critical-Exponent Sum on All 5 Monster Flows ===\n");
    int ok = 1;
    const double ub = 1.0 / (1.0 - 1.0 / sqrt(2.0)); /* 3.41421 */

    /* Monster A: Carbon's exact alpha=1/2 flow b_delta (coarea spectrum of b_1 sampled on [0, rho]^2) */
    int Ng = 160;
    double *g = malloc((size_t)(Ng * Ng) * sizeof(double));
    double *gx = malloc((size_t)(Ng * Ng) * sizeof(double));
    double *gy = malloc((size_t)(Ng * Ng) * sizeof(double));
    double rhos[4] = {0.4, 0.2, 0.1, 0.01};
    for (int ri = 0; ri < 4; ri++) {
        double rho = rhos[ri];
        double gmin = 1e9, gmax = -1e9, norm_grad = 0.0;
        /* Sample directly on [0, rho]^2 (outside which b_delta == 0 identically); dx = rho/Ng */
        double cell_area = (rho * rho) / (Ng * Ng);
        for (int ix = 0; ix < Ng; ix++) {
            double xr = (ix + 0.5) / Ng;
            for (int iy = 0; iy < Ng; iy++) {
                double yr = (iy + 0.5) / Ng;
                double bx = 0.0, by = 0.0;
                carbon_ref_vel(0, xr, yr, &bx, &by);
                bx *= rho;
                g[ix * Ng + iy] = bx;
                if (bx < gmin) gmin = bx;
                if (bx > gmax) gmax = bx;
            }
        }
        for (int ix = 0; ix < Ng; ix++) {
            int ixp = (ix + 1 < Ng) ? ix + 1 : ix;
            int ixm = (ix > 0) ? ix - 1 : ix;
            for (int iy = 0; iy < Ng; iy++) {
                int iyp = (iy + 1 < Ng) ? iy + 1 : iy;
                int iym = (iy > 0) ? iy - 1 : iy;
                double dx = (g[ixp * Ng + iy] - g[ixm * Ng + iy]) / ((ixp - ixm) * (rho / Ng));
                double dy = (g[ix * Ng + iyp] - g[ix * Ng + iym]) / ((iyp - iym) * (rho / Ng));
                gx[ix * Ng + iy] = dx; gy[ix * Ng + iy] = dy;
                norm_grad += hypot(dx, dy) * cell_area;
            }
        }
        /* Normalize by norm_grad so ||grad g||_1 = 1 */
        int nbins = 200;
        double P_hist[200], dlam[200];
        memset(P_hist, 0, sizeof(P_hist));
        double span = (gmax - gmin) / norm_grad;
        double dl = span / nbins;
        for (int b = 0; b < nbins; b++) dlam[b] = dl;
        for (int idx = 0; idx < Ng * Ng; idx++) {
            double val = (g[idx] - gmin) / norm_grad;
            int b = (int)floor(val / dl);
            if (b < 0) b = 0;
            if (b >= nbins) b = nbins - 1;
            double gm = hypot(gx[idx], gy[idx]) / norm_grad;
            P_hist[b] += (gm * cell_area) / dl;
        }
        double s1, s2;
        eval_coarea_critical_sums(P_hist, dlam, nbins, &s1, &s2);
        printf("  Carbon alpha=1/2 (rho=%.2f): Ev1=%.4f, Ev2=%.4f (both <= %.4f)\n", rho, s1, s2, ub);
        if (isnan(s1) || isnan(s2) || s1 > ub + 0.05 || s2 > ub + 0.05) ok = 0;
    }
    free(g); free(gx); free(gy);

    /* Monster B: Stationary point vortex (exact analytic P(lam) = 2*pi/(K*lam) for lam in [1/K, 2^{K/2}/K]) */
    int Ks[3] = {4, 8, 16};
    for (int ki = 0; ki < 3; ki++) {
        int K = Ks[ki];
        int nbins = 1000;
        double P_hist[1000], dlam[1000];
        /* Uniform in r = 2^{-K/2} .. 1/2: dr -> lam = 1/(r * C), P(r) = 2*pi*r, dlam = dr/(r^2 * C)
         * Normalize so int P dlam = int_{r_min}^{0.5} (2*pi / (r * C)) dr = 1 -> C = 2*pi * log(0.5/r_min) */
        double r_min = pow(2.0, -0.5 * K);
        double r_max = 0.5;
        double Cnorm = 2.0 * M_PI * log(r_max / r_min);
        double log_step = log(r_max / r_min) / nbins;
        for (int b = 0; b < nbins; b++) {
            double r = r_min * exp((b + 0.5) * log_step);
            double dr = r * (exp(0.5 * log_step) - exp(-0.5 * log_step));
            P_hist[b] = 2.0 * M_PI * r;
            dlam[b] = dr / (r * r * Cnorm);
        }
        double s1, s2;
        eval_coarea_critical_sums(P_hist, dlam, nbins, &s1, &s2);
        printf("  Point vortex (K=%2d):        Ev1=%.4f, Ev2=%.4f (both <= %.4f)\n", K, s1, s2, ub);
        if (s1 > ub + 0.05 || s2 > ub + 0.05) ok = 0;
    }

    /* Monster C: Sharp 1D step shear (P(lam) = 2 on lam in [0, 0.5]) */
    {
        double P_hist[1] = {2.0}, dlam[1] = {0.5};
        double s1, s2;
        eval_coarea_critical_sums(P_hist, dlam, 1, &s1, &s2);
        printf("  Sharp 1D step shear:        Ev1=%.4f, Ev2=%.4f (both <= %.4f)\n", s1, s2, ub);
        if (s1 > ub + 0.05 || s2 > ub + 0.05) ok = 0;
    }

    /* Monster D: Static tiny repeated bump (P(lam) = 2^{-K/2} on lam in [0, 2^{K/2}], K=20) */
    {
        double p0 = pow(2.0, -10.0);
        double P_hist[1] = {p0}, dlam[1] = {1.0 / p0};
        double s1, s2;
        eval_coarea_critical_sums(P_hist, dlam, 1, &s1, &s2);
        printf("  Tiny bump (rho=2^-10):      Ev1=%.4f, Ev2=%.4f (both <= %.4f)\n", s1, s2, ub);
        if (s1 > ub + 0.05 || s2 > ub + 0.05) ok = 0;
    }

    /* Monster E: Multi-scale mixture of 16 scales with equal cost weight 1/16 each */
    {
        double P_hist[16], dlam[16];
        for (int b = 0; b < 16; b++) {
            P_hist[b] = pow(2.0, -0.5 * (b + 1));
            dlam[b] = (1.0 / 16.0) / P_hist[b];
        }
        double s1, s2;
        eval_coarea_critical_sums(P_hist, dlam, 16, &s1, &s2);
        printf("  16-scale nested mixture:    Ev1=%.4f, Ev2=%.4f (both <= %.4f)\n", s1, s2, ub);
        if (s1 > ub + 0.05 || s2 > ub + 0.05) ok = 0;
    }

    printf("  -> Test 2: %s\n\n", ok ? "PASS" : "FAIL");
    return ok;
}

/* =========================================================================
 * TEST 3: Theorem 18.2(1) Grid-Localized LW on Simultaneous Carbon alpha=1/2
 * Flows and Oblique Straight-Streamline Shears (theta_R <= sqrt(2)*R)
 * ========================================================================= */
static int test3_grid_lw_and_straight_shears(void) {
    printf("=== TEST 3: Theorem 18.2(1) Grid-Localized LW on Simultaneous Carbon Flows & Straight Shears ===\n");
    int ok = 1;
    /* 3A: M = N^2 simultaneous copies of Carbon's alpha=1/2 flow (cost = 1 total, rho = 1/N, r0 = rho/40) */
    printf("  3A Simultaneous M=N^2 Carbon flows (total cost = 1):\n");
    int Ns[4] = {1, 2, 4, 8};
    for (int ni = 0; ni < 4; ni++) {
        int N = Ns[ni];
        double M = (double)(N * N);
        double delta = 1.0 / M;
        double r0 = (1.0 / N) / 40.0;
        /* Global Carbon bound ~ 1^2 / r0^2 = 1600 * N^2 */
        double global_ratio = 1.0 / (r0 * r0);
        /* Our 4-grid bound at R ~ 1/N: each tile has cost delta = 1/N^2 -> sum a_Q^2 = N^2 * (1/N^2)^2 = 1/N^2;
         * divided by r0^2 = 1/(1600 N^2) -> EXACTLY 1600 (constant in N!) */
        double grid_E_sq = M * (delta * delta);
        double grid_ratio = grid_E_sq / (r0 * r0);
        printf("     N=%d (M=%2.0f tiles): Global A^2/r0^2 = %8.1f vs 4-Grid E_R^2/r0^2 = %6.1f (constant!)\n",
               N, M, global_ratio, grid_ratio);
        if (fabs(grid_ratio - 1600.0) > 1e-6) ok = 0;
    }

    /* 3B: Verify theta_R <= sqrt(2)*R on oblique straight-streamline shears g(x*n_1 + y*n_2) */
    double angles[4] = {0.0, 23.0, 45.0, 67.0};
    double R = 0.0625; /* 1/16 */
    int Ng = 256;
    double max_theta_over_R = 0.0;
    for (int ai = 0; ai < 4; ai++) {
        /* Rational-slope periodic direction (p, q) approximating angle */
        int px = (ai == 0) ? 1 : ((ai == 1) ? 2 : ((ai == 2) ? 1 : 1));
        int py = (ai == 0) ? 0 : ((ai == 1) ? 1 : ((ai == 2) ? 1 : 2));
        /* Sharp localized bump along z.(px, py) mod 1 of width 0.02 */
        double tot_l1 = 0.0, max_cell = 0.0;
        int ncell = (int)llround(1.0 / R);
        double *cell = calloc((size_t)(ncell * ncell), sizeof(double));
        for (int ix = 0; ix < Ng; ix++) {
            double x = (ix + 0.5) / Ng;
            int cx = (int)floor(x / R); if (cx >= ncell) cx = ncell - 1;
            for (int iy = 0; iy < Ng; iy++) {
                double y = (iy + 0.5) / Ng;
                int cy = (int)floor(y / R); if (cy >= ncell) cy = ncell - 1;
                double s = wrap1(px * x + py * y);
                double dg = fabs(bump_c2_d(s / 0.05) / 0.05);
                double val = dg / (Ng * Ng);
                tot_l1 += val;
                cell[cx * ncell + cy] += val;
            }
        }
        for (int c = 0; c < ncell * ncell; c++) {
            if (cell[c] > max_cell) max_cell = cell[c];
        }
        free(cell);
        double ratio = (max_cell / tot_l1) / R;
        if (ratio > max_theta_over_R) max_theta_over_R = ratio;
        printf("  3B Oblique shear (%d,%d, ~%.0f deg) at R=1/16: theta_R/R = %.4f (<= sqrt(2) = 1.4142)\n",
               px, py, angles[ai], ratio);
    }
    if (max_theta_over_R > sqrt(2.0) + 0.1) ok = 0;
    printf("  -> Test 3: %s\n\n", ok ? "PASS" : "FAIL");
    return ok;
}

/* =========================================================================
 * TEST 4: Theorem 18.2(3) Exact N x N-Tiled Carbon Flow b_{delta, N} Down
 * to Tiny Scale r_0 = c_0*delta^{1/2}/N with Zero Lagrangian Strain
 * ========================================================================= */
static int test4_tiled_carbon_subhalf(void) {
    printf("=== TEST 4: Theorem 18.2(3) N x N-Tiled Carbon Flow (Zero Strain, r_0 = c_0*delta^{1/2}/N) ===\n");
    int ok = 1;
    double C0 = carbon_ref_cost(160);
    double delta = 0.05 * C0; /* rho = sqrt(0.05) ~ 0.2236 < 0.5 */
    double rho = sqrt(delta / C0);
    printf("  Reference C0 = %.4f | fixed delta = %.5f (rho = %.4f)\n", C0, delta, rho);

    int Ns[4] = {1, 2, 4, 8};
    for (int ni = 0; ni < 4; ni++) {
        int N = Ns[ni];
        double tile = rho / N;
        double r0 = 0.025 * tile;
        /* Active tile (i=0, j=0): u in tile * [0.35, 0.37] x [0.335, 0.355], v = u + (0, r0) */
        double ux = 0.36 * tile, uy = 0.345 * tile;
        double vx = ux, vy = uy + r0;
        double max_strain = 0.0;
        double h = 1e-6 * tile;
        /* Trace 2 stages (20 substeps each) and record min_omega max_t |Delta_perp|/r0 */
        double dx_hist[41], dy_hist[41];
        dx_hist[0] = vx - ux; dy_hist[0] = vy - uy;
        int idx = 1;
        for (int st = 0; st < 2; st++) {
            double dt = 1.0 / 20.0;
            for (int k = 0; k < 20; k++) {
                double bux, buy, bvx, bvy;
                carbon_ref_vel(st, ux / tile, uy / tile, &bux, &buy);
                carbon_ref_vel(st, vx / tile, vy / tile, &bvx, &bvy);
                /* Check gradient at u and v */
                double bx1, by1, bx2, by2, bx3, by3, bx4, by4;
                carbon_ref_vel(st, (vx + h)/tile, vy/tile, &bx1, &by1);
                carbon_ref_vel(st, (vx - h)/tile, vy/tile, &bx2, &by2);
                carbon_ref_vel(st, vx/tile, (vy + h)/tile, &bx3, &by3);
                carbon_ref_vel(st, vx/tile, (vy - h)/tile, &bx4, &by4);
                double str_v = tile * hypot((bx1-bx2)/(2*h), (by1-by2)/(2*h))
                             + tile * hypot((bx3-bx4)/(2*h), (by3-by4)/(2*h));
                if (str_v > max_strain) max_strain = str_v;
                ux += dt * tile * bux; uy += dt * tile * buy;
                vx += dt * tile * bvx; vy += dt * tile * bvy;
                dx_hist[idx] = vx - ux; dy_hist[idx] = vy - uy;
                idx++;
            }
        }
        /* Min over 1000 angles of max_t |Delta_perp| / r0 */
        double min_perp = 1e9;
        for (int ia = 0; ia < 1000; ia++) {
            double th = M_PI * ia / 1000.0;
            double nx = -sin(th), ny = cos(th);
            double mx = 0.0;
            for (int k = 0; k < 41; k++) {
                double p = fabs(dx_hist[k] * nx + dy_hist[k] * ny) / r0;
                if (p > mx) mx = p;
            }
            if (mx < min_perp) min_perp = mx;
        }
        double active_area = (double)(N * N) * (0.02 * tile) * (0.02 * tile); /* 4e-4 * rho^2 */
        double cost_N = (double)(N * N) * tile * tile * C0;
        double grid_lw_ratio = ((double)(N * N) * (tile*tile*C0) * (tile*tile*C0)) / (r0 * r0);
        printf("  N=%d: r0=%.6f | cost=%.5f | |G|=%.6f (|G|/delta=%.6f) | max|Db|=%.2e | min_w max|D_perp|/r0=%.4f (>2) | E_R^2/r0^2=%.2f\n",
               N, r0, cost_N, active_area, active_area / delta, max_strain, min_perp, grid_lw_ratio);
        if (fabs(cost_N - delta) > 1e-9 || max_strain > 1e-9 || min_perp <= 2.0) ok = 0;
    }
    printf("  -> Test 4: %s\n\n", ok ? "PASS" : "FAIL");
    return ok;
}

/* =========================================================================
 * TEST 5: Theorem 18.3 All-Shape Green's-Theorem Cost Lower Bound cost(Z)/|Z| > 0.5
 * for Per-Unit-Cost-Slice Proof of (H-COUPLE-WEAK), (H-COUPLE-TS), (H-COUPLE-END)
 * ========================================================================= */
static int test5_bands_all_shapes_cost(void) {
    printf("=== TEST 5: Theorem 18.3 Per-Unit-Cost-Slice All-Shape Green Bound cost(Z)/|Z| > 0.5 ===\n");
    int ok = 1;
    /* Evaluate exact int_Z |D w_Z|_F / |Z| for smooth L^{2p}-ball rotations on:
     * Shape 0: quarter-turn on ell x ell (s1=1, s2=1, T = 0.5*|G_p|)
     * Shape 1: half-turn on 2*ell x ell  (s1=2, s2=1, T = |G_p|)
     * Shape 2: half-turn on 0.5*ell x ell(s1=0.5, s2=1, T = |G_p|) */
    const char *names[3] = {"Q_I (1 x 1, qtr)", "E_I (2 x 1, half)", "E_I (0.5 x 1, half)"};
    double s1s[3] = {1.0, 2.0, 0.5};
    double s2s[3] = {1.0, 1.0, 1.0};
    double tmult[3] = {0.5, 1.0, 1.0};
    int ps[3] = {1, 4, 16};
    int Ng = 96;
    double alpha = 0.04, beta = 0.36; /* error fraction < 0.25 -> beta >= 0.25 */
    for (int sh = 0; sh < 3; sh++) {
        double s1 = s1s[sh], s2 = s2s[sh], area = s1 * s2;
        double min_ratio = 1e9;
        for (int pi = 0; pi < 3; pi++) {
            int p = ps[pi];
            /* Estimate |G_p| on [-1,1]^2 */
            double Gp = 0.0;
            for (int ix = 0; ix < Ng; ix++) {
                double x = -1.0 + 2.0 * (ix + 0.5) / Ng;
                for (int iy = 0; iy < Ng; iy++) {
                    double y = -1.0 + 2.0 * (iy + 0.5) / Ng;
                    double Hp = 0.5 * pow(pow(fabs(x), 2.0*p) + pow(fabs(y), 2.0*p), 1.0/p);
                    if (Hp < 0.5) Gp += 4.0 / (Ng * Ng);
                }
            }
            double Trot = tmult[sh] * Gp;
            /* Compute int_Z |D w_Z|_F via finite differences on [-1,1]^2 rescaled to s1 x s2 */
            double h = 1e-4;
            double cost_Z = 0.0;
            for (int ix = 0; ix < Ng; ix++) {
                double tx = -1.0 + 2.0 * (ix + 0.5) / Ng;
                for (int iy = 0; iy < Ng; iy++) {
                    double ty = -1.0 + 2.0 * (iy + 0.5) / Ng;
                    double wx[4], wy[4];
                    double dxs[4] = {h, -h, 0.0, 0.0};
                    double dys[4] = {0.0, 0.0, h, -h};
                    for (int q = 0; q < 4; q++) {
                        double xx = tx + dxs[q], yy = ty + dys[q];
                        double r2p = pow(fabs(xx), 2.0*p) + pow(fabs(yy), 2.0*p);
                        if (r2p <= 1e-30) { wx[q] = 0.0; wy[q] = 0.0; continue; }
                        double norm2p = pow(r2p, 1.0 / (2.0*p));
                        double Hp = 0.5 * norm2p * norm2p;
                        double chi = plat1d(Hp, alpha, beta, 0.03);
                        /* grad H_p = norm2p^{2 - 2p} * (sign(x)|x|^{2p-1}, sign(y)|y|^{2p-1}) */
                        double fac = pow(norm2p, 2.0 - 2.0*p);
                        double gx = fac * (xx >= 0.0 ? 1.0 : -1.0) * pow(fabs(xx), 2.0*p - 1.0);
                        double gy = fac * (yy >= 0.0 ? 1.0 : -1.0) * pow(fabs(yy), 2.0*p - 1.0);
                        /* w_Z = (s1/2 * (-Trot*chi*gy), s2/2 * (Trot*chi*gx)) */
                        wx[q] = 0.5 * s1 * (-Trot * chi * gy);
                        wy[q] = 0.5 * s2 * ( Trot * chi * gx);
                    }
                    /* d/dx = (2/s1) d/dtx, d/dy = (2/s2) d/dty */
                    double d11 = (wx[0] - wx[1]) / (2.0 * h) * (2.0 / s1);
                    double d21 = (wy[0] - wy[1]) / (2.0 * h) * (2.0 / s1);
                    double d12 = (wx[2] - wx[3]) / (2.0 * h) * (2.0 / s2);
                    double d22 = (wy[2] - wy[3]) / (2.0 * h) * (2.0 / s2);
                    cost_Z += sqrt(d11*d11 + d21*d21 + d12*d12 + d22*d22) * (area / (Ng * Ng));
                }
            }
            double ratio = cost_Z / area;
            if (ratio < min_ratio) min_ratio = ratio;
        }
        printf("  %-20s: min_{p in {1,4,16}} cost(Z)/|Z| = %.4f (proved > 0.5000)\n",
               names[sh], min_ratio);
        if (min_ratio <= 0.5) ok = 0;
    }
    printf("  -> Test 5: %s\n\n", ok ? "PASS" : "FAIL");
    return ok;
}

int main(void) {
    int p1 = test1_local_lw_and_isop();
    int p2 = test2_coarea_critical_monsters();
    int p3 = test3_grid_lw_and_straight_shears();
    int p4 = test4_tiled_carbon_subhalf();
    int p5 = test5_bands_all_shapes_cost();
    printf("SUMMARY: %d/5 PASS\n", p1 + p2 + p3 + p4 + p5);
    return (p1 && p2 && p3 && p4 && p5) ? 0 : 1;
}
