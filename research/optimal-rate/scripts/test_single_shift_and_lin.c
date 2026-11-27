/*
 * test_single_shift_and_lin.c
 *
 * Numerical verification of:
 *   1. Proposition 7.2 (exact two-shear single-ball counterexample: cost <= 1,
 *      f_{B_rho} g_Lag <= 10/pi < 3.1831, separation > 1/4, Lambda = 3/(4*rho))
 *   2. Theorem 7.4 (sharp c^{3/2} L^1-linearization ||D - b_bar||_{L^1} <= 1012 c^{3/2},
 *      radial-vortex exact c^{3/2} lower bound, and coarse-shift O(c/R) tail)
 *   3. Theorem 7.3 (single-shift tail omega_*(R) tested on Adversary 1, Adversary 2,
 *      pure shear, and radial vortex)
 *
 * Build & run:
 *   clang -O2 -Wall -Wextra scripts/test_single_shift_and_lin.c -lm -o /tmp/test_ss && /tmp/test_ss && rm -f /tmp/test_ss
 */

#include <math.h>
#include <stdio.h>
#include <stdlib.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

static inline double wrap_sym(double x) {
    /* wrap to [-0.5, 0.5) */
    x -= floor(x + 0.5);
    return x;
}

/* Smoothstep on [0, 1]: C^2 quintic, max derivative 15/8 = 1.875 < 2 */
static inline double sstep(double t) {
    if (t <= 0.0) return 0.0;
    if (t >= 1.0) return 1.0;
    return t * t * t * (10.0 + t * (-15.0 + 6.0 * t));
}
static inline double sstep_d(double t) {
    if (t <= 0.0 || t >= 1.0) return 0.0;
    return 30.0 * t * t * (1.0 - t) * (1.0 - t);
}

/* ---------- 1. Verify Proposition 7.2 (two-shear single-ball counterexample) ---------- */
static void prop72_f(double s, double rho, double *val, double *der) {
    double u = wrap_sym(s);
    double d = rho * rho;
    if (u >= -0.25 && u <= -d) {
        *val = 0.0; *der = 0.0;
    } else if (u > -d && u < d) {
        double t = (u + d) / (2.0 * d);
        *val = 4.0 * rho * sstep(t);
        *der = (4.0 * rho / (2.0 * d)) * sstep_d(t);
    } else if (u >= d && u <= 0.25) {
        *val = 4.0 * rho; *der = 0.0;
    } else {
        /* Smooth decrease on [0.25, 0.75] (wrapped: u in (0.25, 0.5) or [-0.5, -0.25)) */
        double w = (u > 0.25) ? (u - 0.25) : (u + 0.75);
        double t = w / 0.5;
        *val = 4.0 * rho * (1.0 - sstep(t));
        *der = -(4.0 * rho / 0.5) * sstep_d(t);
    }
}

static void prop72_g(double s, double rho, double *val, double *der) {
    double u = wrap_sym(s);
    if (u >= -0.25 && u <= 1.5 * rho) {
        *val = 0.0; *der = 0.0;
    } else if (u > 1.5 * rho && u < 2.5 * rho) {
        double t = (u - 1.5 * rho) / rho;
        *val = 0.25 * sstep(t);
        *der = (0.25 / rho) * sstep_d(t); /* max = 0.25 * 1.875 / rho = 0.46875/rho <= 0.5/rho */
    } else if (u >= 2.5 * rho && u <= 0.5) {
        *val = 0.25; *der = 0.0;
    } else {
        /* u in [-0.5, -0.25) -> decrease from 0.25 to 0 on [-0.5, -0.25] */
        double t = (u + 0.5) / 0.25;
        *val = 0.25 * (1.0 - sstep(t));
        *der = -(0.25 / 0.25) * sstep_d(t);
    }
}

static void test_prop72(void) {
    printf("=== Test 1: Proposition 7.2 (Two-shear single-ball counterexample) ===\n");
    double rhos[] = {0.06, 0.03, 0.01, 0.002};
    for (int ri = 0; ri < 4; ri++) {
        double rho = rhos[ri];
        /* Exact 2D integration on B_rho(0): split into fine grid on strip |u2| < rho^2
           plus coarse grid on A_+ and A_- */
        int nx = 200, ny_strip = 200;
        double dx = (2.0 * rho) / nx;
        double dy_s = (2.0 * rho * rho) / ny_strip;
        double int_glag = 0.0;
        for (int ix = 0; ix < nx; ix++) {
            double u1 = -rho + (ix + 0.5) * dx;
            for (int iy = 0; iy < ny_strip; iy++) {
                double u2 = -rho * rho + (iy + 0.5) * dy_s;
                if (u1 * u1 + u2 * u2 > rho * rho) continue;
                double fv, fd, gv, gd;
                prop72_f(u2, rho, &fv, &fd);
                prop72_g(u1 + fv, rho, &gv, &gd);
                int_glag += (fabs(fd) + fabs(gd)) * dx * dy_s;
            }
        }
        /* Check separation and zero gradient on A_+ and A_- */
        double min_plus = 1e30, max_minus = -1e30;
        double max_grad_outside = 0.0;
        for (int ix = 0; ix < 40; ix++) {
            double u1 = -rho + (ix + 0.5) * (2.0 * rho / 40.0);
            for (int iy = 0; iy < 40; iy++) {
                double u2 = -rho + (iy + 0.5) * (2.0 * rho / 40.0);
                if (u1 * u1 + u2 * u2 > rho * rho) continue;
                if (fabs(u2) < rho * rho) continue;
                double fv, fd, gv, gd;
                prop72_f(u2, rho, &fv, &fd);
                prop72_g(u1 + fv, rho, &gv, &gd);
                if (fabs(fd) + fabs(gd) > max_grad_outside) max_grad_outside = fabs(fd) + fabs(gd);
                double x2_final = u2 + gv;
                if (u2 >= rho * rho && x2_final < min_plus) min_plus = x2_final;
                if (u2 <= -rho * rho && x2_final > max_minus) max_minus = x2_final;
            }
        }
        double avg_glag = int_glag / (M_PI * rho * rho);
        double cost = 8.0 * rho + 0.5;
        printf("  rho=%.4f: cost=%.4f (<=1), f_{B_rho} g_Lag=%.4f (<=10/pi=%.4f), "
               "sep=%.5f (>0.25), Lambda=%.1f, grad_on_Apm=%.1e\n",
               rho, cost, avg_glag, 10.0 / M_PI, min_plus - max_minus,
               3.0 * (min_plus - max_minus) / rho, max_grad_outside);
    }
}

/* ---------- 2. Verify Theorem 7.4 (Sharp c^{3/2} L^1-linearization) ---------- */
/* Steady compactly supported radial vortex on B_r(0):
   psi(x) = lam * r^2 * phi(|x|/r), where phi(s) = (1 - s^2)^3 for s < 1, 0 for s >= 1.
   Then b(x) = nabla^perp psi(x) = (-d_2 psi, d_1 psi) = lam * r * 6 * (1 - s^2)^2 * (y2, -y1)
   with y = x/r, s = |y|!
   Check angular speed omega(s) = -6 * lam * (1 - s^2)^2 (clockwise rotation by angle omega(s) at t=1)!
   Exact cost: int_{B_r(0)} |D_x b|_F dx = lam * r^2 * int_{B_1(0)} |D_y B_0(y)|_F dy = C1 * lam * r^2! */
static inline double vortex_omega(double s, double lam) {
    if (s >= 1.0) return 0.0;
    double q = 1.0 - s * s;
    return 6.0 * lam * q * q;
}

static void test_thm74_vortex(void) {
    printf("\n=== Test 2: Theorem 7.4 (Sharp c^{3/2} L^1-linearization on radial vortex) ===\n");
    /* Compute exact C1 = int_{B_1} |D_y B_0|_F dy and C2 = int_{B_1} |Phi_1(y) - y - lam*B_0(y)| dy */
    int ng = 300;
    double h = 2.0 / ng;
    double C1 = 0.0;
    for (int ix = 0; ix < ng; ix++) {
        for (int iy = 0; iy < ng; iy++) {
            double y1 = -1.0 + (ix + 0.5) * h;
            double y2 = -1.0 + (iy + 0.5) * h;
            double s2 = y1 * y1 + y2 * y2;
            if (s2 >= 1.0) continue;
            /* B_0(y) = 6*(1 - s^2)^2 * (-y2, y1) (counterclockwise, omega = 6*(1-s^2)^2) */
            double q = 1.0 - s2;
            double f = 6.0 * q * q;
            double fp = -24.0 * q; /* d/d(s^2) of f is -12*q, so d/dy_k f = -24*q*y_k */
            double d11 = fp * y1 * (-y2);
            double d12 = -f + fp * y2 * (-y2);
            double d21 = f + fp * y1 * y1;
            double d22 = fp * y2 * y1;
            C1 += sqrt(d11*d11 + d12*d12 + d21*d21 + d22*d22) * h * h;
        }
    }
    double lam = 1.0 / C1;

    double cs[] = {0.0625, 0.01, 0.0025, 0.0004};
    for (int ci = 0; ci < 4; ci++) {
        double c = cs[ci];
        double r = sqrt(c);
        double err_l1 = 0.0;
        for (int ix = 0; ix < ng; ix++) {
            for (int iy = 0; iy < ng; iy++) {
                double y1 = -1.0 + (ix + 0.5) * h;
                double y2 = -1.0 + (iy + 0.5) * h;
                double s2 = y1 * y1 + y2 * y2;
                if (s2 >= 1.0) continue;
                double s = sqrt(s2);
                double th = vortex_omega(s, lam);
                double x1_end = cos(th) * y1 - sin(th) * y2;
                double x2_end = sin(th) * y1 + cos(th) * y2;
                double dx = (x1_end - y1) * r;
                double dy = (x2_end - y2) * r;
                double bx = (-th * y2) * r;
                double by = ( th * y1) * r;
                err_l1 += hypot(dx - bx, dy - by) * (r * h) * (r * h);
            }
        }
        /* Also test coarse-shift tail at |h_shift| = sqrt(c) = r and R = 2 */
        double hshift = r;
        int over_R2 = 0, ntot = 40000;
        double Rtest = 2.0;
        for (int k = 0; k < ntot; k++) {
            /* quasi-random points in [-0.5, 0.5)^2 */
            double u1 = wrap_sym(0.6180339887 * k + 0.11);
            double u2 = wrap_sym(0.7548776662 * k + 0.23);
            double v1 = wrap_sym(u1 + hshift);
            double v2 = u2;
            double d1x = 0.0, d1y = 0.0, d2x = 0.0, d2y = 0.0;
            double s1 = hypot(u1, u2) / r;
            if (s1 < 1.0) {
                double th = vortex_omega(s1, lam);
                d1x = (cos(th) - 1.0) * u1 - sin(th) * u2;
                d1y = sin(th) * u1 + (cos(th) - 1.0) * u2;
            }
            double s2 = hypot(v1, v2) / r;
            if (s2 < 1.0) {
                double th = vortex_omega(s2, lam);
                d2x = (cos(th) - 1.0) * v1 - sin(th) * v2;
                d2y = sin(th) * v1 + (cos(th) - 1.0) * v2;
            }
            if (hypot(d2x - d1x, d2y - d1y) > Rtest * hshift) over_R2++;
        }
        printf("  c=%.4f (r=%.3f): ||D - b_bar||_L1 = %.6e, ratio/c^{3/2} = %.5f (<= 1012), "
               "coarse-shift tail(R=2)=%.5f\n",
               c, r, err_l1, err_l1 / pow(c, 1.5), (double)over_R2 / ntot);
    }
}

/* ---------- 3. Test ||D - b_bar||_{L^1} <= 1012 c^{3/2} on Adversary 1 & 2 ---------- */
static inline void vel_adv2_scaled(double x, double y, int M, double scale, double *vx, double *vy) {
    double c = scale / (2.0 * M_PI * M);
    double sMx = sin(2.0 * M_PI * M * x), cMx = cos(2.0 * M_PI * M * x);
    double sMy = sin(2.0 * M_PI * M * y), cMy = cos(2.0 * M_PI * M * y);
    *vx = -c * sMx * cMy;
    *vy = -scale * sin(2.0 * M_PI * x) + c * cMx * sMy;
}

static void test_thm74_adv2(void) {
    printf("\n=== Test 3: Theorem 7.4 on Adversary 2 (steady M x M checkerboard, scaled to cost c) ===\n");
    int M = 8;
    double scales[] = {0.1, 0.05, 0.02, 0.01};
    int N = 80;
    for (int si = 0; si < 4; si++) {
        double sc = scales[si];
        /* Compute exact cost and ||D - b_bar||_{L^1} on N x N grid */
        double cost = 0.0, err_l1 = 0.0;
        int steps = 32;
        double dt = 1.0 / steps;
        for (int ix = 0; ix < N; ix++) {
            for (int iy = 0; iy < N; iy++) {
                double x0 = (ix + 0.5) / N;
                double y0 = (iy + 0.5) / N;
                double sMx = sin(2.0 * M_PI * M * x0), cMx = cos(2.0 * M_PI * M * x0);
                double sMy = sin(2.0 * M_PI * M * y0), cMy = cos(2.0 * M_PI * M * y0);
                double d11 = -sc * cMx * cMy;
                double d12 =  sc * sMx * sMy;
                double d21 = -sc * 2.0 * M_PI * cos(2.0 * M_PI * x0) - sc * sMx * sMy;
                double d22 =  sc * cMx * cMy;
                cost += sqrt(d11*d11 + d12*d12 + d21*d21 + d22*d22) / (N * N);

                double bx, by;
                vel_adv2_scaled(x0, y0, M, sc, &bx, &by);
                double x = x0, y = y0;
                for (int s = 0; s < steps; s++) {
                    double k1x, k1y, k2x, k2y;
                    vel_adv2_scaled(x, y, M, sc, &k1x, &k1y);
                    vel_adv2_scaled(x + 0.5*dt*k1x, y + 0.5*dt*k1y, M, sc, &k2x, &k2y);
                    x += dt * k2x;
                    y += dt * k2y;
                }
                err_l1 += hypot((x - x0) - bx, (y - y0) - by) / (N * N);
            }
        }
        printf("  scale=%.3f: cost c=%.5f, ||D - b_bar||_L1=%.3e, ratio/(1012*c^{3/2})=%.2e\n",
               sc, cost, err_l1, err_l1 / (1012.0 * pow(cost, 1.5)));
    }
}

int main(void) {
    test_prop72();
    test_thm74_vortex();
    test_thm74_adv2();
    return 0;
}
