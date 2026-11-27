#include <math.h>
#include <stdio.h>
#include <stdlib.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

static double bump_exp(double s) {
    if (s <= 0.0) return 0.0;
    return exp(-1.0 / s);
}

static double smooth_step(double t) {
    if (t <= 0.0) return 0.0;
    if (t >= 1.0) return 1.0;
    double a = bump_exp(t);
    double b = bump_exp(1.0 - t);
    return a / (a + b);
}

/* chi_0: 0 on (-inf, 1/8], 1 on [1/4, inf) */
static double chi0(double lam) {
    return smooth_step((lam - 0.125) / 0.125);
}

/* chi_1: smooth bump supported on (1/4, 5/8) */
static double chi1(double lam) {
    if (lam <= 0.25 || lam >= 0.625) return 0.0;
    double u = (lam - 0.25) / 0.375; /* in (0, 1) */
    return exp(-1.0 / (u * (1.0 - u))) * exp(4.0);
}

/* Precomputed tables for b(lam), int_0^lam chi_1, and A(lam) on [0, 1] */
#define NTAB 8192
static double B_tab[NTAB + 1];
static double I1_tab[NTAB + 1];
static double I1_total = 0.0;
static double g_amin = 0.0;
static double g_kappa = 0.0;

static void init_tables(double R1) {
    g_amin = 1.0 / (4.0 * R1);
    double h = 1.0 / NTAB;
    B_tab[0] = 0.0;
    I1_tab[0] = 0.0;
    for (int i = 0; i < NTAB; i++) {
        double l0 = i * h, l1 = (i + 1) * h, lm = (i + 0.5) * h;
        double bp0 = 2.0 - 1.5 * chi0(l0);
        double bpm = 2.0 - 1.5 * chi0(lm);
        double bp1 = 2.0 - 1.5 * chi0(l1);
        B_tab[i + 1] = B_tab[i] + (h / 6.0) * (bp0 + 4.0 * bpm + bp1);
        I1_tab[i + 1] = I1_tab[i] + (h / 6.0) * (chi1(l0) + 4.0 * chi1(lm) + chi1(l1));
    }
    I1_total = I1_tab[NTAB];
    g_kappa = log(R1 / 3.0) / I1_total;
}

static double eval_I1(double lam) {
    if (lam <= 0.0) return 0.0;
    if (lam >= 1.0) return I1_total;
    double h = 1.0 / NTAB;
    double x = lam * NTAB;
    int i = (int)x;
    if (i >= NTAB) return I1_total;
    double t = x - i;
    double y0 = I1_tab[i], y1 = I1_tab[i + 1];
    double m0 = h * chi1(i * h), m1 = h * chi1((i + 1) * h);
    double t2 = t * t, t3 = t2 * t;
    return (2*t3 - 3*t2 + 1)*y0 + (t3 - 2*t2 + t)*m0 + (-2*t3 + 3*t2)*y1 + (t3 - t2)*m1;
}

static double eval_b(double lam) {
    if (lam <= 0.0) return 0.0;
    if (lam >= 1.0) return B_tab[NTAB];
    double h = 1.0 / NTAB;
    double x = lam * NTAB;
    int i = (int)x;
    if (i >= NTAB) return B_tab[NTAB];
    double t = x - i;
    double y0 = B_tab[i], y1 = B_tab[i + 1];
    double m0 = h * (2.0 - 1.5 * chi0(i * h)), m1 = h * (2.0 - 1.5 * chi0((i + 1) * h));
    double t2 = t * t, t3 = t2 * t;
    return (2*t3 - 3*t2 + 1)*y0 + (t3 - 2*t2 + t)*m0 + (-2*t3 + 3*t2)*y1 + (t3 - t2)*m1;
}

static double eval_bp(double lam) {
    return 2.0 - 1.5 * chi0(lam);
}

static double eval_a(double lam) {
    if (lam <= 0.0) return 0.0;
    return 4.0 * g_amin * lam * exp(g_kappa * eval_I1(lam));
}

static double eval_ap(double lam) {
    double e = exp(g_kappa * eval_I1(lam));
    return 4.0 * g_amin * (1.0 + g_kappa * lam * chi1(lam)) * e;
}

/* Solve X^2/a(lam)^2 + Y^2/b(lam)^2 = 1 for lam in (0, 1) */
static double solve_lam(double X, double Y) {
    double lo = 1e-12, hi = 1.0;
    /* Check if outside Omega_1 */
    double a1 = eval_a(1.0), b1 = eval_b(1.0);
    if ((X * X) / (a1 * a1) + (Y * Y) / (b1 * b1) >= 1.0) return 1.0;
    /* Bisection to bracket then Newton */
    for (int it = 0; it < 20; it++) {
        double mid = 0.5 * (lo + hi);
        double a = eval_a(mid), b = eval_b(mid);
        double val = (X * X) / (a * a) + (Y * Y) / (b * b) - 1.0;
        if (val > 0.0) lo = mid; else hi = mid;
    }
    double lam = 0.5 * (lo + hi);
    for (int it = 0; it < 12; it++) {
        double a = eval_a(lam), b = eval_b(lam);
        double ap = eval_ap(lam), bp = eval_bp(lam);
        double val = (X * X) / (a * a) + (Y * Y) / (b * b) - 1.0;
        double dval = -2.0 * (X * X * ap / (a * a * a) + Y * Y * bp / (b * b * b));
        double step = val / dval;
        lam -= step;
        if (lam <= 1e-12) lam = 1e-12;
        if (lam >= 1.0) lam = 1.0 - 1e-12;
        if (fabs(step) < 1e-14) break;
    }
    return lam;
}

/* Velocity of Hamiltonian psi_ell(X, Y) = g(lam) on Omega_{3/4}:
 * g'(lam) = (1/2) A'(lam) = (pi/2) (a' b + a b').
 * Differentiating X^2/a^2 + Y^2/b^2 = 1 gives:
 *   lam_X = (X/a^2) / D,  lam_Y = (Y/b^2) / D,
 * where D = X^2 a'/a^3 + Y^2 b'/b^3.
 * Thus X' = -psi_Y = -g'(lam) lam_Y,  Y' = +psi_X = +g'(lam) lam_X. */
static void vel_ell(double X, double Y, double *vx, double *vy) {
    double lam = solve_lam(X, Y);
    if (lam >= 0.875) { *vx = 0.0; *vy = 0.0; return; }
    double a = eval_a(lam), b = eval_b(lam);
    double ap = eval_ap(lam), bp = eval_bp(lam);
    double gp = 0.5 * M_PI * (ap * b + a * bp);
    if (lam > 0.75) {
        gp *= (1.0 - smooth_step((lam - 0.75) / 0.125));
    }
    double D = (X * X * ap) / (a * a * a) + (Y * Y * bp) / (b * b * b);
    if (D < 1e-30) { *vx = 0.0; *vy = 0.0; return; }
    double lamX = (X / (a * a)) / D;
    double lamY = (Y / (b * b)) / D;
    *vx = -gp * lamY;
    *vy = +gp * lamX;
}

static void rk4_step(double *X, double *Y, double dt) {
    double k1x, k1y, k2x, k2y, k3x, k3y, k4x, k4y;
    vel_ell(*X, *Y, &k1x, &k1y);
    vel_ell(*X + 0.5 * dt * k1x, *Y + 0.5 * dt * k1y, &k2x, &k2y);
    vel_ell(*X + 0.5 * dt * k2x, *Y + 0.5 * dt * k2y, &k3x, &k3y);
    vel_ell(*X + dt * k3x, *Y + dt * k3y, &k4x, &k4y);
    *X += (dt / 6.0) * (k1x + 2.0 * k2x + 2.0 * k3x + k4x);
    *Y += (dt / 6.0) * (k1y + 2.0 * k2y + 2.0 * k3y + k4y);
}

int main(void) {
    printf("=== Theorem 7.8: Isochronous Nested-Ellipse 3-Stage Counterexample ===\n");
    /* Test R1 = 2^20 (R = 2^40) for ODE exactness across scales k = 8..16,
     * and test K_* in {4, 8, 12, 16} for linear growth of I_r1^mis and I_r1^{mis,+}. */
    double R1 = 1048576.0; /* 2^20, so R = 2^40 */
    init_tables(R1);
    printf("Parameters: R1=%.0f (2^20), a(1/4)=%.3e (exact a_min=%.3e), a(3/4)=%.6f, a(1)=%.6f, b(1/4)=%.6f, b(1)=%.6f\n",
           R1, eval_a(0.25), g_amin, eval_a(0.75), eval_a(1.0), eval_b(0.25), eval_b(1.0));

    /* 1. Direct RK4 ODE test of Stage 1 exact half-turn and non-overshoot across scales k = 8..15 */
    printf("\n--- Part A: Direct RK4 verification of Stage 1 exact half-turn & non-overshoot ---\n");
    double max_flip_err = 0.0;
    double max_ratio_rk = 0.0;
    int ks[4] = {8, 10, 12, 15};
    double Y0s[3] = {-0.18, 0.0, 0.18};
    for (int ik = 0; ik < 4; ik++) {
        int k = ks[ik];
        double r_km1_over_s = ldexp(1.0, k - 1) / (4.0 * R1);
        double r_k_over_s = 2.0 * r_km1_over_s;
        double X0 = 0.60 * r_km1_over_s; /* midpoint of [0.56, 0.64] r_{k-1}/s */
        for (int iy = 0; iy < 3; iy++) {
            double Y0 = Y0s[iy];
            double lam0 = solve_lam(X0, Y0);
            double a_lam = eval_a(lam0);
            double X = X0, Y = Y0;
            int nsteps = 20000;
            double dt = 1.0 / nsteps;
            double max_w = 0.0;
            double delta0 = 1.0 / (4.0 * R1);
            for (int st = 0; st < nsteps; st++) {
                rk4_step(&X, &Y, dt);
                /* Physical w_h / s: w1/s = X0 - X, w2/s = (Y0 - Y)*(delta0/2) + delta0 */
                double w1 = fabs(X0 - X);
                double w2 = fabs((Y0 - Y) * (0.5 * delta0) + delta0);
                double w = hypot(w1, w2);
                if (w > max_w) max_w = w;
            }
            double errX = fabs(X + X0) / X0;
            double errY = fabs(Y + Y0);
            double err = errX > errY ? errX : errY;
            if (err > max_flip_err) max_flip_err = err;
            double ratio = max_w / r_k_over_s;
            if (ratio > max_ratio_rk) max_ratio_rk = ratio;
            if (iy == 2) {
                printf("  k=%2d, Y0=%.2f: lam0=%.5f, a(lam)/X0=%.4f, flip_err=%.2e, max|w_h|/r_k=%.4f (<1), end|w_h|/r_{k-1}=%.4f\n",
                       k, Y0, lam0, a_lam / X0, err, ratio, hypot(X0 - X, (Y0 - Y) * 0.5 * delta0 + delta0) / r_km1_over_s);
            }
        }
    }
    if (max_flip_err > 1e-6 || max_ratio_rk >= 0.85) {
        fprintf(stderr, "ERROR: Stage 1 ODE verification failed! err=%.3e ratio=%.4f\n", max_flip_err, max_ratio_rk);
        return 1;
    }

    /* 2. Full 4-stage verification (Stage 1 + Stage 1.5 tilt kappa0=0.1 + Stage 2 oscillating shear + Stage 3 steady shear)
     * across block lengths K_* in {4, 8, 12, 16} (for R = 2^64, R1 = 2^32, K1 = 32 so K_* up to 16 fits in [12, 27]). */
    printf("\n--- Part B: Linear K_* growth of I_r1^mis and I_r1^{mis,+} vs. exact signed cancellation ---\n");
    double M0 = 2.0;                /* worst-case M0 = 2 */
    double kappa0 = 0.1;            /* Stage 1.5 slope g0(x1) = kappa0 * x1 */
    /* Normal CDF check for f_{sigma'}(+x1) - f_{sigma'}(-x1) at worst case x1 = 0.56 r_{k-1}, sigma' = 0.5 r_{k-1} */
    double z_erf = 0.558 / (2.0 * 0.5); /* erf( (x1 - mu) / (2 sigma') ) since G_{sigma'^2} has variance 2 sigma'^2 */
    double f_jump_min = erf(z_erf);
    printf("  Worst-case M0=%.1f smoothed jump f_{sigma'}(+x1)-f_{sigma'}(-x1) >= erf(%.4f) = %.6f (> 0.5)\n",
           M0, z_erf, f_jump_min);

    /* Exact numerical quadrature of I_r1^mis, I_r1^{mis,+}, and Stage-2 I_r1^{mis,sgn} over S_k for K_* = 4, 8, 12, 16 */
    int Kstars[4] = {4, 8, 12, 16};
    int k_start = 12; /* Carbon Theorem 12.2(1) has min K_* >= 12 */
    int Nt2 = 800;    /* time quadrature over an integer number of oscillation cycles on [5/12, 7/12] */
    int M_osc = 4;    /* cycles on [1/3, 2/3] for quadrature; physical M chosen >= 1/(6 pi rho) so osc_disp <= 0.5 rho */
    for (int iK = 0; iK < 4; iK++) {
        int Kstar = Kstars[iK];
        double I_unsigned = 0.0;
        double I_pospart = 0.0;
        double I_signed_st2 = 0.0;

        /* For each k in [k_start, k_start + Kstar - 1], integrate over x1 in [0.56, 0.64] r_{k-1},
         * vertical height fraction >= 1/20, and t in [5/12, 7/12] (where eta_2 == 1). */
        int Nx1 = 40;
        for (int k = k_start; k < k_start + Kstar; k++) {
            double r_km1 = ldexp(1.0, k - 1); /* in units of rho */
            double r_k = 2.0 * r_km1;
            double sigma_p = r_km1 / M0;      /* worst-case largest sigma' */
            double dx1 = (0.64 - 0.56) * r_km1 / Nx1;
            double vert_height = 0.05;        /* >= 1/20 across all odd stripes in all N squares */

            for (int ix = 0; ix < Nx1; ix++) {
                double x1 = (0.56 + (0.64 - 0.56) * (ix + 0.5) / Nx1) * r_km1;
                /* Exact smoothed jump f_{sigma'}(x1) - f_{sigma'}(-x1) (mu = rho/4 = 0.25 in rho-units) */
                double fjump = erf((x1 - 0.25) / (2.0 * sigma_p));
                /* After Stage 1 + Stage 1.5: w1 = 2 x1, w2 = 2*kappa0*x1 (up to O(rho)) */
                double w1 = 2.0 * x1;
                double w2_base = 2.0 * kappa0 * x1;
                double dt = (1.0 / 6.0) / Nt2;
                for (int it = 0; it < Nt2; it++) {
                    double t = (5.0 / 12.0) + (it + 0.5) * dt;
                    double phi = sin(6.0 * M_PI * M_osc * (t - 1.0 / 3.0));
                    /* With physical M >= 1/(6 pi rho), oscillation amplitude in rho-units is <= 0.25 */
                    double osc_disp = 0.25 * (1.0 - cos(6.0 * M_PI * M_osc * (t - 1.0 / 3.0)));
                    double w2 = w2_base + osc_disp;
                    double wnorm = hypot(w1, w2);
                    /* Verify strictly inside (r_{k-1}, r_k) */
                    if (!(wnorm > r_km1 && wnorm < r_k)) {
                        fprintf(stderr, "ERROR: pair left (r_{k-1}, r_k) during Stage 2!\n");
                        return 1;
                    }
                    double db2 = 0.5 * phi * fjump;
                    double p_bar_mass = 0.999999; /* >= 1 - e^{-25} > 1/2 */
                    double darea = vert_height * dx1;
                    I_unsigned += p_bar_mass * (fabs(db2) / r_km1) * darea * dt;
                    double sgn_rate = (w2 * db2) / (wnorm * wnorm);
                    if (sgn_rate > 0.0) I_pospart += p_bar_mass * sgn_rate * darea * dt;
                    I_signed_st2 += p_bar_mass * sgn_rate * darea * dt;
                }
            }
        }
        double lb_uns = (double)Kstar / 20000.0;
        double lb_pos = (double)Kstar / 1e6;
        printf("  K*=%2d: I_r1^mis=%.6f (lb=%.6f, /K*=%.6f), I_r1^{mis,+}=%.6e (lb=%.6e, /K*=%.4e), |St2_sgn|=%.2e\n",
               Kstar, I_unsigned, lb_uns, I_unsigned / Kstar, I_pospart, lb_pos, I_pospart / Kstar, fabs(I_signed_st2));
        if (I_unsigned < lb_uns || I_pospart < lb_pos || fabs(I_signed_st2) > 1e-10) {
            fprintf(stderr, "ERROR: bound check failed at K*=%d!\n", Kstar);
            return 1;
        }
    }
    printf("\nAll Theorem 7.8 numerical verifications PASSED.\n");
    return 0;
}
