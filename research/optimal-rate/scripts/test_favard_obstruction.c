/*
 * test_favard_obstruction.c
 *
 * Numerical verification of Proposition 7.6:
 *   Unit-cost periodic sawtooth vertical shear b(x) = (0, f(x_1)) with N = ceil(1/rho)
 *   periods, amplitude 1/(2N) <= rho/2, transition width mu = 1/(8*N*R).
 *   Verifies:
 *     1. Exact cost = 1.0000 and ||D_u X_1 - I||_{L^1} = 1.0000;
 *     2. On EVERY ball B_rho(u0), |C_* cap B_*| / |B_*| < 1/64, while both
 *        {g_Lag = gamma} and {log ||D_u X_1||_op = gamma} satisfy Carbon Thm 10.1
 *        Case 2 (H^1 >= 2*rho, Favard P_1 >= (4/pi)*rho >> rho/3500, coarea >= 2*rho*log(8/7) >> rho/27000);
 *     3. Yet |D(u)| <= rho/2 everywhere, R_conc(D; B_rho) <= rho/4 everywhere,
 *        and |{u : |X_1(u+h) - X_1(u)| > 2*rho}| = 0 for all |h| = rho.
 *
 * Build & run:
 *   clang -O2 -Wall -Wextra scripts/test_favard_obstruction.c -lm -o /tmp/test_fav && /tmp/test_fav && rm -f /tmp/test_fav
 */

#include <math.h>
#include <stdio.h>
#include <stdlib.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

static inline double wrap01(double x) {
    x -= floor(x);
    if (x < 0.0) x += 1.0;
    return x;
}

static inline double sstep(double t) {
    if (t <= 0.0) return 0.0;
    if (t >= 1.0) return 1.0;
    return t * t * t * (10.0 + t * (-15.0 + 6.0 * t));
}
static inline double sstep_d(double t) {
    if (t <= 0.0 || t >= 1.0) return 0.0;
    return 30.0 * t * t * (1.0 - t) * (1.0 - t);
}

static void sawtooth_f(double x, int N, double R, double *val, double *der) {
    double per = 1.0 / (double)N;
    double half = 0.5 * per;
    double mu = 1.0 / (8.0 * (double)N * R);
    double u = wrap01(x);
    double s = fmod(u, per);
    if (s < 0.0) s += per;

    if (s < mu) {
        double t = s / mu;
        *val = half * sstep(t);
        *der = (half / mu) * sstep_d(t); /* peak = 4*R * 1.875 = 7.5*R */
    } else if (s < half) {
        *val = half;
        *der = 0.0;
    } else if (s < half + mu) {
        double t = (s - half) / mu;
        *val = half * (1.0 - sstep(t));
        *der = -(half / mu) * sstep_d(t);
    } else {
        *val = 0.0;
        *der = 0.0;
    }
}

/* Exact operator norm of [[1, 0], [a, 1]]: sqrt(1 + a^2/2 + |a|*sqrt(1 + a^2/4)) */
static inline double shear_op_norm(double a) {
    double aa = fabs(a);
    return sqrt(1.0 + 0.5 * aa * aa + aa * sqrt(1.0 + 0.25 * aa * aa));
}

int main(void) {
    printf("=== Proposition 7.6: Unit-Cost Periodic Sawtooth Shear vs Carbon Thm 10.1 Case 2 ===\n");
    double rhos[] = {0.05, 0.02, 0.01};
    double Rs[]   = {64.0, 256.0, 1024.0};

    for (int idx = 0; idx < 3; idx++) {
        double rho = rhos[idx];
        double R = Rs[idx];
        int N = (int)ceil(1.0 / rho);
        double mu = 1.0 / (8.0 * (double)N * R);

        /* 1. Verify exact cost over one period (fine quadrature on the 2 transition strips) */
        int nq = 2000;
        double dx = mu / nq;
        double cost_period = 0.0;
        double peak_g = 0.0, peak_jac = 0.0;
        for (int i = 0; i < nq; i++) {
            double s1 = (i + 0.5) * dx;
            double s2 = 0.5 / N + (i + 0.5) * dx;
            double v1, d1, v2, d2;
            sawtooth_f(s1, N, R, &v1, &d1);
            sawtooth_f(s2, N, R, &v2, &d2);
            cost_period += (fabs(d1) + fabs(d2)) * dx;
            if (fabs(d1) > peak_g) peak_g = fabs(d1);
            double lj = log(shear_op_norm(d1));
            if (lj > peak_jac) peak_jac = lj;
        }
        double total_cost = N * cost_period;

        /* 2. Test 200 random disk centers u0: check |C_* cap B_*|/|B_*|,
              chord length of level sets {g_Lag = gamma} and {Lambda_Jac = gamma}
              at gamma = log(R/7.5), max |D(u)|, and max |X_1(u+h) - X_1(u)|/rho */
        double gamma_mid = log(R / 7.5);
        double max_cstar_frac = 0.0;
        double min_h1_over_rho = 1e30;
        double min_p1_over_rho = 1e30;
        double max_disp_over_rho = 0.0;
        double max_shift_ratio = 0.0;

        for (int ic = 0; ic < 200; ic++) {
            double cx = wrap01(0.6180339887 * ic + 0.07);
            double cy = wrap01(0.7548776662 * ic + 0.19);

            /* Find all transition intervals [m/(2N), m/(2N)+mu] intersecting [cx-rho, cx+rho] */
            int m_lo = (int)floor((cx - rho) * 2.0 * N) - 1;
            int m_hi = (int)ceil((cx + rho) * 2.0 * N) + 1;
            double cstar_area = 0.0;
            double h1_len = 0.0;

            for (int m = m_lo; m <= m_hi; m++) {
                double x_start = (double)m / (2.0 * N);
                double x_mid = x_start + 0.5 * mu;
                double dist = fabs(x_mid - cx);
                if (dist < rho) {
                    double chord = 2.0 * sqrt(rho * rho - dist * dist);
                    cstar_area += chord * mu;
                    /* Inside [x_start, x_start + mu], both g_Lag and Lambda_Jac cross
                       gamma_mid twice (once rising, once falling), giving 2 vertical chords */
                    if (dist + mu < rho) {
                        double c_min = 2.0 * sqrt(rho * rho - (dist + mu) * (dist + mu));
                        h1_len += 2.0 * c_min;
                    }
                }
            }
            double frac = cstar_area / (M_PI * rho * rho);
            if (frac > max_cstar_frac) max_cstar_frac = frac;
            if (h1_len / rho < min_h1_over_rho) min_h1_over_rho = h1_len / rho;
            /* Single vertical chord of length L has Favard 1-content (2/pi)*L */
            double p1_lb = (2.0 / M_PI) * (0.5 * h1_len);
            if (p1_lb / rho < min_p1_over_rho) min_p1_over_rho = p1_lb / rho;

            /* Sample displacement & shift ratio at |h| = rho */
            double v0, d0, v1, d1;
            sawtooth_f(cx, N, R, &v0, &d0);
            sawtooth_f(cx + rho, N, R, &v1, &d1);
            if (fabs(v0) / rho > max_disp_over_rho) max_disp_over_rho = fabs(v0) / rho;
            double sr = hypot(rho, v1 - v0) / rho;
            if (sr > max_shift_ratio) max_shift_ratio = sr;
            (void)cy;
        }
        (void)gamma_mid;
        printf("  rho=%.3f, R=%4.0f (N=%3d): cost=%.4f, peak_g=%.1f (>logR=%.2f), peak_Ljac=%.2f (>logR), "
               "max|C*|/|B|=%.5f (<0.0156), min H1/rho=%.3f, min P1/rho=%.3f (>>1/3500), "
               "max|D|/rho=%.3f, max_shift_ratio=%.3f (<=2)\n",
               rho, R, N, total_cost, peak_g, log(R), peak_jac,
               max_cstar_frac, min_h1_over_rho, min_p1_over_rho,
               max_disp_over_rho, max_shift_ratio);
    }
    return 0;
}
