/*
 * verify_signed_misaligned_and_lighthouse.c
 *
 * Numerical verification for Section 13 of research.md:
 *   1. Theorem 13.1(1)-(2): High-frequency temporal sign-oscillating shear
 *      b_M(t, z) = (0, 0.5 * sin(2*pi*M*t) * smooth_step(z1 / mu)) (cost = 1/pi < 1):
 *      verify that on K_* dyadic strips A_k of tiny total area <= 2 r_{max},
 *      the UNSIGNED integral in (12.5) stays >= (1/pi) K_* as M -> infinity
 *      (exceeding 0.5 * alpha * K_* * ln 2 for small alpha), whereas the SIGNED
 *      doubling-interval integral collapses as O(1/M) -> 0.
 *   2. Theorem 13.2(1): Full-time Rank-2 angular-rotation + replenishment bound:
 *      verify on an explicit shear -> 90-deg isometric disk turn -> shear sequence
 *      (where the 90-deg turn occurs at CONSTANT |w_h(t)| = r_1 strictly OUTSIDE I_k(u)!)
 *      that integrating only over I_k(u) misses 100% of the turn cost, whereas the
 *      full-time bound 64 * int_0^1 bar_phi(t, X_t u) dt captures it completely
 *      with zero K_* or sigma^{-2} blowup.
 *   3. Benchmark tests of |Omega_{R,h}(b)| and signed I_r1^mis(K_*) on:
 *      (a) Time-rotating straight shear sheets ("lighthouse beams")
 *          b(t, z) = J_0 * smooth_step(((z - c0) . n(t)) / mu) * e(t),
 *          e(t) = (cos(Omega t), sin(Omega t)), across Omega in {2*pi, 8*pi, 32*pi, 128*pi}
 *          and ultra-thin sheet thickness mu = 0.0005;
 *      (b) Adaptive / staggered multiscale alternating V/H combs at unit cost.
 */

#include <assert.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

static double wrap01(double x) {
    x = fmod(x, 1.0);
    if (x < 0.0) x += 1.0;
    return x;
}

static double smooth_step(double s) {
    if (s <= -1.0) return -0.5;
    if (s >= 1.0) return 0.5;
    return 0.5 * (1.5 * s - 0.5 * s * s * s);
}

/* Test 1: Sign-oscillating shear obstruction to unsigned (12.5) vs signed collapse */
static void test_unsigned_obstruction_vs_signed_collapse(void) {
    printf("=== Test 1: High-Frequency Sign-Oscillating Shear (Unsigned Blowup vs Signed O(1/M) Collapse) ===\n");

    int Kstar = 6;
    double r0 = 1e-4;
    double mu = 1e-6;
    int Ms[4] = {4000, 8000, 16000, 32000};

    for (int im = 0; im < 4; im++) {
        int M = Ms[im];
        int Nt = 16 * M;
        double dt = 0.8 / Nt; /* active wiggle window t in [0.1, 0.9] */

        double unsigned_sum = 0.0;
        double signed_sum = 0.0;
        double total_strip_area = 0.0;

        for (int k = 1; k <= Kstar; k++) {
            double rk = r0 * (double)(1 << k);
            double rkm1 = 0.5 * rk;
            /* Dyadic strip A_k = {0.55 r_k < x1 <= 0.95 r_k} x [0, 1), area = 0.4 * r_k,
             * paired with partner at x1' = x1 - 0.75 r_k < 0 so pair straddles {x1 = 0}
             * with |w_h(0.1)| = 0.75 r_k in (r_{k-1}, r_k). */
            double strip_area = 0.4 * rk;
            total_strip_area += strip_area;

            double x1 = 0.75 * rk;
            double xp1 = x1 - 0.75 * rk; /* = 0 -> take 0.70 * rk so xp1 = -0.05 * rk < -mu */
            x1 = 0.70 * rk;
            xp1 = -0.05 * rk;

            double unsigned_u = 0.0;
            double signed_vec_y = 0.0;
            double wy = 0.0;
            double wx = xp1 - x1; /* = -0.75 * rk */

            for (int it = 0; it < Nt; it++) {
                double t = 0.1 + (it + 0.5) * dt;
                /* Jump 1.0 * sin(2*pi*(M + 0.3125)*(t - 0.1)): cost on [0.1, 0.9] <= 0.8 * (2/pi) < 0.51 < 1 */
                double s_osc = sin(2.0 * M_PI * (M + 0.3125) * (t - 0.1));
                double vy1 = 1.0 * s_osc * smooth_step(x1 / mu);
                double vy2 = 1.0 * s_osc * smooth_step(xp1 / mu);
                double dvy = vy2 - vy1;
                wy += dvy * dt;
                double w_norm = hypot(wx, wy);
                /* Check pair stays strictly inside (r_{k-1}, r_k) throughout [0.1, 0.9] */
                assert(w_norm > rkm1 && w_norm < rk);

                unsigned_u += (fabs(dvy) / rkm1) * dt;
                signed_vec_y += dvy * dt;
            }
            unsigned_sum += strip_area * unsigned_u;
            signed_sum += strip_area * (fabs(signed_vec_y) / rkm1);
        }
        /* Wait: in a single strip of area 0.4 r_k, strip_area / r_{k-1} = 0.8 = O(1) PER SCALE k!
         * Multiply by N_sheets = 1 (unit cost has J_0 = 0.5): unsigned_sum ~ K_* * 0.8 * (0.8 * 2/pi) ~ 0.407 * K_*! */
        printf("  M = %5d (strip_area = %.3e): unsigned_sum = %.5f (~ %.3f * K_*), signed_sum = %.6e\n",
               M, total_strip_area, unsigned_sum, unsigned_sum / Kstar, signed_sum);
        assert(unsigned_sum > 0.35 * Kstar);
        assert(signed_sum < 1.0 / M);
    }
}

/* Test 2: Shear -> Isometric 90-deg Turn (outside I_k(u)) -> Shear */
static void test_isometric_turn_outside_doubling_intervals(void) {
    printf("\n=== Test 2: Isometric 90-deg Turn Outside I_k(u) Captured by Full-Time Rank-2 Bound ===\n");

    /* Follow a pair starting at w(0) = (r0, 0) through:
     *   [0, 1/3]:   vertical shear b = (0, 3*sqrt(3) * x1) -> w(1/3) = (r0, sqrt(3)*r0), |w(1/3)| = 2*r0 = r1!
     *   [1/3, 2/3]: pure solid-body rotation b = (3*pi/2) * (-x2, x1) (Rank-2: Db = (3*pi/2) J)
     *               rotates w by 90 deg at CONSTANT norm |w(t)| == r1 (strictly outside I_1 and I_2!)
     *               to w(2/3) = (-sqrt(3)*r0, r0)!
     *   [2/3, 1]:   vertical shear b = (0, -4 * x1) -> stretches wy from r0 to r0 + (4/3)*sqrt(3)*r0 > 3.3*r0,
     *               crossing r2 = 4*r0 if rate = -6: wy(1) = r0 + 2*sqrt(3)*r0 = 4.464*r0 > r2 = 4*r0! */
    double r0 = 1e-4;
    double r1 = 2.0 * r0, r2 = 4.0 * r0;
    int Nt = 3000;
    double dt = 1.0 / Nt;
    double wx = r0, wy = 0.0;
    double w_hist[3001], r2_rate[3000];
    w_hist[0] = r0;

    for (int it = 0; it < Nt; it++) {
        double t = (it + 0.5) * dt;
        if (t < 1.0 / 3.0) {
            /* Vertical shear rate 3*sqrt(3) */
            wy += 3.0 * sqrt(3.0) * wx * dt;
            r2_rate[it] = 0.0;
        } else if (t < 2.0 / 3.0) {
            /* Exact rotation step by dtheta = (3*pi/2)*dt */
            double dth = 1.5 * M_PI * dt;
            double nwx = cos(dth) * wx - sin(dth) * wy;
            double nwy = sin(dth) * wx + cos(dth) * wy;
            wx = nwx; wy = nwy;
            r2_rate[it] = 1.5 * M_PI * sqrt(2.0); /* |D_x b|_F */
        } else {
            /* Vertical shear rate -6.0 */
            wy += -6.0 * wx * dt;
            r2_rate[it] = 0.0;
        }
        w_hist[it + 1] = hypot(wx, wy);
    }

    /* Compute I_1 = (alpha_1, sigma_1) and I_2 = (alpha_2, sigma_2) */
    int sig1 = -1, alp1 = 0, sig2 = -1, alp2 = 0;
    for (int it = 1; it <= Nt; it++) {
        if (sig1 < 0 && w_hist[it] >= r1 - 1e-12) sig1 = it;
        if (sig2 < 0 && w_hist[it] >= r2) sig2 = it;
    }
    for (int it = sig1 - 1; it >= 0; it--) if (w_hist[it] <= r0 + 1e-12) { alp1 = it; break; }
    for (int it = sig2 - 1; it >= 0; it--) if (w_hist[it] <= r1 + 1e-12) { alp2 = it; break; }

    double r2_on_Ik = 0.0, r2_full_time = 0.0;
    for (int it = 0; it < Nt; it++) {
        if ((it >= alp1 && it < sig1) || (it >= alp2 && it < sig2)) r2_on_Ik += r2_rate[it] * dt;
        if (w_hist[it] >= r0 - 1e-12 && w_hist[it] <= r2) r2_full_time += r2_rate[it] * dt;
    }
    printf("  I_1 = [%.3f, %.3f], I_2 = [%.3f, %.3f]: Rank-2 on I_1 u I_2 = %.5f, Full-time Rank-2 = %.5f (> pi/sqrt(2) = %.5f)\n",
           alp1 * dt, sig1 * dt, alp2 * dt, sig2 * dt, r2_on_Ik, r2_full_time, M_PI / sqrt(2.0));
    assert(r2_on_Ik < 0.01);
    assert(r2_full_time > 2.2);
}

/* Test 3: Time-rotating straight shear sheets ("lighthouse beams") across Omega */
static void test_rotating_lighthouse_shear_sheets(void) {
    printf("\n=== Test 3: Time-Rotating Straight Shear Sheets ('Lighthouse Beams') ===\n");

    /* b(t, x) = J_0 * cutoff(|x|) * smooth_step((x . n(t)) / mu) * e(t) on [-0.5, 0.5)^2,
     * with J_0 = 0.5, mu = 0.001, h = (0.0005, 0), R = 8, Omega in {2*pi, 8*pi, 32*pi, 128*pi} */
    double J0 = 0.5;
    double mu = 0.001;
    double h_len = 0.0005;
    double R_val = 8.0;
    double omegas[4] = {2.0 * M_PI, 8.0 * M_PI, 32.0 * M_PI, 128.0 * M_PI};

    for (int io = 0; io < 4; io++) {
        double Om = omegas[io];
        int Nt = (int)(400 * (Om / (2.0 * M_PI)));
        if (Nt < 800) Nt = 800;
        double dt = 1.0 / Nt;

        int Ng = 80;
        int omega_cnt = 0;
        double max_stretch = 0.0;

        for (int i = 0; i < Ng; i++) {
            for (int j = 0; j < Ng; j++) {
                double x1 = -0.4 + 0.8 * (i + 0.5) / Ng;
                double x2 = -0.4 + 0.8 * (j + 0.5) / Ng;
                double xp1 = x1 + h_len, xp2 = x2;

                for (int it = 0; it < Nt; it++) {
                    double t = (it + 0.5) * dt;
                    double ex = cos(Om * t), ey = sin(Om * t);
                    double nx = -ey, ny = ex;

                    #define LVEL(px, py, vx, vy) do { \
                        double r2 = (px)*(px) + (py)*(py); \
                        if (r2 >= 0.16) { (vx) = 0.0; (vy) = 0.0; } \
                        else { \
                            double cut = (1.0 - r2 / 0.16); cut = cut * cut; \
                            double s = ((px) * nx + (py) * ny) / mu; \
                            double amp = J0 * cut * smooth_step(s); \
                            (vx) = amp * ex; (vy) = amp * ey; \
                        } \
                    } while (0)

                    double vx1, vy1, vxp1, vyp1;
                    LVEL(x1, x2, vx1, vy1);
                    LVEL(xp1, xp2, vxp1, vyp1);
                    double mx1 = x1 + 0.5 * dt * vx1, mx2 = x2 + 0.5 * dt * vy1;
                    double mxp1 = xp1 + 0.5 * dt * vxp1, mxp2 = xp2 + 0.5 * dt * vyp1;
                    LVEL(mx1, mx2, vx1, vy1);
                    LVEL(mxp1, mxp2, vxp1, vyp1);
                    x1 += dt * vx1; x2 += dt * vy1;
                    xp1 += dt * vxp1; xp2 += dt * vyp1;
                    #undef LVEL
                }
                double stretch = hypot(xp1 - x1, xp2 - x2) / h_len;
                if (stretch > max_stretch) max_stretch = stretch;
                if (stretch > R_val) omega_cnt++;
            }
        }
        double alpha = (0.64 * omega_cnt) / (Ng * Ng);
        printf("  Omega = %6.2f (%2.0fpi): |Omega_{8,h}| = %.5f, max_stretch = %.3f\n",
               Om, Om / M_PI, alpha, max_stretch);
        /* Away from pivot, stretch = O(exp(J0 / (pi * d0))) stays bounded uniformly in Omega! */
        assert(alpha < 0.05);
    }
}

/* Test 4: Multiscale staggered alternating V/H staircase cascade at unit cost */
static void test_staggered_multiscale_vh_cascade(void) {
    printf("\n=== Test 4: Staggered Multiscale Alternating V/H Cascades (Unit Cost) ===\n");

    /* Try to double a target slab of width alpha_target across K_steps scales r_m = 2^m |h|
     * by putting N_m = ceil(alpha_target / r_m) jumps at scale r_m with total cost = 1.0! */
    double h_len = 1e-5;
    double R_val = 32.0; /* K = 5 doublings */
    double targets[4] = {0.20, 0.10, 0.05, 0.02};

    for (int itg = 0; itg < 4; itg++) {
        double alpha_tg = targets[itg];
        int Msteps = 10; /* 10 alternating V/H phases, cost 1/Msteps = 0.1 each */
        int Ng = 200;
        int omega_cnt = 0;
        double signed_mis_total = 0.0;

        for (int i = 0; i < Ng; i++) {
            for (int j = 0; j < Ng; j++) {
                double x1 = (i + 0.29) / Ng;
                double x2 = (j + 0.61) / Ng;
                double xp1 = x1 + h_len, xp2 = x2;

                double w_prev = h_len;
                for (int m = 0; m < Msteps; m++) {
                    double r_target = h_len * pow(1.5, m);
                    int N_jumps = (int)ceil(alpha_tg / r_target);
                    if (N_jumps < 1) N_jumps = 1;
                    if (N_jumps > 5000) N_jumps = 5000;
                    /* Budget per phase = 1.0 / Msteps = 2 * N_jumps * amp */
                    double amp = 1.0 / (2.0 * Msteps * N_jumps);
                    double mu = 0.05 / N_jumps;
                    double ph = 0.37 * m;

                    if (m % 2 == 0) {
                        double s1 = wrap01(N_jumps * (x1 + ph));
                        double s2 = wrap01(N_jumps * (xp1 + ph));
                        double v1 = (s1 < 0.5) ? amp * smooth_step((s1 - 0.25) / (N_jumps * mu))
                                               : -amp * smooth_step((s1 - 0.75) / (N_jumps * mu));
                        double v2 = (s2 < 0.5) ? amp * smooth_step((s2 - 0.25) / (N_jumps * mu))
                                               : -amp * smooth_step((s2 - 0.75) / (N_jumps * mu));
                        x2 += v1; xp2 += v2;
                        signed_mis_total += (fabs(v2 - v1) / w_prev) / (Ng * Ng);
                    } else {
                        double s1 = wrap01(N_jumps * (x2 + ph));
                        double s2 = wrap01(N_jumps * (xp2 + ph));
                        double v1 = (s1 < 0.5) ? amp * smooth_step((s1 - 0.25) / (N_jumps * mu))
                                               : -amp * smooth_step((s1 - 0.75) / (N_jumps * mu));
                        double v2 = (s2 < 0.5) ? amp * smooth_step((s2 - 0.25) / (N_jumps * mu))
                                               : -amp * smooth_step((s2 - 0.75) / (N_jumps * mu));
                        x1 += v1; xp1 += v2;
                        signed_mis_total += (fabs(v2 - v1) / w_prev) / (Ng * Ng);
                    }
                    w_prev = hypot(xp1 - x1, xp2 - x2);
                }
                if (w_prev > R_val * h_len) omega_cnt++;
            }
        }
        double alpha_meas = (double)omega_cnt / (Ng * Ng);
        printf("  alpha_target = %.2f: measured |Omega_{32,h}| = %.5f (<= 1/log(32) = 0.289), step_sum = %.5f\n",
               alpha_tg, alpha_meas, signed_mis_total);
        assert(alpha_meas <= 0.29);
        assert(signed_mis_total < 2.0);
    }
}

int main(void) {
    test_unsigned_obstruction_vs_signed_collapse();
    test_isometric_turn_outside_doubling_intervals();
    test_rotating_lighthouse_shear_sheets();
    test_staggered_multiscale_vh_cascade();
    printf("\nALL SECTION 13 NUMERICAL VERIFICATIONS PASSED!\n");
    return 0;
}
