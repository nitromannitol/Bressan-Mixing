#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>

/*
 * verify_sec7.c
 * Verification suite for Section 7:
 *  Test 1: Algebraic & greedy-partition verification of Theorem 7.1 (7.1) and (7.2)
 *          across 50,000 random configs and 3,000 random multi-scale shell profiles.
 *  Test 2: Algebraic verification of Corollary 7.2 (7.3)-(7.4) (K-round balanced
 *          S_V + S_H + R) across 50,000 active random configs.
 *  Test 3: Direct evaluation of E_eps(pi, F) vs Theorem 7.1 (7.1) & (7.2) on
 *          multi-scale pair measures (45-deg tilted s_j ~ 2^-j and uniform
 *          log-scale dust pi*) under pure S_V + S_H maps.
 */

static uint64_t rng_state = 0xfedcba9876543210ULL;
static uint64_t xorshift64(void) {
    uint64_t x = rng_state;
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    rng_state = x;
    return x;
}
static double urand(void) {
    return (xorshift64() >> 11) * (1.0 / 9007199254740992.0);
}

static void test1_thm71_algebra_and_greedy(void) {
    printf("=== Test 1: Theorem 7.1 (7.1) & (7.2) Algebraic & Greedy Partition Checks ===\n");
    int viol_71 = 0, viol_greedy_Q = 0, viol_greedy_loss = 0, viol_const = 0;
    double max_r71 = 0.0, max_r_Q = 0.0, max_r_loss = 0.0;

    /* 1a: 50,000 random (m, cV, cH, eps) checks of eq. (7.1) optimization */
    for (int t = 0; t < 50000; t++) {
        double m = pow(10.0, -6.0 + 6.0 * urand());
        double eps = pow(10.0, -12.0 + 10.7 * urand()); /* < 1/16 = 0.0625 */
        if (eps >= 0.062) eps = 0.06;
        double L = log(1.0 / eps);
        double cV = pow(10.0, -5.0 + 10.0 * urand());
        double cH = pow(10.0, -5.0 + 10.0 * urand());
        if (t % 20 == 0) cH = 0.0;
        if (t % 25 == 0) cV = 0.0;
        double cmax = fmax(cV, cH);
        double X = 44.0 * sqrt(cV * cH);

        /* Compute exact bound from the proof's Q-choice vs trivial m*L */
        double best = m * L;
        int Q_max = (int)ceil(L);
        int Q_pick;
        if (X <= 0.0) {
            Q_pick = Q_max;
        } else if (X >= m * L) {
            Q_pick = 1;
        } else {
            double rt = sqrt(m * L / X);
            Q_pick = (rt >= (double)Q_max) ? Q_max : (int)ceil(rt);
        }
        double band_val = m * (50.0 + L / Q_pick + log(1.0 + (Q_pick + 1.0) * cmax / m)) + (Q_pick + 1.0) * X;
        if (band_val < best) best = band_val;

        double rhs_71 = m * (51.0 + log(1.0 + 2.0 * L * cmax / m)) + 24.0 * sqrt(m * L) * pow(cV * cH, 0.25);
        if (best > rhs_71 + 1e-10) viol_71++;
        if (rhs_71 > 0 && best / rhs_71 > max_r71) max_r71 = best / rhs_71;
    }

    /* 1b: 3,000 random dyadic shell distributions for greedy partition in (7.2) */
    int J0 = 60;
    double s[64];
    for (int t = 0; t < 3000; t++) {
        int mode = t % 4;
        double sum = 0.0;
        for (int j = 0; j < J0; j++) {
            if (mode == 0) {
                s[j] = urand();
            } else if (mode == 1) {
                s[j] = (urand() < 0.15) ? pow(10.0, -3.0 * urand()) : 0.0;
            } else if (mode == 2) {
                s[j] = pow(2.0, -(double)(j + 1)) * (0.5 + urand());
            } else {
                s[j] = ((j % 12) < 3) ? urand() : 0.0;
            }
            sum += s[j];
        }
        if (sum <= 0.0) { s[0] = 1.0; sum = 1.0; }
        double m = pow(10.0, -3.0 * urand());
        for (int j = 0; j < J0; j++) s[j] *= m / sum;

        int jmin = -1, jmax = -1, J_occ = 0;
        for (int j = 0; j < J0; j++) {
            if (s[j] > 0.0) {
                if (jmin < 0) jmin = j;
                jmax = j;
                J_occ++;
            }
        }
        int Delta_J = jmax - jmin;
        double M1 = 0.0;
        for (int j = jmin; j <= jmax; j++) M1 += (double)(j - jmin) * s[j];

        double tau = pow(10.0, -4.0 + 5.0 * urand()) * m;
        if (tau < 1e-12) tau = 1e-12;

        int Q = 0;
        double total_excess = 0.0;
        int a = jmin;
        while (a <= jmax) {
            double acc = 0.0;
            int b = a;
            for (int j = a + 1; j <= jmax; j++) {
                double cand = acc + (double)(j - a) * s[j];
                if (cand <= tau + 1e-15) {
                    acc = cand;
                    b = j;
                } else {
                    break;
                }
            }
            total_excess += acc;
            Q++;
            a = b + 1; /* since s[b+1] > 0 whenever b < jmax */
        }
        if (total_excess > Q * tau + 1e-12) viol_greedy_loss++;
        if (total_excess / (Q * tau) > max_r_loss) max_r_loss = total_excess / (Q * tau);

        double q_bnd = (double)J_occ;
        double q_m1 = 1.0 + M1 / tau;
        double q_cs = 1.0 + sqrt(m * (double)Delta_J / tau);
        if (q_m1 < q_bnd) q_bnd = q_m1;
        if (q_cs < q_bnd) q_bnd = q_cs;
        if ((double)Q > q_bnd + 1e-9) viol_greedy_Q++;
        if ((double)Q / q_bnd > max_r_Q) max_r_Q = (double)Q / q_bnd;
    }

    double c71 = 7.0 * sqrt(11.0);
    double c72 = sqrt(176.0 * log(2.0));
    if (c71 >= 24.0 || c72 >= 12.0) viol_const++;
    printf("  eq (7.1): violations=%d, max ratio=%.6f (7*sqrt(11)=%.6f < 24)\n", viol_71, max_r71, c71);
    printf("  greedy Q bound: violations=%d, max Q/min_bnd=%.6f\n", viol_greedy_Q, max_r_Q);
    printf("  greedy loss<=Q*tau: violations=%d, max loss/(Q*tau)=%.6f\n", viol_greedy_loss, max_r_loss);
    printf("  constant sqrt(176*log 2) = %.6f < 12 (viol=%d)\n", c72, viol_const);
}

static void test2_cor72_algebra(void) {
    printf("\n=== Test 2: Corollary 7.2 (7.3)-(7.4) Algebraic Checks ===\n");
    int tested_sum = 0, tested_inv = 0, viol_sum = 0, viol_inv = 0;
    double max_r_sum = 0.0, max_r_inv = 0.0;

    for (int t = 0; t < 50000; t++) {
        double kappa = 0.01 + 0.48 * urand();
        double L = 300.0 * pow(10.0, 4.0 * urand()); /* L in [300, 3e6] */
        double K_cap_d = floor(L / (4.0 * (51.0 + log(1.0 + 16.0 * L / kappa))));
        if (K_cap_d < 1.0) continue;
        int K_cap = (K_cap_d > 1e6) ? 1000000 : (int)K_cap_d;

        /* Part A: test Holder/Jensen across K_sum <= 200 rounds */
        int K_sum = 1 + (int)(urand() * fmin((double)K_cap, 200.0));
        double cV = 0.0, cH = 0.0;
        double sum_log = 0.0, sum_quart = 0.0;
        for (int r = 0; r < K_sum; r++) {
            double cvr = pow(10.0, -3.0 + 6.0 * urand()) / K_sum;
            double chr = pow(10.0, -3.0 + 6.0 * urand()) / K_sum;
            cV += cvr; cH += chr;
            sum_log += log(1.0 + 16.0 * L * fmax(cvr, chr) / kappa);
            sum_quart += pow(cvr * chr, 0.25);
        }
        double AS = cV + cH;
        double rhs_log = K_sum * log(1.0 + 16.0 * L * AS / (kappa * K_sum));
        double rhs_quart = sqrt((double)K_sum) * pow(cV * cH, 0.25);
        if (sum_log > rhs_log + 1e-9 || sum_quart > rhs_quart + 1e-9) viol_sum++;
        double r1 = (rhs_log > 0) ? sum_log / rhs_log : 0.0;
        double r2 = (rhs_quart > 0) ? sum_quart / rhs_quart : 0.0;
        if (fmax(r1, r2) > max_r_sum) max_r_sum = fmax(r1, r2);
        tested_sum++;

        /* Part B: test sharp inversion of (7.3) => (7.4) across full K in [1, K_cap] */
        int K = 1 + (int)(urand() * K_cap);
        /* Choose M near the critical threshold kappa*L/(147456*K) to stress-test tightness */
        double M_crit = kappa * L / (147456.0 * K);
        double scale = pow(10.0, -0.5 + 3.0 * urand());
        double AR, cV2, cH2;
        if (t % 3 == 0) {
            /* Shear-dominated balanced */
            AR = 0.0; cV2 = 0.5 * M_crit * scale; cH2 = 0.5 * M_crit * scale;
        } else if (t % 3 == 1) {
            /* Turn-dominated */
            AR = M_crit * scale * (1.0 + 50.0 * urand()); cV2 = 0.0; cH2 = 0.0;
        } else {
            /* Mixed */
            double f1 = urand(), f2 = urand(), f3 = urand(), fs = f1 + f2 + f3;
            double M_tot = M_crit * scale;
            AR = M_tot * f1 / fs; cV2 = M_tot * f2 / fs; cH2 = M_tot * f3 / fs;
        }
        double AS2 = cV2 + cH2;
        double M2 = AR + AS2;
        double rhs73 = 6.0 * AR
                     + (kappa / 8.0) * K * (51.0 + log(1.0 + 16.0 * L * AS2 / (kappa * K)))
                     + 6.0 * sqrt(2.0 * kappa * (double)K * L) * pow(cV2 * cH2, 0.25);
        double lhs73 = (kappa / 16.0) * L;
        if (rhs73 >= lhs73) {
            tested_inv++;
            if (M2 <= M_crit - 1e-12) viol_inv++;
            if (M_crit / M2 > max_r_inv) max_r_inv = M_crit / M2;
            /* Also check refined disjunction */
            int ok_disj = (AR + (kappa / 48.0) * AS2 > kappa * L / 384.0)
                       || (sqrt(cV2 * cH2) > kappa * L / (294912.0 * K));
            if (!ok_disj) viol_inv++;
        }
    }
    printf("  Holder/Jensen sum (%d trials): violations=%d, max ratio=%.6f\n",
           tested_sum, viol_sum, max_r_sum);
    printf("  K-round inversion (147456, %d active trials): violations=%d, max M_crit/M=%.6f\n",
           tested_inv, viol_inv, max_r_inv);
}

static double tdist(double x1, double y1, double x2, double y2) {
    double dx = fabs(x1 - x2); if (dx > 0.5) dx = 1.0 - dx;
    double dy = fabs(y1 - y2); if (dy > 0.5) dy = 1.0 - dy;
    return sqrt(dx * dx + dy * dy);
}

static void test3_multiscale_eval(void) {
    printf("\n=== Test 3: Multi-Scale Pure S_V + S_H Evaluation vs Theorem 7.1 (7.1) & (7.2) ===\n");
    double eps = 1e-6;
    double L = log(1.0 / eps);
    int NS = 40000;
    int J0 = (int)ceil(log2(1.0 / (16.0 * eps)));

    for (int imap = 0; imap < 2; imap++) {
        int k = (imap == 0) ? 1 : 8;
        int r_it = (imap == 0) ? 3 : 2;
        double cV = 2.0 * k * r_it, cH = 2.0 * r_it / (double)k, cmax = fmax(cV, cH);

        for (int ipi = 0; ipi < 2; ipi++) {
            double m = (ipi == 0) ? 0.25 : 1.0;
            double E = 0.0;
            double shell_mass[64] = {0};
            for (int n = 0; n < NS; n++) {
                double ux, uy, vx, vy;
                if (ipi == 0) {
                    double s = eps + urand() * (0.25 - eps);
                    uy = urand();
                    ux = 1.0 - s; vx = s; vy = uy + 2.0 * s; vy -= floor(vy);
                } else {
                    int jj = 1 + (int)(urand() * 16.0);
                    double rad = pow(2.0, -(double)(jj + 1));
                    ux = urand(); uy = urand();
                    double ang = urand() * 2.0 * M_PI;
                    vx = ux + rad * cos(ang); vx -= floor(vx);
                    vy = uy + rad * sin(ang); vy -= floor(vy);
                }
                double fux = ux, fuy = uy, fvx = vx, fvy = vy;
                for (int st = 0; st < r_it; st++) {
                    fuy = fuy + k * fux; fuy -= floor(fuy);
                    fux = fux + fuy / k; fux -= floor(fux);
                    fvy = fvy + k * fvx; fvy -= floor(fvy);
                    fvx = fvx + fvy / k; fvx -= floor(fvx);
                }
                double d_in = fmax(tdist(ux, uy, vx, vy), eps);
                double d_out = fmax(tdist(fux, fuy, fvx, fvy), eps);
                if (d_out > d_in) E += log(d_out / d_in);
                double df = tdist(fux, fuy, fvx, fvy);
                if (df >= 4.0 * eps && df < 0.25) {
                    int j = (int)floor(log2(df / (4.0 * eps))) + 1;
                    if (j >= 1 && j <= J0) shell_mass[j] += m / NS;
                }
            }
            E *= m / NS;

            int jmin = -1, jmax = -1, J_occ = 0;
            for (int j = 1; j <= J0; j++) {
                if (shell_mass[j] > 0) {
                    if (jmin < 0) jmin = j;
                    jmax = j;
                    J_occ++;
                }
            }
            int Delta_J = (jmin >= 0) ? (jmax - jmin) : 0;
            double M1 = 0.0;
            for (int j = jmin; j <= jmax && j >= 1; j++) M1 += (double)(j - jmin) * shell_mass[j];

            double rhs_71 = m * (51.0 + log(1.0 + 2.0 * L * cmax / m)) + 24.0 * sqrt(m * L) * pow(cV * cH, 0.25);
            double b1 = 44.0 * (2 * J_occ + 1) * sqrt(cV * cH);
            double b2 = 132.0 * sqrt(cV * cH) + 2.0 * log(2.0) * M1;
            double b3 = 132.0 * sqrt(cV * cH) + 12.0 * sqrt(m * Delta_J) * pow(cV * cH, 0.25);
            double rhs_72 = m * (50.0 + log(1.0 + 2.0 * L * cmax / m)) + fmin(b1, fmin(b2, b3));
            printf("  %s | %s: E=%.4f <= rhs71=%.2f (r=%.5f), rhs72=%.2f (r=%.5f) [Jocc=%d, M1=%.3f]\n",
                   (imap == 0 ? "Cat^3 " : "T_8^2 "),
                   (ipi == 0 ? "45deg_tilt" : "log_dust  "),
                   E, rhs_71, E / rhs_71, rhs_72, E / rhs_72, J_occ, M1);
        }
    }
}

int main(void) {
    test1_thm71_algebra_and_greedy();
    test2_cor72_algebra();
    test3_multiscale_eval();
    return 0;
}
