#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>

/*
 * verify_sec8.c
 * Verification suite for Section 8:
 *  Test 1: Lemma 8.1 (refined single-shear uniform 8*c*L bound) algebraic checks
 *          and direct Monte Carlo test on tiny jump shears c << eps.
 *  Test 2: Theorem 8.2 (8.2)-(8.3) (all-scales weighted S_V + S_H + R bound)
 *          pointwise band-crossing identity (100,000 random pairs) and Q-optimization
 *          (50,000 random parameter tuples).
 *  Test 3: Corollary 8.3 (8.4) (universal Hellinger time-overlap inequality &
 *          3-way disjunction) across 50,000 random K-partitions.
 */

static uint64_t rng_state = 0x13579bdf2468ace0ULL;
static uint64_t xorshift64(void) {
    uint64_t x = rng_state;
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    rng_state = x;
    return x;
}
static double urand(void) {
    return (xorshift64() >> 11) * (1.0 / 9007199254740992.0);
}

static void test1_lemma81(void) {
    printf("=== Test 1: Lemma 8.1 (Refined Single-Shear Uniform 8*c*L Bound) ===\n");
    int viol_alg = 0;
    double max_r_exact = 0.0, max_r_lin = 0.0;

    for (int t = 0; t < 50000; t++) {
        double m = pow(10.0, -8.0 + 8.0 * urand());
        double eps = pow(10.0, -12.0 + 11.0 * urand()); /* < 0.1 < 1/8 */
        if (eps >= 0.12) eps = 0.1;
        double L = log(1.0 / eps);
        double c = pow(10.0, -16.0 + 20.0 * urand()); /* spans c << eps to c >> 1 */

        double lmax = c / (2.0 * eps);
        double l0 = 4.0 * c / m;
        double exact_lc;
        if (l0 >= lmax) {
            exact_lc = m * log(1.0 + 2.0 * lmax);
        } else {
            exact_lc = m * log(1.0 + 2.0 * l0) + 8.0 * c * log((lmax * (1.0 + 2.0 * l0)) / (l0 * (1.0 + 2.0 * lmax)));
        }
        double inner = fmin(1.0 + m / (8.0 * c), m / (8.0 * eps));
        double log_plus = (inner > 1.0) ? log(inner) : 0.0;
        double bnd1 = m * log(1.0 + 8.0 * c / m) + 8.0 * c * log_plus;
        double log_plus_m = (m > 8.0 * eps) ? log(m / (8.0 * eps)) : 0.0;
        double bnd2 = 8.0 * c * (1.0 + log_plus_m);
        double bnd3 = 8.0 * c * L;

        if (exact_lc > bnd1 + 1e-11 || bnd1 > bnd2 + 1e-11 || bnd2 > bnd3 + 1e-11) viol_alg++;
        if (bnd1 > 0 && exact_lc / bnd1 > max_r_exact) max_r_exact = exact_lc / bnd1;
        if (bnd3 > 0 && exact_lc / bnd3 > max_r_lin) max_r_lin = exact_lc / bnd3;
    }
    printf("  algebraic (50000 trials, c in [1e-16, 1e4]): viol=%d, max exact/bnd1=%.6f, max exact/(8cL)=%.6f\n",
           viol_alg, max_r_exact, max_r_lin);

    /* Direct evaluation on tiny jump shear g(x) = (c/2)*1_{[0, 1/2]}(x) with 45-deg tilted measure */
    double eps = 1e-6, L = log(1.0 / eps), m = 0.25;
    double cs[4] = {1e-10, 1e-7, 1e-4, 1e-1};
    for (int ic = 0; ic < 4; ic++) {
        double c = cs[ic];
        /* Exact integral over s in [0, m/2] of log^+(d_eps(Fu, Fv) / d_eps(u, v)) * 2 ds
           Wait: u=(-s, y), v=(s, y+2s), d(u,v) = sqrt(8)*s, Fu=u, Fv=(s, y+2s+c/2),
           d(Fu,Fv) = sqrt(4s^2 + (2s + c/2)^2) = sqrt(8s^2 + 2cs + c^2/4). */
        int N = 200000;
        double E = 0.0;
        /* Use log-spaced quadrature on [1e-12, m/2] */
        double smin = 1e-12, smax = m / 2.0;
        double dlog = log(smax / smin) / N;
        for (int i = 0; i < N; i++) {
            double s1 = smin * exp(i * dlog);
            double s2 = smin * exp((i + 1) * dlog);
            double s = 0.5 * (s1 + s2);
            double ds = s2 - s1;
            double d0 = fmax(sqrt(8.0) * s, eps);
            double d1 = fmax(sqrt(8.0 * s * s + 2.0 * c * s + 0.25 * c * c), eps);
            if (d1 > d0) E += 2.0 * log(d1 / d0) * ds;
        }
        double inner = fmin(1.0 + m / (8.0 * c), m / (8.0 * eps));
        double bnd1 = m * log(1.0 + 8.0 * c / m) + 8.0 * c * ((inner > 1.0) ? log(inner) : 0.0);
        double bnd3 = 8.0 * c * L;
        printf("  jump c=%8.1e: E=%.4e <= bnd1=%.4e (r=%.5f) <= 8cL=%.4e (r=%.5f)\n",
               c, E, bnd1, E / bnd1, bnd3, E / bnd3);
    }
}

static void test2_thm82(void) {
    printf("\n=== Test 2: Theorem 8.2 Pointwise Band-Crossing & Q-Optimization ===\n");
    int viol_pt = 0, viol_cnt = 0, viol_opt = 0;
    double max_r_opt = 0.0;

    /* 2a: 100,000 random (u, eps, Q, d0, d1) checks of pointwise band-crossing & m_q count */
    for (int t = 0; t < 100000; t++) {
        double log_u = -6.0 + 12.0 * urand();
        double M_lam = exp(0.5 * fabs(log_u));
        double eps = pow(10.0, -14.0 + 7.0 * urand());
        double L = log(1.0 / eps);
        double L_lam = L - log(16.0) - fabs(log_u);
        if (L_lam < 12.0) continue;
        int Q_max = (int)floor(L_lam / 6.0);
        int Q = 1 + (int)(urand() * Q_max);
        double logR = L_lam / Q;
        double R = exp(logR);
        double eps_lam = M_lam * eps;
        double d_max = M_lam / sqrt(2.0);
        double d0 = eps_lam * pow(d_max / eps_lam, urand());
        double d1 = eps_lam * pow(d_max / eps_lam, urand());
        if (t % 5 == 0) d0 = eps_lam;
        if (t % 7 == 0) d1 = d_max;

        double S = 0.0;
        int cnt = 0;
        for (int q = 1; q <= Q; q++) {
            double del_q = eps_lam * pow(R, (double)(q - 1));
            double rho_q = eps_lam * pow(R, (double)q);
            if (d1 >= 4.0 * rho_q) {
                double denom = fmax(d0, del_q);
                if (rho_q > denom) S += log(rho_q / denom);
                if (d0 < rho_q) cnt++;
            }
        }
        double log_ratio = (d1 > d0) ? log(d1 / d0) : 0.0;
        if (log_ratio > 3.0 + fabs(log_u) + 2.0 * logR + S + 1e-9) viol_pt++;
        if ((double)cnt > 1.0 + log_ratio / logR + 1e-9) viol_cnt++;
    }

    /* 2b: 50,000 random parameter tuples for Q-optimization in (8.2)-(8.3) */
    for (int t = 0; t < 50000; t++) {
        double m = pow(10.0, -5.0 + 5.0 * urand());
        double log_u = (t % 2 == 0) ? 0.0 : (-5.0 + 10.0 * urand());
        double u = exp(log_u);
        double eps = pow(10.0, -14.0 + 12.7 * urand());
        if (eps >= 0.062) eps = 0.06;
        double L = log(1.0 / eps);
        double L_lam = L - log(16.0) - fabs(log_u);
        double A_H = pow(10.0, -5.0 + 8.0 * urand());
        double A_V = pow(10.0, -5.0 + 8.0 * urand());
        if (t % 10 == 0) { A_H = 0.0; A_V = 0.0; }
        double AC_lam = u * A_H + A_V / u;
        double A_area = urand() * 0.5 * AC_lam;
        double cV = pow(10.0, -5.0 + 8.0 * urand());
        double cH = pow(10.0, -5.0 + 8.0 * urand());
        if (t % 11 == 0) { cV = 0.0; cH = 0.0; }
        double S_lam = cV / u + cH * u;

        double best = m * L;
        if (L_lam >= 12.0) {
            int Q_max = (int)floor(L_lam / 6.0);
            double A = 4.0 * (m + A_area);
            double B = 44.0 * S_lam;
            int Q_pick;
            if (B <= 0.0) {
                Q_pick = Q_max;
            } else {
                double rt = sqrt(A * L_lam / B);
                if (rt >= (double)Q_max) Q_pick = Q_max;
                else if (rt < 1.0) Q_pick = 1;
                else Q_pick = (int)ceil(rt);
            }
            double val = m * (12.0 + 3.0 * fabs(log_u)) + 180.0 * AC_lam + A * L_lam / Q_pick + B * Q_pick;
            if (val < best) best = val;
        }
        double rhs = m * (48.0 + 3.0 * fabs(log_u)) + 200.0 * AC_lam + 40.0 * sqrt((m + A_area) * S_lam * L);
        if (best > rhs + 1e-9) viol_opt++;
        if (rhs > 0 && best / rhs > max_r_opt) max_r_opt = best / rhs;
    }
    printf("  pointwise band-crossing: viol=%d; m_q count: viol=%d\n", viol_pt, viol_cnt);
    printf("  Q-optimization (50000 trials): viol=%d, max best/rhs=%.6f (12*sqrt(11)=%.6f < 40)\n",
           viol_opt, max_r_opt, 12.0 * sqrt(11.0));
}

static void test3_cor83(void) {
    printf("\n=== Test 3: Corollary 8.3 (8.4) Hellinger Overlap & Disjunction ===\n");
    int viol_84 = 0, viol_disj = 0, active = 0;
    double max_r_sum = 0.0;

    for (int t = 0; t < 50000; t++) {
        double kappa = 0.01 + 0.48 * urand();
        double L = 200.0 + 100000.0 * pow(urand(), 2.0);
        int K_max = (int)floor(L / 192.0);
        if (K_max < 1) continue;
        int K = 1 + (int)(urand() * fmin((double)K_max, 150.0));

        double AR = 0.0, AS = 0.0, hell = 0.0, exact_sum = 0.0;
        for (int r = 0; r < K; r++) {
            double ar_r = pow(10.0, -3.0 + 6.0 * urand()) / K;
            double area_r = urand() * 0.5 * ar_r;
            double s_r = pow(10.0, -3.0 + 6.0 * urand()) / K;
            if (t % 3 == 0 && r % 2 == 0) { ar_r = 0.0; area_r = 0.0; }
            if (t % 3 == 0 && r % 2 == 1) { s_r = 0.0; }
            AR += ar_r; AS += s_r;
            hell += sqrt(area_r * s_r);
            exact_sum += 40.0 * sqrt((kappa / 8.0 + area_r) * s_r * L);
        }
        double rhs_split = 10.0 * sqrt(2.0 * kappa * (double)K * L * AS) + 40.0 * sqrt(L) * hell;
        if (exact_sum > rhs_split + 1e-8) viol_84++;
        if (rhs_split > 0 && exact_sum / rhs_split > max_r_sum) max_r_sum = exact_sum / rhs_split;

        double lhs = kappa * L / 16.0;
        double rhs84 = 6.0 * kappa * K + 200.0 * AR + rhs_split;
        if (rhs84 >= lhs) {
            active++;
            int ok = (AR > kappa * L / 19200.0)
                  || (AS > kappa * L / (1843200.0 * K))
                  || (hell > kappa * sqrt(L) / 3840.0);
            if (!ok) viol_disj++;
        }
    }
    printf("  Hellinger split (50000 trials): viol=%d, max exact/rhs=%.6f\n", viol_84, max_r_sum);
    printf("  3-way disjunction (%d active trials): viol=%d\n", active, viol_disj);
}

int main(void) {
    test1_lemma81();
    test2_thm82();
    test3_cor83();
    return 0;
}
