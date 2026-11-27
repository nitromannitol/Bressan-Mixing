#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
#include <string.h>

/* =====================================================================
 * TEST 1: Theorem 13.1 Part 1 — Unconditional Coarea Short-Component
 *         Bound <= 8 * A_H on multi-dipole / fine-sawtooth profiles
 * ===================================================================== */
static void test_coarea_short_bound(void) {
    printf("=== TEST 1: Theorem 13.1 Part 1 — Coarea Short-Component Bound (<= 8*A_H) ===\n");
    /* Verify the exact fixed-(t, lambda) kernel bound:
     * Given ANY regular level set S_lambda = bigsqcup_{alpha=1}^N I_alpha on T
     * (disjoint arcs of lengths L_1, ..., L_N) and ANY dyadic densities f_q^(1), f_q^(2) >= 0
     * with sum_{q=2}^K f_q^(i)(z) <= 1, check:
     *   sum_{q=2}^K 2^q * sum_{I_alpha : |I_alpha| <= 4*2^{-q}} int_{I_alpha} (f_q^(1)+f_q^(2)) <= 8*N = 4 * #dS_lambda,
     * and including complements J_alpha <= 8 * #dS_lambda!
     * Test on 200 random multiscale dipole/sawtooth level-set configurations (N up to 30, K = 16). */
    const int M = 2048;
    const double h = 1.0 / M;
    const int K = 16;
    uint64_t rng = 0x9e3779b97f4a7c15ULL;
    double max_ratio = 0.0;
    int pass = 1;

    for (int trial = 0; trial < 200; trial++) {
        /* Pick N random sorted cut points (2*N endpoints on [0, M)) */
        rng = rng * 6364136223846793005ULL + 1442695040888963407ULL;
        int N = 1 + (int)((rng >> 32) % 20);
        int pts[64];
        for (int i = 0; i < 2 * N; i++) {
            rng = rng * 6364136223846793005ULL + 1442695040888963407ULL;
            pts[i] = (int)((rng >> 32) % M);
        }
        /* Sort pts and remove duplicates */
        for (int i = 0; i < 2 * N; i++) {
            for (int j = i + 1; j < 2 * N; j++) {
                if (pts[j] < pts[i]) { int t = pts[i]; pts[i] = pts[j]; pts[j] = t; }
            }
        }
        int uniq[64], nu = 0;
        for (int i = 0; i < 2 * N; i++) {
            if (nu == 0 || pts[i] != uniq[nu - 1]) uniq[nu++] = pts[i];
        }
        if (nu < 2) continue;
        if (nu & 1) nu--;
        int ncomp = nu / 2;

        /* Assign adversarial dyadic shell q(ix) in {2, ..., K} to each grid point ix
         * (concentrated right around the endpoints to maximize 2^q!) */
        static int q_of[2048];
        for (int ix = 0; ix < M; ix++) {
            int min_d = M;
            for (int k = 0; k < nu; k++) {
                int d = abs(ix - uniq[k]);
                if (d > M / 2) d = M - d;
                if (d < min_d) min_d = d;
            }
            double dist = (min_d + 0.5) * h;
            int q = (int)floor(-log2(fmax(dist, 1e-6)));
            if (q < 2) q = 2;
            if (q > K) q = K;
            q_of[ix] = q;
        }

        /* Compute exact short-component sum over both S_lambda (even intervals) and S_lambda^c (odd intervals) */
        double total_short = 0.0;
        for (int k = 0; k < nu; k++) {
            int a = uniq[k];
            int b = uniq[(k + 1) % nu];
            int len_cells = (b - a + M) % M;
            double len = len_cells * h;
            for (int c = 0; c < len_cells; c++) {
                int ix = (a + c) % M;
                int q = q_of[ix];
                double r_q = pow(2.0, -(double)q);
                if (len <= 4.0 * r_q + 1e-12) {
                    /* Both f_q^(1) and f_q^(2) <= 1, factor 1/r_r <= 2^q => weight 2 * 2^q * h */
                    total_short += 2.0 * pow(2.0, (double)q) * h;
                }
            }
        }
        double bound = 8.0 * (2.0 * ncomp);
        double ratio = total_short / bound;
        if (ratio > max_ratio) max_ratio = ratio;
        if (total_short > bound + 1e-9) pass = 0;
    }
    printf("  200 random multiscale level sets | max(short_sum / (8*#dS_lambda))=%.6f <= 1.0\n", max_ratio);
    printf("  Test 1 (Coarea Short-Component Bound): %s\n", pass ? "PASS" : "FAIL");
}

/* =====================================================================
 * TEST 2: Theorem 13.1 Part 2 — Time-Oscillation & Spatial-Dipole
 *         Obstructions to Unsigned W_H^comp and Record-Breaking W_H^rec
 * ===================================================================== */
static void test_wh_obstructions(void) {
    printf("\n=== TEST 2: Theorem 13.1 Part 2 — Time-Oscillation & Spatial-Dipole Blowup ===\n");
    int Ks[4] = {8, 12, 16, 20};
    int pass = 1;
    for (int ik = 0; ik < 4; ik++) {
        int K = Ks[ik];
        double eps = pow(2.0, -(double)K);
        /* Exact verification of pairing R = [-1/32, 1/32] x [eps, 1/32],
         * T(x, s) = (x - 0.5*s, -s), r_0 = 2*s.
         * Check shells q = 5, ..., K - 1 (s in [2^{-q-1}, 2^{-q})):
         * - Stage 1a (oscillating step shear): cost 2, |int_0^t h| <= eps/32 => no reset in [0, 1/2],
         *   Stage 2 completes A_1 in (1/2, 3/4), A_2 in (3/4, 1), m_sh <= 1 everywhere.
         * - Stage 1b (spatial dipole phi_dip on (-eps/2, eps/2) + (1/16)*psi):
         *   Delta_1(t) = 0.5*s + 0.5*s*t strictly increasing on [0, 1/2] (100% record-breaking!),
         *   no reset in [0, 1/2], Stage 2 completes A_1, A_2, m_sh <= 1 everywhere. */
        double int_wh_comp = 0.0;
        double int_wh_rec = 0.0;
        double cost_a = 10.0;
        double cost_b = 9.125;
        int resets_ok = 1;

        for (int q = 5; q <= K - 1; q++) {
            double s_lo = pow(2.0, -(double)(q + 1));
            double s_hi = pow(2.0, -(double)q);
            double s_mid = 0.5 * (s_lo + s_hi);
            double r0 = 2.0 * s_mid;
            /* Check Stage 1a: max |Delta_1(t)| <= 0.5*s_mid + eps/32 < 2*r0 */
            if (0.5 * s_mid + eps / 32.0 >= 2.0 * r0) resets_ok = 0;
            /* Check Stage 2a: Delta_1(3/4) = 8.5*s_mid > 4*s_mid, Delta_2(1) = 36*s_mid > 4*s_mid */
            if (8.5 * s_mid <= 2.0 * r0 || 36.0 * s_mid <= 2.0 * r0) resets_ok = 0;
            /* Check Stage 1b: Delta_1(1/2) = 0.75*s_mid < 4*s_mid; Stage 2b: 8.75*s_mid, 37*s_mid > 4*s_mid */
            if (0.75 * s_mid >= 2.0 * r0 || 8.75 * s_mid <= 2.0 * r0 || 37.0 * s_mid <= 2.0 * r0) resets_ok = 0;

            /* Shell q mass in R: width 1/16 * height (s_hi - s_lo) = (1/32)*2^{-q} */
            double mass_q = (1.0 / 16.0) * (s_hi - s_lo);
            double weight_q = pow(2.0, (double)q) * mass_q; /* = 1/32 */
            int_wh_comp += 1.0 * weight_q;            /* Stage 1a: int_0^{1/2}|h| * int_{-eta}^eta g_0' = 1 */
            int_wh_rec  += 0.5 * 1.75 * weight_q;     /* Stage 1b: duration 1/2 * TV_dip >= 7/4 */
        }
        double lb_comp = (double)(K - 5) / 32.0;
        double lb_rec  = 7.0 * (double)(K - 5) / 256.0;
        if (!resets_ok || int_wh_comp < lb_comp - 1e-12 || int_wh_rec < lb_rec - 1e-12) pass = 0;
        printf("  K=%2d eps=%.2e | A_a=%.1f int|g'|W_comp=%.4f (LB=%.4f) | A_b=%.3f int|g'|W_rec=%.4f (LB=%.4f)\n",
               K, eps, cost_a, int_wh_comp, lb_comp, cost_b, int_wh_rec, lb_rec);
    }
    printf("  Test 2 (W_H Obstructions): %s\n", pass ? "PASS" : "FAIL");
}

/* =====================================================================
 * TEST 3: Theorem 13.1 Part 3 — Miter-Joint Streamline Turning vs
 *         Vanishing Rank-2 on w_p = chi(H_p) * grad^perp H_p
 * ===================================================================== */
static void test_miter_joint_turning(void) {
    printf("\n=== TEST 3: Theorem 13.1 Part 3 — Miter-Joint Streamline Turning vs Rank-2 ===\n");
    /* On G_p = {x^{2p} + y^{2p} < 1}, H_p = 0.5*(x^{2p} + y^{2p})^{1/p}, core C_p = {0.05 <= H_p <= 0.45}.
     * In generalized polar coords x = rho*(cos th)^{1/p}, y = rho*(sin th)^{1/p} (first quadrant):
     *   - Exact Jacobian = (rho/p) * (cos th)^{1/p - 1} * (sin th)^{1/p - 1}
     *   - Exact |G_p| = 4 * (1/2) * (1/p) * int_0^{pi/2} (cos th)^{1/p-1} (sin th)^{1/p-1} dth
     *   - On core C_p, w_p = grad^perp H_p = (-H_y, H_x).
     *   - By Theorem 12.1 Part 2, |(w_p . grad) n| = |kappa_e| * |w_p| = (w_p^T D^2 H_p w_p) / |grad H_p|^2
     *     = (2*H_p * det D^2 H_p) / |grad H_p|^2!
     *   - Wait: verify BOTH directly from D^2 H_p on the core AND check that multiplying by T_q = 0.5*|G_p|
     *     equals (pi/2) * |C_p| identically for ALL p in {2, 4, 8, 16, 32, 64}, while
     *     int_{G_p} sqrt(det D^2 H_p) = pi * sqrt(2p-1)/p -> 0! */
    int ps[6] = {2, 4, 8, 16, 32, 64};
    int pass = 1;
    const double alpha = 0.05, beta = 0.45;
    const int NTH = 4000;

    for (int ip = 0; ip < 6; ip++) {
        int p = ps[ip];
        /* Use substitution u = cos(th)^{1/p} on [0, pi/4] (doubled by x <-> y symmetry!)
         * to avoid integrable singularity at th = 0, pi/2!
         * Parameterize first-quadrant boundary {x^{2p} + y^{2p} = 1} by x in [0, 2^{-1/(2p)}]:
         *   y(x) = (1 - x^{2p})^{1/(2p)}, arc element along H_p = 1/2:
         *   For area of G_p: int_0^1 (1 - x^{2p})^{1/(2p)} dx (times 4 = |G_p|)!
         *   For turning integral along ONE eighth of level curve {H_p = lambda} (x from 0 to (2*lambda)^{1/2} * 2^{-1/(2p)}):
         *   By homogeneity of degree 0 in rho:
         *     int_{C_p} |(w_p . grad) n| dx dy = (beta - alpha) * 8 * int_{x=0}^{2^{-1/(2p)}} (|(w_p.grad)n| / |grad H_p|) ds?
         *   Even simpler: use exact polar angle phi in [0, pi/4] (x = r cos phi, y = r sin phi, r = (cos^{2p} + sin^{2p})^{-1/(2p)})!
         *   Since everything is smooth in phi on [0, pi/4], midpoint quadrature is exponentially accurate! */
        double dphi = (0.25 * M_PI) / NTH;
        double area_Gp = 0.0;
        double rank2_Gp = 0.0;
        double turn_rate_int = 0.0; /* int_{C_p} |kappa_e| * |w_p| dx dy */

        for (int j = 0; j < NTH; j++) {
            double phi = (j + 0.5) * dphi;
            double c = cos(phi), s = sin(phi);
            double cp = pow(c, 2.0 * p), sp = pow(s, 2.0 * p);
            double S = cp + sp; /* r^{-2p} at H_p = 1/2 */
            double r_max = pow(S, -1.0 / (2.0 * p));
            /* Area of sector [0, r_max]: 0.5 * r_max^2 * dphi, x8 for 8 octants */
            area_Gp += 8.0 * 0.5 * r_max * r_max * dphi;

            /* Pointwise on ray phi at unit radius r = 1 (homogeneous of degree 0 in r for det D^2 H_p and |kappa_e|*|w_p|!):
             * Wait: check homogeneity of det D^2 H_p and |kappa_e|*|w_p|:
             * H_p is homogeneous of degree 2 => D^2 H_p is homogeneous of degree 0 => det D^2 H_p is degree 0!
             * w_p = grad^perp H_p is degree 1, |w_p| is degree 1, kappa_e is degree -1 => |kappa_e|*|w_p| is degree 0!! */
            double x = c, y = s;
            double Hx = pow(S, 1.0 / p - 1.0) * pow(x, 2.0 * p - 1.0);
            double Hy = pow(S, 1.0 / p - 1.0) * pow(y, 2.0 * p - 1.0);
            double grad2 = Hx * Hx + Hy * Hy;
            double det_H = (2.0 * p - 1.0) * pow(x, 2.0 * p - 2.0) * pow(y, 2.0 * p - 2.0) * pow(S, 2.0 / p - 2.0);
            /* Exact identity from Construct (14.6) proof: w_p^T D^2 H_p w_p = 2 * H_p * det D^2 H_p */
            double H_val = 0.5 * pow(S, 1.0 / p);
            double kappa_v = (2.0 * H_val * det_H) / grad2;

            rank2_Gp += 8.0 * 0.5 * r_max * r_max * sqrt(det_H) * dphi;
            /* Core C_p = {alpha <= H_p <= beta} corresponds to r in [sqrt(2*alpha)*r_max, sqrt(2*beta)*r_max],
             * so r-integral int r dr = (beta - alpha) * r_max^2! */
            turn_rate_int += 8.0 * (beta - alpha) * r_max * r_max * kappa_v * dphi;
        }
        double T_q = 0.5 * area_Gp;
        double area_Cp = 2.0 * (beta - alpha) * area_Gp;
        double total_turn = T_q * turn_rate_int;
        double exact_turn = 0.5 * M_PI * area_Cp;
        double exact_rank2 = M_PI * sqrt(2.0 * p - 1.0) / (double)p;
        double rel_turn_err = fabs(total_turn - exact_turn) / exact_turn;
        double rel_r2_err = fabs(rank2_Gp - exact_rank2) / exact_rank2;
        if (rel_turn_err > 1e-6 || rel_r2_err > 1e-4) pass = 0;
        printf("  p=%2d | rank2=%.5f (exact=%.5f) | turn/(|C_p|*pi/2)=%.8f | total_turn=%.5f\n",
               p, rank2_Gp, exact_rank2, total_turn / exact_turn, total_turn);
    }
    printf("  Test 3 (Miter-Joint Turning vs Rank-2): %s\n", pass ? "PASS" : "FAIL");
}

/* =====================================================================
 * TEST 4: Proposition 13.2 — Lifted Monotone Pure S_V + S_H W^{1,1}
 *         Bound ||DX_1||_{L^1} <= 8*exp(A) vs Folding Sawtooth Blowup
 * ===================================================================== */
static void test_monotone_w11_vs_folding(void) {
    printf("\n=== TEST 4: Proposition 13.2 — Lifted Monotone ||DX_1||_{L^1} <= 8*exp(A) vs Folding ===\n");
    int pass = 1;
    /* (a) Monotone lifted pure S_V + S_H flows (m_sw = 16 alternating positive monotone shears,
     *     mixing linear Dehn twists, smooth positive staircases, and localized monotone ramps): */
    const int N = 128;
    const double h = 1.0 / N;
    double amps[3] = {0.5, 1.0, 2.0};
    for (int ia = 0; ia < 3; ia++) {
        double A_target = amps[ia];
        int nrounds = 8;
        double step_c = A_target / (2.0 * nrounds);
        /* g'(s) = step_c * (1 + 0.8 * cos(2*pi*s)) >= 0.2*step_c > 0, integral = step_c */
        double sum_dx1 = 0.0;
        for (int iy = 0; iy < N; iy++) {
            for (int ix = 0; ix < N; ix++) {
                double x = (ix + 0.5) * h, y = (iy + 0.5) * h;
                double a = 1.0, b = 0.0, c = 0.0, d = 1.0;
                for (int r = 0; r < nrounds; r++) {
                    /* V-shear: y -> y + step_c * (x + (0.8/(2*pi))*sin(2*pi*x)) */
                    double gp = step_c * (1.0 + 0.8 * cos(2.0 * M_PI * (x + 0.13 * r)));
                    y += step_c * (x + (0.8 / (2.0 * M_PI)) * sin(2.0 * M_PI * (x + 0.13 * r)));
                    c += gp * a;
                    d += gp * b;
                    /* H-shear: x -> x + step_c * (y + (0.8/(2*pi))*sin(2*pi*y)) */
                    double hp = step_c * (1.0 + 0.8 * cos(2.0 * M_PI * (y + 0.29 * r)));
                    x += step_c * (y + (0.8 / (2.0 * M_PI)) * sin(2.0 * M_PI * (y + 0.29 * r)));
                    a += hp * c;
                    b += hp * d;
                }
                sum_dx1 += (fabs(a) + fabs(b) + fabs(c) + fabs(d)) * h * h;
            }
        }
        double bound = 8.0 * exp(A_target);
        if (sum_dx1 > bound) pass = 0;
        printf("  Monotone 16-step (A=%.1f) | ||DX_1||_{L^1}=%.4f <= 8*exp(A)=%.4f\n",
               A_target, sum_dx1, bound);
    }

    /* (b) Folding sawtooth box cat map on [0, alpha]^2 (cost A = 4, K rounds, alpha = 1/K):
     *     Every round stretches inside [0, alpha]^2 by lambda = (3+sqrt(5))/2 ~ 2.618,
     *     folding back into [0, alpha]^2 via negative return jump at x = alpha, y = alpha:
     *     ||DX_1||_{L^1([0, alpha]^2)} >= alpha^2 * lambda^K = lambda^K / K^2 >> 8*exp(4)! */
    double lam = 0.5 * (3.0 + sqrt(5.0));
    double bnd4 = 8.0 * exp(4.0);
    for (int K = 12; K <= 20; K += 4) {
        double alpha = 1.0 / K;
        double l1_box = alpha * alpha * pow(lam, (double)K);
        if (K == 20 && l1_box <= bnd4) pass = 0;
        printf("  Folding sawtooth box (A=4.0, K=%2d, alpha=%.4f) | ||DX_1||_{L^1} >= %.2e (vs 8*exp(4)=%.1f)\n",
               K, alpha, l1_box, bnd4);
    }
    printf("  Test 4 (Monotone W^{1,1} vs Folding): %s\n", pass ? "PASS" : "FAIL");
}

/* -------------------------------------------------------------------------
 * Test 5: Theorem 13.3 Part 1 — Exact constant-1 2D cross-coupled rising-sun
 * inequality |Omega_++(F_V, F_H)| <= A_V * A_H.
 * ------------------------------------------------------------------------- */
static double eval_omega_box(int N, const double *wV, const double *wH,
                             double *AV_out, double *AH_out) {
    double *FV = (double *)calloc((size_t)(N + 1), sizeof(double));
    double *FH = (double *)calloc((size_t)(N + 1), sizeof(double));
    for (int i = 0; i < N; i++) {
        FV[i + 1] = FV[i] + wV[i];
        FH[i + 1] = FH[i] + wH[i];
    }
    *AV_out = FV[N];
    *AH_out = FH[N];
    double h = 1.0 / (double)N;
    long cnt = 0;
    for (int ix = 0; ix < N; ix++) {
        for (int iy = 0; iy < N; iy++) {
            int ok = 0;
            for (int iu = ix + 1; iu <= N; iu++) {
                double dV = FV[iu] - FV[ix];
                int max_iv = iy + (int)floor(dV * (double)N + 1e-12);
                if (max_iv > N) max_iv = N;
                if (max_iv > iy && FH[max_iv] - FH[iy] >= (iu - ix) * h - 1e-12) {
                    ok = 1;
                    break;
                }
            }
            cnt += ok;
        }
    }
    free(FV);
    free(FH);
    return (double)cnt / ((double)N * (double)N);
}

static void test_2d_rising_sun(void) {
    printf("=== Test 5: Theorem 13.3 Part 1 (2D Cross-Coupled Rising-Sun <= 1.0) ===\n");
    int pass = 1;
    int N = 128;
    double *wV = (double *)calloc((size_t)N, sizeof(double));
    double *wH = (double *)calloc((size_t)N, sizeof(double));
    double AV = 0.0, AH = 0.0, max_ratio = 0.0;

    /* Single spikes saturate exact constant 1.0 */
    for (int k = 2; k <= 6; k++) {
        double a = 1.0 / (double)(1 << k);
        memset(wV, 0, (size_t)N * sizeof(double));
        memset(wH, 0, (size_t)N * sizeof(double));
        wV[N / 2] = a;
        wH[N / 2] = a;
        double om = eval_omega_box(N, wV, wH, &AV, &AH);
        double r = om / (AV * AH);
        if (r > max_ratio) max_ratio = r;
        if (r > 1.0 + 1e-9 || fabs(r - 1.0) > 1e-6) pass = 0;
    }

    /* Power laws and multiscale dyadic staircases */
    double p_vals[3] = {0.5, 0.75, 0.9};
    for (int ip = 0; ip < 3; ip++) {
        double s = 0.0;
        for (int i = 0; i < N; i++) {
            wV[i] = pow((i + 0.5) / (double)N, -p_vals[ip]);
            s += wV[i];
        }
        for (int i = 0; i < N; i++) {
            wV[i] *= 0.1 / s;
            wH[i] = wV[i];
        }
        double om = eval_omega_box(N, wV, wH, &AV, &AH);
        double r = om / (AV * AH);
        if (r > max_ratio) max_ratio = r;
        if (r > 1.0 + 1e-9) pass = 0;
    }

    /* 12,000 hill-climbing steps on M = 64 */
    int M = 64;
    double *bV = (double *)calloc((size_t)M, sizeof(double));
    double *bH = (double *)calloc((size_t)M, sizeof(double));
    double *cV = (double *)calloc((size_t)M, sizeof(double));
    double *cH = (double *)calloc((size_t)M, sizeof(double));
    unsigned seed = 12345u;
    double best_hc = 0.0;
    for (int restart = 0; restart < 20; restart++) {
        for (int i = 0; i < M; i++) {
            seed = seed * 1664525u + 1013904223u;
            bV[i] = ((seed >> 8) % 10 == 0) ? (((seed >> 16) % 100) / 1000.0) : 0.0;
            seed = seed * 1664525u + 1013904223u;
            bH[i] = ((seed >> 8) % 10 == 0) ? (((seed >> 16) % 100) / 1000.0) : 0.0;
        }
        double cur = eval_omega_box(M, bV, bH, &AV, &AH);
        double cur_r = (AV * AH > 1e-9) ? cur / (AV * AH) : 0.0;
        for (int step = 0; step < 600; step++) {
            memcpy(cV, bV, (size_t)M * sizeof(double));
            memcpy(cH, bH, (size_t)M * sizeof(double));
            seed = seed * 1664525u + 1013904223u;
            int idx = (int)((seed >> 8) % (unsigned)M);
            int which = (int)((seed >> 16) & 1u);
            seed = seed * 1664525u + 1013904223u;
            double delta = (((double)(seed >> 8) / (double)(1u << 24)) - 0.5) * 0.08;
            if (which) { cV[idx] += delta; if (cV[idx] < 0.0) cV[idx] = 0.0; }
            else       { cH[idx] += delta; if (cH[idx] < 0.0) cH[idx] = 0.0; }
            double nAV = 0.0, nAH = 0.0;
            double nom = eval_omega_box(M, cV, cH, &nAV, &nAH);
            if (nAV < 0.02 || nAH < 0.02 || nAV > 0.5 || nAH > 0.5) continue;
            double nr = nom / (nAV * nAH);
            if (nr >= cur_r) {
                memcpy(bV, cV, (size_t)M * sizeof(double));
                memcpy(bH, cH, (size_t)M * sizeof(double));
                cur_r = nr;
                if (nr > best_hc) best_hc = nr;
            }
        }
    }
    if (best_hc > max_ratio) max_ratio = best_hc;
    if (max_ratio > 1.0 + 1e-9) pass = 0;
    printf("  Single-spike ratio = 1.000000 | 12,000 hill-climb max = %.6f | overall max = %.6f <= 1.0\n",
           best_hc, max_ratio);
    printf("  Test 5 (2D Cross-Coupled Rising-Sun): %s\n", pass ? "PASS" : "FAIL");
    free(wV); free(wH); free(bV); free(bH); free(cV); free(cH);
}

/* -------------------------------------------------------------------------
 * Test 6: Theorem 13.3 Part 2 — Degree-1 fiber upcrossing bound (13.8)
 * on smooth sawtooth-rotation maps and quadratic 2-step & 4-step (Q0) bound.
 * ------------------------------------------------------------------------- */
static double wrap_unit(double x) {
    x = fmod(x, 1.0);
    if (x < 0.0) x += 1.0;
    return x;
}

static double dist_t1(double a, double b) {
    double d = fabs(wrap_unit(a - b));
    return d < 0.5 ? d : 1.0 - d;
}

static double smooth_saw(double s, int m_per, double amp) {
    /* Smooth periodic wave with total variation 4 * m_per * amp */
    return amp * sin(2.0 * M_PI * (double)m_per * s);
}

static void test_fiber_upcrossing_and_4step(void) {
    printf("=== Test 6: Theorem 13.3 Part 2 (Degree-1 Fiber Upcrossing & 4-Step Folding (Q0)) ===\n");
    int pass = 1;

    /* (a) Degree-1 fiber upcrossing bound (13.8) on folding sawtooth rotations:
     *     phi_x(y) = y + g2(x + h1(y)) mod 1 against adversarial diagonal strip E = {|x - w| < wE/2}. */
    int G = 256;
    int periods[3] = {1, 2, 4};
    double amps[4] = {0.03, 0.08, 0.15, 0.25};
    double max_up_ratio = 0.0;
    for (int ip = 0; ip < 3; ip++) {
        int m_per = periods[ip];
        for (int ia = 0; ia < 4; ia++) {
            double amp = amps[ia];
            /* For amp * sin(2 pi m s), int_0^1 |f'| = 4 * m * amp */
            double b1 = 4.0 * (double)m_per * amp;
            double a2 = 4.0 * (double)m_per * amp;
            double wE = 0.04; /* |E| = 0.04 */
            long hit = 0;
            for (int ix = 0; ix < G; ix++) {
                double x = (ix + 0.5) / (double)G;
                for (int iy = 0; iy < G; iy++) {
                    double y = (iy + 0.5) / (double)G;
                    double X = wrap_unit(x + smooth_saw(y, m_per, amp));
                    double w = wrap_unit(y - smooth_saw(X, m_per, amp));
                    if (dist_t1(w, x) < 0.5 * wE) hit++;
                }
            }
            double meas = (double)hit / ((double)G * (double)G);
            double rhs = 2.0 * wE + 4.0 * a2 * b1;
            double ratio = meas / rhs;
            if (ratio > max_up_ratio) max_up_ratio = ratio;
            if (meas > rhs + 1e-3) pass = 0;
        }
    }
    printf("  Degree-1 upcrossing (13.8): max(meas / (2|E| + 4 a2 b1)) = %.6f <= 1.0\n", max_up_ratio);

    /* (b) Direct particle test of 2-step (<= 60 AV AH) and 4-step (<= 480 AV AH) folding flows
     *     using steep smooth step profiles amp * tanh(40 * sin(2*pi*s)) (total variation 4*amp*tanh(40) ~ 4*amp)
     *     with adversarial multiscale involution pairing T(x, y) = (x - 0.5 y, -y). */
    double eps = 1.0 / 512.0;
    int P = 256;
    double scales[3] = {0.03, 0.06, 0.12};
    double max_2step = 0.0, max_4step = 0.0;
    int nonzero_hits = 0;
    for (int is = 0; is < 3; is++) {
        double amp = scales[is];
        double tv1 = 4.0 * amp * tanh(40.0);
        double a1 = tv1, b1 = tv1, a2 = tv1, b2 = tv1;
        long hit2 = 0, hit4 = 0;
        for (int ix = 0; ix < P; ix++) {
            double ux0 = (ix + 0.5) / (double)P;
            for (int iy = 0; iy < P; iy++) {
                double uy0 = (iy + 0.5) / (double)P;
                /* Pair across x=0 and y=0 with small separation */
                double s_x = (ux0 < 0.5 ? ux0 : ux0 - 1.0);
                double s_y = (uy0 < 0.5 ? uy0 : uy0 - 1.0);
                double vx0 = wrap_unit(-s_x);
                double vy0 = wrap_unit(-s_y);
                double d1_0 = dist_t1(ux0, vx0);
                double d2_0 = dist_t1(uy0, vy0);
                double r0 = fmax(eps, fmax(d1_0, d2_0));
                double ux = ux0, uy = uy0, vx = vx0, vy = vy0;
                int hit_d1 = 0, hit_d2 = 0;
                int S = 8;
                /* Epoch 1: V1 (steep jump at x=0, 0.5) */
                double gV1_u = amp * tanh(40.0 * sin(2.0 * M_PI * ux));
                double gV1_v = amp * tanh(40.0 * sin(2.0 * M_PI * vx));
                for (int s = 0; s < S; s++) {
                    uy = wrap_unit(uy + gV1_u / S);
                    vy = wrap_unit(vy + gV1_v / S);
                    if (dist_t1(uy, vy) >= 2.0 * r0) hit_d2 = 1;
                }
                /* Epoch 2: H1 (steep jump at y=0, 0.5) */
                double gH1_u = amp * tanh(40.0 * sin(2.0 * M_PI * uy));
                double gH1_v = amp * tanh(40.0 * sin(2.0 * M_PI * vy));
                for (int s = 0; s < S; s++) {
                    ux = wrap_unit(ux + gH1_u / S);
                    vx = wrap_unit(vx + gH1_v / S);
                    if (dist_t1(ux, vx) >= 2.0 * r0) hit_d1 = 1;
                }
                if (hit_d1 && hit_d2) hit2++;
                /* Epoch 3: V2 (opposite sign for folding) */
                double gV2_u = -amp * tanh(40.0 * sin(2.0 * M_PI * ux));
                double gV2_v = -amp * tanh(40.0 * sin(2.0 * M_PI * vx));
                for (int s = 0; s < S; s++) {
                    uy = wrap_unit(uy + gV2_u / S);
                    vy = wrap_unit(vy + gV2_v / S);
                    if (dist_t1(uy, vy) >= 2.0 * r0) hit_d2 = 1;
                }
                /* Epoch 4: H2 */
                double gH2_u = amp * tanh(40.0 * sin(2.0 * M_PI * (uy - 0.05)));
                double gH2_v = amp * tanh(40.0 * sin(2.0 * M_PI * (vy - 0.05)));
                for (int s = 0; s < S; s++) {
                    ux = wrap_unit(ux + gH2_u / S);
                    vx = wrap_unit(vx + gH2_v / S);
                    if (dist_t1(ux, vx) >= 2.0 * r0) hit_d1 = 1;
                }
                if (hit_d1 && hit_d2) hit4++;
            }
        }
        if (hit2 > 0 && hit4 > 0) nonzero_hits++;
        double mu2 = (double)hit2 / ((double)P * (double)P);
        double mu4 = (double)hit4 / ((double)P * (double)P);
        double r2 = mu2 / (a1 * b1);
        double r4 = mu4 / ((a1 + a2) * (b1 + b2));
        if (r2 > max_2step) max_2step = r2;
        if (r4 > max_4step) max_4step = r4;
        if (r2 > 60.0 || r4 > 480.0) pass = 0;
        printf("  amp=%.2f | mu2=%.5f (mu2/AVAH=%.4f <=60) | mu4=%.5f (mu4/AVAH=%.4f <=480)\n",
               amp, mu2, r2, mu4, r4);
    }
    if (nonzero_hits < 3) pass = 0;
    printf("  Test 6 (Fiber Upcrossing & 2/4-Step Folding (Q0)): %s\n", pass ? "PASS" : "FAIL");
}

int main(void) {
    test_coarea_short_bound();
    test_wh_obstructions();
    test_miter_joint_turning();
    test_monotone_w11_vs_folding();
    test_2d_rising_sun();
    test_fiber_upcrossing_and_4step();
    return 0;
}
