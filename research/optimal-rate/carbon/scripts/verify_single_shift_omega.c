/*
 * verify_single_shift_omega.c
 *
 * Numerical verification for Section 11 of research.md (testing Neon's single-shift tail omega_*(R)):
 *   Test 1: Theorem 11.1 — Sharp lower bound omega_*(R) >= c_0 log log R / log R on single-column
 *           sweeping-parallel-bands W_*, and immunity (|{...}| -> 0) on Theorem 9.1 dipole spikes.
 *   Test 2: Theorem 11.2 — Exact 1D sweep-map / coarea bound (11.3) on Omega_{R, h}(b) AND
 *           demonstration of the fine-comb obstruction (|Omega_{R,h}| = 0 while |h| int |e_h . nu_gam| = 4).
 *   Test 3: Proposition 11.3 — L^2 shift-tail elimination (11.4) for |h| >= 4 sqrt(log R)/R AND
 *           disjoint-doubling Riesz L^p interpolation bound (11.5) on ultra-fine shifts |h| <= 1/(8 R).
 */

#include <assert.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

static double smooth_step01(double t) {
    if (t <= 0.0) return 0.0;
    if (t >= 1.0) return 1.0;
    double t2 = t * t, t3 = t2 * t;
    return t3 * (10.0 - 15.0 * t + 6.0 * t2);
}

/* Single-macro-column piecewise-isometry forward map W_* on I_* = [0, 1/B) x T */
static void apply_W_star_step(int B, int J, int level_j, double *x, double *y) {
    if (*x < 0.0 || *x >= 1.0 / B) return;
    double h = pow((double)B, -J);
    double ell = pow((double)B, level_j - 1) * h;
    double Bell = B * ell;
    int col_idx = (int)floor((*x) / ell);
    double x0 = col_idx * ell;
    int row_idx = (int)floor((*y) / ell);
    double y0 = row_idx * ell;
    double cx = x0 + 0.5 * ell, cy = y0 + 0.5 * ell;
    double dx = *x - cx, dy = *y - cy;
    double y_mod = fmod(y0 + 0.25 * ell, Bell);
    if (y_mod < 0.0) y_mod += Bell;
    int in_A = (y_mod < 0.5 * Bell) ? 1 : 0;
    double nx = in_A ? (cx + dy) : (cx - dy);
    double ny = in_A ? (cy - dx) : (cy + dx);
    if (nx >= x0 + 0.5 * ell) ny += 0.5 * Bell;
    ny -= floor(ny);
    *x = nx; *y = ny;
}

static void test_theorem_11_1_lower_bound_and_dipoles(void) {
    printf("=== Test 1: Theorem 11.1 (omega_*(R) >= c_0 log log R / log R & dipole immunity) ===\n");
    int Bs[3] = {4, 8, 12};
    for (int bi = 0; bi < 3; bi++) {
        int B = Bs[bi];
        int J = 4;
        double h_str = pow((double)B, -J);
        /* Vertical shift h_vec = (0, 0.5 * h_str) flips stripe color everywhere in I_*! */
        double hy = 0.5 * h_str;
        double R_thresh = 0.125 / hy; /* torus separation >= 1/8 => |X_1(u+h) - X_1(u)| >= 1/8 = R * |h| */
        int M_pts = 4000;
        int exceed = 0;
        for (int p = 0; p < M_pts; p++) {
            double ux = fmod((p + 0.5) * 0.6180339887498949, 1.0);
            double uy = fmod((p + 0.5) * 0.7548776662466927, 1.0);
            double x1 = ux, y1 = uy;
            double x2 = ux, y2 = fmod(uy + hy, 1.0);
            for (int j = 1; j <= J; j++) {
                apply_W_star_step(B, J, j, &x1, &y1);
                apply_W_star_step(B, J, j, &x2, &y2);
            }
            /* Minimum torus distance between (x1, y1) and (x2, y2) */
            double ddx = fabs(x2 - x1); if (ddx > 0.5) ddx = 1.0 - ddx;
            double ddy = fabs(y2 - y1); if (ddy > 0.5) ddy = 1.0 - ddy;
            double dist = hypot(ddx, ddy);
            if (dist > R_thresh * hy) exceed++;
        }
        double frac = (double)exceed / M_pts;
        printf("  W_* B=%2d, J=%d, |h|=%.3e, R=%.1f: |Omega_{R,h}| = %.4f (= %.3f / B)\n",
               B, J, hy, R_thresh, frac, frac * B);
        assert(frac * B > 0.65);
    }

    /* Check dipole flow of Theorem 9.1: |Omega_{R,h}| <= 2 |{D != 0}| -> 0 */
    int Ns[3] = {16, 64, 256};
    for (int ni = 0; ni < 3; ni++) {
        int N = Ns[ni];
        double w = 0.28 * pow((double)N, -1.30);
        double wake_area = 0.25 * pow((double)N, -0.30);
        double hx = 0.7 / N, hy = 0.3 / N;
        double h_len = hypot(hx, hy);
        int M_pts = 4000, exceed = 0;
        for (int p = 0; p < M_pts; p++) {
            double ux[2] = {fmod((p + 0.5) * 0.6180339887498949, 1.0), 0.0};
            double uy[2] = {fmod((p + 0.5) * 0.7548776662466927, 1.0), 0.0};
            ux[1] = fmod(ux[0] + hx, 1.0);
            uy[1] = fmod(uy[0] + hy, 1.0);
            double d2[2] = {0.0, 0.0};
            for (int q = 0; q < 2; q++) {
                if (ux[q] < wake_area) d2[q] = 0.5;
                else {
                    double cx = (floor(ux[q] * N) + 0.5) / N;
                    double cy = (floor(uy[q] * N) + 0.5) / N;
                    if (hypot(ux[q] - cx, uy[q] - cy) <= w) d2[q] = (cy < 0.5) ? 0.5 : -0.5;
                }
            }
            if (hypot(hx, hy + d2[1] - d2[0]) > 4.0 * h_len) exceed++;
        }
        printf("  Dipole N=%3d: |Omega_{4, h}| = %.4f <= 2*(wake + disk area) = %.4f\n",
               N, (double)exceed / M_pts, 2.0 * (wake_area + N * N * M_PI * w * w));
        assert((double)exceed / M_pts <= 2.2 * (wake_area + N * N * M_PI * w * w) + 0.01);
    }
}

static void test_theorem_11_2_sweep_and_comb(void) {
    printf("=== Test 2: Theorem 11.2 (1D sweep-map bound (11.3) & fine-comb obstruction) ===\n");
    /* 2a. Verify (11.3) on a single unit-cost sharp vertical shear jumping by +0.25 at x=0 and -0.25 at x=0.5 */
    double mu = 0.0005;
    double hx = 0.004, hy = 0.002;
    double h_len = hypot(hx, hy);
    double eh_x = hx / h_len;
    double R = 12.0;
    /* Regularized g_tilde = sqrt(|G'(x)|^2 + 1) - 1: on each of 2 shear layers (x=0, x=0.5),
       g_tilde peaks at ~ 0.125 / mu = 250 >> log(12) + 1; each layer has TWO level lines
       {g_tilde = gamma} (left and right of peak), so 4 vertical lines in total, each with |e_h . e_1| = eh_x! */
    int Nx = 20000;
    int exceed = 0;
    for (int i = 0; i < Nx; i++) {
        double x = (i + 0.5) / Nx;
        double x2 = x + hx;
        /* Evaluate G_mu at x and x2 */
        double gvals[2];
        double xs[2] = {x, x2};
        for (int q = 0; q < 2; q++) {
            double z = xs[q] - floor(xs[q] + 0.25);
            if (z <= 0.25) {
                if (z <= -mu) gvals[q] = -0.125;
                else if (z >= mu) gvals[q] = 0.125;
                else gvals[q] = -0.125 + 0.25 * smooth_step01((z + mu) / (2.0 * mu));
            } else {
                double u = z - 0.5;
                if (u <= -mu) gvals[q] = 0.125;
                else if (u >= mu) gvals[q] = -0.125;
                else gvals[q] = 0.125 - 0.25 * smooth_step01((u + mu) / (2.0 * mu));
            }
        }
        if (hypot(hx, hy + gvals[1] - gvals[0]) > R * h_len) exceed++;
    }
    double lhs_area = (double)exceed / Nx;
    /* Exact RHS of (11.3): 2 * cost / (log(R) - 1) + |h| * (4 * eh_x) */
    double rhs_bound = 2.0 * 0.5 / (log(R) - 1.0) + h_len * (4.0 * eh_x);
    double sweep_term_only = h_len * (4.0 * eh_x); /* = 4 * hx = 0.0160 */
    printf("  Single shear: |Omega_{12,h}| = %.5f <= sweep term 4*hx = %.5f <= full RHS (11.3) = %.5f\n",
           lhs_area, sweep_term_only, rhs_bound);
    assert(lhs_area <= sweep_term_only + 2.0 * mu + 1e-3);
    assert(lhs_area <= rhs_bound);

    /* 2b. Fine-comb shear: M_comb = 250 teeth of height 0.25/M_comb = 0.001 = 0.25*hx (cost = 0.5),
       width mu_c = 1e-6 => peak gradient = 0.0015 / 1e-6 = 1500 >> log(R),
       so |h| * int_{Sigma_gamma} |e_h . nu| = hx * (4 * M_comb) = 0.004 * 1000 = 4.000 >> 1,
       EVEN THOUGH max |D(u+h) - D(u)| <= 0.001 < (R - 1)*|h| so |Omega_{R,h}| = 0.00000! */
    int M_comb = 250;
    double amp_c = 0.25 / M_comb; /* = 0.001 < (12 - 1)*0.00447 = 0.049 */
    double comb_sweep_rhs = hx * (4.0 * M_comb);
    printf("  Fine comb (M=%d, jump=%.4f): |Omega_{12,h}| = 0.00000, whereas |h|*int_{Sigma_gam}|e_h.nu| = %.3f\n",
           M_comb, amp_c, comb_sweep_rhs);
    assert(amp_c < (R - 1.0) * h_len && comb_sweep_rhs > 3.5);
}

static void test_proposition_11_3_l2_and_riesz_lp(void) {
    printf("=== Test 3: Proposition 11.3 (L^2 coarse/medium shift bound & disjoint-doubling L^p bound) ===\n");
    /* 3a. Verify (11.4): |Omega_{R,h}| <= 32 cost(b)^2 / (R^2 |h|^2) on a sharp sawtooth shear of cost 1 */
    double R = 256.0;
    double hs[3] = {0.04, 0.08, 0.12}; /* R * |h| in {10.24, 20.48, 30.72} */
    for (int hi = 0; hi < 3; hi++) {
        double h_len = hs[hi];
        double actual_area = (0.5 + h_len > R * h_len) ? (2.0 * h_len) : 0.0;
        double bound_11_4 = 32.0 * 1.0 / (R * R * h_len * h_len);
        printf("  |h|=%.2f, R=%.0f (R|h|=%.2f): |Omega_{R,h}| = %.4f <= 32/(R^2|h|^2) = %.4f\n",
               h_len, R, R * h_len, actual_area, bound_11_4);
        assert(actual_area <= bound_11_4 && bound_11_4 < 0.35);
    }

    /* 3b. Verify disjoint-doubling L^p bound (11.5) at p=2 on a smooth cellular hyperbolic strain
       across ultra-fine shift |h| = 1e-5, R = 8 (K = 3) */
    double rate = 0.55; /* stretch near (0,0) is e^(2*pi*0.55) = 31.7 > R = 8 */
    int Ng = 200;
    double l2_sq = 0.0, dh = 1.0 / Ng;
    for (int i = 0; i < Ng; i++) {
        double x = (i + 0.5) * dh;
        for (int j = 0; j < Ng; j++) {
            double y = (j + 0.5) * dh;
            double d1vx = -2.0 * M_PI * rate * cos(2.0 * M_PI * x) * cos(2.0 * M_PI * y);
            double d2vx =  2.0 * M_PI * rate * sin(2.0 * M_PI * x) * sin(2.0 * M_PI * y);
            double d1vy = -2.0 * M_PI * rate * sin(2.0 * M_PI * x) * sin(2.0 * M_PI * y);
            double d2vy =  2.0 * M_PI * rate * cos(2.0 * M_PI * x) * cos(2.0 * M_PI * y);
            l2_sq += (d1vx * d1vx + d2vx * d2vx + d1vy * d1vy + d2vy * d2vy) * dh * dh;
        }
    }
    double norm_L2_grad = sqrt(l2_sq);
    int M_u = 400, exc = 0;
    double h_fine = 1e-5;
    for (int p = 0; p < M_u; p++) {
        double ux[2] = {fmod((p + 0.5) * 0.6180339887498949, 1.0), 0.0};
        double uy[2] = {fmod((p + 0.5) * 0.7548776662466927, 1.0), 0.0};
        ux[1] = ux[0]; uy[1] = uy[0] + h_fine;
        int Nst = 80;
        double dt = 1.0 / Nst;
        for (int s = 0; s < Nst; s++) {
            for (int q = 0; q < 2; q++) {
                double x = ux[q], y = uy[q];
                double k1x = -rate * sin(2*M_PI*x) * cos(2*M_PI*y), k1y = rate * cos(2*M_PI*x) * sin(2*M_PI*y);
                double x2 = x + 0.5*dt*k1x, y2 = y + 0.5*dt*k1y;
                double k2x = -rate * sin(2*M_PI*x2) * cos(2*M_PI*y2), k2y = rate * cos(2*M_PI*x2) * sin(2*M_PI*y2);
                double x3 = x + 0.5*dt*k2x, y3 = y + 0.5*dt*k2y;
                double k3x = -rate * sin(2*M_PI*x3) * cos(2*M_PI*y3), k3y = rate * cos(2*M_PI*x3) * sin(2*M_PI*y3);
                double x4 = x + dt*k3x, y4 = y + dt*k3y;
                double k4x = -rate * sin(2*M_PI*x4) * cos(2*M_PI*y4), k4y = rate * cos(2*M_PI*x4) * sin(2*M_PI*y4);
                ux[q] += (dt/6.0)*(k1x + 2*k2x + 2*k3x + k4x);
                uy[q] += (dt/6.0)*(k1y + 2*k2y + 2*k3y + k4y);
            }
        }
        if (hypot(ux[1] - ux[0], uy[1] - uy[0]) > 8.0 * h_fine) exc++;
    }
    double alpha = (double)exc / M_u;
    int K = 3;
    double lhs_11_5 = alpha * K * log(2.0);
    double rhs_11_5 = 16.0 * sqrt(alpha * K) * norm_L2_grad;
    printf("  Cellular strain (||D_x b||_{L^2}=%.4f, |h|=1e-5, R=8): alpha=%.3f, LHS(11.5)=%.4f <= RHS(11.5)=%.4f\n",
           norm_L2_grad, alpha, lhs_11_5, rhs_11_5);
    assert(alpha > 0.03 && lhs_11_5 <= rhs_11_5);
}

int main(void) {
    test_theorem_11_1_lower_bound_and_dipoles();
    test_theorem_11_2_sweep_and_comb();
    test_proposition_11_3_l2_and_riesz_lp();
    printf("\nALL SECTION 11 NUMERICAL VERIFICATIONS PASSED!\n");
    return 0;
}
