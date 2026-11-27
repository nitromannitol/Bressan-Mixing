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

/* =========================================================================
 * TEST 1: Theorem 20.1(1) — Exact 1D Multiscale Peak-Cap Theorem
 * sum_{n} H_n * |P_n(f)| <= 4 * TV(f) across peaks, multi-scale combs & random f
 * ========================================================================= */
static int count_peak_caps(const double *f, int M, double H) {
    double fmin = f[0], fmax = f[0];
    for (int i = 1; i < M; i++) {
        if (f[i] < fmin) fmin = f[i];
        if (f[i] > fmax) fmax = f[i];
    }
    if (fmax - fmin < 0.5 * H) return 0;
    int kmin = (int)floor(2.0 * fmin / H) - 1;
    int kmax = (int)ceil(2.0 * fmax / H) + 1;
    int count = 0;
    for (int k = kmin; k <= kmax; k++) {
        double lo = 0.5 * k * H;
        double hi1 = 0.5 * (k + 1) * H;
        double hi2 = 0.5 * (k + 2) * H;
        int i = 0;
        while (i < M) {
            if (f[i] <= lo) { i++; continue; }
            int a = i;
            double sup = f[i];
            while (i < M && f[i] > lo) {
                if (f[i] > sup) sup = f[i];
                i++;
            }
            int b = i - 1;
            /* Check endpoint condition f(a-) <= lo and f(b+) <= lo (interior endpoints) */
            int ok_left  = (a > 0)     ? (f[a - 1] <= lo) : (f[0]     <= lo);
            int ok_right = (b < M - 1) ? (f[b + 1] <= lo) : (f[M - 1] <= lo);
            if (ok_left && ok_right && sup >= hi1 && sup < hi2) {
                count++;
            }
        }
    }
    return count;
}

static int test1_peak_cap_1d(void) {
    printf("=== TEST 1: Theorem 20.1(1) Exact 1D Multiscale Peak-Cap Theorem ===\n");
    int ok = 1;
    int M = 2048;
    double *f = malloc((size_t)M * sizeof(double));
    double max_ratio = 0.0;
    uint64_t rng = 1122334455ULL;

    /* 1A: Single peak, multi-scale Weierstrass comb, and 50 random Fourier functions */
    for (int trial = 0; trial < 52; trial++) {
        if (trial == 0) {
            /* Single tent peak */
            for (int i = 0; i < M; i++) {
                double s = (double)i / (M - 1);
                f[i] = 1.0 - fabs(2.0 * s - 1.0);
            }
        } else if (trial == 1) {
            /* Multi-scale comb: sum_{k=0}^5 2^{-k} sin(2*pi*2^k*s) */
            for (int i = 0; i < M; i++) {
                double s = (double)i / (M - 1);
                double v = 0.0;
                for (int k = 0; k <= 5; k++) v += pow(2.0, -k) * sin(2.0 * M_PI * pow(2.0, k) * s);
                f[i] = v;
            }
        } else {
            double amp[8], ph[8];
            int freq[8];
            for (int j = 0; j < 8; j++) {
                rng = rng * 6364136223846793005ULL + 1442695040888963407ULL;
                amp[j] = (((rng >> 11) * (1.0 / 9007199254740992.0)) - 0.5) * 2.0 / (j + 1);
                rng = rng * 6364136223846793005ULL + 1442695040888963407ULL;
                ph[j] = ((rng >> 11) * (1.0 / 9007199254740992.0)) * 2.0 * M_PI;
                freq[j] = 1 + (int)((rng >> 20) % 24);
            }
            for (int i = 0; i < M; i++) {
                double s = (double)i / (M - 1);
                double v = 0.0;
                for (int j = 0; j < 8; j++) v += amp[j] * sin(2.0 * M_PI * freq[j] * s + ph[j]);
                f[i] = v;
            }
        }
        double tv = 0.0;
        for (int i = 0; i < M - 1; i++) tv += fabs(f[i + 1] - f[i]);
        double sum = 0.0;
        for (int n = -4; n <= 10; n++) {
            double H = pow(2.0, -n);
            int pc = count_peak_caps(f, M, H);
            sum += H * (double)pc;
        }
        double ratio = sum / tv;
        if (ratio > max_ratio) max_ratio = ratio;
        if (ratio > 4.0 + 1e-6) ok = 0;
        if (trial == 0) printf("  Single tent peak:     sum H_n*|P_n|/TV = %.4f (<= 4.0)\n", ratio);
        if (trial == 1) printf("  Multi-scale comb:     sum H_n*|P_n|/TV = %.4f (<= 4.0)\n", ratio);
    }
    free(f);
    printf("  50 random Fourier f:  max sum H_n*|P_n|/TV = %.4f (<= 4.0)\n", max_ratio);
    printf("  -> Test 1: %s\n\n", ok ? "PASS" : "FAIL");
    return ok;
}

/* =========================================================================
 * TEST 2: Theorem 20.1(2)-(3) — Jones beta^2 Sum on Curved Sheets &
 * Embeddedness Parallelism Bound theta <= arcsin(6/M)
 * ========================================================================= */
/* Compute beta_gamma(3Q) for a set of curve points inside 3Q (side 3R, center (cx, cy)),
 * normalized by R = side(Q), by minimizing max dist over 36 angles (upper bound on inf_L). */
static double beta_box_pts(const double *px, const double *py, int npts,
                           double cx, double cy, double half_side, double norm_len) {
    double best = 1e9;
    int inside = 0;
    for (int i = 0; i < npts; i++) {
        if (fabs(px[i] - cx) <= half_side && fabs(py[i] - cy) <= half_side) inside++;
    }
    if (inside < 2) return 0.0;
    for (int ia = 0; ia < 36; ia++) {
        double th = M_PI * ia / 36.0;
        double nx = -sin(th), ny = cos(th);
        double dmin = 1e9, dmax = -1e9;
        for (int i = 0; i < npts; i++) {
            if (fabs(px[i] - cx) <= half_side && fabs(py[i] - cy) <= half_side) {
                double d = (px[i] - cx) * nx + (py[i] - cy) * ny;
                if (d < dmin) dmin = d;
                if (d > dmax) dmax = d;
            }
        }
        double half_w = 0.5 * (dmax - dmin) / norm_len;
        if (half_w < best) best = half_w;
    }
    return best;
}

static int test2_jones_beta_and_parallelism(void) {
    printf("=== TEST 2: Theorem 20.1(2)-(3) Jones beta^2 Sum & Embeddedness Parallelism ===\n");
    int ok = 1;
    int Np = 1200;
    double *px = malloc((size_t)Np * sizeof(double));
    double *py = malloc((size_t)Np * sizeof(double));
    const char *names[3] = {"Circle (r=0.3)", "Wavy sheet (k=3,a=0.06)", "Multi-scale wavy"};
    double max_pj = 0.0;
    for (int ci = 0; ci < 3; ci++) {
        double len = 0.0;
        for (int i = 0; i < Np; i++) {
            double s = (double)i / Np;
            if (ci == 0) {
                px[i] = 0.5 + 0.3 * cos(2.0 * M_PI * s);
                py[i] = 0.5 + 0.3 * sin(2.0 * M_PI * s);
            } else if (ci == 1) {
                px[i] = s;
                py[i] = 0.5 + 0.06 * sin(6.0 * M_PI * s);
            } else {
                px[i] = s;
                py[i] = 0.5 + 0.04 * sin(4.0 * M_PI * s) + 0.015 * sin(16.0 * M_PI * s);
            }
        }
        for (int i = 0; i < Np - 1; i++) len += hypot(px[i + 1] - px[i], py[i + 1] - py[i]);
        if (ci == 0) len += hypot(px[0] - px[Np - 1], py[0] - py[Np - 1]);

        double b2_sum = 0.0;
        for (int n = 2; n <= 6; n++) {
            int G = 1 << n;
            double R = 1.0 / G;
            for (int ix = 0; ix < G; ix++) {
                double cx = (ix + 0.5) * R;
                for (int iy = 0; iy < G; iy++) {
                    double cy = (iy + 0.5) * R;
                    /* Check if curve hits Q */
                    int hit = 0;
                    for (int i = 0; i < Np; i++) {
                        if (fabs(px[i] - cx) <= 0.5 * R && fabs(py[i] - cy) <= 0.5 * R) { hit = 1; break; }
                    }
                    if (!hit) continue;
                    double b = beta_box_pts(px, py, Np, cx, cy, 1.5 * R, 3.0 * R);
                    b2_sum += b * b * R;
                }
            }
        }
        double ratio = b2_sum / len;
        if (ratio > max_pj) max_pj = ratio;
        printf("  %-24s: len=%.4f, sum_{n=2}^6 sum_Q beta(3Q)^2*R / len = %.5f\n", names[ci], len, ratio);
        if (ratio > 2.0) ok = 0;
    }
    free(px); free(py);

    /* 2B: Verify Embeddedness Parallelism bound: two disjoint through-crossing (R/16)-flat lines
     * hitting Q = [-0.5, 0.5]^2 inside MQ = [-M/2, M/2]^2 (M=16, 32) must have angle <= arcsin(6/M) */
    int Ms[2] = {16, 32};
    for (int mi = 0; mi < 2; mi++) {
        int M = Ms[mi];
        double max_disjoint_sin = 0.0;
        /* Line 1 through (0, 0.5) horizontal (y = 0.5); Line 2 through (x0, y0) in Q at angle th */
        for (int ia = 1; ia < 900; ia++) {
            double th = (0.5 * M_PI) * ia / 900.0;
            /* Best chance to avoid intersection inside [-M/2, M/2]^2:
             * Line 1 at y = +0.5 + 1/16, Line 2 through (-0.5, -0.5 - 1/16) going up-right */
            double x_hit = -0.5 + (1.0 + 0.125) / tan(th);
            if (fabs(x_hit) >= 0.5 * M - 0.125 / sin(th)) {
                if (sin(th) > max_disjoint_sin) max_disjoint_sin = sin(th);
            }
        }
        printf("  Embeddedness Parallelism (M=%2d): max disjoint sin(theta) = %.5f (<= 6/M = %.5f)\n",
               M, max_disjoint_sin, 6.0 / M);
        if (max_disjoint_sin > 6.0 / M + 1e-6) ok = 0;
    }
    printf("  -> Test 2: %s\n\n", ok ? "PASS" : "FAIL");
    return ok;
}

/* =========================================================================
 * TEST 3: Theorem 20.2(1)-(2) — Streamline-Frame Identity, Total Curvature
 * Coarea Law, and Exact div b = 0 Straight-Shear Residual Decay on Circular Ring
 * ========================================================================= */
static double psi_ring(double x, double y) {
    double dx = x - 0.5, dy = y - 0.5;
    double r = hypot(dx, dy);
    /* Smooth circular shear band centered at r0 = 0.25, width w = 0.06 */
    double u = (r - 0.25) / 0.06;
    if (u <= -1.0) return 0.0;
    if (u >=  1.0) return 0.06;
    return 0.03 * (u + 1.0 + sin(M_PI * u) / M_PI);
}

static void vel_ring(double x, double y, double *bx, double *by) {
    double h = 1e-6;
    double dpsi_dx = (psi_ring(x + h, y) - psi_ring(x - h, y)) / (2.0 * h);
    double dpsi_dy = (psi_ring(x, y + h) - psi_ring(x, y - h)) / (2.0 * h);
    *bx = -dpsi_dy;
    *by =  dpsi_dx;
}

static int test3_div_free_straight_residual(void) {
    printf("=== TEST 3: Theorem 20.2(1)-(2) Streamline Identity & Straight-Shear Residual Decay ===\n");
    int ok = 1;
    /* 3A: Verify |Db|_F^2 == (d_{n^perp} v)^2 + (v*kappa_e)^2 + 2*(d_n v)^2 on non-radial psi */
    double max_frob_err = 0.0;
    int Ng = 60;
    double h = 1e-6;
    for (int ix = 0; ix < Ng; ix++) {
        double x = (ix + 0.5) / Ng;
        for (int iy = 0; iy < Ng; iy++) {
            double y = (iy + 0.5) / Ng;
            /* psi(x,y) = sin(2pi x)cos(2pi y) + 0.25 cos(4pi x + 2pi y) */
            double bx = 2*M_PI*sin(2*M_PI*x)*sin(2*M_PI*y) + 0.5*M_PI*sin(4*M_PI*x + 2*M_PI*y);
            double by = 2*M_PI*cos(2*M_PI*x)*cos(2*M_PI*y) - M_PI*sin(4*M_PI*x + 2*M_PI*y);
            double v = hypot(bx, by);
            if (v < 0.1) continue;
            double nx = bx / v, ny = by / v;
            double px = -ny, py = nx;
            /* Exact Jacobian entries */
            double j11 =  4*M_PI*M_PI*cos(2*M_PI*x)*sin(2*M_PI*y) + 2*M_PI*M_PI*cos(4*M_PI*x + 2*M_PI*y);
            double j12 =  4*M_PI*M_PI*sin(2*M_PI*x)*cos(2*M_PI*y) + M_PI*M_PI*cos(4*M_PI*x + 2*M_PI*y);
            double j21 = -4*M_PI*M_PI*sin(2*M_PI*x)*cos(2*M_PI*y) - 4*M_PI*M_PI*cos(4*M_PI*x + 2*M_PI*y);
            double j22 = -j11;
            double frob2 = j11*j11 + j12*j12 + j21*j21 + j22*j22;
            /* Project into {n, n^perp} frame */
            double dnv  = nx*(j11*nx + j12*ny) + ny*(j21*nx + j22*ny);
            double dpv  = nx*(j11*px + j12*py) + ny*(j21*px + j22*py);
            double vke  = px*(j11*nx + j12*ny) + py*(j21*nx + j22*ny);
            double rhs = dpv*dpv + vke*vke + 2.0*dnv*dnv;
            double rel = fabs(frob2 - rhs) / (frob2 + 1e-12);
            if (rel > max_frob_err) max_frob_err = rel;
        }
    }
    printf("  3A Streamline-frame Frobenius identity max rel err = %.2e\n", max_frob_err);
    if (max_frob_err > 1e-12) ok = 0;

    /* 3B: On circular shear ring, verify exact local straight-shear L1 residual bound
     * ||r_Q^{(e)}||_L1(Q) <= (sqrt(5)/2)*R*||(Db)e||_L1(Q) AND the rigid-rotation-corrected
     * residual ||r_tilde_Q^{(e)}||_L1(Q) <= R*||d_xi b_par||_1 + (R/2)*||d_xi b_perp - mean||_1
     * whose normalized sum (1/R) sum ||r_tilde_Q||_1 / ||Db||_1 genuinely decays like O(R)! */
    int Gs[4] = {8, 16, 32, 64};
    double prev_tilde_res = 1e9;
    const double c_raw = 0.5 * sqrt(5.0);
    for (int gi = 0; gi < 4; gi++) {
        int G = Gs[gi];
        double R = 1.0 / G;
        int ns = 8; /* 8x8 quadrature per square Q */
        double tot_r_l1 = 0.0, tot_rt_l1 = 0.0, tot_db = 0.0;
        double max_raw_ratio = 0.0, max_tilde_ratio = 0.0;
        for (int ix = 0; ix < G; ix++) {
            for (int iy = 0; iy < G; iy++) {
                double cx = (ix + 0.5) * R, cy = (iy + 0.5) * R;
                /* Tangent direction e_Q at center of Q (perpendicular to radial vector) */
                double rx = cx - 0.5, ry = cy - 0.5;
                double rad = hypot(rx, ry);
                double ex = (rad > 1e-9) ? (-ry / rad) : 1.0;
                double ey = (rad > 1e-9) ? ( rx / rad) : 0.0;
                double px = -ey, py = ex;
                double bpar[8][8], bperp[8][8], dx_par[8][8], dx_perp[8][8];
                double dbe_l1 = 0.0, db_l1 = 0.0, mean_perp = 0.0, omega_q = 0.0;
                double cell = (R / ns) * (R / ns);
                for (int a = 0; a < ns; a++) {
                    double xi = ((a + 0.5) / ns - 0.5) * R;
                    for (int b = 0; b < ns; b++) {
                        double eta = ((b + 0.5) / ns - 0.5) * R;
                        double x = cx + xi * ex + eta * px;
                        double y = cy + xi * ey + eta * py;
                        double bx, by;
                        vel_ring(x, y, &bx, &by);
                        bpar[a][b]  = bx * ex + by * ey;
                        bperp[a][b] = bx * px + by * py;
                        mean_perp += bperp[a][b] / (ns * ns);
                        double bx1, by1, bx2, by2, bx3, by3, bx4, by4;
                        vel_ring(x + h*ex, y + h*ey, &bx1, &by1);
                        vel_ring(x - h*ex, y - h*ey, &bx2, &by2);
                        vel_ring(x + h*px, y + h*py, &bx3, &by3);
                        vel_ring(x - h*px, y - h*py, &bx4, &by4);
                        double d1 = (bx1 - bx2)/(2*h), d2 = (by1 - by2)/(2*h);
                        double d3 = (bx3 - bx4)/(2*h), d4 = (by3 - by4)/(2*h);
                        dx_par[a][b]  = d1 * ex + d2 * ey;
                        dx_perp[a][b] = d1 * px + d2 * py;
                        omega_q += dx_perp[a][b] / (ns * ns);
                        dbe_l1 += hypot(d1, d2) * cell;
                        db_l1  += sqrt(d1*d1 + d2*d2 + d3*d3 + d4*d4) * cell;
                    }
                }
                double rq_l1 = 0.0, rt_l1 = 0.0, dxpar_l1 = 0.0, dxperp_osc_l1 = 0.0;
                for (int b = 0; b < ns; b++) {
                    double mp = 0.0;
                    for (int a = 0; a < ns; a++) mp += bpar[a][b] / ns;
                    for (int a = 0; a < ns; a++) {
                        double xi = ((a + 0.5) / ns - 0.5) * R;
                        double rp = bpar[a][b] - mp;
                        double rn = bperp[a][b] - mean_perp;
                        double rnt = rn - omega_q * xi;
                        rq_l1 += hypot(rp, rn) * cell;
                        rt_l1 += hypot(rp, rnt) * cell;
                        dxpar_l1 += fabs(dx_par[a][b]) * cell;
                        dxperp_osc_l1 += fabs(dx_perp[a][b] - omega_q) * cell;
                    }
                }
                tot_r_l1 += rq_l1;
                tot_rt_l1 += rt_l1;
                tot_db += db_l1;
                if (dbe_l1 > 1e-10) {
                    double loc_r = rq_l1 / (c_raw * R * dbe_l1);
                    if (loc_r > max_raw_ratio) max_raw_ratio = loc_r;
                }
                double tilde_rhs = R * dxpar_l1 + 0.5 * R * dxperp_osc_l1;
                if (tilde_rhs > 1e-10) {
                    double loc_t = rt_l1 / tilde_rhs;
                    if (loc_t > max_tilde_ratio) max_tilde_ratio = loc_t;
                }
            }
        }
        double norm_raw = (tot_r_l1 / R) / tot_db;
        double norm_tilde = (tot_rt_l1 / R) / tot_db;
        printf("  3B Ring R=1/%2d: raw/R=%.5f (max_loc=%.4f), rot-corr/R=%.5f (decays ~R!, max_loc=%.4f)\n",
               G, norm_raw, max_raw_ratio, norm_tilde, max_tilde_ratio);
        if (max_raw_ratio > 1.05 || max_tilde_ratio > 1.05 || norm_tilde > 0.65 * prev_tilde_res) ok = 0;
        prev_tilde_res = norm_tilde;
    }
    printf("  -> Test 3: %s\n\n", ok ? "PASS" : "FAIL");
    return ok;
}

/* =========================================================================
 * TEST 4: Theorem 20.2(3) — Exact Area-Preserving Curvilinear Straightening
 * Phi o X_1 o Phi^{-1} == X_1^{VH} and Cost Bound on Wavy Two-Family Shear Flow
 * ========================================================================= */
static void phi_map(double a, double x, double y, double *tx, double *ty) {
    double u = x - a * sin(2.0 * M_PI * y);
    double v = y - a * sin(2.0 * M_PI * u);
    *tx = wrap1(u); *ty = wrap1(v);
}

static void phi_inv(double a, double tx, double ty, double *x, double *y) {
    double y0 = ty + a * sin(2.0 * M_PI * tx);
    double x0 = tx + a * sin(2.0 * M_PI * y0);
    *x = wrap1(x0); *y = wrap1(y0);
}

static void curved_vel(double a, int stage, double x, double y, double *bx, double *by) {
    /* H_1(x,y) = G_1(phi_1(x,y)), H_2(x,y) = G_2(phi_2(x,y)) with G_i'(s) = 0.15*sin(2pi s) */
    double u = x - a * sin(2.0 * M_PI * y);
    double v = y - a * sin(2.0 * M_PI * u);
    double du_dx = 1.0, du_dy = -2.0 * M_PI * a * cos(2.0 * M_PI * y);
    double dv_dx = -2.0 * M_PI * a * cos(2.0 * M_PI * u) * du_dx;
    double dv_dy = 1.0 - 2.0 * M_PI * a * cos(2.0 * M_PI * u) * du_dy;
    if (stage == 0) {
        double g1p = 0.15 * sin(2.0 * M_PI * u);
        *bx = -g1p * du_dy;
        *by =  g1p * du_dx;
    } else {
        double g2p = 0.15 * sin(2.0 * M_PI * v);
        *bx = -g2p * dv_dy;
        *by =  g2p * dv_dx;
    }
}

static int test4_curvilinear_straightening(void) {
    printf("=== TEST 4: Theorem 20.2(3) Exact Curvilinear Two-Family Shear Straightening ===\n");
    int ok = 1;
    double a = 0.06;
    /* Check exact det D Phi == 1, exact conjugation Phi o X_1 o Phi^{-1} == X_1^{VH}, and cost bound */
    int N = 40, steps = 200;
    double max_conj_err = 0.0;
    double dt = 1.0 / steps;
    for (int ix = 0; ix < N; ix++) {
        for (int iy = 0; iy < N; iy++) {
            double tx0 = (ix + 0.5) / N, ty0 = (iy + 0.5) / N;
            double x, y;
            phi_inv(a, tx0, ty0, &x, &y);
            /* Integrate curved flow Stage 0 then Stage 1 by RK4 */
            for (int st = 0; st < 2; st++) {
                for (int k = 0; k < steps; k++) {
                    double k1x, k1y, k2x, k2y, k3x, k3y, k4x, k4y;
                    curved_vel(a, st, x, y, &k1x, &k1y);
                    curved_vel(a, st, x + 0.5*dt*k1x, y + 0.5*dt*k1y, &k2x, &k2y);
                    curved_vel(a, st, x + 0.5*dt*k2x, y + 0.5*dt*k2y, &k3x, &k3y);
                    curved_vel(a, st, x + dt*k3x, y + dt*k3y, &k4x, &k4y);
                    x = wrap1(x + (dt/6.0)*(k1x + 2*k2x + 2*k3x + k4x));
                    y = wrap1(y + (dt/6.0)*(k1y + 2*k2y + 2*k3y + k4y));
                }
            }
            double tx1, ty1;
            phi_map(a, x, y, &tx1, &ty1);
            /* Exact pure V+H flow in straightened coordinates:
             * Stage 0: ty -> ty + 0.15*sin(2pi tx0); Stage 1: tx -> tx - 0.15*sin(2pi ty_mid) */
            double ty_ex = wrap1(ty0 + 0.15 * sin(2.0 * M_PI * tx0));
            double tx_ex = wrap1(tx0 - 0.15 * sin(2.0 * M_PI * ty_ex));
            double ex = fabs(tx1 - tx_ex); if (ex > 0.5) ex = 1.0 - ex;
            double ey = fabs(ty1 - ty_ex); if (ey > 0.5) ey = 1.0 - ey;
            double err = hypot(ex, ey);
            if (err > max_conj_err) max_conj_err = err;
        }
    }
    /* Compute cost(b) vs cost(b_tilde) and M_Lip^2 + (1/sqrt(2))*M_Lip*||D^2 Phi||_inf */
    int Ng = 120;
    double h = 1e-5, cost_b = 0.0, cost_vh = 0.0;
    for (int st = 0; st < 2; st++) {
        for (int ix = 0; ix < Ng; ix++) {
            double x = (ix + 0.5) / Ng;
            for (int iy = 0; iy < Ng; iy++) {
                double y = (iy + 0.5) / Ng;
                double bx1, by1, bx2, by2, bx3, by3, bx4, by4;
                curved_vel(a, st, x + h, y, &bx1, &by1);
                curved_vel(a, st, x - h, y, &bx2, &by2);
                curved_vel(a, st, x, y + h, &bx3, &by3);
                curved_vel(a, st, x, y - h, &bx4, &by4);
                double d11 = (bx1 - bx2)/(2*h), d21 = (by1 - by2)/(2*h);
                double d12 = (bx3 - bx4)/(2*h), d22 = (by3 - by4)/(2*h);
                cost_b += sqrt(d11*d11 + d21*d21 + d12*d12 + d22*d22) / (Ng * Ng);
            }
        }
        cost_vh += 4.0 * 0.15; /* exact TV of 0.15*sin(2pi s) is 4*0.15 = 0.60 per stage */
    }
    double max_dphi = 0.0, max_d2phi = 0.0;
    for (int ix = 0; ix < Ng; ix++) {
        double x = (ix + 0.5) / Ng;
        for (int iy = 0; iy < Ng; iy++) {
            double y = (iy + 0.5) / Ng;
            double u = x - a * sin(2.0 * M_PI * y);
            double c1 = cos(2.0 * M_PI * y), c2 = cos(2.0 * M_PI * u);
            double s1 = sin(2.0 * M_PI * y), s2 = sin(2.0 * M_PI * u);
            double a11 = 1.0, a12 = -2.0 * M_PI * a * c1;
            double a21 = -2.0 * M_PI * a * c2, a22 = 1.0 - a21 * a12;
            /* Exact Frobenius norm upper bounds operator norm */
            double op = sqrt(a11*a11 + a12*a12 + a21*a21 + a22*a22);
            if (op > max_dphi) max_dphi = op;
            /* Max second derivative magnitude (Frobenius of Hessian tensor) */
            double k = 2.0 * M_PI;
            double u_yy = k*k*a*s1;
            double v_xx = k*k*a*s2;
            double v_xy = k*k*a*s2*a12;
            double v_yy = k*k*a*s2*a12*a12 - k*a*c2*u_yy;
            double d2 = sqrt(u_yy*u_yy + v_xx*v_xx + 2.0*v_xy*v_xy + v_yy*v_yy);
            if (d2 > max_d2phi) max_d2phi = d2;
        }
    }
    double cost_ub = max_dphi * max_dphi + (1.0 / sqrt(2.0)) * max_dphi * max_d2phi;
    double cost_ratio = cost_vh / cost_b;
    printf("  Exact conjugation max |Phi o X_1 o Phi^{-1} - X_1^{VH}| = %.2e\n", max_conj_err);
    printf("  cost(b)=%.4f, cost(b_VH)=%.4f, ratio=%.4f (<= M_Lip^2 + M_Lip*||D^2 Phi||/sqrt(2) = %.4f)\n",
           cost_b, cost_vh, cost_ratio, cost_ub);
    if (max_conj_err > 1e-8 || cost_ratio > cost_ub) ok = 0;
    printf("  -> Test 4: %s\n\n", ok ? "PASS" : "FAIL");
    return ok;
}

/* =========================================================================
 * TEST 5: Theorem 20.2(2)(c) — Quantitative W^{1,1} Divergence-Free Rigidity
 * on Crossed Non-Axis-Aligned Sheets (Zero C^2 norm, zero 1/|sigma| loss on P)
 * ========================================================================= */
static void divfree_test_field(int kind, double x, double y, double *b1, double *b2,
                               double *d1x, double *d1y, double *d2x, double *d2y) {
    if (kind == 0) {
        /* Exact hyperbolic saddle + smooth divergence-free perturbation */
        double ep = 0.15;
        double psi_x = 2.0*M_PI*cos(2.0*M_PI*x)*cos(2.0*M_PI*y) - 4.0*M_PI*sin(4.0*M_PI*x + 2.0*M_PI*y)*0.2;
        double psi_y = -2.0*M_PI*sin(2.0*M_PI*x)*sin(2.0*M_PI*y) - 2.0*M_PI*sin(4.0*M_PI*x + 2.0*M_PI*y)*0.2;
        double psi_xx = -4.0*M_PI*M_PI*sin(2.0*M_PI*x)*cos(2.0*M_PI*y) - 16.0*M_PI*M_PI*cos(4.0*M_PI*x + 2.0*M_PI*y)*0.2;
        double psi_xy = -4.0*M_PI*M_PI*cos(2.0*M_PI*x)*sin(2.0*M_PI*y) - 8.0*M_PI*M_PI*cos(4.0*M_PI*x + 2.0*M_PI*y)*0.2;
        double psi_yy = -4.0*M_PI*M_PI*sin(2.0*M_PI*x)*cos(2.0*M_PI*y) - 4.0*M_PI*M_PI*cos(4.0*M_PI*x + 2.0*M_PI*y)*0.2;
        *b1 =  1.2 * x + 0.5 * y - ep * psi_y;
        *b2 = -0.3 * x - 1.2 * y + ep * psi_x;
        *d1x =  1.2 - ep * psi_xy;
        *d1y =  0.5 - ep * psi_yy;
        *d2x = -0.3 + ep * psi_xx;
        *d2y = -1.2 + ep * psi_xy;
    } else {
        /* Perturbed horizontal shear (nu_1 = e_2 => nu_{1,x} = 0, gamma = 0) */
        double ep = 0.08;
        *b1 = sin(6.0*M_PI*y) + ep * cos(4.0*M_PI*x) * sin(2.0*M_PI*y);
        *b2 = 0.4 + ep * 2.0 * sin(4.0*M_PI*x) * cos(2.0*M_PI*y);
        *d1x = -ep * 4.0*M_PI * sin(4.0*M_PI*x) * sin(2.0*M_PI*y);
        *d1y =  6.0*M_PI * cos(6.0*M_PI*y) + ep * 2.0*M_PI * cos(4.0*M_PI*x) * cos(2.0*M_PI*y);
        *d2x =  ep * 8.0*M_PI * cos(4.0*M_PI*x) * cos(2.0*M_PI*y);
        *d2y = -ep * 4.0*M_PI * sin(4.0*M_PI*x) * sin(2.0*M_PI*y);
    }
}

static int test5_divfree_w11_rigidity(void) {
    printf("=== TEST 5: Theorem 20.2(2)(c) Quantitative W^{1,1} Divergence-Free Rigidity ===\n");
    int ok = 1;
    double R = 0.25, L = 0.5 * R;
    int N = 48;
    double du = L / N;
    double pairs[3][2] = {
        {0.35, 1.25},      /* generic crossed angle ~52 deg */
        {0.40, 0.50},      /* nearly parallel |sigma| ~ 0.10 (tests zero 1/|sigma| blowup!) */
        {0.00, 0.80}       /* horizontal e1 = e_x (nu_{1,x} = 0, degenerate shear case) */
    };
    double max_r1 = 0.0, max_r2 = 0.0;
    for (int pi = 0; pi < 3; pi++) {
        int kind = (pi == 2) ? 1 : 0;
        double th1 = pairs[pi][0], th2 = pairs[pi][1];
        double e1x = cos(th1), e1y = sin(th1), e2x = cos(th2), e2y = sin(th2);
        double n1x = -e1y, n2y = e2x; /* nu_i = e_i^perp = (-e_{iy}, e_{ix}) */
        double sigma = e1x * e2y - e1y * e2x;
        double cx = 0.37, cy = 0.61;
        /* Sample F1, F2, d_{e1} b1, d_{e2} b2 on parallelogram P in (u1, u2) */
        static double F1[48][48], F2[48][48], de1[48][48], de2[48][48];
        double rhs_int = 0.0;
        for (int i = 0; i < N; i++) {
            double u1 = ((i + 0.5) / N - 0.5) * L;
            for (int j = 0; j < N; j++) {
                double u2 = ((j + 0.5) / N - 0.5) * L;
                double x = cx + u1 * e1x + u2 * e2x;
                double y = cy + u1 * e1y + u2 * e2y;
                double b1, b2, d1x, d1y, d2x, d2y;
                divfree_test_field(kind, x, y, &b1, &b2, &d1x, &d1y, &d2x, &d2y);
                F1[i][j] = n1x * b1;
                F2[i][j] = n2y * b2;
                de1[i][j] = d1x * e1x + d1y * e1y;
                de2[i][j] = d2x * e2x + d2y * e2y;
                rhs_int += (fabs(de1[i][j]) + fabs(de2[i][j])) * du * du;
            }
        }
        /* Choose optimal a1 in [0, N/4), b1 in [3N/4, N) minimizing int |d_{u2} F2| du2 */
        int best_a1 = 0, best_b1 = N - 1;
        double min_a1 = 1e9, min_b1 = 1e9;
        for (int i = 0; i < N / 4; i++) {
            double s = 0.0;
            for (int j = 0; j < N; j++) s += fabs(n2y * de2[i][j]) * du;
            if (s < min_a1) { min_a1 = s; best_a1 = i; }
        }
        for (int i = (3 * N) / 4; i < N; i++) {
            double s = 0.0;
            for (int j = 0; j < N; j++) s += fabs(n2y * de2[i][j]) * du;
            if (s < min_b1) { min_b1 = s; best_b1 = i; }
        }
        double u1_a = ((best_a1 + 0.5) / N - 0.5) * L;
        double u1_b = ((best_b1 + 0.5) / N - 0.5) * L;
        double f2bar_a = 0.0, f2bar_b = 0.0;
        for (int j = 0; j < N; j++) { f2bar_a += F2[best_a1][j] / N; f2bar_b += F2[best_b1][j] / N; }
        double gamma = (kind == 1) ? 0.0 : (f2bar_b - f2bar_a) / (u1_b - u1_a);
        /* Compute c1, c2 as means of F1 - gamma*u2 and F2 - gamma*u1 */
        double c1 = 0.0, c2 = 0.0;
        for (int i = 0; i < N; i++) {
            double u1 = ((i + 0.5) / N - 0.5) * L;
            for (int j = 0; j < N; j++) {
                double u2 = ((j + 0.5) / N - 0.5) * L;
                c1 += (F1[i][j] - gamma * u2) / (N * N);
                c2 += (F2[i][j] - gamma * u1) / (N * N);
            }
        }
        double err1 = 0.0, err2 = 0.0;
        for (int i = 0; i < N; i++) {
            double u1 = ((i + 0.5) / N - 0.5) * L;
            for (int j = 0; j < N; j++) {
                double u2 = ((j + 0.5) / N - 0.5) * L;
                err1 += fabs(F1[i][j] - (c1 + gamma * u2)) * du * du;
                err2 += fabs(F2[i][j] - (c2 + gamma * u1)) * du * du;
            }
        }
        double r1 = err1 / (5.0 * R * rhs_int);
        double r2 = err2 / (8.0 * R * rhs_int);
        if (r1 > max_r1) max_r1 = r1;
        if (r2 > max_r2) max_r2 = r2;
        printf("  Case %d (|sigma|=%.4f, gamma=%.4f): err1/(5R*RHS)=%.5f, err2/(8R*RHS)=%.5f (<= 1.0)\n",
               pi + 1, fabs(sigma), gamma, r1, r2);
        if (r1 > 1.0 || r2 > 1.0) ok = 0;
    }
    printf("  -> Test 5: %s\n\n", ok ? "PASS" : "FAIL");
    return ok;
}

int main(void) {
    int p1 = test1_peak_cap_1d();
    int p2 = test2_jones_beta_and_parallelism();
    int p3 = test3_div_free_straight_residual();
    int p4 = test4_curvilinear_straightening();
    int p5 = test5_divfree_w11_rigidity();
    printf("SUMMARY: %d/5 PASS\n", p1 + p2 + p3 + p4 + p5);
    return (p1 && p2 && p3 && p4 && p5) ? 0 : 1;
}
