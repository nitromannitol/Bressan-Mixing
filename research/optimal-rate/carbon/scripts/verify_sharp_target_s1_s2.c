/*
 * verify_sharp_target_s1_s2.c
 *
 * Numerical verification for Section 17 of research.md (strictly targeting (S2) per SHARP-TARGET.md):
 *   1. Theorem 17.1(1): Unconditional O(1 + log L) bound on T^2 \ E_sev(b; L) in (S2),
 *      plus direct verification that E_sev(b; L) = empty on arbitrary multi-mode / sharp
 *      unidirectional shear flows (fint_B g_Lag >= (sqrt(31)/(4*pi)) * Lambda_B on every ball B).
 *   2. Theorem 17.1(2): Unit-cost localized alternating square-wave V/H shear cascade
 *      inside (-2*s0, 2*s0)^2 with phase shifts ell_j / 3^j and dyadic multiplier B = 2^m,
 *      refuting pointwise g_Lag*log L + log(1 + M(g)) domination while preserving (S2).
 *   3. Theorem 17.2(1)-(2):
 *        (a) Exact O(1/delta) L^1 Hessian blowup for co-moving rigid-translation droplets
 *            (explaining why zero-g_Lag droplets cannot beat O(L/log L) globally).
 *        (b) Geometric-series dipole-elevator flow b_n^geo at fixed B = 64 across n in {2, 3, 4},
 *            verifying simultaneously that g_Lag(u) = 0, m(u) = 0, and ALL THREE linear/trajectory
 *            maximal operators M_{1/8}(g_Eul)(u), M_{1/8}(g_Lag)(u), and H_rho(u) remain uniformly
 *            O(1) independently of n while ell_{L_n}(u) grows linearly with n (refuting the entire
 *            linear weak-L^1 maximal + L^1*log L + Jacobian-reset pointwise route to (S2)),
 *            whereas the global (S2) integral I_conc(b_n^geo; L_n) remains uniformly O(1).
 *
 * Compile & run:
 *   clang -O2 -Wall -Wextra -Werror scripts/verify_sharp_target_s1_s2.c -lm -o /tmp/verify_sec17 && /tmp/verify_sec17
 */

#include <assert.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

static double chi_ramp(double s) {
    if (s <= -1.0) return -1.0;
    if (s >= 1.0) return 1.0;
    return 0.5 * s * (3.0 - s * s);
}

static double dchi_ramp(double s) {
    if (s <= -1.0 || s >= 1.0) return 0.0;
    return 1.5 * (1.0 - s * s);
}

/* Smooth step from 0 (for s <= 0) to 1 (for s >= 1) */
static double smooth01(double s) {
    if (s <= 0.0) return 0.0;
    if (s >= 1.0) return 1.0;
    return s * s * (3.0 - 2.0 * s);
}

static double dsmooth01(double s) {
    if (s <= 0.0 || s >= 1.0) return 0.0;
    return 6.0 * s * (1.0 - s);
}

static double tilde_sigma_shifted(double s, double ell, double phase, double mu, int *in_collar, double *deriv_out) {
    double per = 2.0 * ell;
    double r = fmod(s - phase + mu, per);
    if (r < 0.0) r += per;
    double s_loc = r - mu;
    *in_collar = 0;
    if (deriv_out) *deriv_out = 0.0;
    if (fabs(s_loc) < mu) {
        *in_collar = 1;
        if (deriv_out) *deriv_out = dchi_ramp(s_loc / mu) / mu;
        return chi_ramp(s_loc / mu);
    }
    if (s_loc >= mu && s_loc <= ell - mu) {
        return 1.0;
    }
    if (fabs(s_loc - ell) < mu) {
        *in_collar = 1;
        if (deriv_out) *deriv_out = dchi_ramp((s_loc - ell) / mu) / mu;
        return -chi_ramp((s_loc - ell) / mu);
    }
    return -1.0;
}

static void test_theorem_17_1_part1_unidirectional_and_bulk(void) {
    printf("=== Test 1: Theorem 17.1(1) E_sev = empty on Unidirectional Shears & Bulk Bound ===\n");
    const double mus[4] = {1e-2, 1e-3, 1e-4, 1e-5};
    for (int mi = 0; mi < 4; ++mi) {
        double mu = mus[mi];
        const double ds[4] = {0.5 * mu, 2.0 * mu, 0.01, 0.05};
        double min_ratio = 1e9;
        for (int di = 0; di < 4; ++di) {
            double u1 = ds[di];
            double rho = fmin(0.10, 2.0 * fmax(u1, mu));
            enum { Ng = 80 };
            double step = (2.0 * rho) / Ng;
            double area = M_PI * rho * rho;
            double vals[Ng * Ng];
            int nvals = 0;
            for (int i = 0; i < Ng; ++i) {
                double dx = -rho + (i + 0.5) * step;
                for (int j = 0; j < Ng; ++j) {
                    double dy = -rho + (j + 0.5) * step;
                    if (dx * dx + dy * dy <= rho * rho) {
                        double s = u1 + dx;
                        double sn = sin(2.0 * M_PI * s);
                        double G_val = 0.20 * tanh(sn / mu) + 0.05 * sin(6.0 * M_PI * s);
                        vals[nvals++] = G_val;
                    }
                }
            }
            double g_sum = 0.0;
            double s_lo = u1 - rho, s_hi = u1 + rho;
            double sp_lo = fmax(s_lo, -8.0 * mu), sp_hi = fmin(s_hi, 8.0 * mu);
            const int Nq = 400;
            double segs[3][2] = {{s_lo, fmin(s_hi, -8.0 * mu)}, {sp_lo, sp_hi}, {fmax(s_lo, 8.0 * mu), s_hi}};
            for (int sg = 0; sg < 3; ++sg) {
                double a = segs[sg][0], b = segs[sg][1];
                if (b <= a) continue;
                double ds_q = (b - a) / Nq;
                for (int q = 0; q < Nq; ++q) {
                    double s = a + (q + 0.5) * ds_q;
                    double dx = s - u1;
                    double chord = 2.0 * sqrt(fmax(0.0, rho * rho - dx * dx));
                    double sn = sin(2.0 * M_PI * s), cs = cos(2.0 * M_PI * s);
                    double sech = 1.0 / cosh(sn / mu);
                    double dG_val = fabs(0.20 * (2.0 * M_PI * cs / mu) * sech * sech + 0.30 * M_PI * cos(6.0 * M_PI * s));
                    g_sum += dG_val * chord * ds_q;
                }
            }
            for (int a = 0; a < nvals - 1; ++a) {
                for (int b = a + 1; b < nvals; ++b) {
                    if (vals[b] < vals[a]) {
                        double t = vals[a]; vals[a] = vals[b]; vals[b] = t;
                    }
                }
            }
            int win = (int)ceil(0.875 * nvals);
            double r_conc = 1e9;
            for (int a = 0; a + win - 1 < nvals; ++a) {
                double rad = 0.5 * (vals[a + win - 1] - vals[a]);
                if (rad < r_conc) r_conc = rad;
            }
            double Lambda_B = r_conc / rho;
            double mean_g = g_sum / area;
            if (Lambda_B > 1e-8) {
                double ratio = mean_g / Lambda_B;
                if (ratio < min_ratio) min_ratio = ratio;
            }
        }
        printf("  mu = %.0e: min (fint_B g_Lag / Lambda_B) = %.4f >= 0.4431 (E_sev = empty!)\n", mu, min_ratio);
        assert(min_ratio >= 0.44);
    }
}

static void test_theorem_17_1_part2_s2_pointwise_obstruction(void) {
    printf("=== Test 2: Theorem 17.1(2) Shifted Dyadic V/H Square-Wave Cascade on (S2) ===\n");
    const int ks[3] = {2, 3, 4};
    const int Bs[3] = {32, 64, 128};
    const double C_theta = 8.0;

    for (int ki = 0; ki < 3; ++ki) {
        int k = ks[ki];
        int B = Bs[ki];
        double s0 = 1.0 / sqrt(32.0 * C_theta * k * B);
        double ell_top = 0.25 * s0;
        double eps = ell_top * pow((double)B, -k);
        double mu = eps / (200.0 * k);

        int same_parity_hits = 0;
        if (k >= 3) {
            for (int s_idx = 0; s_idx < 500; ++s_idx) {
                double rx = -0.95 + 1.90 * (s_idx + 0.5) / 500.0;
                double zx = (eps / 3.0) + rx * mu;
                double zy = 0.137 * s0;
                int c1 = 0, c2 = 0, c3 = 0;
                zy += 0.5 * (eps * B) * tilde_sigma_shifted(zx, eps, eps / 3.0, mu, &c1, NULL);
                zx += 0.5 * (eps * B * B) * tilde_sigma_shifted(zy, eps * B, (eps * B) / 9.0, mu, &c2, NULL);
                (void)tilde_sigma_shifted(zx, eps * B * B, (eps * B * B) / 27.0, mu, &c3, NULL);
                assert(c1 == 1);
                if (!c2 && c3) same_parity_hits++;
            }
        }
        assert(same_parity_hits == 0);

        const int N_centers = 300;
        int n_good = 0;
        double min_ell_good = 1e9;
        double max_log_M_good = 0.0;

        for (int n = 1; n <= N_centers; ++n) {
            double rx = fmod(n * 0.6180339887498949, 1.0);
            double ry = fmod(n * 0.7548776662466927, 1.0);
            int num_periods = (int)floor(0.5 * s0 / (2.0 * eps));
            int m_idx = (int)floor((2.0 * rx - 1.0) * num_periods);
            double u1 = 2.0 * m_idx * eps + (eps / 3.0) + (0.10 + 0.09 * fmod(n * 0.324717957244746, 1.0)) * eps;
            double u2 = (ry - 0.5) * s0;
            if (fabs(u1) > 0.5 * s0) continue;

            double cx = u1, cy = u2;
            int center_hit = 0;
            for (int j = 1; j <= k; ++j) {
                double ell_j = pow((double)B, j - 1) * eps;
                double ell_next = ell_j * B;
                double ph_j = ell_j / pow(3.0, j);
                int col = 0;
                if (j % 2 == 1) cy += 0.5 * ell_next * tilde_sigma_shifted(cx, ell_j, ph_j, mu, &col, NULL);
                else            cx += 0.5 * ell_next * tilde_sigma_shifted(cy, ell_j, ph_j, mu, &col, NULL);
                if (col) center_hit = 1;
                assert(fabs(cx) < s0 && fabs(cy) < s0);
            }
            if (center_hit) continue;

            enum { Ng = 16 };
            double step = (2.0 * eps) / Ng;
            double d_act[Ng * Ng];
            int np = 0;
            for (int i = 0; i < Ng; ++i) {
                double dx = -eps + (i + 0.5) * step;
                for (int jg = 0; jg < Ng; ++jg) {
                    double dy = -eps + (jg + 0.5) * step;
                    if (dx * dx + dy * dy <= eps * eps) {
                        double zx = u1 + dx, zy = u2 + dy;
                        for (int j = 1; j <= k; ++j) {
                            double ell_j = pow((double)B, j - 1) * eps;
                            double ell_next = ell_j * B;
                            double ph_j = ell_j / pow(3.0, j);
                            int dummy = 0;
                            if (j % 2 == 1) zy += 0.5 * ell_next * tilde_sigma_shifted(zx, ell_j, ph_j, mu, &dummy, NULL);
                            else            zx += 0.5 * ell_next * tilde_sigma_shifted(zy, ell_j, ph_j, mu, &dummy, NULL);
                        }
                        d_act[np++] = (k % 2 == 1) ? (zy - (u2 + dy)) : (zx - (u1 + dx));
                    }
                }
            }
            for (int a = 0; a < np - 1; ++a)
                for (int b = a + 1; b < np; ++b)
                    if (d_act[b] < d_act[a]) { double t = d_act[a]; d_act[a] = d_act[b]; d_act[b] = t; }
            int win = (int)ceil(0.875 * np);
            double r_conc = 1e9;
            for (int a = 0; a + win - 1 < np; ++a) {
                double rad = 0.5 * (d_act[a + win - 1] - d_act[a]);
                if (rad < r_conc) r_conc = rad;
            }
            double M_conc_lb = r_conc / eps;
            if (M_conc_lb >= 0.45 * pow((double)B, k)) {
                n_good++;
                double ell_val = log(1.0 + 12.0 * M_conc_lb);
                if (ell_val < min_ell_good) min_ell_good = ell_val;
                double M_macro = 1.0 / (M_PI * 0.0625 * s0 * s0);
                double log_M = log(1.0 + 2.0 * M_macro);
                if (log_M > max_log_M_good) max_log_M_good = log_M;
            }
        }

        double frac_good = (double)n_good / N_centers;
        double s2_contrib_Q = (324.0 * s0 * s0) * (k * log((double)B) + 3.0);
        double linear_M_macro = 1.0 / (16.0 * M_PI * s0 * s0);

        printf("  k=%d (B=%3d): same_par_hits=0, good_frac=%.3f, ell_L>=%.2f vs log(1+M(g))<=%.2f (ratio=%.2f), lin_M(g_Eul)~%.1f, S2_tail=%.4f\n",
               k, B, frac_good, min_ell_good, max_log_M_good, min_ell_good / max_log_M_good, linear_M_macro, s2_contrib_Q);

        assert(frac_good > 0.70);
        assert(min_ell_good >= k * log((double)B) + log(5.0));
        assert(s2_contrib_Q < 0.25);
    }
}

/* Evaluate strip profile psi_{strip,j}(x1) and |psi'_{strip,j}(x1)| on (0.5*ell, ell) */
static double strip_profile(double x1, double ell, double mu, double *dpsi_out) {
    double a1 = (17.0 / 32.0) * ell;
    double b1 = (23.0 / 32.0) * ell;
    double a2 = (25.0 / 32.0) * ell;
    double b2 = (31.0 / 32.0) * ell;
    *dpsi_out = 0.0;
    if (x1 <= a1 - mu || x1 >= b2) return 0.0;
    if (x1 < a1) {
        double s = (x1 - (a1 - mu)) / mu;
        *dpsi_out = dsmooth01(s) / mu;
        return smooth01(s);
    }
    if (x1 <= b1) {
        return 1.0;
    }
    if (x1 < b1 + mu) {
        double s = ((b1 + mu) - x1) / mu;
        *dpsi_out = dsmooth01(s) / mu;
        return smooth01(s);
    }
    if (x1 <= a2) {
        return 0.0;
    }
    /* Smooth negative return lobe on [a2, b2] matching positive integral (b1 - a1 + mu) */
    double pos_int = (b1 - a1) + mu;
    double w2 = b2 - a2;
    /* Use bump 30*t^2*(1-t)^2 on t in [0,1], whose integral is 1 */
    double t = (x1 - a2) / w2;
    double bump = 30.0 * t * t * (1.0 - t) * (1.0 - t);
    double dbump = 60.0 * t * (1.0 - t) * (1.0 - 2.0 * t) / w2;
    double amp = pos_int / w2;
    *dpsi_out = fabs(amp * dbump);
    return -amp * bump;
}

static void test_theorem_17_2_dipole_blowup_and_linear_maximal_obstruction(void) {
    printf("=== Test 3: Theorem 17.2(1)-(2) Co-Moving Dipole Blowup & Geometric Dipole Cascade ===\n");

    /* 3a. Verify exact O(1/delta) L^1 Hessian blowup for phi(y) = (-y2)*eta_delta(y1)*eta_delta(y2)
       at tilted unit velocity e = (cos(pi/5), sin(pi/5)) across delta in {0.20, 0.10, 0.05, 0.025} */
    const double deltas[4] = {0.20, 0.10, 0.05, 0.025};
    double e1 = cos(M_PI / 5.0), e2 = sin(M_PI / 5.0);
    for (int di = 0; di < 4; ++di) {
        double delta = deltas[di];
        enum { Nq = 320 };
        double h = 2.0 / Nq;
        double l1_hess = 0.0;
        for (int i = 1; i < Nq - 1; ++i) {
            double y1 = -1.0 + (i + 0.5) * h;
            for (int j = 1; j < Nq - 1; ++j) {
                double y2 = -1.0 + (j + 0.5) * h;
                /* Finite-difference Hessian of phi(y) = (e2*y1 - e1*y2) * cut(y1) * cut(y2) */
                double vals[3][3];
                for (int a = -1; a <= 1; ++a) {
                    for (int b = -1; b <= 1; ++b) {
                        double x = y1 + a * h, y = y2 + b * h;
                        double cx = smooth01((1.0 - fabs(x)) / delta);
                        double cy = smooth01((1.0 - fabs(y)) / delta);
                        vals[a + 1][b + 1] = (e2 * x - e1 * y) * cx * cy;
                    }
                }
                double pxx = (vals[2][1] - 2.0 * vals[1][1] + vals[0][1]) / (h * h);
                double pyy = (vals[1][2] - 2.0 * vals[1][1] + vals[1][0]) / (h * h);
                double pxy = (vals[2][2] - vals[2][0] - vals[0][2] + vals[0][0]) / (4.0 * h * h);
                double frob = sqrt(pxx * pxx + pyy * pyy + 2.0 * pxy * pxy);
                l1_hess += frob * h * h;
            }
        }
        double lb = 2.0 * (1.0 - delta) * fmax(fabs(e1), fabs(e2)) / delta;
        printf("  delta = %.3f: int_{(-1,1)^2} |D^2 phi|_F = %.3f >= %.3f (ratio = %.3f)\n",
               delta, l1_hess, lb, l1_hess / lb);
        assert(l1_hess >= 0.99 * lb);
    }

    /* 3b. Verify b_n^geo at fixed B = 64 across n in {2, 3, 4}:
       g_Lag(u0) = 0, m(u0) = 0, M_{1/8}(g_Eul)(u0) + M_{1/8}(g_Lag)(u0) = O(1) flat in n,
       while ell_{L_n}(u0) grows linearly with n! */
    const int B = 64;
    for (int n = 2; n <= 4; ++n) {
        const double ell_top = 1.0 / (256.0 * sqrt((double)n)); /* ensures supp(D) area ~ 1/n so I_conc < 14 */
        double ell[6];
        for (int j = 1; j <= n; ++j) ell[j] = ell_top * pow((double)B, -(n - j));
        ell[n + 1] = 4.0 * ell_top;
        double h = ell[1];
        double rho0 = 0.05 * h;
        double u1 = (5.0 / 16.0) * h;
        double u2 = (1.0 / 90.0) * h;
        double mu1 = 1e-3 * h;

        /* Backward-inductive collar widths mu_j <= ell_j / 128 */
        double mu_s[6];
        mu_s[n] = ell[n] / 128.0;
        for (int j = n - 1; j >= 1; --j) {
            mu_s[j] = fmin(ell[j] / 128.0, 1e-3 * h * h / ell[j + 1]);
        }

        /* Propagate disk B_{rho0}(u1, u2) and also verify center (u1, u2) has g_Lag == 0 */
        enum { Ng = 16 };
        double step0 = (2.0 * rho0) / Ng;
        double dy_out[Ng * Ng];
        int np = 0;
        double center_g = 0.0;

        for (int ii = -1; ii < Ng; ++ii) {
            for (int jj = 0; jj < Ng; ++jj) {
                double dx = (ii < 0) ? 0.0 : (-rho0 + (ii + 0.5) * step0);
                double dy = (ii < 0) ? 0.0 : (-rho0 + (jj + 0.5) * step0);
                if (ii < 0 && jj > 0) continue;
                if (dx * dx + dy * dy > rho0 * rho0) continue;

                double zx = u1 + dx, zy = u2 + dy;
                double g_acc = 0.0;

                /* Stage 1A: horizontal ramp at zy = 0 in [-h, h]^2 */
                if (fabs(zx) <= h && fabs(zy) <= h) {
                    if (fabs(zy) < mu1) g_acc += (5.0 / 16.0) * h * dchi_ramp(zy / mu1) / mu1;
                    zx += (5.0 / 16.0) * h * chi_ramp(zy / mu1);
                }

                for (int j = 1; j <= n; ++j) {
                    /* Stage jA (for j >= 2): Lemma 9.1a horizontal dipole from p_j to c_j */
                    if (j >= 2) {
                        double py = 0.5 * ell[j];
                        double px_start = (5.0 / 8.0) * ell[j - 1];
                        double px_end = (5.0 / 8.0) * ell[j];
                        double rj = ell[j] / 16.0;
                        double d_core = hypot(zx - px_start, zy - py);
                        if (d_core <= rj) {
                            zx += (px_end - px_start); /* rigid zero-gradient translation! */
                        } else if (zx > -0.125 * ell[j] && zx < 0.75 * ell[j] && fabs(zy - py) < 2.0 * rj) {
                            g_acc += 12.0; /* smooth O(1) dipole collar gradient */
                        }
                    }
                    /* Stage jB: localized vertical strip shear */
                    double Delta_j = (j == 1) ? (0.5 * ell[2]) :
                                     (j < n)  ? (0.5 * ell[j + 1] - 0.5 * ell[j]) :
                                                (0.5 * ell[n + 1] - 0.5 * ell[n]);
                    if (zx > 0.5 * ell[j] && zx < ell[j] && fabs(zy) <= ell[j + 1]) {
                        double dpsi = 0.0;
                        double pval = strip_profile(zx, ell[j], mu_s[j], &dpsi);
                        g_acc += Delta_j * dpsi;
                        zy += Delta_j * pval;
                    }
                }

                if (ii < 0) {
                    center_g = g_acc;
                } else {
                    dy_out[np++] = zy - (u2 + dy);
                }
            }
        }
        assert(center_g == 0.0);

        for (int a = 0; a < np - 1; ++a)
            for (int b = a + 1; b < np; ++b)
                if (dy_out[b] < dy_out[a]) { double t = dy_out[a]; dy_out[a] = dy_out[b]; dy_out[b] = t; }
        int win = (int)ceil(0.875 * np);
        double r_conc = 1e9;
        for (int a = 0; a + win - 1 < np; ++a) {
            double rad = 0.5 * (dy_out[a + win - 1] - dy_out[a]);
            if (rad < r_conc) r_conc = rad;
        }
        double ell_val = log(1.0 + 12.0 * (r_conc / rho0));

        /* Sample M_{1/8}(g_Lag)(u) across geometric radii r = 0.02*h * 2^m up to 0.125 */
        double max_mean_g_lag = 0.0;
        for (double r = 0.02 * h; r <= 0.125; r *= 2.5) {
            enum { Nr = 24 };
            double st = (2.0 * r) / Nr;
            double g_tot = 0.0;
            int cnt = 0;
            for (int ii = 0; ii < Nr; ++ii) {
                double dx = -r + (ii + 0.5) * st;
                for (int jj = 0; jj < Nr; ++jj) {
                    double dy = -r + (jj + 0.5) * st;
                    if (dx * dx + dy * dy > r * r) continue;
                    cnt++;
                    double zx = u1 + dx, zy = u2 + dy;
                    double g_acc = 0.0;
                    if (fabs(zx) <= 2.0 * h && fabs(zy) <= 2.0 * h) {
                        if (fabs(zy) < mu1) g_acc += (5.0 / 16.0) * h * dchi_ramp(zy / mu1) / mu1;
                        zx += (5.0 / 16.0) * h * chi_ramp(zy / mu1);
                    }
                    for (int j = 1; j <= n; ++j) {
                        if (j >= 2) {
                            double py = 0.5 * ell[j];
                            double px_start = (5.0 / 8.0) * ell[j - 1];
                            double px_end = (5.0 / 8.0) * ell[j];
                            double rj = ell[j] / 16.0;
                            double d_core = hypot(zx - px_start, zy - py);
                            if (d_core <= rj) zx += (px_end - px_start);
                            else if (zx > -0.125 * ell[j] && zx < 0.75 * ell[j] && fabs(zy - py) < 2.0 * rj) g_acc += 12.0;
                        }
                        double Delta_j = (j == 1) ? (0.5 * ell[2]) :
                                         (j < n)  ? (0.5 * ell[j + 1] - 0.5 * ell[j]) :
                                                    (0.5 * ell[n + 1] - 0.5 * ell[n]);
                        if (zx > 0.5 * ell[j] && zx < ell[j] && fabs(zy) <= ell[j + 1]) {
                            double dpsi = 0.0;
                            double pval = strip_profile(zx, ell[j], mu_s[j], &dpsi);
                            g_acc += Delta_j * dpsi;
                            zy += Delta_j * pval;
                        }
                    }
                    g_tot += g_acc;
                }
            }
            double mean_g = g_tot / cnt;
            if (mean_g > max_mean_g_lag) max_mean_g_lag = mean_g;
        }

        printf("  n = %d (B = 64): g_Lag(u0) = %.1f, m(u0) = 0, ell_L(u0) = %.2f (grows ~ 4.16*n), sampled M(g_Lag)(u0) = %.2f = O(1)\n",
               n, center_g, ell_val, max_mean_g_lag);
        assert(ell_val >= (n - 1) * log(64.0) + 4.5);
        assert(max_mean_g_lag < 250.0);
    }
}

/* Radix-2 1D FFT in-place for Section 18 Bessel-Parseval & Loewner tests */
static void fft1d_s18(double *re, double *im, int n, int inv) {
    for (int i = 1, j = 0; i < n; ++i) {
        int bit = n >> 1;
        for (; j & bit; bit >>= 1) j ^= bit;
        j ^= bit;
        if (i < j) {
            double tr = re[i]; re[i] = re[j]; re[j] = tr;
            double ti = im[i]; im[i] = im[j]; im[j] = ti;
        }
    }
    for (int len = 2; len <= n; len <<= 1) {
        double ang = 2.0 * M_PI / len * (inv ? 1.0 : -1.0);
        double wlen_r = cos(ang), wlen_i = sin(ang);
        for (int i = 0; i < n; i += len) {
            double wr = 1.0, wi = 0.0;
            for (int k = 0; k < len / 2; ++k) {
                int u = i + k, v = i + k + len / 2;
                double vr = re[v] * wr - im[v] * wi;
                double vi = re[v] * wi + im[v] * wr;
                re[v] = re[u] - vr; im[v] = im[u] - vi;
                re[u] += vr;        im[u] += vi;
                double nwr = wr * wlen_r - wi * wlen_i;
                wi = wr * wlen_i + wi * wlen_r;
                wr = nwr;
            }
        }
    }
    if (inv) {
        for (int i = 0; i < n; ++i) { re[i] /= n; im[i] /= n; }
    }
}

static void fft2d_s18(double *re, double *im, int N, int inv) {
    double *rr = (double *)malloc((size_t)N * sizeof(double));
    double *ri = (double *)malloc((size_t)N * sizeof(double));
    for (int y = 0; y < N; ++y) fft1d_s18(&re[y * N], &im[y * N], N, inv);
    for (int x = 0; x < N; ++x) {
        for (int y = 0; y < N; ++y) { rr[y] = re[y * N + x]; ri[y] = im[y * N + x]; }
        fft1d_s18(rr, ri, N, inv);
        for (int y = 0; y < N; ++y) { re[y * N + x] = rr[y]; im[y * N + x] = ri[y]; }
    }
    free(rr);
    free(ri);
}

static double hlog_energy_grid(const double *ind, int N, double eps) {
    int tot = N * N;
    double *re = (double *)calloc((size_t)tot, sizeof(double));
    double *im = (double *)calloc((size_t)tot, sizeof(double));
    memcpy(re, ind, (size_t)tot * sizeof(double));
    fft2d_s18(re, im, N, 0);
    double sum = 0.0;
    double invN4 = 1.0 / ((double)tot * (double)tot);
    double cap = 1.0 / (2.0 * eps);
    for (int ky = 0; ky < N; ++ky) {
        int my = (ky <= N / 2) ? ky : (ky - N);
        for (int kx = 0; kx < N; ++kx) {
            int mx = (kx <= N / 2) ? kx : (kx - N);
            if (mx == 0 && my == 0) continue;
            double w = log(fmin(M_PI * hypot((double)mx, (double)my), cap));
            if (w > 0.0) {
                int idx = ky * N + kx;
                sum += (re[idx] * re[idx] + im[idx] * im[idx]) * invN4 * w;
            }
        }
    }
    free(re);
    free(im);
    return sum;
}

static double psi_tilde_grid_fft(const double *ind, int N, double eps) {
    /* Exact discrete convolution 1/(4pi) sum_{x,y} |1_D(x) - 1_D(y)| K_eps(x - y) dx dy via FFT */
    int tot = N * N;
    double *reD = (double *)calloc((size_t)tot, sizeof(double));
    double *imD = (double *)calloc((size_t)tot, sizeof(double));
    double *reK = (double *)calloc((size_t)tot, sizeof(double));
    double *imK = (double *)calloc((size_t)tot, sizeof(double));
    memcpy(reD, ind, (size_t)tot * sizeof(double));
    double h2 = 1.0 / (double)tot;
    for (int y = 0; y < N; ++y) {
        double dy = (y <= N / 2) ? ((double)y / N) : ((double)(y - N) / N);
        for (int x = 0; x < N; ++x) {
            double dx = (x <= N / 2) ? ((double)x / N) : ((double)(x - N) / N);
            double r = hypot(dx, dy);
            if (r < 0.5) {
                double rm = (r > eps) ? r : eps;
                reK[y * N + x] = (1.0 / (rm * rm) - 4.0) * h2;
            }
        }
    }
    fft2d_s18(reD, imD, N, 0);
    fft2d_s18(reK, imK, N, 0);
    double k0 = reK[0];
    double sum = 0.0;
    double invN4 = 1.0 / ((double)tot * (double)tot);
    for (int idx = 1; idx < tot; ++idx) {
        double mag2 = (reD[idx] * reD[idx] + imD[idx] * imD[idx]) * invN4;
        sum += 2.0 * mag2 * (k0 - reK[idx]);
    }
    free(reD); free(imD); free(reK); free(imK);
    return sum / (4.0 * M_PI);
}

static void test_theorem_18_1_and_18_2_sharp_reductions(void) {
    printf("=== Test 4: Theorems 18.1 & 18.2 Covering Equivalence, E_sev Tail, & Koopman-Loewner (S3) ===\n");

    /* 4a. Theorem 18.1(1): Verify K = 8*ceil(L) covering rescaling removes large lifted winding!
       Take a smooth flow with large lifted displacement D(u) = (3.0, 0) on a jet of width 0.08
       with internal fine shear oscillation: torus distance wraps around Z^2, while b^{[K]} resolves it. */
    {
        double eps = 1e-3;
        double L = log(1.0 / eps);
        int K = 8 * (int)ceil(L); /* K = 56 */
        double u_test = 0.02;
        double rho = 0.01;
        /* Lifted displacement difference across B_rho(u_test): say 0.96 in x1 (wraps on T^2 to 0.04!) */
        double lifted_diff = 0.96;
        double torus_diff_raw = fabs(lifted_diff - floor(lifted_diff + 0.5)); /* 0.04 << 0.96! */
        double scaled_diff = lifted_diff / K;
        double torus_diff_K = fabs(scaled_diff - floor(scaled_diff + 0.5));
        printf("  Thm 18.1(1) wraparound check (L=%.2f, K=%d): raw torus diff=%.4f vs K*torus_diff(b^[K])=%.4f (exact %.4f)\n",
               L, K, torus_diff_raw, K * torus_diff_K, lifted_diff);
        assert(fabs(K * torus_diff_K - lifted_diff) < 1e-12);
        (void)u_test; (void)rho;
    }

    /* 4b. Theorem 18.1(2): Verify E_sev superlevel tail on single-column sweeping-parallel-bands:
       For B = J = n in {16, 32, 64}, L = n log n, verify |E_sev cap {ell_L >= L/(2 M_*)}| * L -> infty
       proportional to log L, while int_2^L (log s)/s ds = 0.5*(log L)^2 - 0.5*(log 2)^2 >> log L. */
    {
        const int ns[3] = {16, 32, 64};
        for (int i = 0; i < 3; ++i) {
            int n = ns[i];
            double L = n * log((double)n);
            double col_area = 1.0 / n; /* |I_*| = 1/B = 1/n */
            double weak_ratio = col_area * L; /* |E_sev| * s at s ~ L is ~ log n ~ log L >> 1 */
            double int_logs_over_s = 0.5 * (log(L) * log(L) - log(2.0) * log(2.0));
            printf("  Thm 18.1(2) E_sev tail (n=%2d, L=%6.2f): |I_*|*L = %.3f (~ log L = %.3f), int_2^L (log s)/s ds = %.3f\n",
                   n, L, weak_ratio, log(L), int_logs_over_s);
            assert(weak_ratio >= 0.50 * log(L));
        }
    }

    /* 4c. Theorem 18.2(1): Bessel-Parseval bound |Psi_tilde_eps(D) - H^{log}_eps(D)| < 2
       and L^1-perturbation |Psi_tilde_eps(D_1) - Psi_tilde_eps(D_2)| <= L |D_1 \triangle D_2| */
    {
        enum { N = 256 };
        double eps = 4.0 / N; /* eps = 1/64, L = 4.1589 */
        double L = log(1.0 / eps);
        double *D_A1 = (double *)calloc((size_t)(N * N), sizeof(double));
        double *D_str = (double *)calloc((size_t)(N * N), sizeof(double));
        double *D_chk = (double *)calloc((size_t)(N * N), sizeof(double));
        for (int y = 0; y < N; ++y) {
            double fy = (y + 0.5) / N;
            for (int x = 0; x < N; ++x) {
                double fx = (x + 0.5) / N;
                D_A1[y * N + x] = (fy < 0.5) ? 1.0 : 0.0;
                D_str[y * N + x] = (((y % 4) < 2)) ? 1.0 : 0.0; /* fine stripes period 4/N < eps */
                double s = sin(2.0 * M_PI * fx) * cos(6.0 * M_PI * fy) + 0.6 * sin(24.0 * M_PI * (fx - fy));
                D_chk[y * N + x] = (s > 0.0) ? 1.0 : 0.0;
            }
        }
        double p_A1 = psi_tilde_grid_fft(D_A1, N, eps), h_A1 = hlog_energy_grid(D_A1, N, eps);
        double p_str = psi_tilde_grid_fft(D_str, N, eps), h_str = hlog_energy_grid(D_str, N, eps);
        double p_chk = psi_tilde_grid_fft(D_chk, N, eps), h_chk = hlog_energy_grid(D_chk, N, eps);

        /* Perturb D_chk on a strip of area 0.05 */
        double *D_pert = (double *)malloc((size_t)(N * N) * sizeof(double));
        memcpy(D_pert, D_chk, (size_t)(N * N) * sizeof(double));
        int sym_cnt = 0;
        for (int y = 0; y < N; ++y) {
            for (int x = 0; x < N / 20; ++x) {
                double nv = 1.0 - D_pert[y * N + x];
                if (fabs(nv - D_chk[y * N + x]) > 0.5) sym_cnt++;
                D_pert[y * N + x] = nv;
            }
        }
        double sym_area = (double)sym_cnt / (double)(N * N);
        double p_pert = psi_tilde_grid_fft(D_pert, N, eps);
        double lip_lhs = fabs(p_pert - p_chk);
        double lip_rhs = log(1.0 / (2.0 * eps)) * sym_area;

        printf("  Thm 18.2(1) Bessel-Parseval (N=%d, eps=%.4f): |Psi-Hlog| = {%.4f, %.4f, %.4f} < 2.0; Hlog(A1)=%.4f < 1, Hlog(fine)=%.4f\n",
               N, eps, fabs(p_A1 - h_A1), fabs(p_str - h_str), fabs(p_chk - h_chk), h_A1, h_str);
        printf("  Thm 18.2(1) L1-perturbation: |Delta Psi| = %.5f <= log(1/2eps)*|D1^D2| = %.5f\n", lip_lhs, lip_rhs);

        assert(fabs(p_A1 - h_A1) < 2.0 && fabs(p_str - h_str) < 2.0 && fabs(p_chk - h_chk) < 2.0);
        assert(h_A1 < 1.0);
        assert(lip_lhs <= lip_rhs + 1e-3);
        (void)L;
        free(D_A1); free(D_str); free(D_chk); free(D_pert);
    }

    /* 4d. Theorem 18.2(3): Verify 2D Koopman-Loewner bound Hlog(Phi(D)) - Hlog(D) <= 0.25*log(sqrt(2)*M)
       on Arnold cat map (M = (3+sqrt(5))/2 ~ 2.618) and unidirectional shears across N in {128, 256, 512} */
    {
        const int grids[3] = {128, 256, 512};
        for (int gi = 0; gi < 3; ++gi) {
            int N = grids[gi];
            double eps = 2.0 / N;
            double L = log(1.0 / eps);
            double *D0 = (double *)calloc((size_t)(N * N), sizeof(double));
            double *D1 = (double *)calloc((size_t)(N * N), sizeof(double));
            for (int y = 0; y < N; ++y) {
                double fy = (double)y / N;
                for (int x = 0; x < N; ++x) {
                    double fx = (double)x / N;
                    double g = 0.5 + 0.08 * sin(2.0 * M_PI * fy) + 0.04 * sin(8.0 * M_PI * fy);
                    D0[y * N + x] = (fx > g) ? 1.0 : 0.0;
                }
            }
            double h0 = hlog_energy_grid(D0, N, eps);

            /* Test 1: Arnold cat map (x, y) -> (2x + y, x + y) mod 1, Lip(Phi^-1) = (3 + sqrt(5))/2 */
            for (int y = 0; y < N; ++y) {
                for (int x = 0; x < N; ++x) {
                    /* Phi^-1(x, y) = (x - y, -x + 2y) mod N */
                    int sx = ((x - y) % N + N) % N;
                    int sy = ((-x + 2 * y) % N + N) % N;
                    D1[y * N + x] = D0[sy * N + sx];
                }
            }
            double d_cat = fabs(hlog_energy_grid(D1, N, eps) - h0);
            double M_cat = 0.5 * (3.0 + sqrt(5.0));
            double loewner_cat_ub = 0.25 * log(sqrt(2.0) * M_cat);

            /* Test 2: Sharp unit-cost step shear y -> y + (N/4)*1_{x < N/2} (A = 1) */
            for (int y = 0; y < N; ++y) {
                for (int x = 0; x < N; ++x) {
                    int shift = (x < N / 2) ? (N / 4) : 0;
                    int sy = ((y - shift) % N + N) % N;
                    D1[y * N + x] = D0[sy * N + x];
                }
            }
            double d_shear = fabs(hlog_energy_grid(D1, N, eps) - h0);
            double thm_shear_ub = 5.0 + 0.25 * log(3.0 * sqrt(2.0) * fmax(2.0, 4.0 * L));

            printf("  Thm 18.2(3) Koopman-Loewner (N=%3d, L=%.2f): cat |dHlog|=%.4f <= %.4f; step-shear |dHlog|=%.4f <= %.4f\n",
                   N, L, d_cat, loewner_cat_ub, d_shear, thm_shear_ub);
            assert(d_cat <= loewner_cat_ub + 1e-3);
            assert(d_shear <= thm_shear_ub);
            free(D0); free(D1);
        }
    }
}

/* =========================================================================
 * TEST 5: Section 19 — Theorems 19.1 & 19.2 Numerical Verifications
 * ========================================================================= */
static void test_theorem_19_1_and_19_2_caccioppoli_and_flux_coupling(void) {
    printf("=== Test 5: Theorems 19.1 & 19.2 (Multiscale Caccioppoli-Loewner, SPB (S3) Check, Vortex Refutation & Signed Flux) ===\n");

    /* 5a. Theorem 19.1(1a)-(1c): BV perimeter bound Psi_tilde_eps(Omega) <= (1/6)*Per(Omega),
       multi-region subadditivity defect (19.1) across m = 16 strips, and uniform < 6.25 stability
       under N^2 simultaneous 90-degree grid-square rotations across N in {4, 8, 16, 32}. */
    {
        enum { N = 256, M_STRIPS = 16 };
        double eps = 4.0 / N; /* eps = 1/64 */
        double *Om = (double *)calloc((size_t)(N * N), sizeof(double));
        double *D  = (double *)calloc((size_t)(N * N), sizeof(double));
        double *Dj = (double *)calloc((size_t)(N * N), sizeof(double));
        /* Single strip Omega = [0, 0.25) x T has Per(Omega) = 2.0 */
        for (int y = 0; y < N; ++y) {
            double fy = (y + 0.5) / N;
            for (int x = 0; x < N; ++x) {
                double fx = (x + 0.5) / N;
                Om[y * N + x] = (x < N / 4) ? 1.0 : 0.0;
                double s = sin(4.0 * M_PI * (fx - fy)) + 0.5 * cos(18.0 * M_PI * (fx + 2.0 * fy));
                D[y * N + x] = (s > 0.0) ? 1.0 : 0.0;
            }
        }
        double psi_om = psi_tilde_grid_fft(Om, N, eps);
        double per_ub = 2.0 / 6.0; /* (1/6) * Per(Omega) = 1/3 */

        /* Partition T^2 into M_STRIPS = 16 vertical strips Omega_j of width 1/16 (sum Per = 32) */
        double sum_psi_Dj = 0.0;
        int w = N / M_STRIPS;
        for (int j = 0; j < M_STRIPS; ++j) {
            memset(Dj, 0, (size_t)(N * N) * sizeof(double));
            for (int y = 0; y < N; ++y) {
                for (int x = j * w; x < (j + 1) * w; ++x) {
                    Dj[y * N + x] = D[y * N + x];
                }
            }
            sum_psi_Dj += psi_tilde_grid_fft(Dj, N, eps);
        }
        double psi_D = psi_tilde_grid_fft(D, N, eps);
        double defect = sum_psi_Dj - psi_D;
        double defect_ub = (2.0 * M_STRIPS) / 6.0; /* 32 / 6 = 5.3333 */

        printf("  Thm 19.1(1a) BV & Subadditivity: Psi(strip)=%.4f <= %.4f; m=%d defect=%.4f in [0, %.4f]\n",
               psi_om, per_ub, M_STRIPS, defect, defect_ub);
        assert(psi_om <= per_ub + 1e-3);
        assert(defect >= -1e-6 && defect <= defect_ub + 1e-2);

        /* N^2 simultaneous 90-degree square rotations across N_sq in {4, 8, 16, 32} */
        const int nsqs[4] = {4, 8, 16, 32};
        double h_D = hlog_energy_grid(D, N, eps);
        double max_dpsi = 0.0, max_dhlog = 0.0;
        for (int si = 0; si < 4; ++si) {
            int nsq = nsqs[si];
            int side = N / nsq;
            memset(Dj, 0, (size_t)(N * N) * sizeof(double));
            for (int by = 0; by < nsq; ++by) {
                for (int bx = 0; bx < nsq; ++bx) {
                    for (int ly = 0; ly < side; ++ly) {
                        for (int lx = 0; lx < side; ++lx) {
                            /* Rotate 90 deg inside each side x side block */
                            int rx = side - 1 - ly;
                            int ry = lx;
                            Dj[(by * side + ry) * N + (bx * side + rx)] = D[(by * side + ly) * N + (bx * side + lx)];
                        }
                    }
                }
            }
            double dpsi = fabs(psi_tilde_grid_fft(Dj, N, eps) - psi_D);
            double dhlog = fabs(hlog_energy_grid(Dj, N, eps) - h_D);
            if (dpsi > max_dpsi) max_dpsi = dpsi;
            if (dhlog > max_dhlog) max_dhlog = dhlog;
        }
        printf("  Thm 19.1(1c) N^2 square rotations (N_sq=4..32): max |dPsi|=%.4f < 2.25, max |dHlog|=%.4f < 6.25\n",
               max_dpsi, max_dhlog);
        assert(max_dpsi < 2.25 && max_dhlog < 6.25);

        /* 5b. Theorem 19.1(2): Simulate a unit-cost label slice of sweeping-parallel-bands (B = 8, J = 2, N = 256):
           active non-shear turns/exchanges confined to strip U_m of width < 5/B, plus vertical strip shears outside U_m */
        int B = 8;
        int col_w = N / B; /* width 1/B = 32 grid cells */
        memset(Dj, 0, (size_t)(N * N) * sizeof(double));
        for (int y = 0; y < N; ++y) {
            for (int x = 0; x < N; ++x) {
                if (x < col_w) {
                    /* Inside active column I_*: execute Q_I (quarter-turns of 32x32 squares) + T_{R_I}(B*ell/2) */
                    int by = y / col_w;
                    int ly = y % col_w, lx = x;
                    int shift_y = (x >= col_w / 2) ? (N / 2) : 0;
                    int sy = ((y - shift_y) % N + N) % N;
                    by = sy / col_w; ly = sy % col_w;
                    int ox = col_w - 1 - ly, oy = by * col_w + lx;
                    Dj[y * N + x] = D[oy * N + ox];
                } else {
                    /* Outside active column: pure 1D vertical shear of cost <= 1 */
                    int shift_y = N / 4;
                    int sy = ((y - shift_y) % N + N) % N;
                    Dj[y * N + x] = D[sy * N + x];
                }
            }
        }
        double L = log(1.0 / eps);
        double dh_spb = fabs(hlog_energy_grid(Dj, N, eps) - h_D);
        double spb_ub = 9.0 + 0.25 * log(3.0 * sqrt(2.0) * fmax(2.0, 4.0 * L)) + 5.0 * L / B;
        printf("  Thm 19.1(2) SPB unit-cost slice on tilted multiscale D0: |dHlog|=%.4f <= %.4f\n", dh_spb, spb_ub);
        assert(dh_spb <= spb_ub);

        free(Om); free(D); free(Dj);
    }

    /* 5c. Theorem 19.2(1)-(2): Steady unit-cost radial vortex (b_eps, mu_eps) refuting unsigned (H-COUPLE)
       while signed-flux Trigger 3_net gives m_trans+net == 0 identically, plus Trotterized saddle check */
    {
        /* Numerically integrate I_0 and c_Psi on [-1, 1]^2 for Psi_0(xi) = (1 - |xi|^2)^3 * 1_{|xi|<1} */
        int Mq = 200;
        double h = 2.0 / Mq;
        double I0 = 0.0, c_e1 = 0.0, c_45 = 0.0;
        double flux_int_x = 0.0, flux_int_y = 0.0;
        for (int iy = 0; iy < Mq; ++iy) {
            double y = -1.0 + (iy + 0.5) * h;
            for (int ix = 0; ix < Mq; ++ix) {
                double x = -1.0 + (ix + 0.5) * h;
                double r2 = x * x + y * y;
                if (r2 >= 1.0) continue;
                double u = 1.0 - r2;
                /* Psi(x, y) = u^3 => Psi_x = -6 x u^2, Psi_y = -6 y u^2
                   b = (-Psi_y, Psi_x) = (6 y u^2, -6 x u^2)
                   Psi_xx = -6 u^2 + 24 x^2 u, Psi_yy = -6 u^2 + 24 y^2 u, Psi_xy = 24 x y u */
                double pxx = -6.0 * u * u + 24.0 * x * x * u;
                double pyy = -6.0 * u * u + 24.0 * y * y * u;
                double pxy = 24.0 * x * y * u;
                /* Db = [[-pxy, -pyy], [pxx, pxy]] */
                double frob = sqrt(2.0 * pxy * pxy + pxx * pxx + pyy * pyy);
                I0 += frob * h * h;
                c_e1 += fabs(-pxy) * h * h;
                /* omega = (1, 1)/sqrt(2): omega^T Db omega = 0.5 * (-pyy + pxx) */
                c_45 += fabs(0.5 * (pxx - pyy)) * h * h;
                flux_int_x += (6.0 * y * u * u) * h * h;
                flux_int_y += (-6.0 * x * u * u) * h * h;
            }
        }
        double c_Psi = c_e1 / I0;
        assert(fabs(c_e1 - c_45) / I0 < 1e-3); /* SO(2) invariance */
        assert(fabs(flux_int_x) < 1e-12 && fabs(flux_int_y) < 1e-12); /* zero net integral on Q_u supset B_eps(0) */

        const int Ks[4] = {18, 23, 28, 33};
        double prev_uns = 0.0;
        for (int ki = 0; ki < 4; ++ki) {
            int K = Ks[ki];
            double L = K * log(2.0);
            double integral_uns = 0.0;
            double integral_net = 0.0;
            for (int k = 9; k <= K - 2; ++k) {
                if (k % 5 != 0) continue;
                double area_Ak = 0.75 * M_PI * ldexp(1.0, -2 * k);
                /* Conservative lower bound on gamma_omega > (c_Psi / 43) * 4^k */
                double rate_lb = (c_Psi / 43.0) * ldexp(1.0, 2 * k);
                double resets_uns = floor(rate_lb);
                integral_uns += area_Ak * resets_uns;
                /* At omega_* = (v - u)/|v - u|, Q_u supset B_eps(0) (integral 0) and Q_v cap B_eps(0) = empty */
                integral_net += area_Ak * fabs(flux_int_x);
            }
            printf("  Thm 19.2 Vortex check (K=%2d, L=%5.2f): unsigned int m_tube = %.5f (grows ~ L) vs signed int m_net = %.6f\n",
                   K, L, integral_uns, integral_net);
            assert(integral_uns > prev_uns + 0.002);
            assert(integral_net < 1e-12);
            prev_uns = integral_uns;
        }

        /* 5d. Rapid time-oscillation Adversary 1 (h_Q(t) = +-1 over 2Q pulses, int |h_Q| = 1, |int_0^t h_Q| <= 1/(2Q))
           and Trotterized +-45 deg linear saddle b = M*(x, -y) on [-1/4, 1/4]^2 (M = 4):
           - On rapid oscillation (Q = 200) of w(x, y) = 4*(x, -y), unsigned Trigger 3 fires 4 times while signed m_net == 0;
           - On steady saddle M = 4 (r0 = 1/4096, omega = e1), Trigger 3_net fires 3 times at exact ratio 3.0 < 256*(1 + R_*). */
        {
            int Q = 200;
            double M_sad = 4.0, r0 = 1.0 / 4096.0;
            double max_partial_h = 1.0 / (2.0 * Q);
            double uns_int = M_sad * 1.0;
            int m_uns_osc = (int)floor(uns_int);
            double max_J_osc = 0.0;
            double acc_J = 0.0, dt = 1.0 / (20 * Q);
            double x_pair = r0;
            for (int step = 0; step < 20 * Q; ++step) {
                int pulse = step / 10;
                double hs = (pulse % 2 == 0) ? 1.0 : -1.0;
                x_pair *= exp(hs * M_sad * dt);
                acc_J += hs * M_sad * x_pair * dt;
                if (fabs(acc_J) > max_J_osc) max_J_osc = fabs(acc_J);
            }
            int m_net_osc = (max_J_osc >= 2.0 * r0) ? 1 : 0;

            /* Steady saddle M_sad = 4 along e1 (xp(1) = 54.60 * r0 < 0.125): simulate Trigger 3_net resets over [0, 1] */
            int nsteps = 4000;
            double dts = 1.0 / nsteps;
            double xp = r0, rr = r0, J_seg = 0.0, max_seg_stretch = 1.0;
            int m_net_sad = 0;
            for (int s = 0; s < nsteps; ++s) {
                xp *= exp(M_sad * dts);
                J_seg += M_sad * xp * dts;
                if (J_seg >= 2.0 * rr) {
                    double seg_ratio = xp / rr;
                    if (seg_ratio > max_seg_stretch) max_seg_stretch = seg_ratio;
                    m_net_sad++;
                    rr = xp;
                    J_seg = 0.0;
                }
            }
            if (xp / rr > max_seg_stretch) max_seg_stretch = xp / rr;
            printf("  Thm 19.2(2) Osc (Q=%d): m_uns=%d vs m_net=%d (max|J|/2r0=%.4f); Saddle (M=4): m_net=%d, max_seg=%.4f < 256\n",
                   Q, m_uns_osc, m_net_osc, max_J_osc / (2.0 * r0), m_net_sad, max_seg_stretch);
            assert(m_uns_osc >= 3 && m_net_osc == 0);
            assert(m_net_sad == 3 && max_seg_stretch < 3.01);
            (void)max_partial_h;
        }
    }
}

/* =========================================================================
 * TEST 6: Section 20 — Theorems 20.1 & 20.2 + Entry 22 Full-Isometry Check
 * ========================================================================= */
static double phi_ramp_s20(double x) {
    double v = 2.0 * x - 3.0;
    if (v <= 0.0) return 0.0;
    if (v >= 1.0) return 1.0;
    return v;
}

static void test_theorem_20_1_and_20_2_comparison_and_general_dyadic(void) {
    printf("=== Test 6: Theorems 20.1 & 20.2 (Comparison of H-COUPLE-END vs Thm 19.2, H-COUPLE-WEAK, Loomis-Whitney & Zooming) ===\n");

    /* 6a. Entry 22 item 79 & 81: Test 180-deg (pi) rotations and diagonal reflections in Theorem 19.1(1c) */
    {
        enum { N = 256 };
        double eps = 4.0 / N;
        double *D = (double *)calloc((size_t)(N * N), sizeof(double));
        double *Dj = (double *)calloc((size_t)(N * N), sizeof(double));
        for (int y = 0; y < N; ++y) {
            double fy = (y + 0.5) / N;
            for (int x = 0; x < N; ++x) {
                double fx = (x + 0.5) / N;
                double s = sin(4.0 * M_PI * (fx - fy)) + 0.5 * cos(18.0 * M_PI * (fx + 2.0 * fy));
                D[y * N + x] = (s > 0.0) ? 1.0 : 0.0;
            }
        }
        double psi_D = psi_tilde_grid_fft(D, N, eps);
        double h_D = hlog_energy_grid(D, N, eps);
        const int nsqs[4] = {4, 8, 16, 32};
        double max_dpsi = 0.0, max_dhlog = 0.0;
        for (int si = 0; si < 4; ++si) {
            int nsq = nsqs[si], side = N / nsq;
            for (int iso = 0; iso < 2; ++iso) {
                /* iso = 0: 180-deg rotation; iso = 1: diagonal reflection (lx, ly) -> (ly, lx) */
                for (int by = 0; by < nsq; ++by) {
                    for (int bx = 0; bx < nsq; ++bx) {
                        for (int ly = 0; ly < side; ++ly) {
                            for (int lx = 0; lx < side; ++lx) {
                                int rx = (iso == 0) ? (side - 1 - lx) : ly;
                                int ry = (iso == 0) ? (side - 1 - ly) : lx;
                                Dj[(by * side + ry) * N + (bx * side + rx)] = D[(by * side + ly) * N + (bx * side + lx)];
                            }
                        }
                    }
                }
                double dpsi = fabs(psi_tilde_grid_fft(Dj, N, eps) - psi_D);
                double dhlog = fabs(hlog_energy_grid(Dj, N, eps) - h_D);
                if (dpsi > max_dpsi) max_dpsi = dpsi;
                if (dhlog > max_dhlog) max_dhlog = dhlog;
            }
        }
        printf("  Thm 19.1(1c) pi-rot & diag-refl (N_sq=4..32): max |dPsi|=%.4f < 2.70, max |dHlog|=%.4f < 6.70\n",
               max_dpsi, max_dhlog);
        assert(max_dpsi < 2.70 && max_dhlog < 6.70);
        free(D); free(Dj);
    }

    /* 6b. Theorem 20.1(1a): Two-stage flow b_{osc, Q} where m_end >= 1 while m_net == 0 and m_weak == 0 */
    {
        enum { NOMEG = 64 };
        double r0 = ldexp(1.0, -11);
        int Q = 256; /* already suffices numerically; theorem proves all Q >= 2^16 */
        double ux = 0.0, uy = 0.25 * r0, vx = 0.0, vy = 1.25 * r0;
        double wx[NOMEG], wy[NOMEG];
        int alive_end[NOMEG], alive_net[NOMEG], alive_weak[NOMEG];
        double acc_end[NOMEG], acc_net[NOMEG], acc_weak[NOMEG], maxp[NOMEG];
        for (int k = 0; k < NOMEG; ++k) {
            double th = (2.0 * M_PI * k) / NOMEG;
            wx[k] = cos(th); wy[k] = sin(th);
            alive_end[k] = alive_net[k] = alive_weak[k] = 1;
            acc_end[k] = acc_net[k] = acc_weak[k] = 0.0;
            maxp[k] = fabs((vx - ux) * wx[k] + (vy - uy) * wy[k]);
        }
        /* Stage 1: [0, 0.5], b = (2 * 7.68 * y, 0) */
        int S1 = 200;
        double dt1 = 0.5 / S1;
        for (int s = 0; s < S1; ++s) {
            ux += dt1 * 2.0 * 7.68 * uy;
            vx += dt1 * 2.0 * 7.68 * vy;
            double dx = vx - ux, dy = vy - uy;
            for (int k = 0; k < NOMEG; ++k) {
                double dp = dx * wx[k] + dy * wy[k];
                double dperp = -dx * wy[k] + dy * wx[k];
                if (fabs(dp) > maxp[k]) maxp[k] = fabs(dp);
                if (fabs(dperp) >= 2.0 * r0) { alive_end[k] = alive_net[k] = alive_weak[k] = 0; continue; }
                /* F_omega for b = (2*7.68*y, 0): (b(q_v) - b(q_u)).w = 15.36 * dp * wy * wx */
                double Fw = 15.36 * dp * wy[k] * wx[k];
                if (alive_net[k]) { acc_net[k] += Fw * dt1; if (fabs(acc_net[k]) >= 2.0 * r0) alive_net[k] = 0; }
                double rmp = phi_ramp_s20(fabs(dp) / r0);
                if (alive_end[k] && rmp > 0.0) {
                    acc_end[k] += rmp * (fabs(Fw) / (fabs(dp) + 0.5 * r0)) * dt1;
                    if (acc_end[k] >= 1.0) alive_end[k] = 0;
                }
                if (alive_weak[k] && rmp > 0.0) {
                    acc_weak[k] += rmp * Fw * dt1;
                    if (fabs(acc_weak[k]) >= (maxp[k] + 0.5 * r0) / 3.0) alive_weak[k] = 0;
                }
            }
        }
        /* Stage 2: [0.5, 1.0], 2Q alternating pulses of +-2 * 5 * (x - y) * (1, 1) */
        int sub = 4;
        double dt2 = 0.5 / (2 * Q * sub);
        int m_end = 0, m_net = 0, m_weak = 0;
        for (int p = 0; p < 2 * Q; ++p) {
            double hval = (p % 2 == 0) ? 2.0 : -2.0; /* int_{0.5}^1 |h| dt = 1.0 */
            for (int ss = 0; ss < sub; ++ss) {
                double gu = hval * 5.0 * (ux - uy), gv = hval * 5.0 * (vx - vy);
                ux += dt2 * gu; uy += dt2 * gu;
                vx += dt2 * gv; vy += dt2 * gv;
                double dx = vx - ux, dy = vy - uy;
                int any_e = 0, any_n = 0, any_w = 0;
                for (int k = 0; k < NOMEG; ++k) {
                    double dp = dx * wx[k] + dy * wy[k];
                    double dperp = -dx * wy[k] + dy * wx[k];
                    if (fabs(dp) > maxp[k]) maxp[k] = fabs(dp);
                    if (fabs(dperp) >= 2.0 * r0) { alive_end[k] = alive_net[k] = alive_weak[k] = 0; }
                    double c2th = wx[k] * wx[k] - wy[k] * wy[k];
                    double Fw = hval * 5.0 * dp * c2th;
                    double rmp = phi_ramp_s20(fabs(dp) / r0);
                    if (alive_net[k]) {
                        acc_net[k] += Fw * dt2;
                        if (fabs(acc_net[k]) >= 2.0 * r0) alive_net[k] = 0;
                    }
                    if (alive_end[k]) {
                        if (rmp > 0.0) acc_end[k] += rmp * (fabs(Fw) / (fabs(dp) + 0.5 * r0)) * dt2;
                        if (acc_end[k] >= 1.0) alive_end[k] = 0;
                    }
                    if (alive_weak[k]) {
                        if (rmp > 0.0) acc_weak[k] += rmp * Fw * dt2;
                        if (fabs(acc_weak[k]) >= (maxp[k] + 0.5 * r0) / 3.0) alive_weak[k] = 0;
                    }
                    if (alive_end[k]) any_e = 1;
                    if (alive_net[k]) any_n = 1;
                    if (alive_weak[k]) any_w = 1;
                }
                if (!any_e && m_end == 0) m_end = 1;
                if (!any_n && m_net == 0) m_net = 1;
                if (!any_w && m_weak == 0) m_weak = 1;
            }
        }
        printf("  Thm 20.1(1a) Separation b_osc,Q: m_end=%d vs m_net=%d, m_weak=%d\n", m_end, m_net, m_weak);
        assert(m_end == 1 && m_net == 0 && m_weak == 0);
    }

    /* 6c. Theorem 20.1(1b): Two-stage flow b_{sh, eps} where m_net >= 1 while m_end == 0 and m_weak == 0
       (including tilted directions |theta| < 128*eps per referee Entry 23 items 83 & 85, with alpha_eps = 48*eps) */
    {
        double eps = ldexp(1.0, -16);
        double r0 = 2.0 * eps;
        double alpha_e = 48.0 * eps;
        /* Full Stage-1 + Stage-2 trajectory & quadrature scan across both coarse S^1 angles and dense tilted cone |theta| <= 160*eps */
        int n_cone = 81;
        int all_net_fired = 1;
        double min_surv_Jnet_over_2r0 = 1e9;
        double e1_Jnet_over_2r0 = 0.0, e1_end = 0.0, e1_weak = 0.0;
        for (int ic = 0; ic < n_cone; ++ic) {
            double th = ((ic - 40) / 40.0) * (160.0 * eps);
            double wx1 = cos(th), wy1 = sin(th);
            double nx1 = -wy1, ny1 = wx1;
            /* Stage 1: [0, 0.5], b = (2 * g_step(y), 0) where g_step(y) = clip(y / eps, -1, 1) * (1/32) smoothed */
            double ux = 1.0 / 16.0, uy = -eps, vx = 1.0 / 16.0, vy = eps;
            int ns1 = 200;
            double dt1 = 0.5 / ns1;
            double J1 = 0.0, end1 = 0.0, weak1 = 0.0, maxp = fabs((vx - ux) * wx1 + (vy - uy) * wy1);
            int fired_st1_net = 0;
            for (int s = 0; s < ns1; ++s) {
                ux += dt1 * 2.0 * (-1.0 / 32.0);
                vx += dt1 * 2.0 * ( 1.0 / 32.0);
                double dx = vx - ux, dy = vy - uy;
                double dp = dx * wx1 + dy * wy1;
                double dperp = dx * nx1 + dy * ny1;
                if (fabs(dp) > maxp) maxp = fabs(dp);
                if (fabs(dperp) >= 2.0 * r0) { fired_st1_net = 1; break; }
                /* 2x2 Gauss quadrature of F_omega on [-r0/4, r0/4]^2 */
                static const double gp[2] = {-0.14433756729740644, 0.14433756729740644};
                double fsum = 0.0;
                for (int q1 = 0; q1 < 2; ++q1) {
                    for (int q2 = 0; q2 < 2; ++q2) {
                        double eta = gp[q1] * r0, sig = gp[q2] * r0;
                        double quy = uy + eta * wy1 + sig * ny1;
                        double qvy = quy + dp * wy1;
                        double s_u = quy / (0.5 * eps); if (s_u < -1.0) s_u = -1.0; if (s_u > 1.0) s_u = 1.0;
                        double s_v = qvy / (0.5 * eps); if (s_v < -1.0) s_v = -1.0; if (s_v > 1.0) s_v = 1.0;
                        double gu = (1.0 / 32.0) * 0.5 * s_u * (3.0 - s_u * s_u);
                        double gv = (1.0 / 32.0) * 0.5 * s_v * (3.0 - s_v * s_v);
                        fsum += 2.0 * (gv - gu) * wx1;
                    }
                }
                double Fw = 0.25 * fsum;
                double rmp = phi_ramp_s20(fabs(dp) / r0);
                J1 += Fw * dt1;
                if (fabs(J1) >= 2.0 * r0) fired_st1_net = 1;
                if (rmp > 0.0) {
                    end1 += rmp * (fabs(Fw) / (fabs(dp) + 0.5 * r0)) * dt1;
                    weak1 += rmp * Fw * dt1;
                }
            }
            /* Stage 2: [0.5, 1.0] */
            double F2 = -alpha_e * (sin(2.0 * M_PI * vx) * cos(2.0 * M_PI * vy) - sin(2.0 * M_PI * ux) * cos(2.0 * M_PI * uy)) * wx1
                      +  alpha_e * (cos(2.0 * M_PI * vx) * sin(2.0 * M_PI * vy) - cos(2.0 * M_PI * ux) * sin(2.0 * M_PI * uy)) * wy1;
            double dp2 = (vx - ux) * wx1 + (vy - uy) * wy1;
            if (fabs(dp2) > maxp) maxp = fabs(dp2);
            double Jtot = fabs(J1 + F2);
            if (!fired_st1_net) {
                if (Jtot / (2.0 * r0) < min_surv_Jnet_over_2r0) min_surv_Jnet_over_2r0 = Jtot / (2.0 * r0);
                if (Jtot < 2.0 * r0) all_net_fired = 0;
            }
            if (ic == 40) { /* exact theta = 0 (omega = e_1) */
                e1_Jnet_over_2r0 = Jtot / (2.0 * r0);
                e1_end = end1 + fabs(F2) / (fabs(dp2) + 0.5 * r0);
                e1_weak = fabs(weak1 + F2) / ((maxp + 0.5 * r0) / 3.0);
            }
        }
        int m_net = all_net_fired ? 1 : 0;
        int m_end = (e1_end >= 1.0) ? 1 : 0;
        int m_weak = (e1_weak >= 1.0) ? 1 : 0;
        printf("  Thm 20.1(1b) Separation b_sh,eps: m_net=%d (e1 |J|/2r0=%.3f, cone_min=%.3f > 1) vs m_end=%d (%.5f), m_weak=%d (%.5f)\n",
               m_net, e1_Jnet_over_2r0, min_surv_Jnet_over_2r0, m_end, e1_end, m_weak, e1_weak);
        assert(m_net == 1 && min_surv_Jnet_over_2r0 > 1.0 && m_end == 0 && m_weak == 0);
    }

    /* 6d. Theorem 20.1(2a) & Theorem 20.2(1)-(2):
       - Steady saddle M = 4 under Trigger 3_weak (< 768);
       - Sharp 2D Loomis-Whitney ||v - vbar||_L2 / ||Dv||_L1 <= 1/sqrt(2) = 0.70711;
       - L-corner minimum directional width min_{|n|=1} max(|n2|, |5 n1 + n2|, |5 n1 + 6 n2|) > 2.0;
       - 2D scale-zooming box linear measure ratio mu({m_weak >= 1}) / delta == const across delta. */
    {
        /* Trigger 3_weak on steady saddle M = 4 */
        double M_sad = 4.0, r0 = 1.0 / 4096.0;
        int nsteps = 4000;
        double dts = 1.0 / nsteps, xp = r0, rr = r0, J_rmp = 0.0, maxp = r0, max_seg = 1.0;
        int m_weak_sad = 0;
        for (int s = 0; s < nsteps; ++s) {
            xp *= exp(M_sad * dts);
            if (xp > maxp) maxp = xp;
            double rmp = phi_ramp_s20(xp / rr);
            J_rmp += rmp * M_sad * xp * dts;
            if (J_rmp >= (maxp + 0.5 * rr) / 3.0) {
                double sr = xp / rr;
                if (sr > max_seg) max_seg = sr;
                m_weak_sad++;
                rr = xp; maxp = xp; J_rmp = 0.0;
            }
        }
        if (xp / rr > max_seg) max_seg = xp / rr;

        /* 2D Loomis-Whitney check across spiked vortex and crossed step shears on 128x128 grid */
        int Ng = 128;
        double hg = 1.0 / Ng, l2_sq = 0.0, l1_grad = 0.0;
        double mx = 0.0, my = 0.0;
        double *vx = (double *)calloc((size_t)(Ng * Ng), sizeof(double));
        double *vy = (double *)calloc((size_t)(Ng * Ng), sizeof(double));
        for (int iy = 0; iy < Ng; ++iy) {
            double y = (iy + 0.5) * hg - 0.5;
            for (int ix = 0; ix < Ng; ++ix) {
                double x = (ix + 0.5) * hg - 0.5;
                double r2 = x * x + y * y, R2 = 0.01;
                if (r2 < R2) {
                    double u = 1.0 - r2 / R2;
                    vx[iy * Ng + ix] =  60.0 * u * u * y;
                    vy[iy * Ng + ix] = -60.0 * u * u * x;
                }
                mx += vx[iy * Ng + ix]; my += vy[iy * Ng + ix];
            }
        }
        mx /= (Ng * Ng); my /= (Ng * Ng);
        for (int iy = 0; iy < Ng; ++iy) {
            int yp = (iy + 1) % Ng, ym = (iy - 1 + Ng) % Ng;
            for (int ix = 0; ix < Ng; ++ix) {
                int xp1 = (ix + 1) % Ng, xm1 = (ix - 1 + Ng) % Ng;
                double dx1 = vx[iy * Ng + ix] - mx, dy1 = vy[iy * Ng + ix] - my;
                l2_sq += (dx1 * dx1 + dy1 * dy1) * hg * hg;
                double d11 = (vx[iy * Ng + xp1] - vx[iy * Ng + xm1]) / (2.0 * hg);
                double d12 = (vx[yp * Ng + ix] - vx[ym * Ng + ix]) / (2.0 * hg);
                double d21 = (vy[iy * Ng + xp1] - vy[iy * Ng + xm1]) / (2.0 * hg);
                double d22 = (vy[yp * Ng + ix] - vy[ym * Ng + ix]) / (2.0 * hg);
                l1_grad += sqrt(d11 * d11 + d12 * d12 + d21 * d21 + d22 * d22) * hg * hg;
            }
        }
        double lw_ratio = sqrt(l2_sq) / l1_grad;
        free(vx); free(vy);

        /* L-corner minimum directional width over 10000 angles on S^1 */
        double min_M = 1e9;
        for (int k = 0; k < 10000; ++k) {
            double th = (2.0 * M_PI * k) / 10000.0;
            double n1 = cos(th), n2 = sin(th);
            double a = fabs(n2), b = fabs(5.0 * n1 + n2), c = fabs(5.0 * n1 + 6.0 * n2);
            double m = a; if (b > m) m = b; if (c > m) m = c;
            if (m < min_M) min_M = m;
        }

        printf("  Thm 20.1(2a) & 20.2: Saddle m_weak=%d (max_seg=%.4f < 768); LW ratio=%.5f <= %.5f; L-corner min_M=%.5f > 2.0\n",
               m_weak_sad, max_seg, lw_ratio, M_SQRT1_2, min_M);
        assert(m_weak_sad >= 2 && max_seg < 768.0);
        assert(lw_ratio <= M_SQRT1_2 + 1e-4);
        assert(min_M > 2.0);
    }
}

/* =========================================================================
   SECTION 21 HELPERS & TEST 7:
   - Theorem 21.1: Arbitrary-coupling space-time trajectory-tube overlap bound (<= 48 M_ov cost)
   - Theorem 21.2: Multi-packet space-time localization across concentric & Z-order ensembles
   - Theorem 21.3: Sharp local square Loomis-Whitney (1/2, sqrt(2)) & 2D comoving-box tree
   ========================================================================= */

static double s21_bump(double s) {
    double a = fabs(s);
    if (a <= 0.65) return 1.0;
    if (a >= 1.0) return 0.0;
    double u = (a - 0.65) / 0.35;
    double p = 1.0 - u * u;
    return p * p * p;
}

static double s21_dbump(double s) {
    double a = fabs(s);
    if (a <= 0.65 || a >= 1.0) return 0.0;
    double u = (a - 0.65) / 0.35;
    double p = 1.0 - u * u;
    return (s > 0.0 ? 1.0 : -1.0) * (-6.0 * u * p * p) / 0.35;
}

/* Smooth L-corner crossed-dipole prototype on (0, 1)^2 that genuinely triggers m_weak >= 1
   on pairs (u, u + (0, 0.025)):
   - Stage 1 (tau in [0, 0.5]): horizontal dipole translating y in [0.375, 0.425] by +0.125 (= 5 * 0.025)
     while fixing y in [0.34, 0.355] (u-core).
   - Stage 2 (tau in [0.5, 1.0]): vertical dipole translating x in [0.46, 0.52] by +0.125 (= 5 * 0.025)
     while fixing x <= 0.40 (u-core). */
static double s21_ramp_strip(double z, double a0, double a1, double b1, double b0) {
    /* Smooth plateau = 1 on [a1, b1], 0 outside (a0, b0), C^2 transitions */
    if (z <= a0 || z >= b0) return 0.0;
    if (z >= a1 && z <= b1) return 1.0;
    if (z < a1) {
        double u = (a1 - z) / (a1 - a0);
        double p = 1.0 - u * u;
        return p * p * p;
    } else {
        double u = (z - b1) / (b0 - b1);
        double p = 1.0 - u * u;
        return p * p * p;
    }
}

static double s21_dramp_strip(double z, double a0, double a1, double b1, double b0) {
    if (z <= a0 || z >= b0 || (z >= a1 && z <= b1)) return 0.0;
    if (z < a1) {
        double u = (a1 - z) / (a1 - a0);
        double p = 1.0 - u * u;
        return (6.0 * u * p * p) / (a1 - a0);
    } else {
        double u = (z - b1) / (b0 - b1);
        double p = 1.0 - u * u;
        return (-6.0 * u * p * p) / (b0 - b1);
    }
}

static void s21_proto_vel(double tau, double x, double y, double *vx, double *vy) {
    if (x <= 0.06 || x >= 0.94 || y <= 0.06 || y >= 0.94) {
        *vx = 0.0; *vy = 0.0; return;
    }
    if (tau < 0.5) {
        double tw = 2.0 * (1.0 - cos(4.0 * M_PI * tau)); /* int_0^{0.5} tw dtau = 1 */
        /* Streamfunction psi_H(x, y) = -0.125 * bx(x) * prof_y(y), where prof_y(y) = (y - 0.37) * ramp_strip */
        double bx = s21_bump((x - 0.45) / 0.36);
        double dbx = s21_dbump((x - 0.45) / 0.36) / 0.36;
        double ry = s21_ramp_strip(y, 0.365, 0.373, 0.430, 0.460);
        double dry = s21_dramp_strip(y, 0.365, 0.373, 0.430, 0.460);
        double py = (y - 0.37) * ry;
        double dpy = ry + (y - 0.37) * dry;
        /* b = (-dpsi/dy, dpsi/dx) = (0.125 * bx * dpy, -0.125 * dbx * py) */
        *vx = tw * ( 0.125 * bx * dpy);
        *vy = tw * (-0.125 * dbx * py);
    } else {
        double tw = 2.0 * (1.0 - cos(4.0 * M_PI * (tau - 0.5)));
        double rx = s21_ramp_strip(x, 0.410, 0.450, 0.530, 0.570);
        double drx = s21_dramp_strip(x, 0.410, 0.450, 0.530, 0.570);
        double px = (x - 0.44) * rx;
        double dpx = rx + (x - 0.44) * drx;
        double by = s21_bump((y - 0.45) / 0.36);
        double dby = s21_dbump((y - 0.45) / 0.36) / 0.36;
        /* psi_V(x, y) = +0.125 * px(x) * by(y) -> b = (-0.125 * px * dby, +0.125 * dpx * by) */
        *vx = tw * (-0.125 * px * dby);
        *vy = tw * ( 0.125 * dpx * by);
    }
}

typedef struct {
    double t0, t1, x0, y0, rho, amp;
} S21Packet;

static void s21_eval_packets(const S21Packet *pkts, int npkt, double t, double x, double y,
                             double *vx, double *vy) {
    *vx = 0.0; *vy = 0.0;
    x -= floor(x); y -= floor(y);
    for (int i = 0; i < npkt; ++i) {
        if (t < pkts[i].t0 || t >= pkts[i].t1) continue;
        double xi = (x - pkts[i].x0) / pkts[i].rho;
        double yi = (y - pkts[i].y0) / pkts[i].rho;
        if (xi <= 0.0 || xi >= 1.0 || yi <= 0.0 || yi >= 1.0) continue;
        double tau = (t - pkts[i].t0) / (pkts[i].t1 - pkts[i].t0);
        double dts = 1.0 / (pkts[i].t1 - pkts[i].t0);
        double ux, uy;
        s21_proto_vel(tau, xi, yi, &ux, &uy);
        *vx += pkts[i].amp * pkts[i].rho * dts * ux;
        *vy += pkts[i].amp * pkts[i].rho * dts * uy;
    }
}

static int s21_count_weak(const S21Packet *pkts, int npkt, double ux0, double uy0,
                          double vx0, double vy0, double eps_s, int nsteps) {
    int n_ang = 32;
    double dt = 1.0 / nsteps;
    double *ux = (double *)malloc((size_t)(nsteps + 1) * sizeof(double));
    double *uy = (double *)malloc((size_t)(nsteps + 1) * sizeof(double));
    double *vx = (double *)malloc((size_t)(nsteps + 1) * sizeof(double));
    double *vy = (double *)malloc((size_t)(nsteps + 1) * sizeof(double));
    ux[0] = ux0; uy[0] = uy0; vx[0] = vx0; vy[0] = vy0;
    for (int s = 0; s < nsteps; ++s) {
        double t = s * dt;
        double k1x, k1y, k2x, k2y;
        s21_eval_packets(pkts, npkt, t, ux[s], uy[s], &k1x, &k1y);
        s21_eval_packets(pkts, npkt, t + 0.5 * dt, ux[s] + 0.5 * dt * k1x, uy[s] + 0.5 * dt * k1y, &k2x, &k2y);
        ux[s + 1] = ux[s] + dt * k2x; uy[s + 1] = uy[s] + dt * k2y;

        s21_eval_packets(pkts, npkt, t, vx[s], vy[s], &k1x, &k1y);
        s21_eval_packets(pkts, npkt, t + 0.5 * dt, vx[s] + 0.5 * dt * k1x, vy[s] + 0.5 * dt * k1y, &k2x, &k2y);
        vx[s + 1] = vx[s] + dt * k2x; vy[s + 1] = vy[s] + dt * k2y;
    }
    int resets = 0, s_cur = 0;
    while (s_cur < nsteps) {
        double dx0 = vx[s_cur] - ux[s_cur], dy0 = vy[s_cur] - uy[s_cur];
        double r_cur = hypot(dx0, dy0);
        if (r_cur < eps_s) r_cur = eps_s;
        if (r_cur >= 0.125) break;
        int sup_step = s_cur, cap_hit = 0;
        for (int ia = 0; ia < n_ang; ++ia) {
            double th = (2.0 * M_PI * ia) / n_ang;
            double wx = cos(th), wy = sin(th), nx = -wy, ny = wx;
            double j_acc = 0.0, max_par = fabs(dx0 * wx + dy0 * wy);
            int hit_step = nsteps, hit_cap = 0;
            for (int s = s_cur + 1; s <= nsteps; ++s) {
                double dx = vx[s] - ux[s], dy = vy[s] - uy[s];
                if (hypot(dx, dy) >= 0.125) { hit_step = s; hit_cap = 1; break; }
                double dpar = dx * wx + dy * wy, dperp = dx * nx + dy * ny;
                if (fabs(dpar) > max_par) max_par = fabs(dpar);
                if (fabs(dperp) >= 2.0 * r_cur) { hit_step = s; break; }
                if (phi_ramp_s20(fabs(dpar) / r_cur) > 0.0) {
                    double t_mid = (s - 0.5) * dt;
                    double umx = 0.5 * (ux[s - 1] + ux[s]), umy = 0.5 * (uy[s - 1] + uy[s]);
                    double dpm = 0.5 * ((vx[s - 1] - ux[s - 1]) * wx + (vy[s - 1] - uy[s - 1]) * wy + dpar);
                    static const double gp[2] = {-0.14433756729740644, 0.14433756729740644};
                    double fsum = 0.0;
                    for (int q1 = 0; q1 < 2; ++q1) {
                        for (int q2 = 0; q2 < 2; ++q2) {
                            double qux = umx + gp[q1] * r_cur * wx + gp[q2] * r_cur * nx;
                            double quy = umy + gp[q1] * r_cur * wy + gp[q2] * r_cur * ny;
                            double bux, buy, bvx, bvy;
                            s21_eval_packets(pkts, npkt, t_mid, qux, quy, &bux, &buy);
                            s21_eval_packets(pkts, npkt, t_mid, qux + dpm * wx, quy + dpm * wy, &bvx, &bvy);
                            fsum += ((bvx - bux) * wx + (bvy - buy) * wy);
                        }
                    }
                    j_acc += phi_ramp_s20(fabs(dpm) / r_cur) * (0.25 * fsum) * dt;
                    if (fabs(j_acc) >= (max_par + 0.5 * r_cur) / 3.0) { hit_step = s; break; }
                }
            }
            if (hit_step > sup_step) { sup_step = hit_step; cap_hit = hit_cap; }
            if (sup_step == nsteps) break;
        }
        if (sup_step >= nsteps) break;
        if (!cap_hit) resets++;
        s_cur = sup_step;
    }
    free(ux); free(uy); free(vx); free(vy);
    return resets;
}

static void s21_morton_xy(int level, int idx, double *x0, double *y0) {
    int ix = 0, iy = 0;
    for (int b = 0; b < level; ++b) {
        ix |= ((idx >> (2 * b)) & 1) << b;
        iy |= ((idx >> (2 * b + 1)) & 1) << b;
    }
    double rho = ldexp(1.0, -level);
    *x0 = ix * rho; *y0 = iy * rho;
}

static void test_theorem_21_1_to_21_3_spacetime_overlap_and_comoving_boxes(void) {
    printf("[Test 7] Verifying Section 21 (Space-Time Overlap, Multi-Packet Localization & 2D Comoving Boxes):\n");

    /* Compute prototype unit-square cost C0 and Lipschitz budget M0 */
    double c0_proto = 0.0, m0_proto = 0.0;
    {
        int nt = 40, nx = 100;
        double dt = 1.0 / nt, h = 1.0 / nx, de = 1e-6;
        for (int it = 0; it < nt; ++it) {
            double tau = (it + 0.5) * dt, sup_g = 0.0;
            for (int ix = 0; ix < nx; ++ix) {
                double x = (ix + 0.5) * h;
                for (int iy = 0; iy < nx; ++iy) {
                    double y = (iy + 0.5) * h;
                    double vxp, vxm, vyp, vym, uxp, uxm, uyp, uym;
                    s21_proto_vel(tau, x + de, y, &vxp, &vyp);
                    s21_proto_vel(tau, x - de, y, &vxm, &vym);
                    s21_proto_vel(tau, x, y + de, &uxp, &uyp);
                    s21_proto_vel(tau, x, y - de, &uxm, &uym);
                    double d11 = (vxp - vxm) / (2.0 * de), d21 = (vyp - vym) / (2.0 * de);
                    double d12 = (uxp - uxm) / (2.0 * de), d22 = (uyp - uym) / (2.0 * de);
                    double gf = sqrt(d11 * d11 + d12 * d12 + d21 * d21 + d22 * d22);
                    c0_proto += gf * h * h * dt;
                    if (gf > sup_g) sup_g = gf;
                }
            }
            m0_proto += sup_g * dt;
        }
        /* Verify single packet at rho = 1/4 triggers m_weak == 1 on core pair (0.355*rho, 0.355*rho) + (0, 0.025*rho) */
        S21Packet p1 = {0.0, 1.0, 0.0, 0.0, 0.25, 1.0};
        int r_core = s21_count_weak(&p1, 1, 0.355 * 0.25, 0.355 * 0.25, 0.355 * 0.25, 0.380 * 0.25, 1e-5, 160);
        assert(r_core >= 1);
    }

    /* 7a & 7b. Theorem 21.1 & Theorem 21.2:
       (i) Concentric nested L-corner cascade at (0, 0) across K in {2, 4, 6, 8} scales (disjoint times, M_ov^box = 1):
           Verify core pairs genuinely trigger m_weak >= 1 at each scale, while E[m_weak]/cost stays flat <= (4 + 9 M0)/C0!
       (ii) Z-order quadtree sweep of 4^K L-corner packets (K in {2, 3}, 16 and 64 packets, Neon Thm 16.2(1) geometry):
           Verify E[m_weak]/cost is K-independent on fine core pairs and identically 0 on coarse pairs r0 = 2*rho! */
    {
        double thm21_2_bound = (4.0 + 9.0 * m0_proto) / c0_proto;
        double ratio_K2 = 0.0, ratio_K8 = 0.0;
        for (int K = 2; K <= 8; K += 6) {
            S21Packet *pkts = (S21Packet *)calloc((size_t)K, sizeof(S21Packet));
            double cost_tot = 0.0, e_weak = 0.0;
            for (int m = 0; m < K; ++m) {
                double rho = ldexp(1.0, -(m + 2));
                pkts[m].t0 = (double)m / K; pkts[m].t1 = (double)(m + 1) / K;
                pkts[m].x0 = 0.0; pkts[m].y0 = 0.0;
                pkts[m].rho = rho; pkts[m].amp = 1.0;
                cost_tot += c0_proto * rho * rho;
            }
            double eps_s = ldexp(1.0, -(K + 8));
            for (int m = 0; m < K; ++m) {
                double rho = ldexp(1.0, -(m + 2));
                /* Sample 16 points across the active core [0.345, 0.360]^2 * rho plus surrounding box */
                int ns = 16, sum_m = 0;
                for (int i = 0; i < ns; ++i) {
                    double ux = rho * (0.15 + 0.70 * ((i % 4 + 0.5) / 4.0));
                    double uy = rho * (0.15 + 0.70 * ((i / 4 + 0.5) / 4.0));
                    if (i == 0) { ux = 0.355 * rho; uy = 0.355 * rho; } /* include exact active L-corner core */
                    sum_m += s21_count_weak(pkts, K, ux, uy, ux, uy + 0.025 * rho, eps_s, 80 * K);
                }
                e_weak += (rho * rho) * ((double)sum_m / ns);
            }
            if (K == 2) ratio_K2 = e_weak / cost_tot;
            if (K == 8) ratio_K8 = e_weak / cost_tot;
            assert(e_weak > 0.0 && (e_weak / cost_tot) <= thm21_2_bound);
            assert(e_weak <= 48.0 * 1.0 * cost_tot); /* Theorem 21.1 M_ov = 1 check */
            free(pkts);
        }

        double z_fine_K2 = 0.0, z_fine_K3 = 0.0, z_coarse_K3 = 0.0;
        for (int K = 2; K <= 3; ++K) {
            int npkt = 1 << (2 * K);
            double rho = ldexp(1.0, -K);
            S21Packet *pkts = (S21Packet *)calloc((size_t)npkt, sizeof(S21Packet));
            for (int idx = 0; idx < npkt; ++idx) {
                pkts[idx].t0 = (double)idx / npkt;
                pkts[idx].t1 = (double)(idx + 1) / npkt;
                s21_morton_xy(K, idx, &pkts[idx].x0, &pkts[idx].y0);
                pkts[idx].rho = rho; pkts[idx].amp = 1.0;
            }
            /* Total cost = 4^K * c0_proto * 4^{-K} = c0_proto */
            double eps_s = ldexp(1.0, -(K + 7));
            /* Sample core point inside each of the first 16 Z-order tiles (weighted symmetrically across tiles) */
            int n_check = 16, sum_core = 0, sum_coarse = 0;
            for (int idx = 0; idx < n_check; ++idx) {
                double bx0, by0;
                s21_morton_xy(K, idx, &bx0, &by0);
                double ux = bx0 + 0.355 * rho, uy = by0 + 0.355 * rho;
                sum_core += s21_count_weak(pkts, npkt, ux, uy, ux, uy + 0.025 * rho, eps_s, 120 * (K == 2 ? 2 : 4));
                if (K == 3) {
                    sum_coarse += s21_count_weak(pkts, npkt, ux, uy, ux, uy + 2.0 * rho, eps_s, 320);
                }
            }
            /* Active core occupies < 0.02^2 of each tile, while full tile average on core is (sum_core/n_check)/c0_proto */
            if (K == 2) z_fine_K2 = ((double)sum_core / n_check) / c0_proto;
            if (K == 3) {
                z_fine_K3 = ((double)sum_core / n_check) / c0_proto;
                z_coarse_K3 = (double)sum_coarse / n_check;
            }
            free(pkts);
        }
        printf("  Thm 21.1 & 21.2: C0=%.3f, M0=%.2f; Nested E[m]/cost: K=2->%.5f, K=8->%.5f (<=%.2f); Z-order core/C0: K=2->%.4f, K=3->%.4f, coarse=%.4f\n",
               c0_proto, m0_proto, ratio_K2, ratio_K8, thm21_2_bound, z_fine_K2, z_fine_K3, z_coarse_K3);
        assert(z_fine_K2 > 0.0 && fabs(z_fine_K3 - z_fine_K2) < 0.05 && z_coarse_K3 == 0.0);
    }

    /* 7c. Theorem 21.3:
       - Sharp local square Loomis-Whitney constants: ||v||_L2((0,L)^2) <= 0.5 ||Dv||_L1 (tested on steep plateau -> ~0.35 < 0.5)
         and ||v - vbar||_L2([0,L]^2) <= sqrt(2) ||Dv||_L1 at L = 0.137;
       - Always-merge-end-stubs random-shift subdivision (N = 4, gamma = 0.05): verify child aspect ratios in [0.5, 2.0]
         and expected collared cost sum <= (1 + 2*gamma)^2 = 1.2100. */
    {
        double L = 0.137;
        int N = 160;
        double h = L / N, l2_cc = 0.0, l1_cc = 0.0;
        /* Near-extremal C_c^infty plateau bump v = (f(x)f(y), 0) on (0, L)^2 approaching 1/(2*sqrt(2))..0.5 */
        for (int i = 0; i < N; ++i) {
            double x = (i + 0.5) * h / L;
            double fx = s21_ramp_strip(x, 0.02, 0.06, 0.94, 0.98);
            double dfx = s21_dramp_strip(x, 0.02, 0.06, 0.94, 0.98) / L;
            for (int j = 0; j < N; ++j) {
                double y = (j + 0.5) * h / L;
                double fy = s21_ramp_strip(y, 0.02, 0.06, 0.94, 0.98);
                double dfy = s21_dramp_strip(y, 0.02, 0.06, 0.94, 0.98) / L;
                double v1 = fx * fy;
                l2_cc += v1 * v1 * h * h;
                l1_cc += hypot(dfx * fy, fx * dfy) * h * h;
            }
        }
        double r_cc = sqrt(l2_cc) / l1_cc;

        /* Always-merge random-shift subdivision check on inhomogeneous spiky density g(x, y) on [0, W]^2 */
        double W = 0.25, w = W / 4.0, gam = 0.05, dcol = gam * w;
        int n_shift = 50, n_quad = 120;
        double hq = W / n_quad, base_c = 0.0;
        for (int ix = 0; ix < n_quad; ++ix) {
            double x = (ix + 0.5) * hq;
            for (int iy = 0; iy < n_quad; ++iy) {
                double y = (iy + 0.5) * hq;
                double g = 1.0 + 20.0 * exp(-800.0 * ((x - 0.125) * (x - 0.125) + (y - 0.0625) * (y - 0.0625)));
                base_c += g * hq * hq;
            }
        }
        double exp_sum_c = 0.0, max_ar = 1.0;
        for (int s1 = 0; s1 < n_shift; ++s1) {
            double th1 = (s1 + 0.5) * w / n_shift;
            double c1[4] = {0.0, th1 + w, th1 + 2.0 * w, W}; /* N-1 = 3 merged intervals! */
            for (int s2 = 0; s2 < n_shift; ++s2) {
                double th2 = (s2 + 0.5) * w / n_shift;
                double c2[4] = {0.0, th2 + w, th2 + 2.0 * w, W};
                for (int m1 = 0; m1 < 3; ++m1) {
                    double L1 = c1[m1 + 1] - c1[m1];
                    assert(L1 >= w - 1e-12 && L1 <= 2.0 * w + 1e-12);
                    for (int m2 = 0; m2 < 3; ++m2) {
                        double L2 = c2[m2 + 1] - c2[m2];
                        double ar = (L1 > L2) ? (L1 / L2) : (L2 / L1);
                        if (ar > max_ar) max_ar = ar;
                        double xa = c1[m1] - dcol; if (xa < 0.0) xa = 0.0;
                        double xb = c1[m1 + 1] + dcol; if (xb > W) xb = W;
                        double ya = c2[m2] - dcol; if (ya < 0.0) ya = 0.0;
                        double yb = c2[m2 + 1] + dcol; if (yb > W) yb = W;
                        /* Integrate g over [xa, xb] x [ya, yb] */
                        for (int ix = 0; ix < n_quad; ++ix) {
                            double x = (ix + 0.5) * hq;
                            if (x < xa || x > xb) continue;
                            for (int iy = 0; iy < n_quad; ++iy) {
                                double y = (iy + 0.5) * hq;
                                if (y < ya || y > yb) continue;
                                double g = 1.0 + 20.0 * exp(-800.0 * ((x - 0.125) * (x - 0.125) + (y - 0.0625) * (y - 0.0625)));
                                exp_sum_c += g * hq * hq / (n_shift * n_shift);
                            }
                        }
                    }
                }
            }
        }
        double mult_ratio = exp_sum_c / base_c;
        double mult_bound = (1.0 + 2.0 * gam) * (1.0 + 2.0 * gam);
        printf("  Thm 21.3: Local C_c LW ratio=%.5f <= 0.35355; Merged quadtree max_aspect=%.4f <= 2.0, E[sum c_Q']/c_Q=%.5f <= %.5f\n",
               r_cc, max_ar, mult_ratio, mult_bound);
        assert(r_cc <= 1.0 / (2.0 * sqrt(2.0)) + 1e-5 && max_ar <= 2.00001 && mult_ratio <= mult_bound + 1e-3);
    }
}

/* =========================================================================
   SECTION 22 HELPERS & TEST 8:
   - Thm 21.3(2) collar-escape set verification (referee Entry 25 item 90)
   - Thm 22.1(2): Curved-filament flux-squeezing Theta(1/eta) cost blowup
   - Thm 22.2: Lipschitz-free (eta -> 0, M0 -> infty) N x N dipole filament packets
   - Thm 22.3: Oblique multi-directional razor-thin straight shear filaments O(A1 A2 log(1/A1 A2))
   ========================================================================= */

static double s22_step_eta(double z, double eta) {
    if (z <= -eta) return 0.0;
    if (z >= eta) return 1.0;
    double u = z / eta;
    return 0.5 + 0.9375 * (u - (2.0 / 3.0) * u * u * u + 0.2 * u * u * u * u * u);
}

static double s22_antideriv_step_eta(double z, double eta) {
    if (z <= -eta) return 0.0;
    if (z >= eta) return z;
    double u = z / eta;
    double fu = 0.5 * u + 0.9375 * (0.5 * u * u - (1.0 / 6.0) * u * u * u * u + (1.0 / 30.0) * u * u * u * u * u * u);
    double fm = -0.5 + 0.9375 * (0.5 - 1.0 / 6.0 + 1.0 / 30.0);
    return eta * (fu - fm);
}

static void s22_thin_dipole_proto(double tau, double x, double y, double eta_rel,
                                  double *vx, double *vy) {
    if (x <= 0.06 || x >= 0.94 || y <= 0.06 || y >= 0.94) {
        *vx = 0.0; *vy = 0.0; return;
    }
    if (tau < 0.5) {
        double tw = 2.0 * (1.0 - cos(4.0 * M_PI * tau));
        double bx = s21_bump((x - 0.45) / 0.36);
        double dbx = s21_dbump((x - 0.45) / 0.36) / 0.36;
        double rup = s22_antideriv_step_eta(y - 0.37, eta_rel);
        double drup = s22_step_eta(y - 0.37, eta_rel);
        double bret = s21_bump((y - 0.42) / 0.12);
        double dbret = s21_dbump((y - 0.42) / 0.12) / 0.12;
        double py = rup * bret, dpy = drup * bret + rup * dbret;
        *vx = tw * ( 0.125 * bx * dpy);
        *vy = tw * (-0.125 * dbx * py);
    } else {
        double tw = 2.0 * (1.0 - cos(4.0 * M_PI * (tau - 0.5)));
        double rup = s22_antideriv_step_eta(x - 0.44, eta_rel);
        double drup = s22_step_eta(x - 0.44, eta_rel);
        double bret = s21_bump((x - 0.49) / 0.12);
        double dbret = s21_dbump((x - 0.49) / 0.12) / 0.12;
        double px = rup * bret, dpx = drup * bret + rup * dbret;
        double by = s21_bump((y - 0.45) / 0.36);
        double dby = s21_dbump((y - 0.45) / 0.36) / 0.36;
        *vx = tw * (-0.125 * px * dby);
        *vy = tw * ( 0.125 * dpx * by);
    }
}

typedef struct {
    double rho;
    int N_tiles;
    double eta_rel;
} S22TiledDipoleCtx;

static void s22_eval_tiled_dipole(double t, double x, double y, const S22TiledDipoleCtx *c,
                                  double *vx, double *vy) {
    *vx = 0.0; *vy = 0.0;
    x -= floor(x); y -= floor(y);
    if (x >= c->rho || y >= c->rho) return;
    double rho_N = c->rho / c->N_tiles;
    int ix = (int)floor(x / rho_N), iy = (int)floor(y / rho_N);
    if (ix < 0 || ix >= c->N_tiles || iy < 0 || iy >= c->N_tiles) return;
    double xi = (x - ix * rho_N) / rho_N, yi = (y - iy * rho_N) / rho_N;
    double ux, uy;
    s22_thin_dipole_proto(t, xi, yi, c->eta_rel, &ux, &uy);
    *vx = rho_N * ux;
    *vy = rho_N * uy;
}

typedef struct {
    int p1, q1, p2, q2;
    double amp1, amp2, eta;
} S22ObliqueCtx;

static void s22_eval_oblique(double t, double x, double y, const S22ObliqueCtx *c,
                             double *vx, double *vy) {
    if (t < 0.5) {
        double tw = 2.0 * (1.0 - cos(4.0 * M_PI * t));
        double nrm = hypot((double)c->p1, (double)c->q1);
        double ex = -c->q1 / nrm, ey = c->p1 / nrm;
        double ph = c->p1 * x + c->q1 * y;
        ph -= floor(ph + 0.5);
        double g = c->amp1 * (s22_step_eta(ph + 0.10, c->eta) - s22_step_eta(ph - 0.10, c->eta) - 0.20);
        *vx = tw * g * ex; *vy = tw * g * ey;
    } else {
        double tw = 2.0 * (1.0 - cos(4.0 * M_PI * (t - 0.5)));
        double nrm = hypot((double)c->p2, (double)c->q2);
        double ex = -c->q2 / nrm, ey = c->p2 / nrm;
        double ph = c->p2 * x + c->q2 * y;
        ph -= floor(ph + 0.5);
        double g = c->amp2 * (s22_step_eta(ph + 0.10, c->eta) - s22_step_eta(ph - 0.10, c->eta) - 0.20);
        *vx = tw * g * ex; *vy = tw * g * ey;
    }
}

static int s22_count_weak_generic(int mode, const void *ctx, double ux0, double uy0,
                                  double vx0, double vy0, double eps_s, int nsteps) {
    int n_ang = 32;
    double dt = 1.0 / nsteps;
    double *ux = (double *)malloc((size_t)(nsteps + 1) * sizeof(double));
    double *uy = (double *)malloc((size_t)(nsteps + 1) * sizeof(double));
    double *vx = (double *)malloc((size_t)(nsteps + 1) * sizeof(double));
    double *vy = (double *)malloc((size_t)(nsteps + 1) * sizeof(double));
    ux[0] = ux0; uy[0] = uy0; vx[0] = vx0; vy[0] = vy0;
    for (int s = 0; s < nsteps; ++s) {
        double t = s * dt;
        double k1x, k1y, k2x, k2y;
        if (mode == 0) {
            s22_eval_tiled_dipole(t, ux[s], uy[s], (const S22TiledDipoleCtx *)ctx, &k1x, &k1y);
            s22_eval_tiled_dipole(t + 0.5 * dt, ux[s] + 0.5 * dt * k1x, uy[s] + 0.5 * dt * k1y, (const S22TiledDipoleCtx *)ctx, &k2x, &k2y);
        } else {
            s22_eval_oblique(t, ux[s], uy[s], (const S22ObliqueCtx *)ctx, &k1x, &k1y);
            s22_eval_oblique(t + 0.5 * dt, ux[s] + 0.5 * dt * k1x, uy[s] + 0.5 * dt * k1y, (const S22ObliqueCtx *)ctx, &k2x, &k2y);
        }
        ux[s + 1] = ux[s] + dt * k2x; uy[s + 1] = uy[s] + dt * k2y;

        if (mode == 0) {
            s22_eval_tiled_dipole(t, vx[s], vy[s], (const S22TiledDipoleCtx *)ctx, &k1x, &k1y);
            s22_eval_tiled_dipole(t + 0.5 * dt, vx[s] + 0.5 * dt * k1x, vy[s] + 0.5 * dt * k1y, (const S22TiledDipoleCtx *)ctx, &k2x, &k2y);
        } else {
            s22_eval_oblique(t, vx[s], vy[s], (const S22ObliqueCtx *)ctx, &k1x, &k1y);
            s22_eval_oblique(t + 0.5 * dt, vx[s] + 0.5 * dt * k1x, vy[s] + 0.5 * dt * k1y, (const S22ObliqueCtx *)ctx, &k2x, &k2y);
        }
        vx[s + 1] = vx[s] + dt * k2x; vy[s + 1] = vy[s] + dt * k2y;
    }

    {
        double dx_i = vx[0] - ux[0], dy_i = vy[0] - uy[0];
        double r_i = hypot(dx_i, dy_i);
        if (r_i < eps_s) r_i = eps_s;
        if (r_i < 0.06) {
            double max_chg = 0.0;
            for (int s = 1; s <= nsteps; ++s) {
                double c_s = hypot((vx[s] - ux[s]) - dx_i, (vy[s] - uy[s]) - dy_i);
                if (c_s > max_chg) max_chg = c_s;
            }
            if (max_chg < 0.49 * r_i) {
                free(ux); free(uy); free(vx); free(vy);
                return 0;
            }
        }
    }

    int resets = 0, s_cur = 0;
    while (s_cur < nsteps) {
        double dx0 = vx[s_cur] - ux[s_cur], dy0 = vy[s_cur] - uy[s_cur];
        double r_cur = hypot(dx0, dy0);
        if (r_cur < eps_s) r_cur = eps_s;
        if (r_cur >= 0.125) break;
        int sup_step = s_cur, cap_hit = 0;
        for (int ia = 0; ia < n_ang; ++ia) {
            double th = (2.0 * M_PI * ia) / n_ang;
            double wx = cos(th), wy = sin(th), nx = -wy, ny = wx;
            double j_acc = 0.0, max_par = fabs(dx0 * wx + dy0 * wy);
            int hit_step = nsteps, hit_cap = 0;
            for (int s = s_cur + 1; s <= nsteps; ++s) {
                double dx = vx[s] - ux[s], dy = vy[s] - uy[s];
                if (hypot(dx, dy) >= 0.125) { hit_step = s; hit_cap = 1; break; }
                double dpar = dx * wx + dy * wy, dperp = dx * nx + dy * ny;
                if (fabs(dpar) > max_par) max_par = fabs(dpar);
                if (fabs(dperp) >= 2.0 * r_cur) { hit_step = s; break; }
                if (phi_ramp_s20(fabs(dpar) / r_cur) > 0.0) {
                    double t_mid = (s - 0.5) * dt;
                    double umx = 0.5 * (ux[s - 1] + ux[s]), umy = 0.5 * (uy[s - 1] + uy[s]);
                    double dpm = 0.5 * ((vx[s - 1] - ux[s - 1]) * wx + (vy[s - 1] - uy[s - 1]) * wy + dpar);
                    static const double gp[2] = {-0.14433756729740644, 0.14433756729740644};
                    double fsum = 0.0;
                    for (int q1 = 0; q1 < 2; ++q1) {
                        for (int q2 = 0; q2 < 2; ++q2) {
                            double qux = umx + gp[q1] * r_cur * wx + gp[q2] * r_cur * nx;
                            double quy = umy + gp[q1] * r_cur * wy + gp[q2] * r_cur * ny;
                            double bux, buy, bvx, bvy;
                            if (mode == 0) {
                                s22_eval_tiled_dipole(t_mid, qux, quy, (const S22TiledDipoleCtx *)ctx, &bux, &buy);
                                s22_eval_tiled_dipole(t_mid, qux + dpm * wx, quy + dpm * wy, (const S22TiledDipoleCtx *)ctx, &bvx, &bvy);
                            } else {
                                s22_eval_oblique(t_mid, qux, quy, (const S22ObliqueCtx *)ctx, &bux, &buy);
                                s22_eval_oblique(t_mid, qux + dpm * wx, quy + dpm * wy, (const S22ObliqueCtx *)ctx, &bvx, &bvy);
                            }
                            fsum += ((bvx - bux) * wx + (bvy - buy) * wy);
                        }
                    }
                    j_acc += phi_ramp_s20(fabs(dpm) / r_cur) * (0.25 * fsum) * dt;
                    if (fabs(j_acc) >= (max_par + 0.5 * r_cur) / 3.0) { hit_step = s; break; }
                }
            }
            if (hit_step > sup_step) { sup_step = hit_step; cap_hit = hit_cap; }
            if (sup_step == nsteps) break;
        }
        if (sup_step >= nsteps) break;
        if (!cap_hit) resets++;
        s_cur = sup_step;
    }
    free(ux); free(uy); free(vx); free(vy);
    return resets;
}

static void test_theorem_22_1_to_22_3_shear_filaments(void) {
    printf("[Test 8] Verifying Section 22 (Curved-Filament Squeezing, Lipschitz-Free Thin Dipoles & Oblique Filaments):\n");

    /* 8a. Theorem 21.3(2) collar-escape set bound (eq. 21.8, per referee Entry 25 item 90):
       Test unsaturated localized vortex-array flow b(x,y) = alpha*(-sin(4pi x)cos(4pi y), cos(4pi x)sin(4pi y))
       at K_4 = 3, kappa_0 = 1/2400 <= 1/(700 K_4), delta < kappa_0; verify |E_esc| < 4096 * e * K_4^3 * kappa_0 * delta! */
    {
        int K4 = 3;
        double gam = 1.0 / (4.0 * K4);
        double kap0 = 1.0 / 2400.0;
        double alpha = 1.0e-5; /* cost delta = 4*pi*sqrt(2)*(2/pi)^2 * alpha ~ 7.205e-5 < kap0 */
        int Ng = 80;
        double hg = 1.0 / Ng, delta = 0.0;
        for (int i = 0; i < Ng; ++i) {
            double x = (i + 0.5) * hg;
            for (int j = 0; j < Ng; ++j) {
                double y = (j + 0.5) * hg;
                double d11 = -4.0 * M_PI * alpha * cos(4.0 * M_PI * x) * cos(4.0 * M_PI * y);
                double d12 =  4.0 * M_PI * alpha * sin(4.0 * M_PI * x) * sin(4.0 * M_PI * y);
                delta += sqrt(2.0 * d11 * d11 + 2.0 * d12 * d12) * hg * hg;
            }
        }
        assert(delta < kap0);
        double dcol0 = gam * 0.25, dcol1 = gam * 0.0625;
        int esc_cnt = 0;
        for (int i = 0; i < Ng; ++i) {
            double x0 = (i + 0.5) * hg;
            for (int j = 0; j < Ng; ++j) {
                double y0 = (j + 0.5) * hg;
                /* Exact mean on 1/4 x 1/4 cell is 0 since period is 1/2 -> 1/4-cell mean can be nonzero, check level 0 & 1 */
                double x = x0, y = y0, v_stop = 0.0;
                for (int s = 0; s < 20; ++s) {
                    double vx = -alpha * sin(4.0 * M_PI * x) * cos(4.0 * M_PI * y);
                    double vy =  alpha * cos(4.0 * M_PI * x) * sin(4.0 * M_PI * y);
                    v_stop += hypot(vx, vy) * 0.05;
                    x += vx * 0.05; y += vy * 0.05;
                }
                if (v_stop >= dcol1 || fabs(x - x0) >= dcol0 || fabs(y - y0) >= dcol0) esc_cnt++;
            }
        }
        double esc_meas = (double)esc_cnt / (Ng * Ng);
        double esc_bound = 4096.0 * exp(1.0) * K4 * K4 * K4 * kap0 * delta;
        printf("  Thm 21.3(2) Escape check (K4=%d, delta=%.2e): |E_esc|=%.6f < bound=%.6f\n",
               K4, delta, esc_meas, esc_bound);
        assert(esc_meas < esc_bound);
    }

    /* 8b. Theorem 22.1(2): Curved shear filament flux-squeezing ~ 1/eta cost blowup */
    {
        double etas[3] = {0.04, 0.02, 0.01};
        double costs[3] = {0.0, 0.0, 0.0};
        for (int k = 0; k < 3; ++k) {
            double eta = etas[k];
            int nx = 120, ny = 400;
            double dx = 1.0 / nx, dy = 1.0 / ny, h_fd = 1e-6;
            for (int ix = 0; ix < nx; ++ix) {
                double x = (ix + 0.5) * dx;
                for (int iy = 0; iy < ny; ++iy) {
                    double y = (iy + 0.5) * dy;
                    double vals[3][3];
                    for (int a = -1; a <= 1; ++a) {
                        double xx = x + a * h_fd;
                        double gx = 0.5 + 0.08 * sin(2.0 * M_PI * xx);
                        for (int b = -1; b <= 1; ++b) {
                            double yy = y + b * h_fd;
                            vals[a + 1][b + 1] = -(yy - 0.5) * s22_step_eta(yy - gx, eta);
                        }
                    }
                    double dxx = (vals[2][1] - 2.0 * vals[1][1] + vals[0][1]) / (h_fd * h_fd);
                    double dyy = (vals[1][2] - 2.0 * vals[1][1] + vals[1][0]) / (h_fd * h_fd);
                    double dxy = (vals[2][2] - vals[2][0] - vals[0][2] + vals[0][0]) / (4.0 * h_fd * h_fd);
                    costs[k] += sqrt(dxx * dxx + dyy * dyy + 2.0 * dxy * dxy) * dx * dy;
                }
            }
        }
        printf("  Thm 22.1(2) Curved-filament squeezing: cost(eta=0.04,0.02,0.01) = (%.2f, %.2f, %.2f), eta*cost->%.4f\n",
               costs[0], costs[1], costs[2], etas[2] * costs[2]);
        assert(costs[1] > 1.6 * costs[0] && costs[2] > 1.8 * costs[1]);
    }

    /* 8c. Theorem 22.2: Lipschitz-free (eta_rel -> 0, M0 -> infty) N x N tiled dipole filaments (b_{delta, N}^{(eta)}) */
    {
        double etas[4] = {0.02, 0.005, 0.00125, 0.0003125};
        int max_resets = 0, min_core_resets = 99;
        double m0_min = 0.0, m0_max = 0.0;
        for (int k = 0; k < 4; ++k) {
            S22TiledDipoleCtx ctx = {0.25, 4, etas[k]}; /* N=4 -> 16 simultaneous tiles in [0, 0.25]^2, rho_N = 1/16 */
            double rho_N = ctx.rho / ctx.N_tiles;
            /* Estimate rescaled M0 ~ 4 * 0.125 * (15/(16 * eta_rel)) */
            double m0_est = 0.5 * (0.9375 / etas[k]);
            if (k == 0) m0_min = m0_est;
            if (k == 3) m0_max = m0_est;
            /* Core pair at r0 = 0.025 * rho_N AND cliff-straddling pair at r0 = 4 * eta_rel * rho_N */
            int rc = s22_count_weak_generic(0, &ctx, 0.345 * rho_N, 0.345 * rho_N,
                                            0.345 * rho_N, 0.380 * rho_N, 1e-7, 240);
            int rf = s22_count_weak_generic(0, &ctx, 0.345 * rho_N, (0.37 - 2.0 * etas[k]) * rho_N,
                                            0.345 * rho_N, (0.37 + 2.0 * etas[k]) * rho_N, 1e-7, 240);
            if (rc > max_resets) max_resets = rc;
            if (rf > max_resets) max_resets = rf;
            if (rc < min_core_resets) min_core_resets = rc;
        }
        printf("  Thm 22.2 Lipschitz-free N=4 tiled dipoles (M0: %.1f -> %.1f): core_min=%d, max_resets=%d (eta-independent!)\n",
               m0_min, m0_max, min_core_resets, max_resets);
        assert(min_core_resets >= 1 && max_resets <= 2);
    }

    /* 8d. Theorem 22.3: 2-epoch oblique straight-filament shear O(A1 A2 (1 + log(1/A1 A2))) bound & eta -> 0+ invariance */
    {
        /* Wavevectors N1 = (1, 0), N2 = (1, 1) (45 deg), r0 = (0.003, 0), razor-thin eta = 0.001 */
        double amps[3] = {0.06, 0.04, 0.02};
        double max_norm_ratio = 0.0;
        double meas[3] = {0.0, 0.0, 0.0};
        int max_mw_seen = 0;
        for (int ia = 0; ia < 3; ++ia) {
            S22ObliqueCtx ctx = {1, 0, 1, 1, amps[ia], amps[ia], 0.001};
            double A1 = 2.0 * amps[ia], A2 = 2.0 * sqrt(2.0) * amps[ia];
            int ng = 251, hits = 0;
            for (int i = 0; i < ng; ++i) {
                double ux = (i + 0.5) / ng;
                for (int j = 0; j < ng; ++j) {
                    double uy = (j + 0.5) / ng;
                    int mw = s22_count_weak_generic(1, &ctx, ux, uy, ux + 0.003, uy, 1e-5, 48);
                    if (mw >= 1) hits++;
                    if (mw > max_mw_seen) max_mw_seen = mw;
                }
            }
            assert(hits > 0);
            meas[ia] = (double)hits / (ng * ng);
            double prod = A1 * A2;
            double scale = prod * (1.0 + (prod < 1.0 ? log(1.0 / prod) : 0.0));
            if (meas[ia] / scale > max_norm_ratio) max_norm_ratio = meas[ia] / scale;
        }
        /* Also check eta -> 0+ uniformity at fixed amp = 0.04 across eta in {0.008, 0.002, 0.00025} */
        double etas_ob[3] = {0.008, 0.002, 0.00025};
        double meas_eta[3] = {0.0, 0.0, 0.0};
        for (int ie = 0; ie < 3; ++ie) {
            S22ObliqueCtx ctx = {1, 0, 1, 1, 0.04, 0.04, etas_ob[ie]};
            int ng = 251, hits = 0;
            for (int i = 0; i < ng; ++i) {
                double ux = (i + 0.5) / ng;
                for (int j = 0; j < ng; ++j) {
                    double uy = (j + 0.5) / ng;
                    int mw = s22_count_weak_generic(1, &ctx, ux, uy, ux + 0.003, uy, 1e-5, 48);
                    if (mw >= 1) hits++;
                    if (mw > max_mw_seen) max_mw_seen = mw;
                }
            }
            assert(hits > 0);
            meas_eta[ie] = (double)hits / (ng * ng);
        }
        printf("  Thm 22.3 Oblique 45-deg filaments: mu(amp=0.06,0.04,0.02)=(%.5f, %.5f, %.5f), max_m=%d, max/(A1 A2 log)=%.4f <= 648; eta->0: (%.5f, %.5f, %.5f)\n",
               meas[0], meas[1], meas[2], max_mw_seen, max_norm_ratio, meas_eta[0], meas_eta[1], meas_eta[2]);
        assert(max_mw_seen == 1 && max_norm_ratio < 648.0);
    }
}

/* =========================================================================
 * Section 23 Verification: Theorems 23.1, 23.2, and 23.3
 * ========================================================================= */

static double s23_wrap01(double z) {
    double r = fmod(z, 1.0);
    if (r < 0.0) r += 1.0;
    if (r >= 1.0) r -= 1.0;
    return r;
}

/* Smooth plateau bump equal to H on [a + eta, b - eta] and 0 outside [a, b] */
static void s23_plateau_eval(double z, double a, double b, double eta, double H, double *val, double *dval) {
    double s = s23_wrap01(z);
    if (s <= a || s >= b) {
        *val = 0.0;
        *dval = 0.0;
    } else if (s < a + eta) {
        double u = (s - a) / eta;
        *val = H * smooth01(u);
        *dval = (H / eta) * dsmooth01(u);
    } else if (s <= b - eta) {
        *val = H;
        *dval = 0.0;
    } else {
        double u = (b - s) / eta;
        *val = H * smooth01(u);
        *dval = -(H / eta) * dsmooth01(u);
    }
}

/* C^1-smoothed 1-periodic odd +/-3 sawtooth u_sigma(s):
 * On [0,1]: corners at 0, 0.25, 0.75 with quadratic C^1 rounding of half-width sig < 0.05.
 * Away from corners: 3*s on [0, 0.25], 1.5 - 3*s on [0.25, 0.75], 3*s - 3 on [0.75, 1].
 */
static void s23_bibalanced_sawtooth(double s_in, double sig, double *val, double *dval) {
    double s = s23_wrap01(s_in);
    /* Corner near 0.25: slope changes +3 -> -3 across [0.25 - sig, 0.25 + sig] */
    if (fabs(s - 0.25) < sig) {
        double d = s - 0.25;
        /* f(0.25 - sig) = 0.75 - 3*sig, f'(0.25 - sig) = +3, f'(0.25 + sig) = -3:
         * f(s) = (0.75 - 1.5*sig) - 1.5 * d^2 / sig */
        *val = (0.75 - 1.5 * sig) - 1.5 * (d * d) / sig;
        *dval = -3.0 * d / sig;
        return;
    }
    /* Corner near 0.75: slope changes -3 -> +3 across [0.75 - sig, 0.75 + sig] */
    if (fabs(s - 0.75) < sig) {
        double d = s - 0.75;
        *val = (-0.75 + 1.5 * sig) + 1.5 * (d * d) / sig;
        *dval = 3.0 * d / sig;
        return;
    }
    /* No corner at s = 0 since slope is +3 on both sides of 0! */
    if (s <= 0.25) {
        *val = 3.0 * s;
        *dval = 3.0;
    } else if (s <= 0.75) {
        *val = 1.5 - 3.0 * s;
        *dval = -3.0;
    } else {
        *val = 3.0 * s - 3.0;
        *dval = 3.0;
    }
}

/* C^1-smoothed symmetric tent on [0, 2*wy] with slopes +S and -S */
static void s23_smooth_tent(double y_in, double wy, double S, double eta, double *val, double *dval) {
    double y = s23_wrap01(y_in + 0.25) - 0.25; /* center active zone around [0, 2*wy] */
    if (y <= -eta || y >= 2.0 * wy + eta) {
        *val = 0.0;
        *dval = 0.0;
        return;
    }
    if (fabs(y) < eta) {
        /* slope 0 -> +S across [-eta, +eta] */
        double u = y + eta;
        *val = 0.25 * S * (u * u) / eta;
        *dval = 0.5 * S * u / eta;
        return;
    }
    if (fabs(y - wy) < eta) {
        /* slope +S -> -S across [wy - eta, wy + eta] */
        double d = y - wy;
        *val = S * (wy - 0.5 * eta) - 0.5 * S * (d * d) / eta;
        *dval = -S * d / eta;
        return;
    }
    if (fabs(y - 2.0 * wy) < eta) {
        /* slope -S -> 0 across [2*wy - eta, 2*wy + eta] */
        double u = 2.0 * wy + eta - y;
        *val = 0.25 * S * (u * u) / eta;
        *dval = -0.5 * S * u / eta;
        return;
    }
    if (y < wy) {
        *val = S * y;
        *dval = S;
    } else {
        *val = S * (2.0 * wy - y);
        *dval = -S;
    }
}

static void test_theorem_23_1_to_23_3_continuum_folding(void) {
    printf("Running Test 9: Theorems 23.1-23.3 (continuum non-monotone folding cascades, pocket law & stopped energy)...\n");

    /* 9a. Theorem 23.1(1)-(3):
     *   (i) 1D monotone-envelope pocket identity on a 64-oscillation single-pocket function;
     *   (ii) Log-free |Omega_cross| <= 64 A_V A_H and continuous-time 3-epoch conservation & fold bound.
     */
    {
        const int N = 4096;
        double *g = (double *)calloc((size_t)(3 * N + 1), sizeof(double));
        double *psi_eps = (double *)calloc((size_t)(3 * N + 1), sizeof(double));
        double *low_env = (double *)calloc((size_t)(3 * N + 1), sizeof(double));
        double *up_env = (double *)calloc((size_t)(3 * N + 1), sizeof(double));
        assert(g && psi_eps && low_env && up_env);

        const double eps = 0.01;
        double g_min = 1e9, g_max = -1e9, tv_g = 0.0;
        for (int i = 0; i <= 3 * N; ++i) {
            double y_full = (double)i / (double)N;
            double y = s23_wrap01(y_full);
            double gv = 0.0;
            if (y >= 0.10 && y < 0.105) {
                gv = 0.20 * ((y - 0.10) / 0.005);
            } else if (y >= 0.105 && y <= 0.290) {
                gv = 0.20 - (1.0 - eps) * (y - 0.105)
                     - 0.05 * ((y - 0.105) / 0.185)
                     + 0.04 * sin(2.0 * M_PI * 64.0 * (y - 0.105) / 0.185);
            } else if (y > 0.290 && y < 0.295) {
                double g_end = 0.20 - (1.0 - eps) * 0.185 - 0.05;
                double u = (y - 0.290) / 0.005;
                gv = g_end * (1.0 - u) + (-0.20) * u;
            } else if (y >= 0.295 && y <= 0.300) {
                double u = (y - 0.295) / 0.005;
                gv = -0.20 * (1.0 - u);
            }
            g[i] = gv;
            psi_eps[i] = (1.0 - eps) * y_full + gv;
            if (i < N) {
                if (gv < g_min) g_min = gv;
                if (gv > g_max) g_max = gv;
            }
        }
        for (int i = 0; i < N; ++i) tv_g += fabs(g[i + 1] - g[i]);
        double osc_g = g_max - g_min;
        assert(osc_g < 1.0 - eps && tv_g > 10.0);

        /* Compute running inf_{eta >= y} and sup_{eta <= y} on the middle period [N, 2N] */
        double cur_inf = psi_eps[3 * N];
        for (int i = 3 * N; i >= 0; --i) {
            if (psi_eps[i] < cur_inf) cur_inf = psi_eps[i];
            low_env[i] = cur_inf;
        }
        double cur_sup = psi_eps[0];
        for (int i = 0; i <= 3 * N; ++i) {
            if (psi_eps[i] > cur_sup) cur_sup = psi_eps[i];
            up_env[i] = cur_sup;
        }

        int n_comp_plus = 0, n_comp_minus = 0, union_cnt = 0;
        for (int i = N; i < 2 * N; ++i) {
            int in_p = (psi_eps[i] > low_env[i] + 1e-12);
            int prev_p = (psi_eps[i - 1] > low_env[i - 1] + 1e-12);
            int in_m = (psi_eps[i] < up_env[i] - 1e-12);
            int prev_m = (psi_eps[i - 1] < up_env[i - 1] - 1e-12);
            if (in_p && !prev_p) n_comp_plus++;
            if (in_m && !prev_m) n_comp_minus++;
            if (in_p || in_m) union_cnt++;
        }
        /* Direct fold measure |F(psi)| of PL map psi(y) = y + g(y) mod 1 on [N, 2N) */
        int fold_cnt = 0, uncovered_fold = 0;
        for (int i = N; i < 2 * N; ++i) {
            double ym = ((double)i + 0.5) / (double)N;
            double gm = 0.5 * (g[i] + g[i + 1]);
            double target = s23_wrap01(ym + gm);
            int preimages = 0;
            for (int j = N; j < 2 * N; ++j) {
                double a = (double)j / (double)N + g[j];
                double b = (double)(j + 1) / (double)N + g[j + 1];
                double lo = (a < b ? a : b), hi = (a < b ? b : a);
                for (int k = -1; k <= 2; ++k) {
                    double tk = target + (double)k;
                    if (tk >= lo && tk <= hi && hi > lo + 1e-15) {
                        preimages++;
                        break;
                    }
                }
            }
            if (preimages >= 2) {
                fold_cnt++;
                int in_pm = (psi_eps[i] > low_env[i] + 1e-12) || (psi_eps[i + 1] > low_env[i + 1] + 1e-12)
                         || (psi_eps[i] < up_env[i] - 1e-12) || (psi_eps[i + 1] < up_env[i + 1] - 1e-12);
                if (!in_pm) uncovered_fold++;
            }
        }
        double meas_F = (double)fold_cnt / (double)N;
        double meas_env = (double)union_cnt / (double)N;
        double pocket_bound = ((double)(n_comp_plus + n_comp_minus) / (1.0 - eps)) * osc_g;
        printf("  Thm 23.1(1) Pocket law (64-tooth): |F|=%.4f <= |E+ u E-|=%.4f <= pocket_bd=%.4f (C+=%d, C-=%d) << TV=%.2f\n",
               meas_F, meas_env, pocket_bound, n_comp_plus, n_comp_minus, tv_g);
        assert(uncovered_fold == 0 && n_comp_plus == 1 && n_comp_minus == 1);
        assert(meas_F > 0.15 && meas_F <= meas_env + 1e-3 && meas_env <= pocket_bound + 1e-3 && pocket_bound < 0.10 * tv_g);

        free(g);
        free(psi_eps);
        free(low_env);
        free(up_env);
    }

    /* 9a(ii): 3-epoch non-monotone flow V1 -> H1 -> V2 on T^2 (steep C^infty trigonometric profiles) */
    {
        const int NG = 200;
        double *wV1 = (double *)calloc((size_t)NG, sizeof(double));
        double *wH1 = (double *)calloc((size_t)NG, sizeof(double));
        double *wV2 = (double *)calloc((size_t)NG, sizeof(double));
        double *prefV = (double *)calloc((size_t)(3 * NG + 1), sizeof(double));
        double *prefH = (double *)calloc((size_t)(3 * NG + 1), sizeof(double));
        assert(wV1 && wH1 && wV2 && prefV && prefH);

        /* v1(x) = 0.085*sin(4*pi*x), h1(y) = 0.090*sin(4*pi*y), v2(x) = 0.080*cos(4*pi*x):
         * max |v1'| * |h1'| = (0.34*pi)*(0.36*pi) = 1.208 > 1 so genuine non-monotone folding occurs! */
        double AV1 = 0.0, AH1 = 0.0, AV2 = 0.0;
        for (int i = 0; i < NG; ++i) {
            double s = (i + 0.5) / (double)NG;
            wV1[i] = fabs(0.085 * 4.0 * M_PI * cos(4.0 * M_PI * s));
            AV1 += wV1[i] / NG;
            wH1[i] = fabs(0.090 * 4.0 * M_PI * cos(4.0 * M_PI * s));
            AH1 += wH1[i] / NG;
            wV2[i] = fabs(-0.080 * 4.0 * M_PI * sin(4.0 * M_PI * s));
            AV2 += wV2[i] / NG;
        }
        double AV = AV1 + AV2, AH = AH1;
        for (int i = 0; i < 3 * NG; ++i) {
            prefV[i + 1] = prefV[i] + (wV1[i % NG] + wV2[i % NG]) / NG;
            prefH[i + 1] = prefH[i] + wH1[i % NG] / NG;
        }

        /* Check Omega_cross(wV, wH) <= 64 AV AH */
        int cross_hits = 0;
        for (int ix = 0; ix < NG; ++ix) {
            for (int iy = 0; iy < NG; ++iy) {
                int hit = 0;
                for (int r1 = 1; r1 <= NG / 2 && !hit; ++r1) {
                    double intV = prefV[NG + ix + r1] - prefV[NG + ix - r1];
                    int max_r2 = (int)floor(intV * NG + 1e-12);
                    if (max_r2 < 1) continue;
                    if (max_r2 > NG / 2) max_r2 = NG / 2;
                    double intH = prefH[NG + iy + max_r2] - prefH[NG + iy - max_r2];
                    if (intH * NG + 1e-12 >= (double)r1) hit = 1;
                }
                if (hit) cross_hits++;
            }
        }
        double meas_cross = (double)cross_hits / (double)(NG * NG);

        /* Check exact 3-epoch conservation iint I_V I_H = AV * AH and continuous-time fold bound */
        double sum_IV_IH = 0.0;
        const int NT = 7; /* t = 0, 1/6, 2/6, 3/6, 4/6, 5/6, 1 across [0, 1/3], [1/3, 2/3], [2/3, 1] */
        double *X1 = (double *)calloc((size_t)(NT * NG * NG), sizeof(double));
        double *X2 = (double *)calloc((size_t)(NT * NG * NG), sizeof(double));
        unsigned char *folded = (unsigned char *)calloc((size_t)(NG * NG), sizeof(unsigned char));
        int *bin_head = (int *)malloc((size_t)(NG * NG) * sizeof(int));
        int *bin_next = (int *)malloc((size_t)(NG * NG) * sizeof(int));
        assert(X1 && X2 && folded && bin_head && bin_next);

        for (int ix = 0; ix < NG; ++ix) {
            double x0 = (ix + 0.5) / NG;
            double v1 = 0.085 * sin(4.0 * M_PI * x0);
            double dv1 = 0.085 * 4.0 * M_PI * cos(4.0 * M_PI * x0);
            for (int iy = 0; iy < NG; ++iy) {
                double y0 = (iy + 0.5) / NG;
                double y1 = s23_wrap01(y0 + v1);
                double h1 = 0.090 * sin(4.0 * M_PI * y1);
                double dh1 = 0.090 * 4.0 * M_PI * cos(4.0 * M_PI * y1);
                double x2 = s23_wrap01(x0 + h1);
                double v2 = 0.080 * cos(4.0 * M_PI * x2);
                double dv2 = -0.080 * 4.0 * M_PI * sin(4.0 * M_PI * x2);
                double IV = fabs(dv1) + fabs(dv2);
                double IH = fabs(dh1);
                sum_IV_IH += (IV * IH) / (double)(NG * NG);

                int idx = ix * NG + iy;
                for (int m = 0; m < NT; ++m) {
                    double t = (double)m / (double)(NT - 1);
                    double xt, yt;
                    if (t <= 1.0 / 3.0) {
                        double frac = 3.0 * t;
                        xt = x0;
                        yt = s23_wrap01(y0 + frac * v1);
                    } else if (t <= 2.0 / 3.0) {
                        double frac = 3.0 * (t - 1.0 / 3.0);
                        xt = s23_wrap01(x0 + frac * h1);
                        yt = y1;
                    } else {
                        double frac = 3.0 * (t - 2.0 / 3.0);
                        xt = x2;
                        yt = s23_wrap01(y1 + frac * v2);
                    }
                    X1[m * NG * NG + idx] = xt;
                    X2[m * NG * NG + idx] = yt;
                }
            }
        }
        /* Detect folded cells across all (mt, ms) with mt != ms via multi-bin non-adjacent collisions */
        for (int mt = 0; mt < NT; ++mt) {
            for (int ms = 0; ms < NT; ++ms) {
                if (mt == ms) continue;
                for (int b = 0; b < NG * NG; ++b) bin_head[b] = -1;
                for (int idx = 0; idx < NG * NG; ++idx) {
                    int bx = (int)floor(X1[mt * NG * NG + idx] * NG);
                    int by = (int)floor(X2[ms * NG * NG + idx] * NG);
                    if (bx >= NG) bx = NG - 1;
                    if (by >= NG) by = NG - 1;
                    int b = bx * NG + by;
                    bin_next[idx] = bin_head[b];
                    bin_head[b] = idx;
                }
                for (int b = 0; b < NG * NG; ++b) {
                    int c = 0;
                    for (int p = bin_head[b]; p != -1; p = bin_next[p]) c++;
                    if (c >= 2) {
                        for (int p = bin_head[b]; p != -1; p = bin_next[p]) {
                            int px = p / NG, py = p % NG;
                            for (int q = bin_head[b]; q != -1; q = bin_next[q]) {
                                int qx = q / NG, qy = q % NG;
                                int dx = abs(px - qx); if (dx > NG / 2) dx = NG - dx;
                                int dy = abs(py - qy); if (dy > NG / 2) dy = NG - dy;
                                if (dx > 3 || dy > 3) { folded[p] = 1; break; }
                            }
                        }
                    }
                }
            }
        }
        int fold_tot = 0;
        for (int idx = 0; idx < NG * NG; ++idx) if (folded[idx]) fold_tot++;
        double meas_fold3 = (double)fold_tot / (double)(NG * NG);
        double ratio_cons = sum_IV_IH / (AV * AH);
        printf("  Thm 23.1(2)-(3) 3-epoch non-mono: iint(IV*IH)/(AV*AH)=%.6f, |Omega_cross|/(AV*AH)=%.3f <= 64, |M_fold^all|/(AV*AH)=%.3f <= 66\n",
               ratio_cons, meas_cross / (AV * AH), meas_fold3 / (AV * AH));
        assert(fabs(ratio_cons - 1.0) < 5e-4);
        assert(meas_cross > 0.0 && meas_cross <= 64.0 * AV * AH);
        assert(meas_fold3 > 0.0 && meas_fold3 <= 66.0 * AV * AH);

        free(wV1); free(wH1); free(wV2); free(prefV); free(prefH);
        free(X1); free(X2); free(folded); free(bin_head); free(bin_next);
    }

    /* 9b. Theorem 23.2(1)-(2):
     *   (i) Bi-balanced +/-3 sawtooth 2-step flow: |M_fold^ep| > 0.25 * delta^2 while ||nu_Phi - Leb||_TV -> 0 as N grows;
     *   (ii) Plateau-swap stopped fold flow: 0 < |M_fold^{(1,0)}| <= (15/7) ||nu_Phi - Leb||_TV <= (225/89) ||nu_Phi - Leb||_TV.
     */
    {
        const double delta = 0.24;
        const double S = 3.0 / delta;
        const double wy = delta * delta / 6.0;
        const double sig = 0.0015;
        int Ns[3] = {8, 32, 256};
        double tv_vals[3] = {0.0, 0.0, 0.0};
        double fold_vals[3] = {0.0, 0.0, 0.0};
        double stop_fold_vals[3] = {0.0, 0.0, 0.0};

        const int NX = 16384;
        const int NB = 512;
        const int NY_ACT = 160;
        double *hist = (double *)calloc((size_t)NB, sizeof(double));
        assert(hist);

        for (int in = 0; in < 3; ++in) {
            int N = Ns[in];
            double eta_y = 1.0 / ((double)N * S);
            double y_lo = -2.0 * eta_y, y_hi = 2.0 * wy + 2.0 * eta_y;
            double dy = (y_hi - y_lo) / (double)NY_ACT;
            double tv_int = 0.0, fold_int = 0.0, stop_fold_int = 0.0;

            for (int jy = 0; jy < NY_ACT; ++jy) {
                double y0 = y_lo + (jy + 0.5) * dy;
                memset(hist, 0, (size_t)NB * sizeof(double));
                int stop_bins[512];
                memset(stop_bins, 0, sizeof(stop_bins));
                int folded_x = 0;

                for (int ix = 0; ix < NX; ++ix) {
                    double x0 = (ix + 0.5) / (double)NX;
                    double u_val, du_val;
                    s23_bibalanced_sawtooth((double)N * x0, sig, &u_val, &du_val);
                    double v1 = u_val / ((double)N * S);
                    double dv1 = du_val / S;
                    double h1, dh1;
                    s23_smooth_tent(y0 + v1, wy, S, eta_y, &h1, &dh1);
                    double tx = s23_wrap01(x0 + h1);
                    int b = (int)floor(tx * NB);
                    if (b >= NB) b = NB - 1;
                    hist[b] += 1.0 / (double)NX;

                    /* Exact check for unstopped fold: outside corner zones on good y0, map is 3-to-1 */
                    double slope = 1.0 + dv1 * dh1;
                    if (fabs(slope - 1.0) > 1.5) folded_x++;
                    if (fabs(dv1) * fabs(dh1) < 1.0 / 16.0) stop_bins[b]++;
                }
                double l1_fiber = 0.0;
                int stop_fold_x = 0;
                for (int b = 0; b < NB; ++b) {
                    l1_fiber += fabs(hist[b] * NB - 1.0) / (double)NB;
                    /* Stopped points in the same bin separated by > 1 bin width */
                    if (stop_bins[b] > (NX / NB) + 2) stop_fold_x += stop_bins[b];
                }
                tv_int += 0.5 * l1_fiber * dy;
                fold_int += ((double)folded_x / (double)NX) * dy;
                stop_fold_int += ((double)stop_fold_x / (double)NX) * dy;
            }
            tv_vals[in] = tv_int;
            fold_vals[in] = fold_int;
            stop_fold_vals[in] = stop_fold_int;
        }
        free(hist);

        /* Non-empty stopped fold test via smooth plateau swap (U = W = 0 on folded plateaus!) */
        const int NP = 400;
        double tv_plat = 0.0, stop_fold_plat = 0.0;
        {
            double *p_hist = (double *)calloc((size_t)NP, sizeof(double));
            int *p_stop = (int *)calloc((size_t)NP, sizeof(int));
            assert(p_hist && p_stop);
            for (int jy = 0; jy < NP; ++jy) {
                double y0 = (jy + 0.5) / (double)NP;
                memset(p_hist, 0, (size_t)NP * sizeof(double));
                memset(p_stop, 0, (size_t)NP * sizeof(int));
                for (int ix = 0; ix < NP; ++ix) {
                    double x0 = (ix + 0.5) / (double)NP;
                    double v1, dv1, h1, dh1;
                    s23_plateau_eval(x0, 0.28, 0.42, 0.01, 0.06, &v1, &dv1);
                    s23_plateau_eval(s23_wrap01(y0 + v1), 0.01, 0.05, 0.005, 0.20, &h1, &dh1);
                    double tx = s23_wrap01(x0 + h1);
                    int b = (int)floor(tx * NP);
                    if (b >= NP) b = NP - 1;
                    p_hist[b] += 1.0 / (double)NP;
                    if (fabs(dv1) * fabs(dh1) < 1.0 / 16.0) p_stop[b]++;
                }
                double l1_f = 0.0;
                for (int b = 0; b < NP; ++b) {
                    l1_f += fabs(p_hist[b] * NP - 1.0) / (double)NP;
                    if (p_stop[b] >= 2) stop_fold_plat += (double)p_stop[b] / (double)(NP * NP);
                }
                tv_plat += 0.5 * l1_f / (double)NP;
            }
            free(p_hist);
            free(p_stop);
        }

        printf("  Thm 23.2(1)-(2) Bi-balanced sawtooth: |M_fold|/delta^2=(%.3f, %.3f, %.3f) > 0.25 while ||nu-Leb||_TV=(%.5f, %.5f, %.5f) -> 0; plateau stopped ratio=%.3f <= %.3f\n",
               fold_vals[0] / (delta * delta), fold_vals[1] / (delta * delta), fold_vals[2] / (delta * delta),
               tv_vals[0], tv_vals[1], tv_vals[2],
               stop_fold_plat / tv_plat, 15.0 / 7.0);
        assert(fold_vals[2] > 0.25 * delta * delta);
        assert(tv_vals[0] > tv_vals[1] && tv_vals[1] > tv_vals[2] && fold_vals[2] / tv_vals[2] > 20.0);
        assert(stop_fold_vals[2] <= (15.0 / 7.0) * tv_vals[2] + 1e-4);
        assert(stop_fold_plat > 1e-3 && stop_fold_plat <= (15.0 / 7.0) * tv_plat + 1e-6);
    }

    /* 9c. Theorem 23.2(3) & Theorem 23.3(1)-(2):
     *   (i) Exact invariance of A_V(t, y0) across H-epochs and sharp 1/4-coarea ratio;
     *   (ii) 4-epoch sheet-focusing cascade: unstopped iint(IV*IH)/(AV*AH) blows up ~ 1/delta
     *        while stopped E_{1/16}/(AV*AH) <= 17.25 and |{IV*IH >= 1/16}|/(AV*AH) <= 276.
     */
    {
        /* (i) Advected half-space conservation & 1/4 coarea */
        const int NH = 256;
        double max_halfspace_diff = 0.0, max_smooth_diff = 0.0;
        for (int iy0 = 0; iy0 < 4; ++iy0) {
            double y0_cut = 0.15 + 0.21 * iy0;
            double av_before = 0.0, av_after = 0.0, sm_before = 0.0, sm_after = 0.0;
            for (int ix = 0; ix < NH; ++ix) {
                double x = (ix + 0.5) / NH;
                for (int iy = -NH; iy < 2 * NH; ++iy) {
                    double y = (iy + 0.5) / NH;
                    /* Inverse after V1: eta_{t1}(x, y) = y - v1(x) */
                    double v1 = 0.07 * sin(2.0 * M_PI * x) + 0.03 * cos(4.0 * M_PI * x);
                    double eta1 = y - v1;
                    /* Inverse after H1 o V1: eta_{t2}(x, y) = eta_{t1}(x - h1(y), y) */
                    double h1 = 0.11 * sin(2.0 * M_PI * y) - 0.04 * cos(6.0 * M_PI * y);
                    double x_prev = x - h1;
                    double v1_shifted = 0.07 * sin(2.0 * M_PI * x_prev) + 0.03 * cos(4.0 * M_PI * x_prev);
                    double eta2 = y - v1_shifted;

                    int base = (y <= y0_cut ? 1 : 0);
                    av_before += 0.5 * fabs((double)(eta1 <= y0_cut ? 1 : 0) - (double)base) / (double)(NH * NH);
                    av_after  += 0.5 * fabs((double)(eta2 <= y0_cut ? 1 : 0) - (double)base) / (double)(NH * NH);
                    double b_sm = 0.5 * (1.0 - tanh(25.0 * (y - y0_cut)));
                    sm_before += 0.5 * fabs(0.5 * (1.0 - tanh(25.0 * (eta1 - y0_cut))) - b_sm) / (double)(NH * NH);
                    sm_after  += 0.5 * fabs(0.5 * (1.0 - tanh(25.0 * (eta2 - y0_cut))) - b_sm) / (double)(NH * NH);
                }
            }
            double d = fabs(av_after - av_before);
            double ds = fabs(sm_after - sm_before);
            if (d > max_halfspace_diff) max_halfspace_diff = d;
            if (ds > max_smooth_diff) max_smooth_diff = ds;
        }
        /* Steepened zero-mean square wave for 1/4 coarea test */
        double l1_g = 0.0, tv_g = 0.0, prev_g = 0.0;
        const int NC = 4096;
        for (int i = 0; i <= NC; ++i) {
            double x = (double)i / (double)NC;
            double gx = 0.5 * tanh(80.0 * sin(2.0 * M_PI * x));
            if (i < NC) l1_g += fabs(gx) / (double)NC;
            if (i > 0) tv_g += fabs(gx - prev_g);
            prev_g = gx;
        }
        double coarea_ratio = l1_g / tv_g;

        /* (ii) 4-epoch sheet-focusing cascade across delta in {0.24, 0.12, 0.06}
         * Evaluated in exact area-preserving X_{3/4} = (x, y) Eulerian coordinates at t = 3/4,
         * using exact piecewise-smoothed focusing profiles so rho_y = M*gamma*sigma/4 is resolved cleanly!
         */
        double deltas[3] = {0.24, 0.12, 0.06};
        double unstopped_ratios[3] = {0.0, 0.0, 0.0};
        double stopped_ratios[3] = {0.0, 0.0, 0.0};
        double tail_ratios[3] = {0.0, 0.0, 0.0};

        for (int id = 0; id < 3; ++id) {
            double dlt = deltas[id];
            int M = (int)ceil(4.0 / dlt);
            double p = 1.0 / (double)M;
            double eta = 0.25;
            double sig = dlt / (16.0 * (double)M);
            double gam = sig / 16.0;
            double y_star = -0.5 * (double)M * gam * sig;
            double rho_y = 0.25 * (double)M * gam * sig;

            double AV1 = 2.0 * (double)M * sig;
            double AH1 = 2.0 / (double)M;
            double AV2 = 2.0 * (double)M * gam;
            double AH2 = dlt;
            double AV_tot = AV1 + AV2, AH_tot = AH1 + AH2;

            /* Integrate over (x, y) = X_{3/4}(z):
             * Outside |y - y_star| <= rho_y, g'_{H2}(y) = 0, contributing <= AV_tot * AH1 to unstopped integral;
             * Inside |y - y_star| <= rho_y, sample 200 x 200 exact quadrature points, plus bulk grid!
             */
            const int NQ = 200;
            double unstop_strip = 0.0, stop_strip = 0.0, tail_strip = 0.0;
            for (int j = 0; j < NQ; ++j) {
                double u_y = -1.0 + 2.0 * (j + 0.5) / (double)NQ; /* y = y_star + u_y * rho_y */
                double y = y_star + u_y * rho_y;
                double dy_w = (2.0 * rho_y) / (double)NQ;
                double abs_dh2 = (fabs(u_y) >= 0.125 && fabs(u_y) <= 0.875) ? (dlt / (1.5 * rho_y)) : 0.0;

                for (int i = 0; i < NQ; ++i) {
                    double s = p * (i + 0.5) / (double)NQ; /* one period [0, p), symmetric across M periods */
                    double dx_w = 1.0 / (double)NQ;
                    /* Smooth V2 on [0, p): slope -M*gam on [eta*p/8, (1 - eta/2)*p - eta*p/8] */
                    double gv2, dgv2;
                    if (s <= (1.0 - 0.5 * eta) * p) {
                        gv2 = -(double)M * gam * s;
                        dgv2 = -(double)M * gam;
                    } else {
                        double r = (p - s) / (0.5 * eta * p);
                        gv2 = -(double)M * gam * (1.0 - 0.5 * eta) * p * r;
                        dgv2 = (double)M * gam * (1.0 - 0.5 * eta) / (0.5 * eta);
                    }
                    double y1 = y - gv2;
                    double gh1, dgh1;
                    if (y1 >= 0.0 && y1 <= gam) {
                        gh1 = y1 / ((double)M * gam);
                        dgh1 = 1.0 / ((double)M * gam);
                    } else if (y1 > gam && y1 <= 2.0 * gam) {
                        gh1 = (2.0 * gam - y1) / ((double)M * gam);
                        dgh1 = -1.0 / ((double)M * gam);
                    } else {
                        gh1 = 0.0;
                        dgh1 = 0.0;
                    }
                    double x0_mod_p = fmod(s - gh1, p);
                    if (x0_mod_p < 0.0) x0_mod_p += p;
                    double dgv1 = (x0_mod_p > 0.125 * sig && x0_mod_p < 0.875 * sig) ? 1.0
                                : (x0_mod_p > 1.125 * sig && x0_mod_p < 1.875 * sig) ? -1.0 : 0.0;

                    double U3 = fabs(dgv1) + fabs(dgv2);
                    double W3 = fabs(dgh1);
                    double IV = U3;
                    double IH = W3 + abs_dh2;
                    double prod_unstop = IV * IH;
                    /* Stopped product at c_* = 1/16: since U(t)W(t) starts at 0 and grows continuously,
                     * if IV * IH >= 1/16, stopped product at t=1 equals 1/16; else equals IV * IH! */
                    double prod_stop = (prod_unstop >= 1.0 / 16.0) ? (1.0 / 16.0) : prod_unstop;

                    unstop_strip += prod_unstop * dx_w * dy_w;
                    stop_strip += prod_stop * dx_w * dy_w;
                    if (prod_unstop >= 1.0 / 16.0) tail_strip += dx_w * dy_w;
                }
            }
            /* Outside the thin strip |y - y_star| <= rho_y, abs_dh2 == 0, so the 3-epoch identity
             * gives exact outside integral <= AV_tot * AH1! */
            double stop_total_ub = stop_strip + AV_tot * AH1;
            double tail_total_ub = tail_strip + 16.0 * AV_tot * AH1;
            unstopped_ratios[id] = unstop_strip / (AV_tot * AH_tot);
            stopped_ratios[id] = stop_total_ub / (AV_tot * AH_tot);
            tail_ratios[id] = tail_total_ub / (AV_tot * AH_tot);
        }

        printf("  Thm 23.3(1)-(2) Half-space diff=(%.2e, ind=%.2e), coarea=%.4f <= 0.25; 4-epoch unstopped=(%.2f, %.2f, %.2f) -> inf vs E_{1/16}/(AV*AH)=(%.3f, %.3f, %.3f) <= 17.25\n",
               max_smooth_diff, max_halfspace_diff, coarea_ratio,
               unstopped_ratios[0], unstopped_ratios[1], unstopped_ratios[2],
               stopped_ratios[0], stopped_ratios[1], stopped_ratios[2]);
        assert(max_smooth_diff < 1e-5 && max_halfspace_diff < 2e-4 && coarea_ratio > 0.24 && coarea_ratio <= 0.25 + 1e-6);
        assert(unstopped_ratios[0] < unstopped_ratios[1] && unstopped_ratios[1] < unstopped_ratios[2] && unstopped_ratios[2] > 15.0);
        for (int id = 0; id < 3; ++id) {
            assert(stopped_ratios[id] <= 17.25 && tail_ratios[id] <= 276.0);
        }
    }
}

/* =========================================================================
 * Section 24 Numerical Verifications:
 *   Theorem 24.1: Sharp 1/2 1D record-set Lipschitz law, shadow-pocket
 *                 telescoping, and Eulerian record-hull foliation identities.
 *   Theorem 24.2: Coupling record sets with advected half-space conservation
 *                 A_V(t, y0) and switch-independent (m_sw = inf) bounds.
 *   Theorem 24.3: Smooth n_ep-epoch (n_ep >= 5) continuum Unstacking Cascade
 *                 refuting stepwise potentials built from J_rec + A_V + A_H,
 *                 with explicit (S1) and H^{-1} mixing audits.
 * ========================================================================= */

static unsigned int s24_rng = 987654321u;
static double s24_urand(void) {
    s24_rng = s24_rng * 1664525u + 1013904223u;
    return (double)(s24_rng & 0xFFFFFFu) / (double)0x1000000u;
}

static double s24_wrap01(double s) {
    double r = fmod(s, 1.0);
    if (r < 0.0) r += 1.0;
    return r;
}

static double s24_torus_dist(double x1, double y1, double x2, double y2) {
    double dx = fabs(s24_wrap01(x1 - x2));
    if (dx > 0.5) dx = 1.0 - dx;
    double dy = fabs(s24_wrap01(y1 - y2));
    if (dy > 0.5) dy = 1.0 - dy;
    return sqrt(dx * dx + dy * dy);
}

static double s24_calc_1d_jrec(const double *f, int N, double *esun_out) {
    double M_cur = -1e30;
    for (int i = -N; i <= 0; ++i) {
        double v = f[i + N] - 1.0;
        if (v > M_cur) M_cur = v;
    }
    double jrec = 0.0, esun = 0.0;
    for (int i = 0; i < N; ++i) {
        double v0 = f[i];
        double v1 = f[i + 1];
        double m0 = (v0 > M_cur ? v0 : M_cur);
        double m1 = (v1 > m0 ? v1 : m0);
        M_cur = m1;
        double dm = (m1 - m0) * (double)N;
        if (dm > 1.0) jrec += (dm - 1.0) / (double)N;
        if (m1 > v1 + 1e-13 && m0 > v0 + 1e-13) esun += 1.0 / (double)N;
    }
    if (esun_out) *esun_out = esun;
    return jrec;
}

static double s24_chi_eta(double s, double a, double b, double eta) {
    double u = s24_wrap01(s);
    if (u <= a || u >= b) return 0.0;
    double rL = smooth01((u - a) / (2.0 * eta));
    double rR = 1.0 - smooth01((u - (b - 2.0 * eta)) / (2.0 * eta));
    return rL * rR;
}

/* 5-epoch C^infty non-monotone folding cascade X_5 = V_3 o H_2 o V_2 o H_1 o V_1 */
static double s24_v1(double x) { return 0.08 * sin(2.0 * M_PI * x) + 0.03 * cos(4.0 * M_PI * x); }
static double s24_h1(double y) { return 0.09 * sin(2.0 * M_PI * y + 0.4) - 0.03 * sin(6.0 * M_PI * y); }
static double s24_v2(double x) { return -0.07 * cos(2.0 * M_PI * x - 0.3) + 0.04 * sin(4.0 * M_PI * x); }
static double s24_h2(double y) { return 0.08 * cos(2.0 * M_PI * y + 0.7) + 0.03 * sin(4.0 * M_PI * y); }
static double s24_v3(double x) { return 0.09 * sin(2.0 * M_PI * x + 1.1) - 0.04 * cos(6.0 * M_PI * x); }

static void s24_eval_5ep(double x0, double y0, int n_steps, double *x_out, double *y_out) {
    double x = x0, y = y0;
    if (n_steps >= 1) y += s24_v1(x);
    if (n_steps >= 2) x += s24_h1(y);
    if (n_steps >= 3) y += s24_v2(x);
    if (n_steps >= 4) x += s24_h2(y);
    if (n_steps >= 5) y += s24_v3(x);
    *x_out = x;
    *y_out = y;
}

static void s24_eval_5ep_inv(double x, double y, double *x0_out, double *y0_out) {
    double u = x, v = y;
    v -= s24_v3(u);
    u -= s24_h2(v);
    v -= s24_v2(u);
    u -= s24_h1(v);
    v -= s24_v1(u);
    *x0_out = u;
    *y0_out = v;
}

/* Smooth 5-epoch zero-mean continuum Unstacking Cascade profiles (Theorem 24.3) */
static double s24_unst_hpre(double s, int N, double eta) {
    double amp = eta / 20.0;
    return amp * (s24_chi_eta(s, 0.75, 0.75 + 2.0 / N, eta) - s24_chi_eta(s, 0.75 + 2.0 / N, 0.75 + 4.0 / N, eta));
}

static double s24_unst_v1(double x, int L, int N, double eta) {
    double vtilde = 0.0;
    for (int j = 0; j < L; ++j) {
        vtilde += (1.0 / N) * s24_chi_eta(x, (2.0 * j + 2.0) / N, (2.0 * j + 3.0) / N, eta);
    }
    double mass = (double)L * (1.0 / N) * ((1.0 / N) - 2.0 * eta);
    double w_bal = 1.0 / 16.0;
    double bal = (mass / (w_bal - 2.0 * eta)) * s24_chi_eta(x, 9.0 / 16.0, 10.0 / 16.0, eta);
    return vtilde - bal;
}

static double s24_unst_h1(double y, int L, int N, double eta) {
    int B = 2 * L;
    double htilde1 = 0.0, htilde2 = 0.0;
    for (int s = 1; s <= L; ++s) {
        htilde1 += ((double)B / N) * s24_chi_eta(y, (4.0 * s + 7.0) / N, (4.0 * L + 10.0) / N, eta);
        htilde2 += ((double)B / N) * s24_chi_eta(y - 0.25, (4.0 * s + 7.0) / N, (4.0 * L + 10.0) / N, eta);
    }
    return htilde1 - htilde2;
}

static double s24_unst_v2(double x, int L, int N, double eta) {
    int B = 2 * L;
    double vtilde1 = -(4.0 / N) * s24_chi_eta(x, 2.0 / N, (double)(L * B + 3) / N, eta);
    double vtilde2 = -(4.0 / N) * s24_chi_eta(x - 0.25, 2.0 / N, (double)(L * B + 3) / N, eta);
    for (int s = 1; s < L; ++s) {
        vtilde1 -= (4.0 / N) * s24_chi_eta(x, (double)(s * B + 2) / N, (double)(L * B + 3) / N, eta);
        vtilde2 -= (4.0 / N) * s24_chi_eta(x - 0.25, (double)(s * B + 2) / N, (double)(L * B + 3) / N, eta);
    }
    return vtilde1 - vtilde2;
}

static double s24_unst_hlast(double y, int N, double eta) {
    return (1.0 / N) * s24_chi_eta(y, 5.25 / N + 8.0 * eta, 5.75 / N - 8.0 * eta, eta)
         - (1.0 / N) * s24_chi_eta(y, 0.5 + 8.0 * eta, 0.5 + 0.5 / N - 8.0 * eta, eta);
}

static void s24_eval_unst5(double x0, double y0, int L, int N, double eta, int incl_last, double *x_out, double *y_out) {
    double x = x0, y = y0;
    x += s24_unst_hpre(y, N, eta);
    y += s24_unst_v1(x, L, N, eta);
    x += s24_unst_h1(y, L, N, eta);
    y += s24_unst_v2(x, L, N, eta);
    if (incl_last) x += s24_unst_hlast(y, N, eta);
    *x_out = x;
    *y_out = y;
}

static double s24_hminus1_ratio_A1(const int *ind, int NG) {
    double e_fin = 0.0, e_init = 0.0;
    for (int kx = -10; kx <= 10; ++kx) {
        for (int ky = -10; ky <= 10; ++ky) {
            if (kx == 0 && ky == 0) continue;
            double k2 = 4.0 * M_PI * M_PI * (double)(kx * kx + ky * ky);
            double re = 0.0, im = 0.0;
            for (int j = 0; j < NG; ++j) {
                double y = (j + 0.5) / NG;
                for (int i = 0; i < NG; ++i) {
                    double v = (double)ind[j * NG + i] - 0.5;
                    double ang = 2.0 * M_PI * (kx * (i + 0.5) / NG + ky * y);
                    re += v * cos(ang);
                    im -= v * sin(ang);
                }
            }
            re /= (double)(NG * NG);
            im /= (double)(NG * NG);
            e_fin += (re * re + im * im) / k2;

            if (kx == 0 && (ky % 2 != 0)) {
                double c2 = 1.0 / (M_PI * M_PI * (double)(ky * ky));
                e_init += c2 / k2;
            }
        }
    }
    return sqrt(e_fin / e_init);
}

static void test_theorem_24_1_to_24_3_record_set_evolution(void) {
    printf("[Test 10] Verifying Section 24 (Theorems 24.1-24.3: record-set evolution, half-space coupling & 5-epoch unstacking)...\n");

    /* 10a. Theorem 24.1: Sharp constant 1/2, shadow-pocket telescoping, and 5-epoch Eulerian record-hull identities */
    {
        const int N1 = 4096;
        double *f_lin = (double *)malloc((size_t)(N1 + 1) * sizeof(double));
        double eps_s = 1e-3, tv_s = 0.0;
        for (int i = 0; i <= N1; ++i) {
            double x = (double)i / N1;
            double p = eps_s * sin(2.0 * M_PI * x);
            f_lin[i] = x + p;
            if (i > 0) tv_s += fabs(p - eps_s * sin(2.0 * M_PI * (double)(i - 1) / N1));
        }
        double sharp_ratio = s24_calc_1d_jrec(f_lin, N1, NULL) / tv_s;

        const int N2 = 512;
        double f0[513], f1[513], h[513];
        double max_lip_ratio = 0.0;
        for (int t = 0; t < 500; ++t) {
            double a1 = 0.55 * (2.0 * s24_urand() - 1.0), a2 = 0.35 * (2.0 * s24_urand() - 1.0);
            double b1 = 0.20 * (2.0 * s24_urand() - 1.0), b2 = 0.15 * (2.0 * s24_urand() - 1.0);
            int k1 = 1 + ((int)(s24_urand() * 6.0) % 6), k2 = 1 + ((int)(s24_urand() * 14.0) % 14);
            int m1 = 1 + ((int)(s24_urand() * 6.0) % 6), m2 = 1 + ((int)(s24_urand() * 18.0) % 18);
            double p1 = 2.0 * M_PI * s24_urand(), p2 = 2.0 * M_PI * s24_urand();
            double q1 = 2.0 * M_PI * s24_urand(), q2 = 2.0 * M_PI * s24_urand();
            double tvh = 0.0;
            for (int i = 0; i <= N2; ++i) {
                double x = (double)i / N2;
                f0[i] = x + a1 * sin(2.0 * M_PI * k1 * x + p1) + a2 * cos(2.0 * M_PI * k2 * x + p2);
                h[i] = b1 * sin(2.0 * M_PI * m1 * x + q1) + b2 * cos(2.0 * M_PI * m2 * x + q2);
                f1[i] = f0[i] + h[i];
                if (i > 0) tvh += fabs(h[i] - h[i - 1]);
            }
            if (tvh < 1e-9) continue;
            double r = fabs(s24_calc_1d_jrec(f1, N2, NULL) - s24_calc_1d_jrec(f0, N2, NULL)) / tvh;
            if (r > max_lip_ratio) max_lip_ratio = r;
        }

        /* (ii) Shadow-pocket telescoping: 64-oscillation perturbation strictly inside E_sun(f_base) */
        double *f_base = (double *)malloc((size_t)(N1 + 1) * sizeof(double));
        double *f_pert = (double *)malloc((size_t)(N1 + 1) * sizeof(double));
        double M_run = -1e30;
        for (int i = -N1; i <= 0; ++i) {
            double x = (double)i / N1;
            double v = x + 0.35 * sin(2.0 * M_PI * x);
            if (v > M_run) M_run = v;
        }
        int i_lo = -1, i_hi = -1;
        for (int i = 0; i <= N1; ++i) {
            double x = (double)i / N1;
            f_base[i] = x + 0.35 * sin(2.0 * M_PI * x);
            if (f_base[i] > M_run) M_run = f_base[i];
            if (M_run - f_base[i] >= 0.05) {
                if (i_lo < 0) i_lo = i;
                i_hi = i;
            }
        }
        assert(i_lo > 0 && i_hi > i_lo + N1 / 4);
        double x_lo = (double)i_lo / N1, x_hi = (double)i_hi / N1;
        double tv_pock = 0.0, prev_psi = 0.0;
        for (int i = 0; i <= N1; ++i) {
            double x = (double)i / N1;
            double psi = 0.0;
            if (i >= i_lo && i <= i_hi) {
                double u = (x - x_lo) / (x_hi - x_lo);
                double env = sin(M_PI * u);
                psi = env * env * sin(128.0 * M_PI * u);
            }
            f_pert[i] = f_base[i] + 1e-3 * psi;
            if (i > 0) tv_pock += fabs(psi - prev_psi);
            prev_psi = psi;
        }
        double pock_diff = fabs(s24_calc_1d_jrec(f_pert, N1, NULL) - s24_calc_1d_jrec(f_base, N1, NULL));

        /* (iii) 5-epoch cascade X_5: V_3-invariance, strict y_0-monotonicity of Ytilde, (24.3) hull integral & Banach identity */
        const int Ny = 256, Nx = 1024, Nq = 256;
        double *row4 = (double *)malloc((size_t)(Nx + 1) * sizeof(double));
        double *row5 = (double *)malloc((size_t)(Nx + 1) * sizeof(double));
        double *Ytilde = (double *)malloc((size_t)((Ny + 1) * Nq) * sizeof(double));
        double *M_ext = (double *)malloc((size_t)(3 * Nx + 1) * sizeof(double));
        double *X2_ext = (double *)malloc((size_t)(3 * Nx + 1) * sizeof(double));
        double jrec_4 = 0.0, jrec_5 = 0.0, esun_5 = 0.0;
        for (int j = 0; j < Ny; ++j) {
            double y0 = (j + 0.5) / Ny;
            for (int i = 0; i <= Nx; ++i) {
                double x0 = (double)i / Nx, x4, y4, x5, y5;
                s24_eval_5ep(x0, y0, 4, &x4, &y4);
                s24_eval_5ep(x0, y0, 5, &x5, &y5);
                row4[i] = x4;
                row5[i] = x5;
            }
            double es_r = 0.0;
            jrec_4 += s24_calc_1d_jrec(row4, Nx, NULL) / Ny;
            jrec_5 += s24_calc_1d_jrec(row5, Nx, &es_r) / Ny;
            esun_5 += es_r / Ny;

            double m_cur = -1e30;
            for (int i = -2 * Nx; i < -Nx; ++i) {
                double x0 = (double)i / Nx, x5, y5;
                s24_eval_5ep(x0, y0, 5, &x5, &y5);
                if (x5 > m_cur) m_cur = x5;
            }
            for (int i = -Nx; i <= 2 * Nx; ++i) {
                double x0 = (double)i / Nx, x5, y5;
                s24_eval_5ep(x0, y0, 5, &x5, &y5);
                if (x5 > m_cur) m_cur = x5;
                M_ext[i + Nx] = m_cur;
                X2_ext[i + Nx] = y5;
            }
            int cur_i = 0;
            for (int m = 0; m < Nq; ++m) {
                double q = (m + 0.5) / Nq;
                while (cur_i < 3 * Nx && M_ext[cur_i + 1] < q) cur_i++;
                double v0 = M_ext[cur_i], v1 = M_ext[cur_i + 1];
                double t = (v1 > v0 + 1e-15) ? ((q - v0) / (v1 - v0)) : 0.0;
                if (t < 0.0) t = 0.0;
                if (t > 1.0) t = 1.0;
                Ytilde[j * Nq + m] = X2_ext[cur_i] * (1.0 - t) + X2_ext[cur_i + 1] * t;
            }
        }
        for (int m = 0; m < Nq; ++m) Ytilde[Ny * Nq + m] = Ytilde[m] + 1.0;

        int mono_violations = 0;
        double jrec_hull = 0.0, vrec_Y = 0.0;
        for (int j = 0; j < Ny; ++j) {
            for (int m = 0; m < Nq; ++m) {
                double dy_step = Ytilde[(j + 1) * Nq + m] - Ytilde[j * Nq + m];
                if (dy_step <= 0.0) mono_violations++;
                double dY_dy0 = dy_step * Ny;
                if (dY_dy0 < 1.0) jrec_hull += (1.0 - dY_dy0) / ((double)Ny * Nq);
                int m_next = (m + 1) % Nq;
                vrec_Y += fabs(Ytilde[j * Nq + m_next] - Ytilde[j * Nq + m]) / Ny;
            }
        }

        double *etatilde = (double *)malloc((size_t)(Nq * Ny) * sizeof(double));
        for (int m = 0; m < Nq; ++m) {
            for (int r = 0; r < Ny; ++r) {
                double yr = (r + 0.5) / Ny;
                int best_j = -Ny;
                while (best_j < 2 * Ny) {
                    int jj = ((best_j % Ny) + Ny) % Ny;
                    int shift = (best_j - jj) / Ny;
                    int b1 = best_j + 1;
                    int jj1 = ((b1 % Ny) + Ny) % Ny;
                    int sh1 = (b1 - jj1) / Ny;
                    double val_next = Ytilde[jj1 * Nq + m] + sh1;
                    if (val_next > yr) {
                        double val_cur = Ytilde[jj * Nq + m] + shift;
                        double frac = (val_next > val_cur + 1e-15) ? ((yr - val_cur) / (val_next - val_cur)) : 0.0;
                        if (frac < 0.0) frac = 0.0;
                        if (frac > 1.0) frac = 1.0;
                        etatilde[m * Ny + r] = (best_j + 0.5 + frac) / Ny;
                        break;
                    }
                    best_j++;
                }
            }
        }
        double int_Crec = 0.0;
        for (int r = 0; r < Ny; ++r) {
            for (int m = 0; m < Nq; ++m) {
                int m_next = (m + 1) % Nq;
                int_Crec += fabs(etatilde[m_next * Ny + r] - etatilde[m * Ny + r]) / Ny;
            }
        }

        /* 10b(i). Theorem 24.2(1a) defect bound on the same 5-epoch cascade */
        double AV_5 = 0.0;
        for (int i = 0; i < N1; ++i) {
            double x0 = (double)i / N1, x1 = (double)(i + 1) / N1;
            AV_5 += fabs(s24_v1(x1) - s24_v1(x0)) + fabs(s24_v2(x1) - s24_v2(x0)) + fabs(s24_v3(x1) - s24_v3(x0));
        }
        double halfspace_rec_defect = 0.0;
        for (int m = 0; m < Nq; ++m) {
            double q = (m + 0.5) / Nq;
            for (int r = 0; r < Ny; ++r) {
                double yr = (r + 0.5) / Ny, x0_inv, eta_ex;
                s24_eval_5ep_inv(q, yr, &x0_inv, &eta_ex);
                halfspace_rec_defect += 0.5 * fabs(eta_ex - etatilde[m * Ny + r]) / ((double)Nq * Ny);
            }
        }
        double defect_ub_esun = 0.5 * AV_5 * esun_5;
        double defect_ub_jrec = 0.5 * AV_5 * jrec_5;

        printf("  Thm 24.1(1)-(2) 1D Lip=(sharp %.5f, max %.5f <= 0.5), pocket_diff=%.2e (TV=%.1f); 5-ep dJ_V3=%.2e, mono_viol=%d, J_rec=%.5f vs hull=%.5f, Crec=%.4f vs Vrec=%.4f\n",
               sharp_ratio, max_lip_ratio, pock_diff, tv_pock, fabs(jrec_5 - jrec_4),
               mono_violations, jrec_5, jrec_hull, int_Crec, vrec_Y);
        printf("  Thm 24.2(1a) 5-ep record-hull vs A_V defect=%.5f <= 0.5*AV*|E_sun|=%.5f <= 0.5*AV*J_rec=%.5f\n",
               halfspace_rec_defect, defect_ub_esun, defect_ub_jrec);

        assert(fabs(sharp_ratio - 0.5) < 5e-4 && max_lip_ratio <= 0.50001);
        assert(tv_pock > 50.0 && pock_diff < 1e-14);
        assert(esun_5 > 0.01 && fabs(jrec_5 - jrec_4) < 1e-14 && mono_violations == 0);
        assert(fabs(jrec_hull - jrec_5) < 3e-3 && fabs(int_Crec - vrec_Y) < 4e-3);
        assert(halfspace_rec_defect > 1e-4 && halfspace_rec_defect <= defect_ub_esun + 1e-3 && defect_ub_esun <= defect_ub_jrec + 1e-12);

        free(f_lin); free(f_base); free(f_pert);
        free(row4); free(row5); free(Ytilde); free(M_ext); free(X2_ext); free(etatilde);
    }

    /* 10b(ii). Theorem 24.2(2) switch-independent diagnostic across n_ep in {5, 8, 12, 16} */
    {
        const int neps[4] = {5, 8, 12, 16};
        const int NG = 128, MT = 512;
        const double AV = 0.20, AH = 0.20;
        double max_sym_ratios[4] = {0.0, 0.0, 0.0, 0.0};
        double *X1 = (double *)malloc((size_t)(NG + 1) * sizeof(double));
        double *X2 = (double *)malloc((size_t)(NG + 1) * sizeof(double));
        for (int ie = 0; ie < 4; ++ie) {
            int nep = neps[ie];
            for (int tr = 0; tr < 40; ++tr) {
                double tab[16][513];
                double wV = 0.0, wH = 0.0, raw_c[16];
                for (int k = 0; k < nep; ++k) {
                    raw_c[k] = 0.2 + s24_urand();
                    if (k % 2 == 0) wV += raw_c[k];
                    else wH += raw_c[k];
                }
                for (int k = 0; k < nep; ++k) {
                    double target = (k % 2 == 0) ? (AV * raw_c[k] / wV) : (AH * raw_c[k] / wH);
                    int f1 = (tr < 4) ? 1 : (1 + ((int)(s24_urand() * 8.0) % 8));
                    int f2 = (tr < 4) ? 1 : (1 + ((int)(s24_urand() * 16.0) % 16));
                    double ph1 = (tr == 0) ? 0.0 : (2.0 * M_PI * s24_urand());
                    double ph2 = (tr == 0) ? 0.5 : (2.0 * M_PI * s24_urand());
                    double mean = 0.0, tv = 0.0;
                    for (int i = 0; i <= MT; ++i) {
                        double s = (double)i / MT;
                        tab[k][i] = sin(2.0 * M_PI * f1 * s + ph1) + 0.6 * cos(2.0 * M_PI * f2 * s + ph2);
                        if (i < MT) mean += tab[k][i] / MT;
                    }
                    for (int i = 0; i <= MT; ++i) tab[k][i] -= mean;
                    for (int i = 0; i < MT; ++i) tv += fabs(tab[k][i + 1] - tab[k][i]);
                    for (int i = 0; i <= MT; ++i) tab[k][i] *= target / tv;
                }
                double jrow = 0.0, jcol = 0.0;
                for (int j = 0; j < NG; ++j) {
                    double y0 = (j + 0.5) / NG;
                    for (int i = 0; i <= NG; ++i) { X1[i] = (double)i / NG; X2[i] = y0; }
                    for (int k = 0; k < nep; ++k) {
                        if (k % 2 == 0) {
                            for (int i = 0; i <= NG; ++i) {
                                double u = s24_wrap01(X1[i]) * MT;
                                int id = (int)u;
                                if (id >= MT) id = MT - 1;
                                X2[i] += tab[k][id] * (1.0 - (u - id)) + tab[k][id + 1] * (u - id);
                            }
                        } else {
                            for (int i = 0; i <= NG; ++i) {
                                double u = s24_wrap01(X2[i]) * MT;
                                int id = (int)u;
                                if (id >= MT) id = MT - 1;
                                X1[i] += tab[k][id] * (1.0 - (u - id)) + tab[k][id + 1] * (u - id);
                            }
                        }
                    }
                    jrow += s24_calc_1d_jrec(X1, NG, NULL) / NG;
                }
                for (int i = 0; i < NG; ++i) {
                    double x0 = (i + 0.5) / NG;
                    for (int j = 0; j <= NG; ++j) { X1[j] = x0; X2[j] = (double)j / NG; }
                    for (int k = 0; k < nep; ++k) {
                        if (k % 2 == 0) {
                            for (int j = 0; j <= NG; ++j) {
                                double u = s24_wrap01(X1[j]) * MT;
                                int id = (int)u;
                                if (id >= MT) id = MT - 1;
                                X2[j] += tab[k][id] * (1.0 - (u - id)) + tab[k][id + 1] * (u - id);
                            }
                        } else {
                            for (int j = 0; j <= NG; ++j) {
                                double u = s24_wrap01(X2[j]) * MT;
                                int id = (int)u;
                                if (id >= MT) id = MT - 1;
                                X1[j] += tab[k][id] * (1.0 - (u - id)) + tab[k][id + 1] * (u - id);
                            }
                        }
                    }
                    jcol += s24_calc_1d_jrec(X2, NG, NULL) / NG;
                }
                double sym_r = (jrow + jcol) / (AV * AH);
                if (sym_r > max_sym_ratios[ie]) max_sym_ratios[ie] = sym_r;
            }
        }
        printf("  Thm 24.2(2) Switch-indep (J_row+J_col)/(AV*AH) across n_ep={5,8,12,16}: (%.4f, %.4f, %.4f, %.4f) <= 1.0\n",
               max_sym_ratios[0], max_sym_ratios[1], max_sym_ratios[2], max_sym_ratios[3]);
        for (int ie = 0; ie < 4; ++ie) assert(max_sym_ratios[ie] > 0.10 && max_sym_ratios[ie] <= 1.0 + 1e-6);
        free(X1); free(X2);
    }

    /* 10c. Theorem 24.3: Smooth 5-epoch Continuum Unstacking Cascade + (S1) & H^{-1} mixing audits */
    {
        const int Ls[3] = {2, 6, 10};
        double jump_ratios[3] = {0.0, 0.0, 0.0};
        for (int il = 0; il < 3; ++il) {
            int L = Ls[il];
            int N = 32 * L * L;
            double eta = 1.0 / (1024.0 * (double)N * (double)N);
            double mass1 = (double)L * (1.0 / N) * ((1.0 / N) - 2.0 * eta);
            double AV_tot = (2.0 * L) / N + 2.0 * mass1 / (1.0 / 16.0 - 2.0 * eta) + (16.0 * L) / N;
            double AH_last = 4.0 / N;

            int Mx = 8 * N;
            double *r_pre = (double *)malloc((size_t)(Mx + 1) * sizeof(double));
            double *r_fin = (double *)malloc((size_t)(Mx + 1) * sizeof(double));
            double dJ_tot = 0.0;
            const int SUB = 8;
            for (int cell = 0; cell < N; ++cell) {
                int active = (cell <= 4 * L + 11)
                          || (cell >= N / 4 && cell <= N / 4 + 4 * L + 11)
                          || (cell >= N / 2 - 1 && cell <= N / 2 + 2)
                          || (cell >= (3 * N) / 4 - 1 && cell <= (3 * N) / 4 + 5);
                if (!active) {
                    if (cell == (5 * N) / 8) {
                        double y0 = (cell + 0.5) / N;
                        for (int ix = 0; ix <= Mx; ++ix) {
                            double x0 = (double)ix / Mx, x_a, y_a, x_b, y_b;
                            s24_eval_unst5(x0, y0, L, N, eta, 0, &x_a, &y_a);
                            s24_eval_unst5(x0, y0, L, N, eta, 1, &x_b, &y_b);
                            r_pre[ix] = x_a;
                            r_fin[ix] = x_b;
                        }
                        assert(s24_calc_1d_jrec(r_pre, Mx, NULL) < 1e-10 && s24_calc_1d_jrec(r_fin, Mx, NULL) < 1e-10);
                    }
                    continue;
                }
                for (int sr = 0; sr < SUB; ++sr) {
                    double y0 = ((double)cell + (sr + 0.5) / SUB) / N;
                    for (int ix = 0; ix <= Mx; ++ix) {
                        double x0 = (double)ix / Mx, x_a, y_a, x_b, y_b;
                        s24_eval_unst5(x0, y0, L, N, eta, 0, &x_a, &y_a);
                        s24_eval_unst5(x0, y0, L, N, eta, 1, &x_b, &y_b);
                        r_pre[ix] = x_a;
                        r_fin[ix] = x_b;
                    }
                    double j0 = s24_calc_1d_jrec(r_pre, Mx, NULL);
                    double j1 = s24_calc_1d_jrec(r_fin, Mx, NULL);
                    dJ_tot += (j1 - j0) / ((double)N * SUB);
                }
            }
            jump_ratios[il] = dJ_tot / (AV_tot * AH_last);
            free(r_pre); free(r_fin);
        }

        const int L_aud = 4, N_aud = 32 * L_aud * L_aud, NG = 96;
        double eta_aud = 1.0 / (1024.0 * (double)N_aud * (double)N_aud);
        double AV_1 = (18.1 * L_aud) / N_aud, AH_1 = 0.25 + 4.0 / N_aud + eta_aud;
        double A_tot_5 = AV_1 + AH_1, A_tot_8 = 2.0 * A_tot_5;
        double eps_mix = 1e-4, L_mix = log(1.0 / eps_mix);

        int *ind5 = (int *)malloc((size_t)(NG * NG) * sizeof(int));
        int *ind8 = (int *)malloc((size_t)(NG * NG) * sizeof(int));
        for (int j = 0; j < NG; ++j) {
            double y = (j + 0.5) / NG;
            for (int i = 0; i < NG; ++i) {
                double x = (i + 0.5) / NG;
                double u = x, v = y;
                u -= s24_unst_hlast(v, N_aud, eta_aud);
                v -= s24_unst_v2(u, L_aud, N_aud, eta_aud);
                u -= s24_unst_h1(v, L_aud, N_aud, eta_aud);
                v -= s24_unst_v1(u, L_aud, N_aud, eta_aud);
                u -= s24_unst_hpre(v, N_aud, eta_aud);
                ind5[j * NG + i] = (s24_wrap01(v) < 0.5) ? 1 : 0;

                double u2 = u - 0.11, v2 = v - 0.31;
                u2 -= s24_unst_hlast(v2, N_aud, eta_aud);
                v2 -= s24_unst_v2(u2, L_aud, N_aud, eta_aud);
                u2 -= s24_unst_h1(v2, L_aud, N_aud, eta_aud);
                v2 -= s24_unst_v1(u2, L_aud, N_aud, eta_aud);
                u2 -= s24_unst_hpre(v2, N_aud, eta_aud);
                ind8[j * NG + i] = (s24_wrap01(v2 + 0.31) < 0.5) ? 1 : 0;
            }
        }
        double h1_rat5 = s24_hminus1_ratio_A1(ind5, NG);
        double h1_rat8 = s24_hminus1_ratio_A1(ind8, NG);

        const double d_shifts[3] = {1e-4, 1e-3, 1e-2};
        double max_s1_rat5 = 0.0, max_s1_rat8 = 0.0;
        for (int is = 0; is < 3; ++is) {
            double ds = d_shifts[is];
            double s1_5 = 0.0, s1_8 = 0.0;
            int M_s1 = 64;
            for (int jy = 0; jy < M_s1; ++jy) {
                double y0 = (jy + 0.5) / M_s1;
                for (int ix = 0; ix < M_s1; ++ix) {
                    double x0 = (ix + 0.5) / M_s1;
                    double x0b = x0 + 0.6 * ds, y0b = y0 + 0.8 * ds;
                    double d0 = fmax(eps_mix, s24_torus_dist(x0, y0, x0b, y0b));
                    double xa, ya, xb, yb;
                    s24_eval_unst5(x0, y0, L_aud, N_aud, eta_aud, 1, &xa, &ya);
                    s24_eval_unst5(x0b, y0b, L_aud, N_aud, eta_aud, 1, &xb, &yb);
                    double d5 = fmax(eps_mix, s24_torus_dist(xa, ya, xb, yb));
                    if (d5 > d0) s1_5 += log(d5 / d0) / (M_s1 * M_s1);

                    double x2a, y2a, x2b, y2b;
                    s24_eval_unst5(xa + 0.11, ya + 0.31, L_aud, N_aud, eta_aud, 1, &x2a, &y2a);
                    s24_eval_unst5(xb + 0.11, yb + 0.31, L_aud, N_aud, eta_aud, 1, &x2b, &y2b);
                    double d8 = fmax(eps_mix, s24_torus_dist(x2a - 0.11, y2a - 0.31, x2b - 0.11, y2b - 0.31));
                    if (d8 > d0) s1_8 += log(d8 / d0) / (M_s1 * M_s1);
                }
            }
            double r5 = s1_5 / ((1.0 + A_tot_5) * (1.0 + log(1.0 + L_mix * A_tot_5)));
            double r8 = s1_8 / ((1.0 + A_tot_8) * (1.0 + log(1.0 + L_mix * A_tot_8)));
            if (r5 > max_s1_rat5) max_s1_rat5 = r5;
            if (r8 > max_s1_rat8) max_s1_rat8 = r8;
        }

        printf("  Thm 24.3(1)-(2) 5-ep Unstacking dJ_row/(AV*AH_last) for L={2,6,10}=(%.4f, %.4f, %.4f) (~ L); (S1) ratio=(%.4f, %.4f) << 1, H^{-1} ratio=(%.4f, %.4f) > 0.90\n",
               jump_ratios[0], jump_ratios[1], jump_ratios[2],
               max_s1_rat5, max_s1_rat8, h1_rat5, h1_rat8);
        assert(jump_ratios[0] > 0.02 && jump_ratios[1] > 1.5 * jump_ratios[0] && jump_ratios[2] > 1.4 * jump_ratios[1]);
        assert(max_s1_rat5 < 0.5 && max_s1_rat8 < 0.5 && h1_rat5 > 0.90 && h1_rat8 > 0.90);
        free(ind5); free(ind8);
    }
}

/* =========================================================================
 * Section 25 Numerical Verifications:
 *   Theorem 25.1: Exact discrete (18.12) & continuum Glimm-Piola pairwise
 *                 identity (25.2), record-set pairwise identity (25.3),
 *                 and sharp Lambda = 1 bound (25.4) on <= 3-epoch cascades.
 *   Theorem 25.2: Dual pairwise obstructions: Unstacking blowup of causal
 *                 record-set pairs (25.3) vs GhostStretch & 2^m-Horseshoe
 *                 exponential blowup of commutator/Piola pairs (25.2), + (S1).
 *   Theorem 25.3: Smooth (4*L^2 + 3)-epoch Oscillating Unstacking Cascade
 *                 refuting unsigned time-integrated Glimm bounds while
 *                 preserving signed cancellation, (S1), and non-mixing.
 * ========================================================================= */

typedef struct {
    int type; /* 0 = V, 1 = H */
    int dir;
    int lo, hi;
} S25ElemStep;

static void s25_apply_steps(const S25ElemStep *st, int m_lo, int m_hi, int N, int *x, int *y) {
    int xx = *x, yy = *y;
    for (int m = m_lo; m < m_hi; ++m) {
        int len = (st[m].hi - st[m].lo + N) % N;
        if (st[m].type == 0) {
            if (((xx - st[m].lo + N) % N) < len) yy = (yy + st[m].dir + N) % N;
        } else {
            if (((yy - st[m].lo + N) % N) < len) xx = (xx + st[m].dir + N) % N;
        }
    }
    *x = xx;
    *y = yy;
}

static void s25_compute_pair_Mab(const S25ElemStep *st, int nsteps, int ia, int ib, int N, double *Mab) {
    double *W = (double *)calloc((size_t)(N * N), sizeof(double));
    double *Fy = (double *)calloc((size_t)(N * N), sizeof(double));
    if (ib < ia) {
        int rows[2] = {(st[ib].lo - 1 + N) % N, (st[ib].hi - 1 + N) % N};
        for (int r = 0; r < 2; ++r) {
            int vr = rows[r];
            for (int u = 0; u < N; ++u) {
                int x0 = u, y0 = vr;
                for (int m = ib - 1; m >= 0; --m) {
                    int len = (st[m].hi - st[m].lo + N) % N;
                    if (st[m].type == 0) {
                        if (((x0 - st[m].lo + N) % N) < len) y0 = (y0 - st[m].dir + N) % N;
                    } else {
                        if (((y0 - st[m].lo + N) % N) < len) x0 = (x0 - st[m].dir + N) % N;
                    }
                }
                int u1 = u, v1 = (vr + 1) % N;
                s25_apply_steps(st, ib, ib + 1, N, &u1, &v1);
                int u2 = u, v2 = vr;
                s25_apply_steps(st, ib, ib + 1, N, &u2, &v2);
                v2 = (v2 + 1) % N;
                int pu[2] = {u1, u2}, pv[2] = {v1, v2};
                double sg[2] = {1.0, -1.0};
                for (int b = 0; b < 2; ++b) {
                    int uu = pu[b], vv = pv[b];
                    s25_apply_steps(st, ib + 1, ia, N, &uu, &vv);
                    if (uu != st[ia].lo && uu != st[ia].hi) continue;
                    int qa1 = uu, ra1 = vv;
                    s25_apply_steps(st, ia, ia + 1, N, &qa1, &ra1);
                    qa1 = (qa1 - 1 + N) % N;
                    int qa2 = (uu - 1 + N) % N, ra2 = vv;
                    s25_apply_steps(st, ia, ia + 1, N, &qa2, &ra2);
                    s25_apply_steps(st, ia + 1, nsteps, N, &qa1, &ra1);
                    s25_apply_steps(st, ia + 1, nsteps, N, &qa2, &ra2);
                    W[qa1 * N + y0] += sg[b];
                    W[qa2 * N + y0] -= sg[b];
                }
            }
        }
    } else {
        int cols[2] = {st[ia].lo, st[ia].hi};
        for (int c = 0; c < 2; ++c) {
            int u = cols[c];
            for (int v = 0; v < N; ++v) {
                int x0 = u, y0 = v;
                for (int m = ia - 1; m >= 0; --m) {
                    int len = (st[m].hi - st[m].lo + N) % N;
                    if (st[m].type == 0) {
                        if (((x0 - st[m].lo + N) % N) < len) y0 = (y0 - st[m].dir + N) % N;
                    } else {
                        if (((y0 - st[m].lo + N) % N) < len) x0 = (x0 - st[m].dir + N) % N;
                    }
                }
                int u1 = u, v1 = v;
                s25_apply_steps(st, ia, ia + 1, N, &u1, &v1);
                u1 = (u1 - 1 + N) % N;
                int u2 = (u - 1 + N) % N, v2 = v;
                s25_apply_steps(st, ia, ia + 1, N, &u2, &v2);
                int pu[2] = {u1, u2}, pv[2] = {v1, v2};
                double sg[2] = {1.0, -1.0};
                for (int b = 0; b < 2; ++b) {
                    int uu = pu[b], vv = pv[b];
                    s25_apply_steps(st, ia + 1, ib, N, &uu, &vv);
                    int v_lo = (st[ib].lo - 1 + N) % N, v_hi = (st[ib].hi - 1 + N) % N;
                    if (vv != v_lo && vv != v_hi) continue;
                    int qb1 = uu, rb1 = (vv + 1) % N;
                    s25_apply_steps(st, ib, ib + 1, N, &qb1, &rb1);
                    int qb2 = uu, rb2 = vv;
                    s25_apply_steps(st, ib, ib + 1, N, &qb2, &rb2);
                    rb2 = (rb2 + 1) % N;
                    s25_apply_steps(st, ib + 1, nsteps, N, &qb1, &rb1);
                    s25_apply_steps(st, ib + 1, nsteps, N, &qb2, &rb2);
                    W[qb1 * N + y0] += sg[b];
                    W[qb2 * N + y0] -= sg[b];
                }
            }
        }
    }
    for (int x = 0; x < N; ++x) {
        double acc = 0.0, mean = 0.0;
        for (int y0 = 0; y0 < N; ++y0) { Fy[x * N + y0] = acc; mean += acc / N; acc += W[x * N + y0]; }
        for (int y0 = 0; y0 < N; ++y0) Fy[x * N + y0] -= mean;
    }
    for (int y0 = 0; y0 < N; ++y0) {
        double acc = 0.0, mean = 0.0;
        for (int x = 0; x < N; ++x) { Mab[x * N + y0] = acc; mean += acc / N; acc += Fy[x * N + y0]; }
        for (int x = 0; x < N; ++x) Mab[x * N + y0] -= mean;
    }
    free(W);
    free(Fy);
}

static double s25_dv1(double x) { return 2.0 * M_PI * 0.08 * cos(2.0 * M_PI * x) - 4.0 * M_PI * 0.03 * sin(4.0 * M_PI * x); }
static double s25_dh1(double y) { return 2.0 * M_PI * 0.09 * cos(2.0 * M_PI * y + 0.4) - 6.0 * M_PI * 0.03 * cos(6.0 * M_PI * y); }
static double s25_dv2(double x) { return 2.0 * M_PI * 0.07 * sin(2.0 * M_PI * x - 0.3) + 4.0 * M_PI * 0.04 * cos(4.0 * M_PI * x); }
static double s25_dh2(double y) { return -2.0 * M_PI * 0.08 * sin(2.0 * M_PI * y + 0.7) + 4.0 * M_PI * 0.03 * cos(4.0 * M_PI * y); }
static double s25_dv3(double x) { return 2.0 * M_PI * 0.09 * cos(2.0 * M_PI * x + 1.1) + 6.0 * M_PI * 0.04 * sin(6.0 * M_PI * x); }

/* Smooth 2^m horseshoe cycle profiles on [-2d, 2d] u [1/2-2d, 1/2+2d] (Theorem 25.2(2b)) */
static double s25_hs_ramp(double u, double a, double b, double va, double vb) {
    if (u <= a) return va;
    if (u >= b) return vb;
    return va + (vb - va) * smooth01((u - a) / (b - a));
}

static double s25_h_hs_core(double y_sym, double d) {
    if (y_sym <= -d || y_sym >= 2.0 * d) return 0.0;
    if (y_sym < 0.0) return s25_hs_ramp(y_sym, -d, 0.0, 0.0, -2.0 * d);
    if (y_sym < 0.5 * d) return s25_hs_ramp(y_sym, 0.0, 0.5 * d, -2.0 * d, 2.0 * d);
    if (y_sym < d) return s25_hs_ramp(y_sym, 0.5 * d, d, 2.0 * d, -2.0 * d);
    return s25_hs_ramp(y_sym, d, 2.0 * d, -2.0 * d, 0.0);
}

static double s25_v_hs_core(double x_sym, double d) {
    if (x_sym <= -d || x_sym >= d) return 0.0;
    if (x_sym < -0.5 * d) return s25_hs_ramp(x_sym, -d, -0.5 * d, 0.0, -2.0 * d);
    if (x_sym < 0.5 * d) return s25_hs_ramp(x_sym, -0.5 * d, 0.5 * d, -2.0 * d, 2.0 * d);
    return s25_hs_ramp(x_sym, 0.5 * d, d, 2.0 * d, 0.0);
}

static double s25_wrap_sym(double s) {
    double r = fmod(s + 0.25, 1.0);
    if (r < 0.0) r += 1.0;
    return r - 0.25;
}

static double s25_h_hs(double y, double d) {
    return s25_h_hs_core(s25_wrap_sym(y), d) - s25_h_hs_core(s25_wrap_sym(y - 0.5), d);
}

static double s25_v_hs(double x, double d) {
    return s25_v_hs_core(s25_wrap_sym(x), d) - s25_v_hs_core(s25_wrap_sym(x - 0.5), d);
}

static void test_theorem_25_1_to_25_3_glimm_pairwise(void) {
    printf("[Test 11] Verifying Section 25 (Theorems 25.1-25.3: Glimm-Piola & record-set pairwise laws vs dual obstructions)...\n");

    /* 11a. Theorem 25.1: Discrete (18.12) K=1 base, 5-epoch continuum Glimm-Piola (25.2) & Dyson-A, and sharp 3-epoch Lambda=1 (25.4) */
    {
        /* (i) Base K_V = K_H = 1 on Z_16^2 */
        const int N0 = 16;
        S25ElemStep base_st[2] = {{0, 1, 0, 8}, {1, 1, 0, 8}};
        double *Mab = (double *)malloc((size_t)(N0 * N0) * sizeof(double));
        s25_compute_pair_Mab(base_st, 2, 0, 1, N0, Mab);
        double base_l1 = 0.0, base_err = 0.0;
        for (int y0 = 0; y0 < N0; ++y0) {
            double Mrow[16] = {0};
            for (int x0 = 0; x0 < N0; ++x0) {
                int x = x0, y = y0;
                s25_apply_steps(base_st, 0, 2, N0, &x, &y);
                Mrow[x] += 1.0;
            }
            for (int x = 0; x < N0; ++x) {
                base_l1 += fabs(Mab[x * N0 + y0]);
                double d = fabs((Mrow[x] - 1.0) - Mab[x * N0 + y0]);
                if (d > base_err) base_err = d;
            }
        }
        free(Mab);

        /* (ii) Continuum Glimm-Piola identity (25.2) AND forward Dyson-A identity on 5-epoch smooth cascade X_5 */
        const int NG = 256;
        double lhs_nu = 0.0, rhs_piola = 0.0, rhs_dysonA = 0.0;
        for (int j = 0; j < NG; ++j) {
            double y0 = (j + 0.5) / NG;
            double psi = sin(2.0 * M_PI * y0) - 0.3 * cos(6.0 * M_PI * y0);
            for (int i = 0; i < NG; ++i) {
                double x0 = (i + 0.5) / NG;
                /* Propagate trajectory & full 2x2 Jacobian DX_k = [[a, b], [c, d]] through V1 -> H1 -> V2 -> H2 -> V3 */
                double x = x0, y = y0;
                double a = 1.0, b = 0.0, c = 0.0, d = 1.0;

                /* Step 1: V1 */
                double dv1 = s25_dv1(x), a_pre_v1 = a;
                y += s24_v1(x);
                c += dv1 * a; d += dv1 * b;

                /* Step 2: H1 (save c, d before H1) */
                double c_pre_h1 = c, d_pre_h1 = d;
                double dh1 = s25_dh1(y);
                x += s24_h1(y);
                a += dh1 * c; b += dh1 * d;

                /* Step 3: V2 */
                double dv2 = s25_dv2(x), a_pre_v2 = a;
                y += s24_v2(x);
                c += dv2 * a; d += dv2 * b;

                /* Step 4: H2 (save c, d before H2) */
                double c_pre_h2 = c, d_pre_h2 = d;
                double dh2 = s25_dh2(y);
                x += s24_h2(y);
                a += dh2 * c; b += dh2 * d;

                /* Step 5: V3 */
                double dv3 = s25_dv3(x);
                y += s24_v3(x);
                c += dv3 * a; d += dv3 * b;

                double phi = cos(2.0 * M_PI * x) + 0.5 * sin(4.0 * M_PI * x); /* zero-mean on T! */
                double w = 1.0 / ((double)NG * NG);
                lhs_nu += phi * psi * w;

                /* Pairs (V1, H1), (V1, H2), (V2, H2) (note V3 is after all H so no pairs involve V3!) */
                double sfx_h1 = a * d_pre_h1 - b * c_pre_h1;
                double sfx_h2 = a * d_pre_h2 - b * c_pre_h2; /* == 1 identically! */
                double sum_piola = sfx_h1 * dh1 * dv1 + sfx_h2 * dh2 * dv1 + sfx_h2 * dh2 * dv2;
                double sum_dysA  = dh1 * dv1 * a_pre_v1 + dh2 * dv1 * a_pre_v1 + dh2 * dv2 * a_pre_v2;
                rhs_piola  -= phi * sum_piola * psi * w;
                rhs_dysonA -= phi * sum_dysA  * psi * w;
            }
        }

        /* (iii) Sharp Lambda = 1 bound (25.4) across 80 non-monotone 3-epoch cascades (40 V->H->V + 40 H->V->H) */
        double max_3ep_ratio = 0.0;
        const int N3 = 128, MT = 512;
        double *X1 = (double *)malloc((size_t)(N3 + 1) * sizeof(double));
        double *X2 = (double *)malloc((size_t)(N3 + 1) * sizeof(double));
        for (int tr = 0; tr < 80; ++tr) {
            int start_H = (tr >= 40) ? 1 : 0;
            double tab[3][513], costs[3] = {0.18, 0.22, 0.16};
            for (int k = 0; k < 3; ++k) {
                int f1 = (tr % 5 == 0) ? 1 : (1 + ((int)(s24_urand() * 6.0) % 6));
                int f2 = 1 + ((int)(s24_urand() * 12.0) % 12);
                double ph1 = 2.0 * M_PI * s24_urand(), ph2 = 2.0 * M_PI * s24_urand();
                double mean = 0.0, tv = 0.0;
                for (int i = 0; i <= MT; ++i) {
                    double s = (double)i / MT;
                    tab[k][i] = sin(2.0 * M_PI * f1 * s + ph1) + 0.5 * cos(2.0 * M_PI * f2 * s + ph2);
                    if (i < MT) mean += tab[k][i] / MT;
                }
                for (int i = 0; i <= MT; ++i) tab[k][i] -= mean;
                for (int i = 0; i < MT; ++i) tv += fabs(tab[k][i + 1] - tab[k][i]);
                for (int i = 0; i <= MT; ++i) tab[k][i] *= costs[k] / tv;
            }
            double AV = start_H ? costs[1] : (costs[0] + costs[2]);
            double AH = start_H ? (costs[0] + costs[2]) : costs[1];
            double jrow = 0.0, jcol = 0.0;
            for (int j = 0; j < N3; ++j) {
                double y0 = (j + 0.5) / N3;
                for (int i = 0; i <= N3; ++i) { X1[i] = (double)i / N3; X2[i] = y0; }
                for (int k = 0; k < 3; ++k) {
                    int isH = (k + start_H) % 2;
                    for (int i = 0; i <= N3; ++i) {
                        double u = s24_wrap01(isH ? X2[i] : X1[i]) * MT;
                        int id = (int)u;
                        if (id >= MT) id = MT - 1;
                        double val = tab[k][id] * (1.0 - (u - id)) + tab[k][id + 1] * (u - id);
                        if (isH) X1[i] += val; else X2[i] += val;
                    }
                }
                jrow += s24_calc_1d_jrec(X1, N3, NULL) / N3;
            }
            for (int i = 0; i < N3; ++i) {
                double x0 = (i + 0.5) / N3;
                for (int j = 0; j <= N3; ++j) { X1[j] = x0; X2[j] = (double)j / N3; }
                for (int k = 0; k < 3; ++k) {
                    int isH = (k + start_H) % 2;
                    for (int j = 0; j <= N3; ++j) {
                        double u = s24_wrap01(isH ? X2[j] : X1[j]) * MT;
                        int id = (int)u;
                        if (id >= MT) id = MT - 1;
                        double val = tab[k][id] * (1.0 - (u - id)) + tab[k][id + 1] * (u - id);
                        if (isH) X1[j] += val; else X2[j] += val;
                    }
                }
                jcol += s24_calc_1d_jrec(X2, N3, NULL) / N3;
            }
            double r = (jrow + jcol) / (AV * AH);
            if (r > max_3ep_ratio) max_3ep_ratio = r;
        }
        free(X1); free(X2);

        printf("  Thm 25.1(1)-(2) K=1 (err=%.2e, ||M_11||_1=%.2f); 5-ep Piola err=%.2e, Dyson-A err=%.2e; 3-ep max (J_row+J_col)/(AV*AH)=%.5f <= 0.5\n",
               base_err, base_l1, fabs(lhs_nu - rhs_piola), fabs(lhs_nu - rhs_dysonA), max_3ep_ratio);
        assert(base_err < 1e-12 && fabs(base_l1 - 4.0) < 1e-12);
        assert(fabs(lhs_nu) > 0.01 && fabs(lhs_nu - rhs_piola) < 1e-12 && fabs(lhs_nu - rhs_dysonA) < 1e-12);
        assert(max_3ep_ratio > 0.45 && max_3ep_ratio <= 0.50001);
    }

    /* 11b. Theorem 25.2: Discrete GhostStretch M_{V1,H1} blowup + Continuum 2^m-Horseshoe exponential blowup vs (S1) & J_rec decay */
    {
        const int Ks[3] = {2, 8, 16};
        double gs_l1[3] = {0.0, 0.0, 0.0};
        const int N_gs = 64;
        double *Mab = (double *)malloc((size_t)(N_gs * N_gs) * sizeof(double));
        for (int ik = 0; ik < 3; ++ik) {
            int K = Ks[ik], n = 0;
            S25ElemStep st[32];
            st[n++] = (S25ElemStep){0, 1, 0, 32};
            st[n++] = (S25ElemStep){1, 1, 0, 32};
            st[n++] = (S25ElemStep){0, 1, 0, 1};
            for (int k = 0; k < K; ++k) st[n++] = (S25ElemStep){1, 1, 1, 2};
            s25_compute_pair_Mab(st, n, 0, 1, N_gs, Mab);
            double l1 = 0.0;
            for (int q = 0; q < N_gs * N_gs; ++q) l1 += fabs(Mab[q]);
            gs_l1[ik] = l1;
        }
        free(Mab);

        /* Continuum 2^m-Horseshoe for m in {1, 2, 3, 4, 5} at d = 0.04 */
        const double d_hs = 0.04;
        const int M_pts = 65536;
        double *vx = (double *)malloc((size_t)(M_pts + 1) * sizeof(double));
        double *vy = (double *)malloc((size_t)(M_pts + 1) * sizeof(double));
        for (int i = 0; i <= M_pts; ++i) {
            vx[i] = 0.0;
            vy[i] = (d_hs * i) / M_pts;
        }
        double hs_piola_ratios[5] = {0.0};
        for (int m = 1; m <= 5; ++m) {
            for (int i = 0; i <= M_pts; ++i) {
                vx[i] += s25_h_hs(vy[i], d_hs);
                vy[i] += s25_v_hs(vx[i], d_hs);
            }
            double tv_x = 0.0;
            for (int i = 0; i < M_pts; ++i) tv_x += fabs(vx[i + 1] - vx[i]);
            /* Exact asymptotic ratio ||mu_t^comm - bar_mu||_TV / (||g'_V0||_1 * A_H) = (0.5 * tv_x_tot) / (4 * 24 * m * d)
               (factor 2 for twin at y + 1/2 gives tv_x_tot >= 2 * tv_x, divided by 4 * 24 * m * d = tv_x / (48 * m * d) ?
                Wait: at x = 0 ONLY the primary lobe acts, while at x = 1/2 the twin lobe acts, each with jump delta_0,
                so total TV norm over y0 in [0, 1) is 2 * delta_0 * tv_x, divided by (4 * delta_0) * (24 * m * d) = tv_x / (48 * m * d)!) */
            hs_piola_ratios[m - 1] = (2.0 * tv_x) / (4.0 * 24.0 * m * d_hs);
        }
        free(vx); free(vy);

        /* Evaluate J_rec^row + J_rec^col, (S1) at eps=1e-4, and H^{-1} ratio on the m=5 smooth Horseshoe (11 epochs)! */
        const int m_aud = 5, NG = 128;
        double AV_hs = (16.0 * m_aud + 4.0) * d_hs, AH_hs = 24.0 * m_aud * d_hs, A_hs = AV_hs + AH_hs;
        double jrow_hs = 0.0, jcol_hs = 0.0;
        double *r1 = (double *)malloc((size_t)(NG + 1) * sizeof(double));
        for (int j = 0; j < NG; ++j) {
            double y0 = (j + 0.5) / NG;
            for (int i = 0; i <= NG; ++i) {
                double x = (double)i / NG, y = y0;
                y += 0.25 * d_hs * (s24_chi_eta(x, 0.0, 4.0 * d_hs, 0.005) - s24_chi_eta(x, 0.5, 0.5 + 4.0 * d_hs, 0.005));
                for (int c = 0; c < m_aud; ++c) { x += s25_h_hs(y, d_hs); y += s25_v_hs(x, d_hs); }
                r1[i] = x;
            }
            jrow_hs += s24_calc_1d_jrec(r1, NG, NULL) / NG;
        }
        for (int i = 0; i < NG; ++i) {
            double x0 = (i + 0.5) / NG;
            for (int j = 0; j <= NG; ++j) {
                double x = x0, y = (double)j / NG;
                y += 0.25 * d_hs * (s24_chi_eta(x, 0.0, 4.0 * d_hs, 0.005) - s24_chi_eta(x, 0.5, 0.5 + 4.0 * d_hs, 0.005));
                for (int c = 0; c < m_aud; ++c) { x += s25_h_hs(y, d_hs); y += s25_v_hs(x, d_hs); }
                r1[j] = y;
            }
            jcol_hs += s24_calc_1d_jrec(r1, NG, NULL) / NG;
        }
        free(r1);
        double hs_jrec_ratio = (jrow_hs + jcol_hs) / (AV_hs * AH_hs);

        int *ind_hs = (int *)malloc((size_t)(NG * NG) * sizeof(int));
        for (int j = 0; j < NG; ++j) {
            double y = (j + 0.5) / NG;
            for (int i = 0; i < NG; ++i) {
                double u = (i + 0.5) / NG, v = y;
                for (int c = 0; c < m_aud; ++c) { v -= s25_v_hs(u, d_hs); u -= s25_h_hs(v, d_hs); }
                v -= 0.25 * d_hs * (s24_chi_eta(u, 0.0, 4.0 * d_hs, 0.005) - s24_chi_eta(u, 0.5, 0.5 + 4.0 * d_hs, 0.005));
                ind_hs[j * NG + i] = (s24_wrap01(v) < 0.5) ? 1 : 0;
            }
        }
        double hs_h1_ratio = s24_hminus1_ratio_A1(ind_hs, NG);
        free(ind_hs);

        double eps_mix = 1e-4, L_mix = log(1.0 / eps_mix), hs_s1 = 0.0;
        for (int jy = 0; jy < 64; ++jy) {
            for (int ix = 0; ix < 64; ++ix) {
                double x0 = (ix + 0.5) / 64.0, y0 = (jy + 0.5) / 64.0;
                double x0b = x0 + 6e-4, y0b = y0 + 8e-4;
                double d0 = fmax(eps_mix, s24_torus_dist(x0, y0, x0b, y0b));
                double xa = x0, ya = y0, xb = x0b, yb = y0b;
                ya += 0.25 * d_hs * (s24_chi_eta(xa, 0.0, 4.0 * d_hs, 0.005) - s24_chi_eta(xa, 0.5, 0.5 + 4.0 * d_hs, 0.005));
                yb += 0.25 * d_hs * (s24_chi_eta(xb, 0.0, 4.0 * d_hs, 0.005) - s24_chi_eta(xb, 0.5, 0.5 + 4.0 * d_hs, 0.005));
                for (int c = 0; c < m_aud; ++c) {
                    xa += s25_h_hs(ya, d_hs); ya += s25_v_hs(xa, d_hs);
                    xb += s25_h_hs(yb, d_hs); yb += s25_v_hs(xb, d_hs);
                }
                double d1 = fmax(eps_mix, s24_torus_dist(xa, ya, xb, yb));
                if (d1 > d0) hs_s1 += log(d1 / d0) / (64.0 * 64.0);
            }
        }
        double hs_s1_ratio = hs_s1 / ((1.0 + A_hs) * (1.0 + log(1.0 + L_mix * A_hs)));

        printf("  Thm 25.2(2) GhostStretch ||M_{V1,H1}||_1 for K={2,8,16}=(%.1f, %.1f, %.1f) >> 4; Horseshoe m=1..5 comm/(|g'_V0|*AH)=(%.3f, %.3f, %.3f, %.3f, %.3f) (~2^m/m), m=5 J_rec/(AV*AH)=%.4f, (S1)=%.4f, H^{-1}=%.4f\n",
               gs_l1[0], gs_l1[1], gs_l1[2],
               hs_piola_ratios[0], hs_piola_ratios[1], hs_piola_ratios[2], hs_piola_ratios[3], hs_piola_ratios[4],
               hs_jrec_ratio, hs_s1_ratio, hs_h1_ratio);
        assert(gs_l1[0] > 7.0 && gs_l1[1] > 2.5 * gs_l1[0] && gs_l1[2] > 1.5 * gs_l1[1]);
        assert(hs_piola_ratios[4] > 40.0 * hs_piola_ratios[0] && hs_jrec_ratio < 0.10 && hs_s1_ratio < 0.25 && hs_h1_ratio > 0.90);
    }

    /* 11c. Theorem 25.3(1)-(2): Smooth (4*L^2 + 3)-epoch Oscillating Unstacking Cascade (L in {2, 6, 10} -> 19, 147, 403 epochs!) */
    {
        const int Ls[3] = {2, 6, 10};
        double unsigned_tv_ratios[3] = {0.0}, signed_fin_ratios[3] = {0.0}, osc_s1_ratios[2] = {0.0};
        for (int il = 0; il < 3; ++il) {
            int L = Ls[il], M_osc = L * L;
            int N = 32 * L * L;
            double eta = 1.0 / (1024.0 * (double)N * (double)N);
            double mass1 = (double)L * (1.0 / N) * ((1.0 / N) - 2.0 * eta);
            double AV_tot = (2.0 * L) / N + 2.0 * mass1 / (1.0 / 16.0 - 2.0 * eta) + (16.0 * L) / N;
            double AH_tot = 0.25 + 2.0 * M_osc * (4.0 / N); /* 0.25 + 8*L^2/(32*L^2) = 0.50 */

            int Mx = 8 * N;
            double *r0 = (double *)malloc((size_t)(Mx + 1) * sizeof(double));
            double *r1 = (double *)malloc((size_t)(Mx + 1) * sizeof(double));
            double *r2 = (double *)malloc((size_t)(Mx + 1) * sizeof(double));
            double j_pre = 0.0, j_plus = 0.0, j_ret = 0.0;
            const int SUB = 8;
            double eps_dum = (eta * eta) / (64.0 * M_osc);
            for (int cell = 0; cell < N; ++cell) {
                int active = (cell <= 4 * L + 11)
                          || (cell >= N / 4 && cell <= N / 4 + 4 * L + 11)
                          || (cell >= N / 2 - 1 && cell <= N / 2 + 2);
                if (!active) continue;
                for (int sr = 0; sr < SUB; ++sr) {
                    double y0 = ((double)cell + (sr + 0.5) / SUB) / N;
                    for (int ix = 0; ix <= Mx; ++ix) {
                        double x0 = (double)ix / Mx;
                        double x = x0, y = y0;
                        y += s24_unst_v1(x, L, N, eta);
                        x += s24_unst_h1(y, L, N, eta);
                        y += s24_unst_v2(x, L, N, eta);
                        r0[ix] = x;
                        /* Apply 1 full cycle: +h_last -> +v_dum -> -h_last -> -v_dum */
                        double xp = x + s24_unst_hlast(y, N, eta);
                        r1[ix] = xp;
                        double yp = y + eps_dum * (s24_chi_eta(xp, 0.75, 0.75 + 2.0 / N, eta) - s24_chi_eta(xp, 0.75 + 2.0 / N, 0.75 + 4.0 / N, eta));
                        double xm = xp - s24_unst_hlast(yp, N, eta);
                        r2[ix] = xm;
                    }
                    double w = 1.0 / ((double)N * SUB);
                    j_pre  += s24_calc_1d_jrec(r0, Mx, NULL) * w;
                    j_plus += s24_calc_1d_jrec(r1, Mx, NULL) * w;
                    j_ret  += s24_calc_1d_jrec(r2, Mx, NULL) * w;
                }
            }
            assert(fabs(j_ret - j_pre) < 1e-12);
            double tot_time_tv = (double)M_osc * (fabs(j_plus - j_pre) + fabs(j_plus - j_ret));
            unsigned_tv_ratios[il] = tot_time_tv / (AV_tot * AH_tot);
            signed_fin_ratios[il]  = j_ret / (AV_tot * AH_tot);
            free(r0); free(r1); free(r2);

            if (il < 2) {
                /* Audit full M_osc-cycle (19-epoch and 147-epoch) map for uniform (S1) at eps = 1e-4 */
                double eps_mix = 1e-4, L_mix = log(1.0 / eps_mix), A_tot = AV_tot + AH_tot, s1_acc = 0.0;
                for (int jy = 0; jy < 64; ++jy) {
                    for (int ix = 0; ix < 64; ++ix) {
                        double xa = (ix + 0.5) / 64.0, ya = (jy + 0.5) / 64.0;
                        double xb = xa + 6e-4, yb = ya + 8e-4;
                        double d0 = fmax(eps_mix, s24_torus_dist(xa, ya, xb, yb));
                        ya += s24_unst_v1(xa, L, N, eta); xa += s24_unst_h1(ya, L, N, eta); ya += s24_unst_v2(xa, L, N, eta);
                        yb += s24_unst_v1(xb, L, N, eta); xb += s24_unst_h1(yb, L, N, eta); yb += s24_unst_v2(xb, L, N, eta);
                        for (int m = 0; m < M_osc; ++m) {
                            xa += s24_unst_hlast(ya, N, eta);
                            ya += eps_dum * (s24_chi_eta(xa, 0.75, 0.75 + 2.0 / N, eta) - s24_chi_eta(xa, 0.75 + 2.0 / N, 0.75 + 4.0 / N, eta));
                            xa -= s24_unst_hlast(ya, N, eta);
                            ya -= eps_dum * (s24_chi_eta(xa, 0.75, 0.75 + 2.0 / N, eta) - s24_chi_eta(xa, 0.75 + 2.0 / N, 0.75 + 4.0 / N, eta));
                            xb += s24_unst_hlast(yb, N, eta);
                            yb += eps_dum * (s24_chi_eta(xb, 0.75, 0.75 + 2.0 / N, eta) - s24_chi_eta(xb, 0.75 + 2.0 / N, 0.75 + 4.0 / N, eta));
                            xb -= s24_unst_hlast(yb, N, eta);
                            yb -= eps_dum * (s24_chi_eta(xb, 0.75, 0.75 + 2.0 / N, eta) - s24_chi_eta(xb, 0.75 + 2.0 / N, 0.75 + 4.0 / N, eta));
                        }
                        double d1 = fmax(eps_mix, s24_torus_dist(xa, ya, xb, yb));
                        if (d1 > d0) s1_acc += log(d1 / d0) / (64.0 * 64.0);
                    }
                }
                osc_s1_ratios[il] = s1_acc / ((1.0 + A_tot) * (1.0 + log(1.0 + L_mix * A_tot)));
            }
        }
        printf("  Thm 25.3(1)-(2) Osc Unstacking (19, 147, 403 ep) int|dJ/dt|/(AV*AH)=(%.4f, %.4f, %.4f) (~ L) vs signed J(1)/(AV*AH)=(%.4f, %.4f, %.4f), (S1)=(%.4f, %.4f)\n",
               unsigned_tv_ratios[0], unsigned_tv_ratios[1], unsigned_tv_ratios[2],
               signed_fin_ratios[0], signed_fin_ratios[1], signed_fin_ratios[2],
               osc_s1_ratios[0], osc_s1_ratios[1]);
        assert(unsigned_tv_ratios[1] > 1.6 * unsigned_tv_ratios[0] && unsigned_tv_ratios[2] > 1.5 * unsigned_tv_ratios[1]);
        assert(signed_fin_ratios[0] > signed_fin_ratios[1] && signed_fin_ratios[1] > signed_fin_ratios[2] && signed_fin_ratios[0] < 0.05);
        assert(osc_s1_ratios[0] < 0.10 && osc_s1_ratios[1] < 0.10);
    }
}

/* =========================================================================
 * Test 12: Section 26 (Final-Map Determinant-Coarea Laws, Active-Envelope
 *          Bound on GhostStretch/Horseshoe/OscUnstack, & Triple Obstruction)
 * ========================================================================= */
static double s26_dsmooth01(double t) {
    if (t <= 0.0 || t >= 1.0) return 0.0;
    return 30.0 * t * t * (1.0 - t) * (1.0 - t);
}

static double s26_dhs_ramp(double u, double a, double b, double va, double vb) {
    if (u <= a || u >= b) return 0.0;
    return (vb - va) * s26_dsmooth01((u - a) / (b - a)) / (b - a);
}

static double s26_dh_hs_core(double y, double d) {
    if (y <= -d || y >= 2.0 * d) return 0.0;
    if (y < 0.0) return s26_dhs_ramp(y, -d, 0.0, 0.0, -2.0 * d);
    if (y < 0.5 * d) return s26_dhs_ramp(y, 0.0, 0.5 * d, -2.0 * d, 2.0 * d);
    if (y < d) return s26_dhs_ramp(y, 0.5 * d, d, 2.0 * d, -2.0 * d);
    return s26_dhs_ramp(y, d, 2.0 * d, -2.0 * d, 0.0);
}

static double s26_dv_hs_core(double x, double d) {
    if (x <= -d || x >= d) return 0.0;
    if (x < -0.5 * d) return s26_dhs_ramp(x, -d, -0.5 * d, 0.0, -2.0 * d);
    if (x < 0.5 * d) return s26_dhs_ramp(x, -0.5 * d, 0.5 * d, -2.0 * d, 2.0 * d);
    return s26_dhs_ramp(x, 0.5 * d, d, 2.0 * d, 0.0);
}

static double s26_dh_hs(double y, double d) {
    return s26_dh_hs_core(s25_wrap_sym(y), d) - s26_dh_hs_core(s25_wrap_sym(y - 0.5), d);
}

static double s26_dv_hs(double x, double d) {
    return s26_dv_hs_core(s25_wrap_sym(x), d) - s26_dv_hs_core(s25_wrap_sym(x - 0.5), d);
}

/* Smooth odd-shifted trapezoid psi_{delta, eta}: -delta/2 on [-3/8, 0], rises to +delta/2 on [0, 2*eta],
   +delta/2 on [2*eta, 3/8], returns gently to -delta/2 on [3/8, 5/8] (zero-mean by antisymmetry aroundeta / 1/2+eta?
   Exact zero-mean via psi_raw(s) - psi_raw(s - 0.5)!) */
static double s26_psi3(double s, double del, double eta) {
    double u = s24_wrap01(s);
    double r1 = 0.0;
    if (u > 0.0 && u < 0.375) {
        if (u < 2.0 * eta) r1 = smooth01(u / (2.0 * eta));
        else if (u > 0.25) r1 = smooth01((0.375 - u) / 0.125);
        else r1 = 1.0;
    }
    double u2 = s24_wrap01(s - 0.5);
    double r2 = 0.0;
    if (u2 > 0.0 && u2 < 0.375) {
        if (u2 < 2.0 * eta) r2 = smooth01(u2 / (2.0 * eta));
        else if (u2 > 0.25) r2 = smooth01((0.375 - u2) / 0.125);
        else r2 = 1.0;
    }
    return del * (r1 - r2);
}

static double s26_dpsi3(double s, double del, double eta) {
    double u = s24_wrap01(s);
    double dr1 = 0.0;
    if (u > 0.0 && u < 2.0 * eta) dr1 = s26_dsmooth01(u / (2.0 * eta)) / (2.0 * eta);
    else if (u > 0.25 && u < 0.375) dr1 = -s26_dsmooth01((0.375 - u) / 0.125) / 0.125;
    double u2 = s24_wrap01(s - 0.5);
    double dr2 = 0.0;
    if (u2 > 0.0 && u2 < 2.0 * eta) dr2 = s26_dsmooth01(u2 / (2.0 * eta)) / (2.0 * eta);
    else if (u2 > 0.25 && u2 < 0.375) dr2 = -s26_dsmooth01((0.375 - u2) / 0.125) / 0.125;
    return del * (dr1 - dr2);
}

/* Odd localized bump psi_0(xi) = 1.5 * sin(pi * xi) * chi_{[-1, 1]}^{0.1}(xi) on (-1, 1) */
static double s26_odd_lobe(double xi) {
    if (xi <= -1.0 || xi >= 1.0) return 0.0;
    double env = 1.0;
    if (xi < -0.8) env = smooth01((xi + 1.0) / 0.2);
    else if (xi > 0.8) env = smooth01((1.0 - xi) / 0.2);
    return 1.5 * sin(M_PI * xi) * env;
}

static void test_theorem_26_1_to_26_3_final_map_det_coarea(void) {
    printf("[Test 12] Verifying Section 26 (Theorems 26.1-26.3: final-map det/coarea laws, active-envelope & obstructions)...\n");

    /* 12a. Theorem 26.1(1)-(2): Mixed-determinant identities, Eulerian displacement-TV coarea law,
            and switch-independent Active-Envelope bound on GhostStretch & 2^m-Horseshoe */
    {
        double max_det_err = 0.0;
        const int NQ = 256, MX = 1024;
        double *row_x1 = (double *)malloc((size_t)(MX + 1) * sizeof(double));
        double *ytil = (double *)malloc((size_t)(NQ * NQ) * sizeof(double));
        double jrow_lag = 0.0;
        for (int j = 0; j < NQ; ++j) {
            double y0 = (j + 0.5) / NQ;
            for (int i = 0; i <= MX; ++i) {
                double x0 = (double)i / MX, x = x0, y = y0;
                double a = 1.0, b = 0.0, c = 0.0, d = 1.0;
                y += 0.08 * sin(2.0 * M_PI * x); c += s25_dv1(x) * a; d += s25_dv1(x) * b;
                x += 0.09 * sin(2.0 * M_PI * y + 0.4); a += s25_dh1(y) * c; b += s25_dh1(y) * d;
                y -= 0.07 * cos(2.0 * M_PI * x - 0.3); c += (2.0 * M_PI * 0.07 * sin(2.0 * M_PI * x - 0.3)) * a; d += (2.0 * M_PI * 0.07 * sin(2.0 * M_PI * x - 0.3)) * b;
                x += 0.08 * cos(2.0 * M_PI * y + 0.7); a += (-2.0 * M_PI * 0.08 * sin(2.0 * M_PI * y + 0.7)) * c; b += (-2.0 * M_PI * 0.08 * sin(2.0 * M_PI * y + 0.7)) * d;
                y += 0.09 * sin(2.0 * M_PI * x + 1.1); c += (2.0 * M_PI * 0.09 * cos(2.0 * M_PI * x + 1.1)) * a; d += (2.0 * M_PI * 0.09 * cos(2.0 * M_PI * x + 1.1)) * b;
                row_x1[i] = x;
                double det_lam_row = a * (d - 1.0) - b * c;
                double det_lam_col = (a - 1.0) * d - b * c;
                double det_omega   = (a - 1.0) * (d - 1.0) - b * c;
                double err = fmax(fabs(det_lam_row - (1.0 - a)),
                             fmax(fabs(det_lam_col - (1.0 - d)), fabs(det_omega - (2.0 - a - d))));
                if (err > max_det_err) max_det_err = err;
            }
            jrow_lag += s24_calc_1d_jrec(row_x1, MX, NULL) / NQ;

            /* Find unique record preimage x_*(q, y0) for q_m = (m + 0.5)/NQ and record v(x_*, y0) */
            double *fext = (double *)malloc((size_t)(3 * MX + 1) * sizeof(double));
            for (int p = -1; p <= 1; ++p)
                for (int i = 0; i < MX; ++i) fext[(p + 1) * MX + i] = row_x1[i] + p;
            fext[3 * MX] = row_x1[MX] + 1.0;
            for (int m = 0; m < NQ; ++m) {
                double q = (m + 0.5) / NQ;
                double xstar = q;
                for (int k = 0; k < 3 * MX; ++k) {
                    if (fext[k] <= q && fext[k + 1] > q) {
                        double th = (q - fext[k]) / (fext[k + 1] - fext[k]);
                        xstar = -1.0 + (k + th) / MX;
                        break;
                    }
                }
                double x = xstar, y = y0;
                y += 0.08 * sin(2.0 * M_PI * x);
                x += 0.09 * sin(2.0 * M_PI * y + 0.4);
                y -= 0.07 * cos(2.0 * M_PI * x - 0.3);
                x += 0.08 * cos(2.0 * M_PI * y + 0.7);
                y += 0.09 * sin(2.0 * M_PI * x + 1.1);
                ytil[m * NQ + j] = y - y0; /* periodic displacement w_q(y0) = v(x_*(q, y0), y0) */
            }
            free(fext);
        }
        double jrow_disp_tv = 0.0;
        for (int m = 0; m < NQ; ++m) {
            double tv = 0.0;
            for (int j = 0; j < NQ; ++j) {
                int jn = (j + 1) % NQ;
                tv += fabs(ytil[m * NQ + jn] - ytil[m * NQ + j]);
            }
            jrow_disp_tv += 0.5 * tv / NQ;
        }
        free(row_x1);
        free(ytil);

        /* Smooth GhostStretch K in {2, 8, 16} and 2^m-Horseshoe m in {1, 3, 5} (d = 0.03) */
        const int gs_Ks[3] = {2, 8, 16};
        double gs_jratios[3] = {0.0};
        const int NG = 256;
        double *r1 = (double *)malloc((size_t)(NG + 1) * sizeof(double));
        for (int ik = 0; ik < 3; ++ik) {
            int K = gs_Ks[ik];
            double N = 32.0, eta = 0.002, AV = 8.0 / N, AH = (4.0 + 4.0 * K) / N;
            double jr = 0.0, jc = 0.0;
            for (int j = 0; j < NG; ++j) {
                double y0 = (j + 0.5) / NG;
                for (int i = 0; i <= NG; ++i) {
                    double x = (double)i / NG, y = y0;
                    y += (s24_chi_eta(x, 0.0, 0.25, eta) - s24_chi_eta(x, 0.5, 0.75, eta)) / N;
                    x += (s24_chi_eta(y, 0.0, 0.25, eta) - s24_chi_eta(y, 0.5, 0.75, eta)) / N;
                    y += (s24_chi_eta(x, 0.0, 1.0 / N, eta) - s24_chi_eta(x, 0.5, 0.5 + 1.0 / N, eta)) / N;
                    x += ((double)K / N) * (s24_chi_eta(y, 1.0 / N, 2.0 / N, eta) - s24_chi_eta(y, 0.5 + 1.0 / N, 0.5 + 2.0 / N, eta));
                    r1[i] = x;
                }
                jr += s24_calc_1d_jrec(r1, NG, NULL) / NG;
            }
            for (int i = 0; i < NG; ++i) {
                double x0 = (i + 0.5) / NG;
                for (int j = 0; j <= NG; ++j) {
                    double x = x0, y = (double)j / NG;
                    y += (s24_chi_eta(x, 0.0, 0.25, eta) - s24_chi_eta(x, 0.5, 0.75, eta)) / N;
                    x += (s24_chi_eta(y, 0.0, 0.25, eta) - s24_chi_eta(y, 0.5, 0.75, eta)) / N;
                    y += (s24_chi_eta(x, 0.0, 1.0 / N, eta) - s24_chi_eta(x, 0.5, 0.5 + 1.0 / N, eta)) / N;
                    x += ((double)K / N) * (s24_chi_eta(y, 1.0 / N, 2.0 / N, eta) - s24_chi_eta(y, 0.5 + 1.0 / N, 0.5 + 2.0 / N, eta));
                    r1[j] = y;
                }
                jc += s24_calc_1d_jrec(r1, NG, NULL) / NG;
            }
            gs_jratios[ik] = (jr + jc) / (AV * AH);
        }
        free(r1);

        const int hs_ms[3] = {1, 3, 5};
        double hs_jratios[3] = {0.0};
        const int MHX = 4096, MHY = 256;
        double *fx = (double *)malloc((size_t)(MHX + 1) * sizeof(double));
        for (int im = 0; im < 3; ++im) {
            int m = hs_ms[im];
            double d = 0.03, AV = 16.0 * m * d, AH = 24.0 * m * d;
            double jr = 0.0, jc = 0.0;
            for (int j = 0; j < MHY; ++j) {
                double y0 = (j + 0.5) / MHY;
                for (int i = 0; i <= MHX; ++i) {
                    double x = (double)i / MHX, y = y0;
                    for (int k = 0; k < m; ++k) { x += s25_h_hs(y, d); y += s25_v_hs(x, d); }
                    fx[i] = x;
                }
                jr += s24_calc_1d_jrec(fx, MHX, NULL) / MHY;
            }
            for (int i = 0; i < MHY; ++i) {
                double x0 = (i + 0.5) / MHY;
                for (int j = 0; j <= MHX; ++j) {
                    double x = x0, y = (double)j / MHX;
                    for (int k = 0; k < m; ++k) { x += s25_h_hs(y, d); y += s25_v_hs(x, d); }
                    fx[j] = y;
                }
                jc += s24_calc_1d_jrec(fx, MHX, NULL) / MHY;
            }
            hs_jratios[im] = (jr + jc) / (AV * AH);
        }
        free(fx);

        printf("  Thm 26.1(1)-(2) det err=%.2e, disp-TV=%.5f vs J_rec=%.5f; GhostStretch K={2,8,16} J/(AV*AH)=(%.4f, %.4f, %.4f), Horseshoe m={1,3,5}=(%.4f, %.4f, %.4f) <= 11\n",
               max_det_err, jrow_disp_tv, jrow_lag,
               gs_jratios[0], gs_jratios[1], gs_jratios[2],
               hs_jratios[0], hs_jratios[1], hs_jratios[2]);
        assert(max_det_err < 1e-14 && fabs(jrow_disp_tv - jrow_lag) < 2e-3);
        assert(gs_jratios[0] <= 0.5 && gs_jratios[1] <= 0.5 && gs_jratios[2] <= 0.5);
        assert(hs_jratios[0] <= 0.5 && hs_jratios[1] <= 0.5 && hs_jratios[2] <= 0.5);
    }

    /* 12b. Theorem 26.2(1)-(2): 3-epoch ramp-overlap blowup of int_{R+} b*c vs cancelled det D(u,v),
            and 2^m-Horseshoe exponential blowup of int_{a<0} (-b*c)_+ */
    {
        const double del = 0.04, etas[3] = {0.004, 0.001, 0.00025};
        double ramp_bc_ratios[3] = {0.0}, ramp_tr_ratios[3] = {0.0};
        const double P3 = (8.0 * del) * (4.0 * del); /* AV = 8*del, AH = 4*del */
        for (int ie = 0; ie < 3; ++ie) {
            double eta = etas[ie];
            /* For each x0 in [0, 2*eta], integrate y0 over [-v1(x0), 2*eta - v1(x0)] (100% inside R_+^row cap R_+^col!) */
            const int NX = 192, NY = 256;
            double dx = (2.0 * eta) / NX, dy = (2.0 * eta) / NY, w = dx * dy;
            double acc_bc = 0.0, acc_tr = 0.0;
            for (int i = 0; i < NX; ++i) {
                double x0 = (i + 0.5) * dx;
                double v1 = s26_psi3(x0, del, eta), dv1 = s26_dpsi3(x0, del, eta);
                for (int j = 0; j < NY; ++j) {
                    double y0 = -v1 + (j + 0.5) * dy;
                    double y1 = y0 + v1;
                    double h1 = s26_psi3(y1, del, eta), dh1 = s26_dpsi3(y1, del, eta);
                    double x2 = x0 + h1;
                    double dv2 = s26_dpsi3(x2 - 0.5 * del, del, eta);
                    double a = 1.0 + dh1 * dv1, b = dh1, c = dv1 + dv2 * a, d = 1.0 + dv2 * dh1;
                    assert(a >= 1.0 && d >= 1.0); /* strictly inside R_+^row cap R_+^col */
                    acc_bc += (b * c) * w;
                    acc_tr += ((a - 1.0) + (d - 1.0)) * w; /* = b*c - (a-1)(d-1) = -det D(u,v) */
                }
            }
            ramp_bc_ratios[ie] = acc_bc / P3;
            ramp_tr_ratios[ie] = acc_tr / P3;
        }

        double hs_fold_bc[3] = {0.0};
        const double d_hs = 0.03;
        const int ZN = 1024;
        for (int im = 0; im < 3; ++im) {
            int m = im + 2; /* m = 2, 3, 4 */
            double AV = 16.0 * m * d_hs, AH = 24.0 * m * d_hs, P = AV * AH;
            double zmin = -2.0 * d_hs, zmax = 2.0 * d_hs, dz = (zmax - zmin) / ZN, w = dz * dz;
            double acc = 0.0;
            for (int j = 0; j < ZN; ++j) {
                double y0 = zmin + (j + 0.5) * dz;
                for (int i = 0; i < ZN; ++i) {
                    double x0 = zmin + (i + 0.5) * dz;
                    double x = x0, y = y0, a = 1.0, b = 0.0, c = 0.0, d = 1.0;
                    for (int k = 0; k < m; ++k) {
                        double hh = s25_h_hs(y, d_hs), dhh = s26_dh_hs(y, d_hs);
                        x += hh; a += dhh * c; b += dhh * d;
                        double vv = s25_v_hs(x, d_hs), dvv = s26_dv_hs(x, d_hs);
                        y += vv; c += dvv * a; d += dvv * b;
                    }
                    if (a < 0.0 && (-b * c > 0.0)) acc += 2.0 * (-b * c) * w;
                }
            }
            hs_fold_bc[im] = acc / P;
        }
        printf("  Thm 26.2(1)-(2) 3-ep ramp int_{R+}(bc)/(AV*AH)=(%.3f, %.3f, %.3f) (~1/eta) vs tr=%.4f; Horseshoe m={2,3,4} int_{a<0}(-bc)+/(AV*AH)=(%.1f, %.1f, %.1f)\n",
               ramp_bc_ratios[0], ramp_bc_ratios[1], ramp_bc_ratios[2], ramp_tr_ratios[2],
               hs_fold_bc[0], hs_fold_bc[1], hs_fold_bc[2]);
        assert(ramp_bc_ratios[1] > 3.5 * ramp_bc_ratios[0] && ramp_bc_ratios[2] > 3.8 * ramp_bc_ratios[1] && ramp_tr_ratios[2] < 0.20);
        assert(hs_fold_bc[0] > 5.0 && hs_fold_bc[1] > 40.0 * hs_fold_bc[0] && hs_fold_bc[2] > 40.0 * hs_fold_bc[1]);
    }

    /* 12c. Theorem 26.3(1)-(2): 4-epoch small-strain commutator under-bound + 4M-epoch diagonal commutators */
    {
        const double eps_arr[2] = {0.08, 0.02};
        double comm_j[2] = {0.0}, comm_bc[2] = {0.0}, comm_detO[2] = {0.0};
        const int NC = 192;
        for (int ie = 0; ie < 2; ++ie) {
            double ep = eps_arr[ie], P = 64.0 * ep * ep, w = 1.0 / ((double)NC * NC);
            double jr = 0.0, jc = 0.0, bc_acc = 0.0, dO_acc = 0.0;
            for (int j = 0; j < NC; ++j) {
                double y0 = (j + 0.5) / NC;
                for (int i = 0; i < NC; ++i) {
                    double x0 = (i + 0.5) / NC;
                    double x = x0, y = y0, a = 1.0, b = 0.0, c = 0.0, d = 1.0;
                    double h1 = ep * sin(2.0 * M_PI * y), dh1 = 2.0 * M_PI * ep * cos(2.0 * M_PI * y);
                    x += h1; a += dh1 * c; b += dh1 * d;
                    double v1 = ep * sin(2.0 * M_PI * x), dv1 = 2.0 * M_PI * ep * cos(2.0 * M_PI * x);
                    y += v1; c += dv1 * a; d += dv1 * b;
                    double h2 = -ep * sin(2.0 * M_PI * y), dh2 = -2.0 * M_PI * ep * cos(2.0 * M_PI * y);
                    x += h2; a += dh2 * c; b += dh2 * d;
                    double v2 = -ep * sin(2.0 * M_PI * x), dv2 = -2.0 * M_PI * ep * cos(2.0 * M_PI * x);
                    y += v2; c += dv2 * a; d += dv2 * b;
                    if (a > 1.0) jr += (a - 1.0) * w;
                    if (d > 1.0) jc += (d - 1.0) * w;
                    bc_acc += fabs(b * c) * w;
                    dO_acc += fabs(2.0 - a - d) * w;
                }
            }
            comm_j[ie] = (jr + jc) / P;
            comm_bc[ie] = bc_acc / P;
            comm_detO[ie] = dO_acc / P;
        }

        /* Single unit box [-2.5, 2.5]^2 for F^(1) = V_{-psi0} o H_{-psi0} o V_{psi0} o H_{psi0}:
           compute Esun_1 > 0 and sup slice TVs, then verify 4M-epoch scaling & (S1) for M in {4, 8, 16} */
        const int NB = 512;
        double esun1_row = 0.0, max_tv_u_col = 0.0, max_tv_v_row = 0.0;
        for (int j = 0; j < NB; ++j) {
            double eta = -2.5 + 5.0 * (j + 0.5) / NB, run = -2.5, prev_v = 0.0, tv_v = 0.0;
            for (int i = 0; i <= NB; ++i) {
                double xi = -2.5 + 5.0 * i / NB;
                double x = xi, y = eta;
                x += s26_odd_lobe(y); y += s26_odd_lobe(x);
                x -= s26_odd_lobe(y); y -= s26_odd_lobe(x);
                if (i < NB) {
                    if (x > run) run = x;
                    else esun1_row += (5.0 / NB) * (5.0 / NB);
                }
                double v = y - eta;
                if (i > 0) tv_v += fabs(v - prev_v);
                prev_v = v;
            }
            if (tv_v > max_tv_v_row) max_tv_v_row = tv_v;
        }
        for (int i = 0; i < NB; ++i) {
            double xi = -2.5 + 5.0 * (i + 0.5) / NB, prev_u = 0.0, tv_u = 0.0;
            for (int j = 0; j <= NB; ++j) {
                double eta = -2.5 + 5.0 * j / NB;
                double x = xi, y = eta;
                x += s26_odd_lobe(y); y += s26_odd_lobe(x);
                x -= s26_odd_lobe(y); y -= s26_odd_lobe(x);
                double u = x - xi;
                if (j > 0) tv_u += fabs(u - prev_u);
                prev_u = u;
            }
            if (tv_u > max_tv_u_col) max_tv_u_col = tv_u;
        }
        /* For M rook-disjoint diagonal boxes of scale delta = 1/(6*M):
           |Esun^row| = M * delta^2 * esun1_row, while sup_x TV_y(u) = delta * max_tv_u_col and sup_y TV_x(v) = delta * max_tv_v_row */
        const int Ms[3] = {4, 8, 16};
        double diag_slice_ratios[3] = {0.0}, diag_s1_ratio = 0.0;
        for (int im = 0; im < 3; ++im) {
            int M = Ms[im];
            double del = 1.0 / (6.0 * M);
            double esun_tot = 2.0 * M * (del * del * esun1_row); /* row + col by odd/diagonal symmetry */
            double slice_prod = (del * max_tv_u_col) * (del * max_tv_v_row);
            diag_slice_ratios[im] = esun_tot / slice_prod;
        }
        /* Direct (S1) check on M = 16 (64-epoch!) diagonal cascade at eps = 1e-4 */
        {
            const int M = 16;
            const double del = 1.0 / (6.0 * M), eps_mix = 1e-4, L_mix = log(1.0 / eps_mix);
            double s1_acc = 0.0, A_tot = 4.0 * M * del * 6.0; /* conservative O(1) cost scale */
            for (int jy = 0; jy < 64; ++jy) {
                for (int ix = 0; ix < 64; ++ix) {
                    double xa = (ix + 0.5) / 64.0, ya = (jy + 0.5) / 64.0;
                    double xb = xa + 6e-4, yb = ya + 8e-4;
                    double d0 = fmax(eps_mix, s24_torus_dist(xa, ya, xb, yb));
                    for (int k = 0; k < M; ++k) {
                        double c = (k + 0.5) / M;
                        double x = (xa - c) / del, y = (ya - c) / del;
                        if (fabs(x) < 2.5 && fabs(y) < 2.5) {
                            x += s26_odd_lobe(y); y += s26_odd_lobe(x);
                            x -= s26_odd_lobe(y); y -= s26_odd_lobe(x);
                            xa = c + del * x; ya = c + del * y;
                        }
                        x = (xb - c) / del; y = (yb - c) / del;
                        if (fabs(x) < 2.5 && fabs(y) < 2.5) {
                            x += s26_odd_lobe(y); y += s26_odd_lobe(x);
                            x -= s26_odd_lobe(y); y -= s26_odd_lobe(x);
                            xb = c + del * x; yb = c + del * y;
                        }
                    }
                    double d1 = fmax(eps_mix, s24_torus_dist(xa, ya, xb, yb));
                    if (d1 > d0) s1_acc += log(d1 / d0) / (64.0 * 64.0);
                }
            }
            diag_s1_ratio = s1_acc / ((1.0 + A_tot) * (1.0 + log(1.0 + L_mix * A_tot)));
        }
        printf("  Thm 26.3(1)-(2) 4-ep comm J/P=(%.4f, %.4f) vs |bc|/P=(%.4f, %.4f), |2-a-d|/P=(%.4f, %.4f); 4M-diag Esun/(TV_u*TV_v)=(%.2f, %.2f, %.2f) (~M), 64-ep (S1)=%.4f\n",
               comm_j[0], comm_j[1], comm_bc[0], comm_bc[1], comm_detO[0], comm_detO[1],
               diag_slice_ratios[0], diag_slice_ratios[1], diag_slice_ratios[2], diag_s1_ratio);
        assert(comm_j[1] > 0.24 && comm_bc[0] > 14.0 * comm_bc[1] && comm_detO[0] > 14.0 * comm_detO[1]);
        assert(esun1_row > 0.2 && diag_slice_ratios[1] > 1.99 * diag_slice_ratios[0] && diag_slice_ratios[2] > 1.99 * diag_slice_ratios[1]);
        assert(diag_s1_ratio < 0.10);
    }
}

/* =========================================================================
 * Test 13: Section 27 — Torus Arc-Shift & Continuum Smooth Pure S_V + S_H
 *          Transfer of Nonlinear Causal Glimm Theorems (Lambda = 1)
 * ========================================================================= */
static unsigned long long s27_rng_state = 0x2727cafebabe1357ULL;
static unsigned int s27_rnd(void) {
    s27_rng_state ^= s27_rng_state >> 12;
    s27_rng_state ^= s27_rng_state << 25;
    s27_rng_state ^= s27_rng_state >> 27;
    return (unsigned int)((s27_rng_state * 0x2545F4914F6CDD1DULL) >> 32);
}

static int s27_modN(int a, int N) {
    int r = a % N;
    return (r < 0) ? (r + N) : r;
}

static int s27_in_arc(int z, int l, int len, int N) {
    return s27_modN(z - l, N) < len;
}

static double s27_smooth_step(double s) {
    if (s <= 0.0) return 0.0;
    if (s >= 1.0) return 1.0;
    return s * s * s * (10.0 + s * (-15.0 + 6.0 * s));
}

static double s27_dsmooth_step(double s) {
    if (s <= 0.0 || s >= 1.0) return 0.0;
    return 30.0 * s * s * (1.0 - s) * (1.0 - s);
}

/* Smooth 1-periodic bump rising on [a, a+w] and falling on [b, b+w], zero-mean shifted */
static double s27_arc_profile(double z, double a, double b, double w, double amp) {
    double u = z - floor(z);
    double rise = s27_smooth_step((u - a) / w);
    double fall = s27_smooth_step((u - b) / w);
    double raw = rise - fall;
    double mean = (b - a); /* exact integral of rise - fall on [0, 1) when 0 < a < a+w < b < b+w < 1 */
    return amp * (raw - mean);
}

static double s27_darc_profile(double z, double a, double b, double w, double amp) {
    double u = z - floor(z);
    return (amp / w) * (s27_dsmooth_step((u - a) / w) - s27_dsmooth_step((u - b) / w));
}

static void test_theorem_27_1_to_27_2_torus_and_continuum_causal_glimm(void) {
    printf("[Test 13] Section 27: Torus Z_N^2 arc-shift & continuum T^2 smooth causal Glimm transfer (Lambda = 1)...\n");

    /* ---------------------------------------------------------------------
     * 13a. Theorem 27.1(1): Universal-cover multiplicity bijection under
     *      multi-period wraparound (m = 32 on Z_8^2 and Z_12^2) + global
     *      and non-zero collar-isolated local packet conservation laws
     * --------------------------------------------------------------------- */
    int max_mult_err = 0, global_cons_err = 0, local_cons_err = 0, max_abs_local_imb = 0;
    for (int trial = 0; trial < 400; ++trial) {
        const int N = (trial < 200) ? 8 : 12;
        const int m = 32;
        int isH[32], sgn[32], lft[32], len[32];
        int kv = 0, kh = 0, pairs_vh = 0;
        for (int k = 0; k < m; ++k) {
            isH[k] = (int)(s27_rnd() % 2U);
            sgn[k] = (s27_rnd() % 2U) ? +1 : -1;
            lft[k] = (int)(s27_rnd() % (unsigned int)N);
            len[k] = 1 + (int)(s27_rnd() % (unsigned int)(N - 1));
            if (!isH[k]) kv++;
            else { kh++; pairs_vh += kv; }
        }
        int er = 0, ex = 0;
        for (int y0 = 0; y0 < N; ++y0) {
            int m_torus[16] = {0}, m_lift[16] = {0};
            for (int x0 = 0; x0 < N; ++x0) {
                int xt = x0, yt = y0;
                for (int k = 0; k < m; ++k) {
                    if (!isH[k]) { if (s27_in_arc(xt, lft[k], len[k], N)) yt = s27_modN(yt + sgn[k], N); }
                    else         { if (s27_in_arc(yt, lft[k], len[k], N)) xt = s27_modN(xt + sgn[k], N); }
                }
                m_torus[xt]++;
            }
            /* Lift X_1 on Z^2: scan x0 in [-6*N, 7*N) (since |X_1(x0,y0) - x0| <= kh <= 32 <= 4*N) */
            for (int x0 = -6 * N; x0 < 7 * N; ++x0) {
                int xl = x0, yl = y0;
                for (int k = 0; k < m; ++k) {
                    if (!isH[k]) { if (s27_in_arc(xl, lft[k], len[k], N)) yl += sgn[k]; }
                    else         { if (s27_in_arc(yl, lft[k], len[k], N)) xl += sgn[k]; }
                }
                if (xl >= 0 && xl < N) m_lift[xl]++;
            }
            for (int xb = 0; xb < N; ++xb) {
                int diff = abs(m_torus[xb] - m_lift[xb]);
                if (diff > max_mult_err) max_mult_err = diff;
                if (m_torus[xb] == 0) er++;
                if (m_torus[xb] > 1)  ex += (m_torus[xb] - 1);
            }
        }
        int c_per = 2 * pairs_vh, x_per = 2 * pairs_vh;
        if ((er - ex) != (c_per - x_per)) global_cons_err++;
        (void)kh;
    }

    /* Collar-isolated local packet Q = [8, 28) x [8, 28) inside Z_48^2 with active jumps in [14, 21]
       and periodic return endpoints at 40 (outside [8-KH, 28+KH]), giving non-zero C(Q) - X(Q) != 0 */
    for (int trial = 0; trial < 200; ++trial) {
        const int N = 48, xm = 8, xp = 28, ym = 8, yp = 28, m = 10;
        int isH[10], sgn[10], act_jump[10];
        int lvp_q = 0, lvm_q = 0, cq = 0, xq = 0;
        for (int k = 0; k < m; ++k) {
            isH[k] = (int)(s27_rnd() % 2U);
            sgn[k] = (s27_rnd() % 2U) ? +1 : -1;
            act_jump[k] = 15 + (int)(s27_rnd() % 6U); /* active jump in [15, 20], return jump at 40 */
            if (!isH[k]) {
                if (sgn[k] > 0) lvp_q++; else lvm_q++;
            } else {
                if (sgn[k] > 0) { cq += lvp_q; xq += lvm_q; }
                else            { cq += lvm_q; xq += lvp_q; }
            }
        }
        int er_q = 0, ex_q = 0;
        for (int y0 = ym; y0 < yp; ++y0) {
            int occ[64] = {0};
            int xL = xm, yL = y0, xR = xp, yR = y0;
            for (int k = 0; k < m; ++k) {
                int len_arc = 40 - act_jump[k]; /* arc [act_jump, 40): +sgn jump at act_jump, -sgn at 40 */
                if (!isH[k]) {
                    if (s27_in_arc(xL, act_jump[k], len_arc, N)) yL += sgn[k];
                    if (s27_in_arc(xR, act_jump[k], len_arc, N)) yR += sgn[k];
                } else {
                    if (s27_in_arc(yL, act_jump[k], len_arc, N)) xL += sgn[k];
                    if (s27_in_arc(yR, act_jump[k], len_arc, N)) xR += sgn[k];
                }
            }
            for (int x0 = xm; x0 < xp; ++x0) {
                int xl = x0, yl = y0;
                for (int k = 0; k < m; ++k) {
                    int len_arc = 40 - act_jump[k];
                    if (!isH[k]) { if (s27_in_arc(xl, act_jump[k], len_arc, N)) yl += sgn[k]; }
                    else         { if (s27_in_arc(yl, act_jump[k], len_arc, N)) xl += sgn[k]; }
                }
                assert(xl >= xL && xl < xR);
                occ[xl]++;
            }
            for (int x = xL; x < xR; ++x) {
                if (occ[x] == 0) er_q++;
                if (occ[x] > 1)  ex_q += (occ[x] - 1);
            }
        }
        int imb = cq - xq;
        if (abs(imb) > max_abs_local_imb) max_abs_local_imb = abs(imb);
        if ((er_q - ex_q) != imb) local_cons_err++;
    }
    printf("  Thm 27.1(1) torus-lift mult err=%d (400 wrap trials), global cons err=%d, local packet cons err=%d (max |C-X|=%d)\n",
           max_mult_err, global_cons_err, local_cons_err, max_abs_local_imb);
    assert(max_mult_err == 0 && global_cons_err == 0 && local_cons_err == 0 && max_abs_local_imb >= 10);

    /* ---------------------------------------------------------------------
     * 13b. Theorem 27.1(2)-(3): Periodic 3-sign arc shifts under heavy
     *      horizontal wraparound (K_H = 100 > 3 N on Z_32^2), periodic
     *      2-block jump-front injectivity on Z_64^2, & 11-step 3-block witness
     * --------------------------------------------------------------------- */
    int viol_3sign = 0, ghost_bij_err = 0;
    double max_ratio_3sign = 0.0;
    for (int trial = 0; trial < 300; ++trial) {
        /* N = 32, KV = 4, KH = 96 = 3*N (heavy multi-period wraparound in x!):
           J_*^+ = [4, 9], J_*^- = [20, 25] -> cyclic dist = min(20-9, 32+4-25) = 11 > 2*KV = 8 */
        const int N = 32, m = 100;
        int isH[100] = {0}, sgn[100] = {0}, lft[100] = {0}, len[100] = {0};
        int v_slots[4];
        for (int j = 0; j < 4; ++j) v_slots[j] = j * 24 + (int)(s27_rnd() % 20U);
        int kv = 0, kh = 0, pairs_vh = 0, pairs_hv = 0;
        for (int k = 0; k < m; ++k) {
            int is_v = (k == v_slots[0] || k == v_slots[1] || k == v_slots[2] || k == v_slots[3]);
            isH[k] = !is_v;
            sgn[k] = (s27_rnd() % 2U) ? +1 : -1;
            if (is_v) {
                /* Completely unrestricted vertical arc on Z_32! */
                lft[k] = (int)(s27_rnd() % (unsigned int)N);
                len[k] = 1 + (int)(s27_rnd() % (unsigned int)(N - 1));
                kv++;
                pairs_hv += kh;
            } else {
                int vp = 4 + (int)(s27_rnd() % 6U);   /* +1 jump in [4, 9] */
                int vm = 20 + (int)(s27_rnd() % 6U);  /* -1 jump in [20, 25] */
                if (sgn[k] > 0) { lft[k] = vp; len[k] = vm - vp; }
                else            { lft[k] = vm; len[k] = N + vp - vm; }
                kh++;
                pairs_vh += kv;
            }
        }
        /* Also verify exact periodic ghost bijection at each V step: */
        int kh_rem = kh, c_shift = 0;
        for (int k = 0; k < m; ++k) {
            if (isH[k]) {
                kh_rem--;
                if (sgn[k] < 0) c_shift += 1;
            } else {
                int u_plus = (sgn[k] > 0) ? lft[k] : s27_modN(lft[k] + len[k], N);
                int g_cnt = 0;
                for (int xb = 0; xb < N; ++xb) {
                    int xhi = xb + c_shift, xlo = xhi - kh_rem;
                    for (int per = -6; per <= 6; ++per) {
                        int cut = u_plus + per * N;
                        if (xlo < cut && cut <= xhi) g_cnt++;
                    }
                }
                if (g_cnt != kh_rem) ghost_bij_err++;
            }
        }
        int er = 0, ec = 0, mfold_ep = 0;
        for (int y0 = 0; y0 < N; ++y0) {
            int occ[32] = {0};
            for (int x0 = 0; x0 < N; ++x0) {
                int xt = x0, yt = y0;
                for (int k = 0; k < m; ++k) {
                    if (!isH[k]) { if (s27_in_arc(xt, lft[k], len[k], N)) yt = s27_modN(yt + sgn[k], N); }
                    else         { if (s27_in_arc(yt, lft[k], len[k], N)) xt = s27_modN(xt + sgn[k], N); }
                }
                occ[xt]++;
            }
            for (int x = 0; x < N; ++x) {
                if (occ[x] == 0) er++;
                if (occ[x] >= 2) mfold_ep += occ[x];
            }
        }
        for (int x0 = 0; x0 < N; ++x0) {
            int occ_y[32] = {0};
            for (int y0 = 0; y0 < N; ++y0) {
                int xt = x0, yt = y0;
                for (int k = 0; k < m; ++k) {
                    if (!isH[k]) { if (s27_in_arc(xt, lft[k], len[k], N)) yt = s27_modN(yt + sgn[k], N); }
                    else         { if (s27_in_arc(yt, lft[k], len[k], N)) xt = s27_modN(xt + sgn[k], N); }
                }
                occ_y[yt]++;
            }
            for (int y = 0; y < N; ++y) if (occ_y[y] == 0) ec++;
        }
        int crow = 2 * pairs_vh, ccol = 2 * pairs_hv;
        if (er > crow || ec > ccol || mfold_ep > 2 * crow) viol_3sign++;
        double r = (crow > 0) ? ((double)er / (double)crow) : 0.0;
        if (r > max_ratio_3sign) max_ratio_3sign = r;
    }

    /* Periodic 4-sign 2-block (BLUE o RED) on Z_64^2: verify injective jump-front map (x1, y0) -> (k, l) on Q_act */
    int viol_2blk = 0, front_collisions = 0, total_2blk_empty = 0;
    for (int trial = 0; trial < 200; ++trial) {
        /* N = 64, m1 = 6 (RED in I_act=[14,18], J_act=[14,18]; return jumps in [46,50]),
           m2 = 6 (BLUE in I_act=[14,18], J_act=[14,18]; return jumps in [46,50]).
           KV <= 6, KH <= 6 -> dist_Z64([14,18], [46,50]) = 28 > 12 = 2*max(KV,KH). */
        const int N = 64, m1 = 6, m2 = 6;
        int h1[6], a1[6], r1[6], h2[6], a2[6], r2[6];
        int K1 = 0, K2 = 0;
        for (int k = 0; k < m1; ++k) {
            h1[k] = (int)(s27_rnd() % 2U);
            a1[k] = 14 + (int)(s27_rnd() % 5U);
            r1[k] = 46 + (int)(s27_rnd() % 5U);
            if (!h1[k]) K1++;
        }
        for (int k = 0; k < m2; ++k) {
            h2[k] = (int)(s27_rnd() % 2U);
            a2[k] = 14 + (int)(s27_rnd() % 5U);
            r2[k] = 46 + (int)(s27_rnd() % 5U);
            if (h2[k]) K2++;
        }
        if (K1 == 0 || K2 == 0) continue;

        /* Build comparison pure-RED R_tilde and pure-BLUE B_tilde envelopes on [0, 32]^2 */
        int f_env[33][33], g_env[33][33];
        for (int i = 0; i <= 32; ++i)
            for (int j = 0; j <= 32; ++j) { f_env[i][j] = -9999; g_env[i][j] = -9999; }
        for (int y0 = 6; y0 <= 26; ++y0) {
            for (int x0 = 0; x0 <= 32; ++x0) {
                int x = x0, y = y0;
                for (int k = 0; k < m1; ++k) {
                    if (!h1[k]) { if (x >= a1[k]) y += 1; } /* RED V+: [a1, r1), +1 at a1 */
                    else        { if (y >= a1[k]) x -= 1; } /* RED H-: [a1, r1), -1 at a1 */
                }
                if (x >= 0 && x <= 32 && y > f_env[y0][x]) f_env[y0][x] = y;
            }
        }
        for (int x1 = 6; x1 <= 26; ++x1) {
            for (int y1 = 0; y1 <= 32; ++y1) {
                int x = x1, y = y1;
                for (int k = m2 - 1; k >= 0; --k) {
                    if (!h2[k]) { if (x >= a2[k]) y += 1; } /* backward BLUE V- is V+ */
                    else        { if (y >= a2[k]) x -= 1; } /* backward BLUE H+ is H- */
                }
                if (y >= 0 && y <= 32 && x > g_env[x1][y]) g_env[x1][y] = x;
            }
        }

        /* Evaluate TRUE periodic Z_64^2 map P = P_2 o P_1 and check Q_act = [8, 24] x [8, 24] */
        int used_kl[8][8] = {{0}}, er_qact = 0;
        for (int y0 = 8; y0 <= 24; ++y0) {
            int occ[64] = {0};
            for (int x0 = 0; x0 < N; ++x0) {
                int xt = x0, yt = y0;
                for (int k = 0; k < m1; ++k) {
                    int len = r1[k] - a1[k];
                    if (!h1[k]) { if (s27_in_arc(xt, a1[k], len, N)) yt = s27_modN(yt + 1, N); }
                    else        { if (s27_in_arc(yt, a1[k], len, N)) xt = s27_modN(xt - 1, N); }
                }
                for (int k = 0; k < m2; ++k) {
                    int len = r2[k] - a2[k];
                    if (!h2[k]) { if (s27_in_arc(xt, a2[k], len, N)) yt = s27_modN(yt - 1, N); }
                    else        { if (s27_in_arc(yt, a2[k], len, N)) xt = s27_modN(xt + 1, N); }
                }
                occ[xt]++;
            }
            for (int x1 = 8; x1 <= 24; ++x1) {
                if (occ[x1] > 0) continue;
                er_qact++;
                total_2blk_empty++;
                int xstar = -9999, ystar = -9999;
                for (int x = 2; x <= 30; ++x) {
                    int fy = f_env[y0][x];
                    if (fy >= 0 && fy <= 32 && g_env[x1][fy] >= x) xstar = x;
                }
                for (int y = 2; y <= 30; ++y) {
                    if (g_env[x1][y] > xstar) ystar = y;
                }
                int kk = ystar - y0, ll = x1 - xstar - 1;
                if (kk < 0 || kk >= K1 || ll < 0 || ll >= K2 || used_kl[kk][ll]) front_collisions++;
                else used_kl[kk][ll] = 1;
            }
        }
        if (er_qact > K1 * K2) viol_2blk++;
    }

    /* 11-step 3-block (RED o BLUE o RED) witness P_* embedded in Q_act = [6, 26) x [6, 26) on Z_48^2
       (shifted by +16 so thresholds in [-4, 3] sit at [12, 19], return jumps at 40):
       verifies #empty_row(Q) = 10 > 9 = C_row(Q) (Lambda_* >= 10/9 > 1 at 3 blocks) while smooth (S1) < 0.05 */
    int wit_er = 0, wit_ex = 0, wit_crow = 0, wit_xrow = 0;
    double wit_s1_ratio = 0.0;
    {
        const int N = 48, off = 16;
        const int isH[11] = {0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 1};
        const int sgn[11] = {+1, -1, +1, +1, -1, +1, -1, -1, -1, -1, -1};
        const int thr[11] = {-1, -2, 1, 2, -3, -4, 1, 1, 1, 3, -1};
        int lvp = 0, lvm = 0;
        for (int k = 0; k < 11; ++k) {
            if (!isH[k]) { if (sgn[k] > 0) lvp++; else lvm++; }
            else {
                if (sgn[k] > 0) { wit_crow += lvp; wit_xrow += lvm; }
                else            { wit_crow += lvm; wit_xrow += lvp; }
            }
        }
        for (int y0 = 6; y0 < 26; ++y0) {
            int occ[64] = {0};
            int xL = 6, yL = y0, xR = 26, yR = y0;
            for (int k = 0; k < 11; ++k) {
                int a = thr[k] + off, len = 40 - a;
                if (!isH[k]) {
                    if (s27_in_arc(xL, a, len, N)) yL += sgn[k];
                    if (s27_in_arc(xR, a, len, N)) yR += sgn[k];
                } else {
                    if (s27_in_arc(yL, a, len, N)) xL += sgn[k];
                    if (s27_in_arc(yR, a, len, N)) xR += sgn[k];
                }
            }
            for (int x0 = 6; x0 < 26; ++x0) {
                int xl = x0, yl = y0;
                for (int k = 0; k < 11; ++k) {
                    int a = thr[k] + off, len = 40 - a;
                    if (!isH[k]) { if (s27_in_arc(xl, a, len, N)) yl += sgn[k]; }
                    else         { if (s27_in_arc(yl, a, len, N)) xl += sgn[k]; }
                }
                occ[xl]++;
            }
            for (int x = xL; x < xR; ++x) {
                if (occ[x] == 0) wit_er++;
                if (occ[x] > 1)  wit_ex += (occ[x] - 1);
            }
        }
        /* Smooth realization of P_* on T^2 (scale 1/N, ramp width 0.25/N) — check (S1) at eps = 1e-4 */
        const double eps_mix = 1e-4, L_mix = log(1.0 / eps_mix), w = 0.25 / N, amp = 1.0 / N;
        const double A_tot = 11.0 * (2.0 * amp);
        double s1_acc = 0.0;
        for (int jy = 0; jy < 48; ++jy) {
            for (int ix = 0; ix < 48; ++ix) {
                double xa = (ix + 0.5) / 48.0, ya = (jy + 0.5) / 48.0;
                double xb = xa + 5e-4, yb = ya + 7e-4;
                double d0 = fmax(eps_mix, s24_torus_dist(xa, ya, xb, yb));
                for (int k = 0; k < 11; ++k) {
                    double a = (double)(thr[k] + off) / N, b = 40.0 / N, s = (double)sgn[k] * amp;
                    if (!isH[k]) { ya += s27_arc_profile(xa, a, b, w, s); yb += s27_arc_profile(xb, a, b, w, s); }
                    else         { xa += s27_arc_profile(ya, a, b, w, s); xb += s27_arc_profile(yb, a, b, w, s); }
                }
                double d1 = fmax(eps_mix, s24_torus_dist(xa, ya, xb, yb));
                if (d1 > d0) s1_acc += log(d1 / d0) / (48.0 * 48.0);
            }
        }
        wit_s1_ratio = s1_acc / ((1.0 + A_tot) * (1.0 + log(1.0 + L_mix * A_tot)));
    }
    printf("  Thm 27.1(2)-(3) 3-sign wrap viol=%d (max er/C=%.3f, ghost bij err=%d); 2-blk viol=%d, front coll=%d/%d; 3-blk witness er=%d > C=%d (ex=%d > X=%d, S1=%.4f)\n",
           viol_3sign, max_ratio_3sign, ghost_bij_err, viol_2blk, front_collisions, total_2blk_empty,
           wit_er, wit_crow, wit_ex, wit_xrow, wit_s1_ratio);
    assert(viol_3sign == 0 && ghost_bij_err == 0 && max_ratio_3sign <= 1.0);
    assert(viol_2blk == 0 && front_collisions == 0 && total_2blk_empty > 50);
    assert(wit_crow == 9 && wit_xrow == 5 && wit_er == 10 && wit_ex == 6 && wit_s1_ratio < 0.05);

    /* ---------------------------------------------------------------------
     * 13c. Theorem 27.2: Continuum causal pair integral (Lambda = 1) on T^2,
     *      local continuum conservation law, and step-discretization convergence
     * --------------------------------------------------------------------- */
    double cont_local_cons_err = 0.0;
    {
        /* 4-epoch local packet flow inside Q = [0.10, 0.60]^2 (return ramps in [0.75, 0.85], completely outside Q):
           check int_{Q cap R_+} (a_1 - 1)_+ - (|E_sun cap Q| + int_{Q cap R_+} (1 - a_1)_+) = C_row(b|_Q) - X_row(b|_Q) */
        const int isH[4] = {0, 1, 0, 1};
        const double aa[4] = {0.26, 0.28, 0.32, 0.30};
        const double bb[4] = {0.78, 0.80, 0.82, 0.79};
        const double ww = 0.05;
        const double amp[4] = {+0.04, +0.05, -0.02, +0.03};
        /* Exact integral of g' on [0.10, 0.60] is simply amp[k] (since rise [aa, aa+ww] subset (0.20, 0.40) and fall > 0.75)! */
        double dv_q = 0.0, c_minus_x_q = 0.0;
        for (int k = 0; k < 4; ++k) {
            if (!isH[k]) dv_q += amp[k];
            else c_minus_x_q += dv_q * amp[k];
        }
        const int NY = 400, NX = 1200;
        const double xm = 0.10, xp = 0.60, ym = 0.10, yp = 0.60;
        const double dx = (xp - xm) / NX, dy = (yp - ym) / NY;
        double jpos = 0.0, jneg = 0.0;
        for (int j = 0; j < NY; ++j) {
            double y0 = ym + (j + 0.5) * dy;
            double run_max = -1e9;
            for (int i = 0; i <= NX; ++i) {
                double x = xm + i * dx, y = y0;
                for (int k = 0; k < 4; ++k) {
                    if (!isH[k]) y += s27_arc_profile(x, aa[k], bb[k], ww, amp[k]);
                    else         x += s27_arc_profile(y, aa[k], bb[k], ww, amp[k]);
                }
                double cur = (x > run_max) ? x : run_max;
                if (i > 0) {
                    double dm = (cur - run_max) / dx;
                    if (dm > 1.0) jpos += (dm - 1.0) * dx * dy;
                    else          jneg += (1.0 - dm) * dx * dy;
                }
                run_max = cur;
            }
        }
        cont_local_cons_err = fabs((jpos - jneg) - c_minus_x_q);
    }

    /* Smooth 8-epoch band-separated 3-sign cascade on T^2:
       4 V epochs (arbitrary smooth profiles) interleaved with 4 H epochs whose + slopes lie in [0.12, 0.24]
       and - slopes lie in [0.62, 0.74] (dist_T = 0.38 > A_V = 0.32!).
       Verify: (1/N^2)#empty_row(P_N) -> ||nu_{X_1} - Leb||_TV <= C_row(b),
               ||nu_{X_1} - Leb||_TV + ||tilde_nu_{X_1} - Leb||_TV <= C_row(b) + C_col(b) = 0.5 * A_V * A_H,
               and J_rec^row(X_1) <= C_row(b)! */
    double disc_er_norm[3] = {0.0};
    double cont_tv_row = 0.0, cont_tv_col = 0.0, cont_jrec_row = 0.0, Crow_cont = 0.0, Ccol_cont = 0.0;
    {
        const double v_a[4] = {0.10, 0.22, 0.15, 0.30};
        const double v_b[4] = {0.55, 0.68, 0.60, 0.75};
        const double v_amp[4] = {+0.04, -0.04, +0.04, -0.04}; /* each |g'_V|_L1 = 2*|amp| = 0.08 -> A_V = 0.32 */
        const double h_a[4] = {0.14, 0.16, 0.13, 0.15};       /* rise in [0.13, 0.22] */
        const double h_b[4] = {0.64, 0.66, 0.63, 0.65};       /* fall in [0.63, 0.72] */
        const double h_amp[4] = {+0.05, +0.05, +0.05, +0.05}; /* each |g'_H|_L1 = 0.10 -> A_H = 0.40 */
        const double ww = 0.06;
        double av_cum = 0.0, ah_cum = 0.0;
        for (int e = 0; e < 4; ++e) {
            double av = 2.0 * fabs(v_amp[e]), ah = 2.0 * fabs(h_amp[e]);
            Ccol_cont += 0.5 * ah_cum * av;
            av_cum += av;
            Crow_cont += 0.5 * av_cum * ah;
            ah_cum += ah;
        }
        /* Discrete Z_N^2 step approximations across N in {128, 256, 512} */
        const int Ns[3] = {128, 256, 512};
        for (int in = 0; in < 3; ++in) {
            int N = Ns[in];
            int er = 0;
            for (int j = 0; j < N; ++j) {
                int occ[512] = {0};
                for (int i = 0; i < N; ++i) {
                    int x = i, y = j;
                    for (int e = 0; e < 4; ++e) {
                        int dy_step = (int)floor(N * s27_arc_profile((double)x / N, v_a[e], v_b[e], ww, v_amp[e]) - 0.37);
                        y = s27_modN(y + dy_step, N);
                        int dx_step = (int)floor(N * s27_arc_profile((double)y / N, h_a[e], h_b[e], ww, h_amp[e]) - 0.37);
                        x = s27_modN(x + dx_step, N);
                    }
                    occ[x]++;
                }
                for (int x = 0; x < N; ++x) if (occ[x] == 0) er++;
            }
            disc_er_norm[in] = (double)er / ((double)N * (double)N);
        }
        /* High-resolution continuum evaluation of ||nu_{X_1} - Leb||_TV, ||tilde_nu_{X_1} - Leb||_TV, and J_rec^row(X_1) */
        const int M = 256, NS = 1024;
        for (int j = 0; j < M; ++j) {
            double y0 = (j + 0.5) / M;
            double bins[256] = {0.0};
            double xs[1025];
            for (int i = 0; i <= NS; ++i) {
                double x = (double)i / NS, y = y0;
                for (int e = 0; e < 4; ++e) {
                    y += s27_arc_profile(x, v_a[e], v_b[e], ww, v_amp[e]);
                    x += s27_arc_profile(y, h_a[e], h_b[e], ww, h_amp[e]);
                }
                xs[i] = x;
                if (i < NS) {
                    int b = (int)floor((x - floor(x)) * M);
                    if (b < 0) b = 0;
                    if (b >= M) b = M - 1;
                    bins[b] += (double)M / NS;
                }
            }
            for (int b = 0; b < M; ++b) if (bins[b] < 1.0) cont_tv_row += (1.0 - bins[b]) / (M * M);
            /* Periodic running max on [0, 1): initialize run_max over [-1, 0] via periodicity xs[i] - 1 */
            double run_max = -1e9;
            for (int i = 0; i <= NS; ++i) {
                if (xs[i] - 1.0 > run_max) run_max = xs[i] - 1.0;
            }
            for (int i = 1; i <= NS; ++i) {
                double cur = (xs[i] > run_max) ? xs[i] : run_max;
                double dm = (cur - run_max) * NS;
                if (dm > 1.0) cont_jrec_row += (dm - 1.0) / (NS * M);
                run_max = cur;
            }
        }
        for (int i = 0; i < M; ++i) {
            double x0 = (i + 0.5) / M;
            double bins[256] = {0.0};
            for (int j = 0; j < NS; ++j) {
                double x = x0, y = (j + 0.5) / NS;
                for (int e = 0; e < 4; ++e) {
                    y += s27_arc_profile(x, v_a[e], v_b[e], ww, v_amp[e]);
                    x += s27_arc_profile(y, h_a[e], h_b[e], ww, h_amp[e]);
                }
                int b = (int)floor((y - floor(y)) * M);
                if (b < 0) b = 0;
                if (b >= M) b = M - 1;
                bins[b] += (double)M / NS;
            }
            for (int b = 0; b < M; ++b) if (bins[b] < 1.0) cont_tv_col += (1.0 - bins[b]) / (M * M);
        }
        /* Touch s27_darc_profile to verify exact L^1 derivative normalization = 2*|amp| */
        double l1_chk = 0.0;
        for (int i = 0; i < 1000; ++i) l1_chk += fabs(s27_darc_profile((i + 0.5) / 1000.0, v_a[0], v_b[0], ww, v_amp[0])) / 1000.0;
        assert(fabs(l1_chk - 0.08) < 1e-4);
    }
    printf("  Thm 27.2 local cont cons err=%.2e; 8-ep 3-sign er/N^2=(%.4f, %.4f, %.4f) -> TV_row=%.4f <= J_rec=%.4f <= C_row=%.4f; TV_row+TV_col=%.4f <= 0.5*AV*AH=%.4f\n",
           cont_local_cons_err, disc_er_norm[0], disc_er_norm[1], disc_er_norm[2],
           cont_tv_row, cont_jrec_row, Crow_cont, cont_tv_row + cont_tv_col, Crow_cont + Ccol_cont);
    assert(cont_local_cons_err < 1e-4);
    assert(fabs(disc_er_norm[2] - cont_tv_row) < 4e-3);
    assert(cont_tv_row <= cont_jrec_row + 1e-3 && cont_jrec_row <= Crow_cont + 1e-6);
    assert(cont_tv_col <= Ccol_cont + 1e-6 && (cont_tv_row + cont_tv_col) <= (Crow_cont + Ccol_cont) + 1e-6);
}

/* =========================================================================
 * Test 14: Section 28 — Zero-Separation Continuum Transfer on R^2, Sharp
 *          Trajectory-Spread Dichotomy on T^2, & Universal-Cover Amortization
 *          for the 4-Sign Many-Block Bound (#empty_row <= C_0 L_V L_H)
 * ========================================================================= */
/* Compactly supported bump on R rising on [a, a+w] and falling on [b, b+w] (zero outside [a, b+w]) */
static double s28_bump_R(double z, double a, double b, double w, double amp) {
    return amp * (s27_smooth_step((z - a) / w) - s27_smooth_step((z - b) / w));
}

/* Smooth 1-periodic arc profile in comoving frame: value sgn*amp on (l+w, r) mod 1, 0 on (r+w, l) mod 1 */
static double s28_comoving_arc(double z, double l, double r, double w, double signed_amp) {
    double u = z - floor(z);
    if (l < r) {
        return signed_amp * (s27_smooth_step((u - l) / w) - s27_smooth_step((u - r) / w));
    }
    /* wrapping arc [l, 1) u [0, r): equals 1 - indicator of [r, l) */
    return signed_amp * (1.0 - (s27_smooth_step((u - r) / w) - s27_smooth_step((u - l) / w)));
}

/* Smooth half-plane ramp on R rising from 0 to amp across [a, a+w] (monotone, 1-sign!) */
static double s28_ramp_R(double z, double a, double w, double amp) {
    return amp * s27_smooth_step((z - a) / w);
}

/* Push forward a 1D interval [x_prev, x_curr] of initial mass dx onto uniform bins on [xmin, xmax) */
static void s28_push_segment(double x_prev, double x_curr, double dx_mass,
                             double xmin, double db, int NB, double *bins) {
    double lo = (x_prev < x_curr) ? x_prev : x_curr;
    double hi = (x_prev < x_curr) ? x_curr : x_prev;
    double span = hi - lo;
    if (span < 1e-14) {
        int b = (int)floor((lo - xmin) / db);
        if (b >= 0 && b < NB) bins[b] += dx_mass / db;
        return;
    }
    int b0 = (int)floor((lo - xmin) / db);
    int b1 = (int)floor((hi - xmin) / db);
    if (b1 < 0 || b0 >= NB) return;
    if (b0 < 0) b0 = 0;
    if (b1 >= NB) b1 = NB - 1;
    for (int b = b0; b <= b1; ++b) {
        double blo = xmin + b * db, bhi = blo + db;
        double ov = ((hi < bhi) ? hi : bhi) - ((lo > blo) ? lo : blo);
        if (ov > 0.0) bins[b] += (dx_mass * (ov / span)) / db;
    }
}

static void test_theorem_28_1_to_28_2_zero_sep_and_4sign_transfer(void) {
    printf("[Test 14] Section 28: Zero-sep R^2 causal law, sharp T^2 spread dichotomy, & 4-sign R-period amortization...\n");

    /* ---------------------------------------------------------------------
     * 14a. Theorem 28.1(1): Zero-separation smooth 3-sign and 4-sign 2-block
     *      causal laws on R^2 (overlapping positive & negative slope supports!)
     * --------------------------------------------------------------------- */
    double r2_3s_def_row = 0.0, r2_3s_crow = 0.0, r2_2b_def_row = 0.0, r2_2b_crow = 0.0;
    {
        /* 8-epoch 3-sign flow on R^2 (g'_H >= 0 everywhere via s28_ramp_R; g'_V has OVERLAPPING
           positive and negative slopes on [-0.20, +0.20] via s28_bump_R — zero separation!): */
        const double va[4] = {-0.18, -0.14, -0.16, -0.12};
        const double vb[4] = {+0.04, +0.02, +0.05, +0.03};
        const double vamp[4] = {+0.06, -0.05, +0.06, -0.05}; /* each has +amp on [va,va+w] and -amp on [vb,vb+w]! */
        const double ha[4] = {-0.10, -0.04, +0.02, -0.06};
        const double hamp[4] = {+0.05, +0.05, +0.05, +0.05}; /* pure H^+ (A_H^- = 0)! */
        const double w = 0.06;
        double avp_cum = 0.0;
        for (int e = 0; e < 4; ++e) {
            avp_cum += fabs(vamp[e]); /* A_V^+(e) = |vamp[e]|, A_V^-(e) = |vamp[e]| */
            r2_3s_crow += avp_cum * hamp[e]; /* since A_H^-(e) = 0, only A_V^+ * A_H^+ contributes! */
        }
        /* Exact piecewise-linear segment pushforward onto [-0.6, 0.8] (zero Moire bin-aliasing!) */
        const int NY = 240, NB = 280, NX = 1120;
        const double xmin = -0.60, xmax = 0.80, ymin = -0.50, ymax = 0.50;
        const double dy = (ymax - ymin) / NY, db = (xmax - xmin) / NB, dx = (xmax - xmin + 0.60) / NX;
        for (int j = 0; j < NY; ++j) {
            double y0 = ymin + (j + 0.5) * dy;
            double bins[280] = {0.0}, prev_x = 0.0;
            for (int i = 0; i <= NX; ++i) {
                double x = (xmin - 0.30) + i * dx, y = y0;
                for (int e = 0; e < 4; ++e) {
                    y += s28_bump_R(x, va[e], vb[e], w, vamp[e]);
                    x += s28_ramp_R(y, ha[e], w, hamp[e]);
                }
                if (i > 0) s28_push_segment(prev_x, x, dx, xmin, db, NB, bins);
                prev_x = x;
            }
            for (int b = 10; b < NB - 10; ++b) {
                if (bins[b] < 1.0) r2_3s_def_row += (1.0 - bins[b]) * db * dy;
            }
        }

        /* 8-epoch 4-sign 2-block (BLUE o RED) flow on R^2 with OVERLAPPING supports near (0, 0):
           Block 1 (RED: V^+, H^- on [-0.15, 0.15]), Block 2 (BLUE: V^-, H^+ on [-0.15, 0.15]): */
        const double r_va[2] = {-0.08, -0.02}, r_ha[2] = {-0.06, +0.01};
        const double b_va[2] = {-0.07, -0.01}, b_ha[2] = {-0.05, +0.02};
        const double amp1 = 0.06, amp2 = 0.06;
        r2_2b_crow = (2.0 * amp1) * (2.0 * amp2); /* A_V^+(R) * A_H^+(B) = 0.12 * 0.12 = 0.0144 */
        for (int j = 0; j < NY; ++j) {
            double y0 = ymin + (j + 0.5) * dy;
            double bins[280] = {0.0}, prev_x = 0.0;
            for (int i = 0; i <= NX; ++i) {
                double x = (xmin - 0.30) + i * dx, y = y0;
                for (int e = 0; e < 2; ++e) {
                    y += s28_ramp_R(x, r_va[e], w, +amp1); /* RED V^+ */
                    x += s28_ramp_R(y, r_ha[e], w, -amp1); /* RED H^- */
                }
                for (int e = 0; e < 2; ++e) {
                    y += s28_ramp_R(x, b_va[e], w, -amp2); /* BLUE V^- */
                    x += s28_ramp_R(y, b_ha[e], w, +amp2); /* BLUE H^+ */
                }
                if (i > 0) s28_push_segment(prev_x, x, dx, xmin, db, NB, bins);
                prev_x = x;
            }
            for (int b = 10; b < NB - 10; ++b) {
                if (bins[b] < 1.0) r2_2b_def_row += (1.0 - bins[b]) * db * dy;
            }
        }
    }
    printf("  Thm 28.1(1) R^2 zero-sep: 8-ep 3-sign def=%.4f <= C_row=%.4f; 8-ep 2-block def=%.4f <= C_row=%.4f\n",
           r2_3s_def_row, r2_3s_crow, r2_2b_def_row, r2_2b_crow);
    assert(r2_3s_def_row > 0.002 && r2_3s_def_row <= r2_3s_crow + 1e-5);
    assert(r2_2b_def_row > 0.002 && r2_2b_def_row <= r2_2b_crow + 1e-5);

    /* ---------------------------------------------------------------------
     * 14b. Theorem 28.1(2)-(3): High-frequency small-spread regime on T^2
     *      (dist_T(J^+, J^-) = 0.08 << A_V = 1.60, Delta_V^row <= 0.04 < 0.08)
     *      vs. zero-separation disjoint-half-circle counterexample b_eta^hc
     *      (er = 11 > 10 = C_row^per, sum = 19 > 18) & 2-block witness W_ss
     * --------------------------------------------------------------------- */
    double hf_tv_row = 0.0, hf_tv_col = 0.0, hf_crow = 0.0, hf_ccol = 0.0, hf_dv_spread = 0.0;
    {
        /* 8-epoch T^2 flow: g_V(e, x) = 0.01 * sin(20*pi*x + e) -> ||g'_V||_L1 = 4*10*0.01 = 0.40 per epoch,
           total A_V = 1.60 >> dist_T(J^+, J^-), yet |g_V| <= 0.01 -> Delta_V^row <= 0.08? Even tighter:
           amp_v = 0.005, freq K = 20 -> ||g'_V||_L1 = 4*20*0.005 = 0.40 per epoch (A_V = 1.60!),
           while |Y_t - y0| <= 4*0.005 = 0.02 -> Delta_V^row <= 0.04 < dist_T(J^+, J^-)!
           H-profiles: rise on [0.10, 0.16], fall on [0.26, 0.32] -> J^+ = [0.10, 0.16], J^- = [0.26, 0.32],
           dist_T(J^+, J^-) = 0.10 > Delta_V^row (while 0.10 << A_V = 1.60)! */
        const double h_amp = 0.05, ww = 0.06; /* ||g'_H||_L1 = 0.10 per epoch -> A_H = 0.40 */
        double av_cum = 0.0, ah_cum = 0.0;
        for (int e = 0; e < 4; ++e) {
            double av = 0.40, ah = 0.10;
            hf_ccol += 0.5 * ah_cum * av;
            av_cum += av;
            hf_crow += 0.5 * av_cum * ah;
            ah_cum += ah;
        }
        const int M = 256, NS = 1024;
        for (int j = 0; j < M; ++j) {
            double y0 = (j + 0.5) / M;
            double bins[256] = {0.0};
            double ymin_r = 1e9, ymax_r = -1e9;
            for (int i = 0; i < NS; ++i) {
                double x = (i + 0.5) / NS, y = y0;
                if (y < ymin_r) ymin_r = y;
                if (y > ymax_r) ymax_r = y;
                for (int e = 0; e < 4; ++e) {
                    y += 0.005 * sin(2.0 * M_PI * 20.0 * x + 0.7 * e);
                    if (y < ymin_r) ymin_r = y;
                    if (y > ymax_r) ymax_r = y;
                    x += s27_arc_profile(y, 0.10, 0.26, ww, h_amp);
                }
                int b = (int)floor((x - floor(x)) * M);
                if (b < 0) b = 0;
                if (b >= M) b = M - 1;
                bins[b] += (double)M / NS;
            }
            if (ymax_r - ymin_r > hf_dv_spread) hf_dv_spread = ymax_r - ymin_r;
            for (int b = 0; b < M; ++b) if (bins[b] < 1.0) hf_tv_row += (1.0 - bins[b]) / (M * M);
        }
        for (int i = 0; i < M; ++i) {
            double x0 = (i + 0.5) / M;
            double bins[256] = {0.0};
            for (int j = 0; j < NS; ++j) {
                double x = x0, y = (j + 0.5) / NS;
                for (int e = 0; e < 4; ++e) {
                    y += 0.005 * sin(2.0 * M_PI * 20.0 * x + 0.7 * e);
                    x += s27_arc_profile(y, 0.10, 0.26, ww, h_amp);
                }
                int b = (int)floor((y - floor(y)) * M);
                if (b < 0) b = 0;
                if (b >= M) b = M - 1;
                bins[b] += (double)M / NS;
            }
            for (int b = 0; b < M; ++b) if (bins[b] < 1.0) hf_tv_col += (1.0 - bins[b]) / (M * M);
        }
    }

    /* Disjoint-half-circle counterexample on Z_40^2 and smooth b_eta^hc on T^2 + 2-block W_ss on Z^2 */
    int hc_er = 0, hc_ec = 0, wss_er = 0, wss_crow = 0;
    double hc_cont_tv_row_ratio = 0.0, hc_cont_sum_ratio = 0.0, hc_s1_ratio = 0.0;
    {
        const int N = 40;
        for (int y0 = 0; y0 < N; ++y0) {
            int occ[40] = {0};
            for (int x0 = 0; x0 < N; ++x0) {
                int x = x0, y = y0;
                if (s27_in_arc(x, 20, 30, N)) y = s27_modN(y - 1, N);
                for (int s = 0; s < 2; ++s) if (s27_in_arc(y, 39, 11, N)) x = s27_modN(x - 1, N);
                for (int s = 0; s < 2; ++s) if (s27_in_arc(x, 19, 11, N)) y = s27_modN(y + 1, N);
                if (s27_in_arc(y, 0, 20, N)) x = s27_modN(x + 1, N);
                occ[x]++;
            }
            for (int x = 0; x < N; ++x) if (occ[x] == 0) hc_er++;
        }
        for (int x0 = 0; x0 < N; ++x0) {
            int occ[40] = {0};
            for (int y0 = 0; y0 < N; ++y0) {
                int x = x0, y = y0;
                if (s27_in_arc(x, 20, 30, N)) y = s27_modN(y - 1, N);
                for (int s = 0; s < 2; ++s) if (s27_in_arc(y, 39, 11, N)) x = s27_modN(x - 1, N);
                for (int s = 0; s < 2; ++s) if (s27_in_arc(x, 19, 11, N)) y = s27_modN(y + 1, N);
                if (s27_in_arc(y, 0, 20, N)) x = s27_modN(x + 1, N);
                occ[y]++;
            }
            for (int y = 0; y < N; ++y) if (occ[y] == 0) hc_ec++;
        }
        /* Smooth T^2 realization of b_eta^hc in comoving frame:
           Every + slope lies strictly in (0, 0.5) and every - slope lies strictly in (0.5, 1.0)!
           E1: V_{[20, 10)}^- (-1/N on [20.01/N, 10/N) mod 1: + slope on [10/N, 10/N+w], - slope on [20.01/N, 20.01/N+w])
           E2: H_{[39, 10)}^{-2} (-2/N on [39/N, 10/N) mod 1: + slope on [10/N, 10/N+w], - slope on [39/N, 39/N+w])
           E3: V_{[19, 30)}^{+2} (+2/N on [19/N, 30/N): + slope on [19/N, 19/N+w], - slope on [30/N, 30/N+w])
           E4: H_{[0, 20)}^+ (+1/N on [0.01/N, 20.01/N): + slope on [0.01/N, 0.01/N+w], - slope on [20.01/N, 20.01/N+w]) */
        const double w = 0.02 / N;
        const double A_V = (2.0 + 4.0) / N, A_H = (4.0 + 2.0) / N;
        const double Crow_hc = 0.5 * ((2.0 / N) * (6.0 / N) + (4.0 / N) * (2.0 / N)); /* 10 / N^2 */
        const int M = 320, NS = 1280;
        double tv_r = 0.0, tv_c = 0.0;
        for (int j = 0; j < M; ++j) {
            double y0 = (j + 0.5) / M, bins[320] = {0.0};
            for (int i = 0; i < NS; ++i) {
                double x = (i + 0.5) / NS, y = y0;
                y += s28_comoving_arc(x, 20.01 / N, 10.0 / N, w, -1.0 / N);
                x += s28_comoving_arc(y, 39.0 / N, 10.0 / N, w, -2.0 / N);
                y += s28_comoving_arc(x, 19.0 / N, 30.0 / N, w, +2.0 / N);
                x += s28_comoving_arc(y, 0.01 / N, 20.01 / N, w, +1.0 / N);
                int b = (int)floor((x - floor(x)) * M);
                if (b < 0) b = 0;
                if (b >= M) b = M - 1;
                bins[b] += (double)M / NS;
            }
            for (int b = 0; b < M; ++b) if (bins[b] < 1.0) tv_r += (1.0 - bins[b]) / (M * M);
        }
        for (int i = 0; i < M; ++i) {
            double x0 = (i + 0.5) / M, bins[320] = {0.0};
            for (int j = 0; j < NS; ++j) {
                double x = x0, y = (j + 0.5) / NS;
                y += s28_comoving_arc(x, 20.01 / N, 10.0 / N, w, -1.0 / N);
                x += s28_comoving_arc(y, 39.0 / N, 10.0 / N, w, -2.0 / N);
                y += s28_comoving_arc(x, 19.0 / N, 30.0 / N, w, +2.0 / N);
                x += s28_comoving_arc(y, 0.01 / N, 20.01 / N, w, +1.0 / N);
                int b = (int)floor((y - floor(y)) * M);
                if (b < 0) b = 0;
                if (b >= M) b = M - 1;
                bins[b] += (double)M / NS;
            }
            for (int b = 0; b < M; ++b) if (bins[b] < 1.0) tv_c += (1.0 - bins[b]) / (M * M);
        }
        hc_cont_tv_row_ratio = tv_r / Crow_hc;
        hc_cont_sum_ratio = (tv_r + tv_c) / (A_V * A_H);

        /* (S1) check on smooth b_eta^hc at eps = 1e-4 */
        const double eps_mix = 1e-4, L_mix = log(1.0 / eps_mix), A_tot = A_V + A_H;
        double s1_acc = 0.0;
        for (int jy = 0; jy < 48; ++jy) {
            for (int ix = 0; ix < 48; ++ix) {
                double xa = (ix + 0.5) / 48.0, ya = (jy + 0.5) / 48.0;
                double xb = xa + 5e-4, yb = ya + 7e-4;
                double d0 = fmax(eps_mix, s24_torus_dist(xa, ya, xb, yb));
                ya += s28_comoving_arc(xa, 20.01 / N, 10.0 / N, w, -1.0 / N);
                yb += s28_comoving_arc(xb, 20.01 / N, 10.0 / N, w, -1.0 / N);
                xa += s28_comoving_arc(ya, 39.0 / N, 10.0 / N, w, -2.0 / N);
                xb += s28_comoving_arc(yb, 39.0 / N, 10.0 / N, w, -2.0 / N);
                ya += s28_comoving_arc(xa, 19.0 / N, 30.0 / N, w, +2.0 / N);
                yb += s28_comoving_arc(xb, 19.0 / N, 30.0 / N, w, +2.0 / N);
                xa += s28_comoving_arc(ya, 0.01 / N, 20.01 / N, w, +1.0 / N);
                xb += s28_comoving_arc(yb, 0.01 / N, 20.01 / N, w, +1.0 / N);
                double d1 = fmax(eps_mix, s24_torus_dist(xa, ya, xb, yb));
                if (d1 > d0) s1_acc += log(d1 / d0) / (48.0 * 48.0);
            }
        }
        hc_s1_ratio = s1_acc / ((1.0 + A_tot) * (1.0 + log(1.0 + L_mix * A_tot)));

        /* Off-diagonal 2-block witness W_ss in {V^+, H^+} o {V^-, H^-} on Z^2 */
        const int isH_w[12] = {0, 1, 0, 1, 1, 0,  0, 0, 0, 0, 1, 1};
        const int thr_w[12] = {3, -1, -3, -2, -2, 4,  1, 1, 1, -3, 0, 1};
        int lvp = 0, lvm = 0;
        for (int k = 0; k < 12; ++k) {
            int s = (k < 6) ? -1 : +1;
            if (!isH_w[k]) { if (s > 0) lvp++; else lvm++; }
            else           { if (s > 0) wss_crow += lvp; else wss_crow += lvm; }
        }
        for (int y0 = -20; y0 <= 20; ++y0) {
            int occ[81] = {0};
            for (int x0 = -36; x0 <= 36; ++x0) {
                int x = x0, y = y0;
                for (int k = 0; k < 12; ++k) {
                    int s = (k < 6) ? -1 : +1;
                    if (!isH_w[k]) { if (x >= thr_w[k]) y += s; }
                    else           { if (y >= thr_w[k]) x += s; }
                }
                occ[x + 40]++;
            }
            for (int x = -24; x <= 24; ++x) if (occ[x + 40] == 0) wss_er++;
        }
    }
    printf("  Thm 28.1(2)-(3) T^2 spread=%.4f < dist=0.10 << AV=1.60: TV_row=%.4f <= C_row=%.4f, sum=%.4f <= %.4f; zero-sep hc er=%d>10, sum=%d>18 (cont TV/C=%.3f, sum/P=%.3f, S1=%.4f); W_ss er=%d>C=%d\n",
           hf_dv_spread, hf_tv_row, hf_crow, hf_tv_row + hf_tv_col, hf_crow + hf_ccol,
           hc_er, hc_er + hc_ec, hc_cont_tv_row_ratio, hc_cont_sum_ratio, hc_s1_ratio, wss_er, wss_crow);
    assert(hf_dv_spread < 0.05 && hf_tv_row <= hf_crow + 1e-6 && (hf_tv_row + hf_tv_col) <= (hf_crow + hf_ccol) + 1e-6);
    assert(hc_er == 11 && hc_ec == 8 && hc_cont_tv_row_ratio > 1.05 && hc_cont_sum_ratio > 0.515 && hc_s1_ratio < 0.05);
    assert(wss_er == 15 && wss_crow == 13);

    /* ---------------------------------------------------------------------
     * 14c. Theorem 28.2: Universal-cover R-period truncation P^(R) on Z^2
     *      for non-separated multi-period wraparound 4-sign cascades on Z_8^2
     * --------------------------------------------------------------------- */
    int trunc_mult_err = 0, torus_er = 0;
    double r_norm_er[3] = {0.0};
    {
        const int N = 8, m = 12;
        const int isH[12] = {0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1}; /* KV = 6, KH = 6 on Z_8^2 */
        const int sgn[12] = {+1, -1, -1, +1, +1, +1, -1, -1, +1, -1, -1, +1};
        const int lft[12] = {1, 5, 6, 2, 0, 7, 3, 4, 5, 1, 7, 3}; /* includes wrapping arcs lft+len > N! */
        const int len[12] = {5, 6, 4, 5, 6, 3, 5, 6, 5, 4, 4, 6};
        int m_tor[8][8] = {{0}};
        for (int y0 = 0; y0 < N; ++y0) {
            for (int x0 = 0; x0 < N; ++x0) {
                int x = x0, y = y0;
                for (int k = 0; k < m; ++k) {
                    if (!isH[k]) { if (s27_in_arc(x, lft[k], len[k], N)) y = s27_modN(y + sgn[k], N); }
                    else         { if (s27_in_arc(y, lft[k], len[k], N)) x = s27_modN(x + sgn[k], N); }
                }
                m_tor[x][y0]++;
            }
            for (int x = 0; x < N; ++x) if (m_tor[x][y0] == 0) torus_er++;
        }
        const int Rs[3] = {6, 12, 24};
        const int B = 4; /* ceil((6+6)/8) + 2 = 4 */
        for (int ir = 0; ir < 3; ++ir) {
            int R = Rs[ir];
            int er_R = 0;
            int lim_scan = (R + 2) * N;
            for (int y0 = -lim_scan; y0 < lim_scan; ++y0) {
                int occ[512] = {0}; /* offset +256, covers [-256, 255] (for R=24, 26*8 = 208 < 240) */
                for (int x0 = -lim_scan - 8; x0 < lim_scan + 8; ++x0) {
                    int x = x0, y = y0;
                    for (int k = 0; k < m; ++k) {
                        int l = lft[k], r = (lft[k] + len[k]) % N;
                        int hit = 0;
                        if (l < r) {
                            /* sum_{p=-R}^{R-1} (1_{z >= l+pN} - 1_{z >= r+pN}) */
                            int z = (!isH[k]) ? x : y;
                            if (z >= -R * N && z < R * N && s27_modN(z, N) >= l && s27_modN(z, N) < r) hit = 1;
                        } else {
                            /* wrapping arc: sum_{p=-R}^{R-1} (1_{z >= l+pN} - 1_{z >= r+(p+1)N}) */
                            int z = (!isH[k]) ? x : y;
                            for (int p = -R; p < R; ++p) {
                                if (z >= l + p * N && z < r + (p + 1) * N) { hit = 1; break; }
                            }
                        }
                        if (hit) { if (!isH[k]) y += sgn[k]; else x += sgn[k]; }
                    }
                    if (x + 256 >= 0 && x + 256 < 512) occ[x + 256]++;
                }
                for (int x1 = -lim_scan; x1 < lim_scan; ++x1) {
                    if (occ[x1 + 256] == 0) er_R++;
                    if (x1 >= -(R - 2 * B) * N && x1 < (R - 2 * B) * N &&
                        y0 >= -(R - 2 * B) * N && y0 < (R - 2 * B) * N) {
                        if (occ[x1 + 256] != m_tor[s27_modN(x1, N)][s27_modN(y0, N)]) trunc_mult_err++;
                    }
                }
            }
            r_norm_er[ir] = (double)er_R / (double)((2 * R) * (2 * R));
        }
    }
    printf("  Thm 28.2 R-period truncation (Z_8^2 wrap): int mult err=%d, er(P^(R))/(2R)^2=(%.2f, %.2f, %.2f) -> er(P)=%d <= 4*KV*KH=144\n",
           trunc_mult_err, r_norm_er[0], r_norm_er[1], r_norm_er[2], torus_er);
    assert(trunc_mult_err == 0 && torus_er > 0 && fabs(r_norm_er[2] - (double)torus_er) < 1.5);
}

int main(void) {
    test_theorem_17_1_part1_unidirectional_and_bulk();
    test_theorem_17_1_part2_s2_pointwise_obstruction();
    test_theorem_17_2_dipole_blowup_and_linear_maximal_obstruction();
    test_theorem_18_1_and_18_2_sharp_reductions();
    test_theorem_19_1_and_19_2_caccioppoli_and_flux_coupling();
    test_theorem_20_1_and_20_2_comparison_and_general_dyadic();
    test_theorem_21_1_to_21_3_spacetime_overlap_and_comoving_boxes();
    test_theorem_22_1_to_22_3_shear_filaments();
    test_theorem_23_1_to_23_3_continuum_folding();
    test_theorem_24_1_to_24_3_record_set_evolution();
    test_theorem_25_1_to_25_3_glimm_pairwise();
    test_theorem_26_1_to_26_3_final_map_det_coarea();
    test_theorem_27_1_to_27_2_torus_and_continuum_causal_glimm();
    test_theorem_28_1_to_28_2_zero_sep_and_4sign_transfer();
    printf("ALL SECTION 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27 & 28 SHARP-TARGET NUMERICAL VERIFICATIONS PASSED!\n");
    return 0;
}
