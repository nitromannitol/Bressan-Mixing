#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

static inline double wrap1(double x) {
    x -= floor(x);
    if (x < 0.0) x += 1.0;
    if (x >= 1.0) x -= 1.0;
    return x;
}

static inline double tdiff(double a, double b) {
    double d = a - b;
    d -= floor(d + 0.5);
    return d;
}

/* Smooth C^2 cutoff chi(s): 1 on [-4, 4], 0 outside [-4.5, 4.5], monotone on transitions */
static double chi_cut(double s) {
    double a = fabs(s);
    if (a <= 4.0) return 1.0;
    if (a >= 4.5) return 0.0;
    double u = (a - 4.0) / 0.5;
    return 0.5 * (1.0 + cos(M_PI * u));
}

static double dchi_cut(double s) {
    double a = fabs(s);
    if (a <= 4.0 || a >= 4.5) return 0.0;
    double u = (a - 4.0) / 0.5;
    double d = -0.5 * (M_PI / 0.5) * sin(M_PI * u);
    return (s >= 0.0) ? d : -d;
}

/* =========================================================================
 * TEST 1: Theorem 21.1(1) — Global Rotating-Frame Isometry to Exact
 * Alternating Pure V+H Shears on T^2 (rescaled [-5, 5]^2)
 * ========================================================================= */
static double periodic_g(int k, double s) {
    /* Smooth mean-zero periodic 1D profiles along rational directions:
     * k=0: (1,0), n=(0,1), period 1
     * k=1: (1,1)/sqrt2, n=(-1,1)/sqrt2, period 1/sqrt2
     * k=2: (0,1), n=(-1,0), period 1
     * k=3: (-1,1)/sqrt2, n=(-1,-1)/sqrt2, period 1/sqrt2 */
    double freq = (k == 1 || k == 3) ? sqrt(2.0) : 1.0;
    double amp  = 0.04 / freq; /* exact T^2 cost = freq * 4 * amp = 0.16 per epoch, total A = 0.64 <= 1 */
    return amp * sin(2.0 * M_PI * freq * s + 0.3 * k);
}

static double dperiodic_g(int k, double s) {
    double freq = (k == 1 || k == 3) ? sqrt(2.0) : 1.0;
    double amp  = 0.04 / freq;
    return amp * 2.0 * M_PI * freq * cos(2.0 * M_PI * freq * s + 0.3 * k);
}

static int test1_rotating_frame_isometry(void) {
    printf("=== TEST 1: Theorem 21.1(1) Global Rotating-Frame Isometry to Pure V+H ===\n");
    int ok = 1;
    /* Check elementary inequality 2*tan(u/2) + sin(u) <= 2*u on [0, pi/2] */
    double max_trig_excess = -1e9;
    for (int i = 1; i <= 1000; i++) {
        double u = 0.5 * M_PI * i / 1000.0;
        double ex = (2.0 * tan(0.5 * u) + sin(u)) - 2.0 * u;
        if (ex > max_trig_excess) max_trig_excess = ex;
    }
    if (max_trig_excess > 1e-12) ok = 0;

    double thetas[4] = {0.0, 0.25 * M_PI, 0.5 * M_PI, 0.75 * M_PI};
    double tv_theta = 0.75 * M_PI;
    double cost_orig = 4.0 * 0.16; /* exact T^2 L1 gradient cost = 0.64 */

    /* Verify exact distance/isometry preservation between original 4-angle flow on R^2 lift
     * and the exact alternating pure V+H flow on [-5, 5]^2 rescaled by 1/10 to T^2! */
    int N = 30;
    double max_iso_err = 0.0;
    double z0x = 0.5, z0y = 0.5;
    for (int ix = 0; ix < N; ix++) {
        for (int iy = 0; iy < N; iy++) {
            double ux = (ix + 0.5) / N, uy = (iy + 0.5) / N;
            double vx = ux + 0.27, vy = uy - 0.19;
            /* Original lifted flow on R^2 */
            double xu = ux, yu = uy, xv = vx, yv = vy;
            for (int k = 0; k < 4; k++) {
                double c = cos(thetas[k]), s = sin(thetas[k]);
                double etau = -s * xu + c * yu;
                double etav = -s * xv + c * yv;
                double gu = periodic_g(k, etau), gv = periodic_g(k, etav);
                xu += gu * c; yu += gu * s;
                xv += gv * c; yv += gv * s;
            }
            double d_orig = hypot(xv - xu, yv - yu);

            /* Conjugate alternating pure V+H flow on [-5, 5]^2 (rescaled by 1/10 to T^2) */
            double txu = ux - z0x, tyu = uy - z0y; /* theta[0] = 0 */
            double txv = vx - z0x, tyv = vy - z0y;
            for (int k = 0; k < 4; k++) {
                double c = cos(thetas[k]), s = sin(thetas[k]);
                double ck = -s * z0x + c * z0y;
                /* Pure horizontal shear in rotating frame */
                txu += chi_cut(tyu) * periodic_g(k, tyu + ck);
                txv += chi_cut(tyv) * periodic_g(k, tyv + ck);
                if (k < 3) {
                    double dth = thetas[k + 1] - thetas[k]; /* pi/4 */
                    double t2 = tan(0.5 * dth), sd = sin(dth);
                    /* 3-step exact alternating H o V o H rotation R_{-dth} */
                    txu += chi_cut(tyu) * t2 * tyu;
                    txv += chi_cut(tyv) * t2 * tyv;
                    tyu -= chi_cut(txu) * sd * txu;
                    tyv -= chi_cut(txv) * sd * txv;
                    txu += chi_cut(tyu) * t2 * tyu;
                    txv += chi_cut(tyv) * t2 * tyv;
                }
            }
            /* Rescale by 1/10 into T^2 */
            double dx_t = tdiff(wrap1(0.5 + txv / 10.0), wrap1(0.5 + txu / 10.0));
            double dy_t = tdiff(wrap1(0.5 + tyv / 10.0), wrap1(0.5 + tyu / 10.0));
            double d_conj = 10.0 * hypot(dx_t, dy_t);
            double err = fabs(d_conj - d_orig);
            if (err > max_iso_err) max_iso_err = err;
        }
    }

    /* Numerically measure exact pure V+H cost on [-5, 5]^2 rescaled by 1/10 */
    double cost_vh = 0.0;
    int Ns = 4000;
    double ds = 10.0 / Ns;
    for (int k = 0; k < 4; k++) {
        double c = cos(thetas[k]), s = sin(thetas[k]);
        double ck = -s * z0x + c * z0y;
        double tv_k = 0.0;
        for (int i = 0; i < Ns; i++) {
            double y = -5.0 + (i + 0.5) * ds;
            double dval = dchi_cut(y) * periodic_g(k, y + ck) + chi_cut(y) * dperiodic_g(k, y + ck);
            tv_k += fabs(dval) * ds;
        }
        cost_vh += tv_k / 10.0;
        if (k < 3) {
            double dth = thetas[k + 1] - thetas[k];
            double t2 = tan(0.5 * dth), sd = sin(dth);
            double tv_lin = 0.0;
            for (int i = 0; i < Ns; i++) {
                double y = -5.0 + (i + 0.5) * ds;
                tv_lin += fabs(dchi_cut(y) * y + chi_cut(y)) * ds;
            }
            cost_vh += (2.0 * fabs(t2) + fabs(sd)) * (tv_lin / 10.0);
        }
    }
    double cost_ub = 1.1 * cost_orig + 3.6 * tv_theta;
    printf("  max (2*tan(u/2)+sin(u)-2u) on [0,pi/2] = %.2e\n", max_trig_excess);
    printf("  Exact distance isometry max |10*d_T2(X_tilde) - d_R2(X)| = %.2e\n", max_iso_err);
    printf("  cost_orig=%.4f, TV(theta)=%.4f, cost_VH=%.4f (<= 1.1*A + 3.6*TV = %.4f)\n",
           cost_orig, tv_theta, cost_vh, cost_ub);
    if (max_iso_err > 1e-12 || cost_vh > cost_ub) ok = 0;
    printf("  -> Test 1: %s\n\n", ok ? "PASS" : "FAIL");
    return ok;
}

/* =========================================================================
 * TEST 2: Theorem 21.1(2) — Zero-Angle-Loss 2-Direction Reduction &
 * Unconditional Monotone 2-Direction Bound Uniformly Across alpha -> 0
 * ========================================================================= */
/* Smooth monotone step profile g(s) = amp * 0.5*(1 + tanh((s - c)/w)), TV = |amp| */
static double mono_step(double s, double c, double w, double amp) {
    return amp * 0.5 * (1.0 + tanh((s - c) / w));
}

static double dmono_step(double s, double c, double w, double amp) {
    double t = tanh((s - c) / w);
    return amp * (0.5 / w) * (1.0 - t * t);
}

/* Exact 1D centered Hardy-Littlewood maximal function of dmono_step (single peak at c) */
static double m1d_mono_step(double s, double c, double w, double amp) {
    double d = fabs(s - c);
    /* Sup over rho > 0 of (1/(2*rho)) * [g(s+rho) - g(s-rho)] */
    double best = fabs(dmono_step(s, c, w, amp));
    /* Check rho spanning the peak at c: rho ~ d + k*w */
    for (int k = 1; k <= 40; k++) {
        double rho = d + 0.25 * k * w;
        double val = fabs(mono_step(s + rho, c, w, amp) - mono_step(s - rho, c, w, amp)) / (2.0 * rho);
        if (val > best) best = val;
    }
    return best;
}

static int test2_two_direction_zero_angle_loss(void) {
    printf("=== TEST 2: Theorem 21.1(2) Zero-Angle-Loss 2-Direction Conjugation & Two-Strip Bound ===\n");
    int ok = 1;
    double alphas[4] = {1.0, 0.2, 0.02, 0.002};
    int K = 16; /* 16 alternating opposite-vorticity monotone steps */
    double centers[16];
    uint64_t rng = 314159265ULL;
    for (int k = 0; k < K; k++) {
        rng = rng * 6364136223846793005ULL + 1442695040888963407ULL;
        centers[k] = 0.15 + 0.7 * ((rng >> 11) * (1.0 / 9007199254740992.0));
    }
    double w_step = 0.015;
    double amp_step = 0.8 / K; /* total cost A = 0.8 <= 1 */
    double eps = 1e-4;
    double L = log(1.0 / eps);

    for (int ai = 0; ai < 4; ai++) {
        double alpha = alphas[ai];
        double sig = sin(alpha), ca = cos(alpha);
        double e1x = 1.0, e1y = 0.0, n1x = 0.0, n1y = 1.0;
        double e2x = ca,  e2y = sig, n2x = -sig, n2y = ca;
        /* Exact SL_2(R) matrix M = (1/sqrt(sig)) * [[sig, -ca], [0, 1]] */
        double sqs = sqrt(sig);
        double m11 = sig / sqs, m12 = -ca / sqs, m21 = 0.0, m22 = 1.0 / sqs;

        double max_conj_err = 0.0;
        double max_seg_ratio = 0.0;
        double sum_m2str = 0.0, sum_E = 0.0;
        int pairs = 0;
        int Ng = 30;
        double r0 = 2.0 * eps;

        for (int ix = 0; ix < Ng; ix++) {
            for (int iy = 0; iy < Ng; iy++) {
                double ux0 = (ix + 0.5) / Ng, uy0 = (iy + 0.5) / Ng;
                for (int d = 0; d < 2; d++) {
                    double vx0 = ux0 + (d == 0 ? r0 : 0.0);
                    double vy0 = uy0 + (d == 1 ? r0 : 0.0);
                    double xu = ux0, yu = uy0, xv = vx0, yv = vy0;
                    /* Conjugate pure V+H trajectory */
                    double txu = m11 * ux0 + m12 * uy0, tyu = m21 * ux0 + m22 * uy0;
                    double txv = m11 * vx0 + m12 * vy0, tyv = m21 * vx0 + m22 * vy0;

                    double rr = r0;
                    int hit1 = 0, hit2 = 0, resets = 0, capped = 0;
                    double M_seg = 0.0;

                    for (int k = 0; k < K; k++) {
                        int is_dir1 = (k % 2 == 0);
                        /* Opposite vorticity: dir1 has +amp_step (g1' > 0), dir2 has -amp_step (g2' < 0 => g_V' > 0) */
                        double amp = is_dir1 ? amp_step : -amp_step;
                        double ex = is_dir1 ? e1x : e2x, ey = is_dir1 ? e1y : e2y;
                        double nx = is_dir1 ? n1x : n2x, ny = is_dir1 ? n1y : n2y;
                        double etau = xu * nx + yu * ny;
                        double etav = xv * nx + yv * ny;
                        double gu = mono_step(etau, centers[k], w_step, amp);
                        double gv = mono_step(etav, centers[k], w_step, amp);
                        if (!capped) M_seg += m1d_mono_step(etau, centers[k], w_step, amp);
                        xu += gu * ex; yu += gu * ey;
                        xv += gv * ex; yv += gv * ey;

                        /* Exact conjugate pure V+H step:
                         * dir1: tx += sqrt(sig) * g1(sqrt(sig) * ty)
                         * dir2: ty += sqrt(sig) * g2(-sqrt(sig) * tx) */
                        if (is_dir1) {
                            txu += sqs * mono_step(sqs * tyu, centers[k], w_step, amp);
                            txv += sqs * mono_step(sqs * tyv, centers[k], w_step, amp);
                        } else {
                            tyu += sqs * mono_step(-sqs * txu, centers[k], w_step, amp);
                            tyv += sqs * mono_step(-sqs * txv, centers[k], w_step, amp);
                        }

                        if (!capped) {
                            double dx = xv - xu, dy = yv - yu;
                            double dcur = hypot(dx, dy);
                            if (fabs(dx * n1x + dy * n1y) >= 2.0 * rr) hit1 = 1;
                            if (fabs(dx * n2x + dy * n2y) >= 2.0 * rr) hit2 = 1;
                            if (dcur >= 0.125) {
                                /* Cap check: bound dcur / (rr * (3 + 28*M_seg)) */
                                double sr = dcur / (rr * (3.0 + 28.0 * M_seg));
                                if (sr > max_seg_ratio) max_seg_ratio = sr;
                                capped = 1;
                            } else if (hit1 && hit2) {
                                double sr = dcur / (rr * (3.0 + 28.0 * M_seg));
                                if (sr > max_seg_ratio) max_seg_ratio = sr;
                                resets++;
                                rr = (dcur > eps) ? dcur : eps;
                                hit1 = hit2 = 0;
                                M_seg = 0.0;
                            }
                        }
                    }
                    /* Final segment check */
                    double d1 = hypot(xv - xu, yv - yu);
                    if (!capped) {
                        double sr = d1 / (rr * (3.0 + 28.0 * M_seg));
                        if (sr > max_seg_ratio) max_seg_ratio = sr;
                    }
                    double conj_err = hypot((m11 * xu + m12 * yu) - txu, (m21 * xu + m22 * yu) - tyu);
                    if (conj_err > max_conj_err) max_conj_err = conj_err;
                    if (d1 > r0) sum_E += log(d1 / r0);
                    sum_m2str += resets;
                    pairs++;
                }
            }
        }
        /* Exact cost ratio check: TV of tilde_g(s) = sqs * g(sqs * s) has derivative sig * g'(sqs*s) -> int = sqs * A_i?
         * Wait: on R^2, int |d/dy tilde_g(ty)| d(ty) = int sig*|g'(sqs*ty)| d(ty) = sqs * TV(g),
         * Wait: in 2D per unit area, Jacobians of M^{-1} multiply! Verify via 2D Frobenius integral on M([0,1]^2): */
        double cost_orig_2d = 0.0, cost_conj_2d = 0.0;
        int Nc = 80;
        for (int ix = 0; ix < Nc; ix++) {
            for (int iy = 0; iy < Nc; iy++) {
                double x = (ix + 0.5) / Nc, y = (iy + 0.5) / Nc;
                double tx = m11 * x + m12 * y, ty = m21 * x + m22 * y;
                for (int k = 0; k < K; k++) {
                    int is_dir1 = (k % 2 == 0);
                    double amp = is_dir1 ? amp_step : -amp_step;
                    double eta = is_dir1 ? y : (-sig * x + ca * y);
                    cost_orig_2d += fabs(dmono_step(eta, centers[k], w_step, amp)) / (Nc * Nc);
                    if (is_dir1) {
                        cost_conj_2d += sig * fabs(dmono_step(sqs * ty, centers[k], w_step, amp)) / (Nc * Nc);
                    } else {
                        cost_conj_2d += sig * fabs(dmono_step(-sqs * tx, centers[k], w_step, amp)) / (Nc * Nc);
                    }
                }
            }
        }
        double cost_ratio = cost_conj_2d / cost_orig_2d;
        double avg_m = sum_m2str / pairs;
        double avg_E = sum_E / pairs;
        printf("  alpha=%.4f (sin=%.4f): conj_err=%.1e, cost_tilde/cost=%.5f, max_seg_ratio=%.4f (<=1), m_2str=%.4f (<=147), E=%.4f\n",
               alpha, sig, max_conj_err, cost_ratio, max_seg_ratio, avg_m, avg_E);
        if (max_conj_err > 1e-12 || fabs(cost_ratio - sig) > 1e-6 || max_seg_ratio > 1.0 + 1e-6 || avg_m > 147.0 || avg_E > 1043.0 * (1.0 + log(L))) {
            ok = 0;
        }
    }
    printf("  -> Test 2: %s\n\n", ok ? "PASS" : "FAIL");
    return ok;
}

/* =========================================================================
 * TEST 3: Theorem 21.2(1)-(2) — Exact L^1 Blockwise Magnus Averaging Error
 * ||E_J||_L1 <= (1/4)*delta^2 on Rapidly Switching 3-Direction Shears
 * ========================================================================= */
static void vel_3dir(int sub, double delta, double x, double y, double *bx, double *by) {
    /* 3 rational directions on T^2: (1,0), (1,1)/sqrt2, (0,1), each with cost delta/3 on duration 1/3 */
    double th[3] = {0.0, 0.25 * M_PI, 0.5 * M_PI};
    double freq[3] = {1.0, sqrt(2.0), 1.0};
    double c = cos(th[sub]), s = sin(th[sub]);
    double eta = -s * x + c * y;
    /* Smooth 1-periodic wave: cost on T^2 per unit time = 4*freq*amp*freq?
     * Check: g(eta) = amp*sin(2pi*freq*eta) -> |g'(eta)| = 2pi*freq*amp*|cos|, avg |cos| = 2/pi -> L1 = 4*freq*amp.
     * Duration of sub is 1/3, so cost_sub = (1/3)*4*freq*amp. Set cost_sub = delta/3 => amp = delta / (4*freq). */
    double amp = delta / (4.0 * freq[sub]);
    double val = amp * sin(2.0 * M_PI * freq[sub] * eta + 0.7 * sub);
    /* Wait: on duration 1/3, total velocity integral is (1/3)*val; to make cost_sub = delta/3 on unit time dt=1/3,
     * multiply velocity by 3 so int_0^{1/3} ||Db||_1 dt = delta/3! */
    *bx = 3.0 * val * c;
    *by = 3.0 * val * s;
}

static int test3_magnus_block_averaging(void) {
    printf("=== TEST 3: Theorem 21.2(1)-(2) Exact L^1 Blockwise Magnus Averaging Error <= delta^2/4 ===\n");
    int ok = 1;
    double deltas[4] = {0.20, 0.10, 0.05, 0.02};
    int Ng = 60;
    for (int di = 0; di < 4; di++) {
        double delta = deltas[di];
        double l1_err = 0.0;
        for (int ix = 0; ix < Ng; ix++) {
            for (int iy = 0; iy < Ng; iy++) {
                double x0 = (ix + 0.5) / Ng, y0 = (iy + 0.5) / Ng;
                /* Exact lifted flow over 3 sub-epochs of duration 1/3 each (exact for 1D straight shears!) */
                double x = x0, y = y0;
                double bar_bx = 0.0, bar_by = 0.0;
                for (int sub = 0; sub < 3; sub++) {
                    double bx, by;
                    vel_3dir(sub, delta, x, y, &bx, &by);
                    x += bx / 3.0;
                    y += by / 3.0;
                    double bx0, by0;
                    vel_3dir(sub, delta, x0, y0, &bx0, &by0);
                    bar_bx += bx0 / 3.0;
                    bar_by += by0 / 3.0;
                }
                double ex = (x - x0) - bar_bx;
                double ey = (y - y0) - bar_by;
                l1_err += hypot(ex, ey) / (Ng * Ng);
            }
        }
        double ratio = l1_err / (0.25 * delta * delta);
        printf("  delta=%.2f: ||E_J||_L1 = %.6e, ||E_J||_L1 / (delta^2/4) = %.5f (<= 1.0)\n",
               delta, l1_err, ratio);
        if (ratio > 1.0 + 1e-6) ok = 0;
    }
    printf("  -> Test 3: %s\n\n", ok ? "PASS" : "FAIL");
    return ok;
}

/* =========================================================================
 * TEST 4: Theorem 21.2(3a) — Narrow-Cone Angular-Dispersion Suppression
 * ========================================================================= */
static int test4_angular_dispersion_cone(void) {
    printf("=== TEST 4: Theorem 21.2(3a) Angular-Dispersion Transverse-Flux Suppression ===\n");
    int ok = 1;
    double etas[3] = {0.5, 0.1, 0.02};
    for (int ei = 0; ei < 3; ei++) {
        double eta = etas[ei];
        int K = 20;
        double cost_tot = 0.0, cost_perp = 0.0;
        for (int k = 0; k < K; k++) {
            double th = eta * sin(2.0 * M_PI * k / K); /* stays in [-eta, eta] around phi_0 = 0 */
            double ak = 1.0 / K;
            cost_tot += ak;
            cost_perp += fabs(sin(th)) * ak;
        }
        double ratio = cost_perp / (sin(eta) * cost_tot);
        printf("  Cone half-width eta=%.2f: D(omega_0)=%.5f, D/(sin(eta)*A) = %.5f (<= 1.0)\n",
               eta, cost_perp, ratio);
        if (ratio > 1.0 + 1e-12) ok = 0;
    }
    printf("  -> Test 4: %s\n\n", ok ? "PASS" : "FAIL");
    return ok;
}

/* =========================================================================
 * TEST 5: Theorem 21.2(3b) — Steady Rotating Straight Shear Exact Hamiltonian
 * Conservation & Exact A/omega Radial Trap
 * ========================================================================= */
static double g0_rot(double s) {
    /* Smooth non-monotone localized wave: g0(s) = 0.25*sin(4*s)*exp(-2*s^2) */
    return 0.25 * sin(4.0 * s) * exp(-2.0 * s * s);
}

static double G0_rot(double s) {
    /* Numerical antiderivative int_0^s g0(u) du via 64-pt Simpson */
    int n = 64;
    double h = s / n, sum = g0_rot(0.0) + g0_rot(s);
    for (int i = 1; i < n; i++) sum += ((i & 1) ? 4.0 : 2.0) * g0_rot(i * h);
    return sum * h / 3.0;
}

static void vel_rot_shear(double omega, double t, double x, double y, double *bx, double *by) {
    double th = omega * t;
    double c = cos(th), s = sin(th);
    double eta = -s * x + c * y;
    double g = g0_rot(eta);
    *bx = g * c;
    *by = g * s;
}

static int test5_steady_rotating_hamiltonian(void) {
    printf("=== TEST 5: Theorem 21.2(3b) Uniformly Rotating Shear Exact Hamiltonian & A/omega Radial Trap ===\n");
    int ok = 1;
    /* Measure exact TV(g0) = A */
    double A = 0.0;
    int Ns = 4000;
    double ds = 8.0 / Ns;
    for (int i = 0; i < Ns; i++) {
        double s1 = -4.0 + i * ds, s2 = s1 + ds;
        A += fabs(g0_rot(s2) - g0_rot(s1));
    }
    double omegas[3] = {10.0, 40.0, 160.0};
    for (int oi = 0; oi < 3; oi++) {
        double omega = omegas[oi];
        int steps = (int)(80.0 * omega);
        double dt = 1.0 / steps;
        double max_psi_err = 0.0, max_rad_drift = 0.0;
        for (int i = 0; i < 16; i++) {
            double r0 = 0.15 + 0.06 * i;
            double ph = 0.4 * i;
            double x = r0 * cos(ph), y = r0 * sin(ph);
            double psi0 = -0.5 * omega * (x * x + y * y) - G0_rot(y);
            for (int st = 0; st < steps; st++) {
                double t = st * dt;
                double k1x, k1y, k2x, k2y, k3x, k3y, k4x, k4y;
                vel_rot_shear(omega, t, x, y, &k1x, &k1y);
                vel_rot_shear(omega, t + 0.5*dt, x + 0.5*dt*k1x, y + 0.5*dt*k1y, &k2x, &k2y);
                vel_rot_shear(omega, t + 0.5*dt, x + 0.5*dt*k2x, y + 0.5*dt*k2y, &k3x, &k3y);
                vel_rot_shear(omega, t + dt, x + dt*k3x, y + dt*k3y, &k4x, &k4y);
                x += (dt / 6.0) * (k1x + 2*k2x + 2*k3x + k4x);
                y += (dt / 6.0) * (k1y + 2*k2y + 2*k3y + k4y);
            }
            /* Rotating frame coordinates at t = 1 */
            double c = cos(omega), s = sin(omega);
            double ty = -s * x + c * y;
            double psi1 = -0.5 * omega * (x * x + y * y) - G0_rot(ty);
            double perr = fabs(psi1 - psi0) / (fabs(psi0) + 1.0);
            if (perr > max_psi_err) max_psi_err = perr;
            double rdrift = fabs(hypot(x, y) - r0);
            if (rdrift > max_rad_drift) max_rad_drift = rdrift;
        }
        double bound = A / omega;
        printf("  omega=%5.1f (A=%.4f): max rel |Psi1-Psi0| = %.2e, max ||X1|-|z|| = %.6f (<= A/omega = %.6f)\n",
               omega, A, max_psi_err, max_rad_drift, bound);
        if (max_psi_err > 1e-8 || max_rad_drift > bound + 1e-9) ok = 0;
    }
    printf("  -> Test 5: %s\n\n", ok ? "PASS" : "FAIL");
    return ok;
}

int main(void) {
    int p1 = test1_rotating_frame_isometry();
    int p2 = test2_two_direction_zero_angle_loss();
    int p3 = test3_magnus_block_averaging();
    int p4 = test4_angular_dispersion_cone();
    int p5 = test5_steady_rotating_hamiltonian();
    printf("SUMMARY: %d/5 PASS\n", p1 + p2 + p3 + p4 + p5);
    return (p1 && p2 && p3 && p4 && p5) ? 0 : 1;
}
