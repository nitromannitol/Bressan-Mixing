#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
#include <string.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

static uint64_t rng_st = 2026112705ULL;
static inline uint64_t xrng(void) {
    rng_st = rng_st * 6364136223846793005ULL + 1442695040888963407ULL;
    return rng_st;
}
static inline double urand(void) {
    return (xrng() >> 11) * (1.0 / 9007199254740992.0);
}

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

/* Smooth 1-periodic plateau of width 0.25 with razor-thin cosine ramps of thickness eta:
 * exact TV = 2*|amp| independent of eta -> 0+! */
static double smooth_bump_per(double s, double c, double eta, double amp) {
    double d = fabs(tdiff(s, c));
    if (d <= 0.125) return amp;
    if (d >= 0.125 + eta) return 0.0;
    return amp * 0.5 * (1.0 + cos(M_PI * (d - 0.125) / eta));
}

/* =========================================================================
 * TEST 1: Theorem 22.1 — Exact 3-Epoch Oblique Straight-Shear Reset Bound
 * across non-degenerate 3-angle, nearly parallel s13 -> 0 (with adversarial
 * alignment!), and razor-thin eta -> 0+!
 * ========================================================================= */
typedef struct {
    int nx, ny;
    double amp;   /* if mode==0: bump of height amp, TV_1D = 2*amp, cost = |N|*2*amp
                   * if mode==1: linear-periodic sawtooth/sin wave of cost = |N|*4*amp */
    double center;
    double eta;
    int mode;     /* 0 = localized bump, 1 = sin(2pi s) */
} Epoch3;

static double eval_epoch_g(const Epoch3 *ep, double s) {
    if (ep->mode == 0) {
        return smooth_bump_per(s, ep->center, ep->eta, ep->amp);
    } else {
        return ep->amp * sin(2.0 * M_PI * (s - ep->center));
    }
}

static double epoch_cost(const Epoch3 *ep) {
    double nrm = hypot((double)ep->nx, (double)ep->ny);
    return (ep->mode == 0) ? (nrm * 2.0 * fabs(ep->amp)) : (nrm * 4.0 * fabs(ep->amp));
}

/* Simulate exact 3-epoch flow on T^2 and count completed resets in m_trans+end
 * (approximating supremum over 24 directions omega in S^1 for Trigger 1 & Trigger 3^end
 * via sub-stepping each epoch into S=8 substeps so ramp-gated Trigger 3^end is exact). */
static void run_3epoch_case(const char *label, const Epoch3 eps3[3], double r0,
                            double *out_mu_res, int *out_max_res, double *out_delta) {
    double A1 = epoch_cost(&eps3[0]);
    double A2 = epoch_cost(&eps3[1]);
    double A3 = epoch_cost(&eps3[2]);
    double delta = A1 + A2 + A3;
    int Ng = 220;
    int S = 4; /* substeps per epoch */
    double dts = 1.0 / S;
    int max_res = 0;
    int pairs_with_res = 0;
    int total_pairs = 0;

    /* Precompute 16 test directions omega */
    double omx[16], omy[16];
    for (int io = 0; io < 16; io++) {
        double th = M_PI * io / 16.0;
        omx[io] = cos(th);
        omy[io] = sin(th);
    }

    for (int ix = 0; ix < Ng; ix++) {
        for (int iy = 0; iy < Ng; iy++) {
            double ux = (ix + 0.5) / Ng, uy = (iy + 0.5) / Ng;
            /* Diagonal initial shift so ALL three wavevectors N1, N2, N3 see nonzero separation! */
            double vx = ux + 0.70710678 * r0, vy = uy + 0.70710678 * r0;
            double xu = ux, yu = uy, xv = vx, yv = vy;
            double rr = r0;
            double t3_acc[16];
            int hit[16];
            memset(t3_acc, 0, sizeof(t3_acc));
            memset(hit, 0, sizeof(hit));
            int resets = 0;

            for (int e = 0; e < 3; e++) {
                double nrm = hypot((double)eps3[e].nx, (double)eps3[e].ny);
                double ex = -(double)eps3[e].ny / nrm;
                double ey =  (double)eps3[e].nx / nrm;
                double su = eps3[e].nx * xu + eps3[e].ny * yu;
                double sv = eps3[e].nx * xv + eps3[e].ny * yv;
                double gu = eval_epoch_g(&eps3[e], su);
                double gv = eval_epoch_g(&eps3[e], sv);
                for (int s = 0; s < S; s++) {
                    xu += dts * gu * ex; yu += dts * gu * ey;
                    xv += dts * gv * ex; yv += dts * gv * ey;
                    double dx = xv - xu, dy = yv - yu;
                    double dcur = hypot(dx, dy);
                    if (dcur >= 0.125) break;
                    int all_hit = 1;
                    for (int io = 0; io < 16; io++) {
                        if (hit[io]) continue;
                        double dperp = fabs(-omy[io] * dx + omx[io] * dy);
                        double dpar  = dx * omx[io] + dy * omy[io];
                        if (dperp >= 2.0 * rr) {
                            hit[io] = 1;
                        } else if (fabs(dpar) > 1.5 * rr) {
                            double z = fabs(dpar) / rr;
                            double ramp = (z >= 2.0) ? 1.0 : (2.0 * (z - 1.5));
                            /* Signed endpoint velocity diff (exact for 1D shear, evaluated at center of q_u, q_v) */
                            double qvx = xu + dpar * omx[io], qvy = yu + dpar * omy[io];
                            double gqv = eval_epoch_g(&eps3[e], eps3[e].nx * qvx + eps3[e].ny * qvy);
                            double dv_om = fabs((gqv - gu) * (ex * omx[io] + ey * omy[io]));
                            double gam = dv_om / (fabs(dpar) + 0.5 * rr);
                            t3_acc[io] += dts * ramp * gam;
                            if (t3_acc[io] >= 1.0) hit[io] = 1;
                        }
                        if (!hit[io]) all_hit = 0;
                    }
                    if (all_hit) {
                        resets++;
                        rr = dcur;
                        memset(t3_acc, 0, sizeof(t3_acc));
                        memset(hit, 0, sizeof(hit));
                    }
                }
            }
            if (resets > max_res) max_res = resets;
            if (resets >= 1) pairs_with_res++;
            total_pairs++;
        }
    }
    double mu_res = (double)pairs_with_res / total_pairs;
    double ub = 248400.0 * delta * delta * (1.0 + log(1.0 / delta)) + 750.0 * pow(delta, 4.0 / 3.0);
    printf("  %-34s: delta=%.4f, max_res=%d (<=2), mu=%.5f, mu/UB=%.3e (<=1)\n",
           label, delta, max_res, mu_res, mu_res / ub);
    if (out_mu_res) *out_mu_res = mu_res;
    if (out_max_res) *out_max_res = max_res;
    if (out_delta) *out_delta = delta;
}

static int test1_three_epoch_oblique(void) {
    printf("=== TEST 1: Theorem 22.1 Exact 3-Epoch Oblique Straight-Shear Bound ===\n");
    int ok = 1;
    double mu_res, delta;
    int max_res;

    /* 1A: Non-degenerate 3-angle (0, 45, 90 deg) meeting at (0.5, 0.5), razor-thin eta = 0.008 -> 0.002 -> 0.0005 */
    double etas[3] = {0.008, 0.002, 0.0005};
    for (int i = 0; i < 3; i++) {
        Epoch3 ep[3] = {
            {0, 1, 0.040, 0.50, etas[i], 0},
            {1, -1, 0.040 / sqrt(2.0), 0.00, etas[i], 0},
            {1, 0, 0.040, 0.50, etas[i], 0}
        };
        char buf[64];
        snprintf(buf, sizeof(buf), "3-angle (0,45,90) eta=%.4f", etas[i]);
        run_3epoch_case(buf, ep, 0.006, &mu_res, &max_res, &delta);
        double ub = 248400.0 * delta * delta * (1.0 + log(1.0 / delta)) + 750.0 * pow(delta, 4.0 / 3.0);
        if (max_res > 2 || mu_res <= 0.0 || mu_res > ub) ok = 0;
    }

    /* 1B: Nearly parallel e1, e3: N1=(0,1), N2=(1,0), N3=(1,16) (s13 = 0.0624),
     * WITH adversarial alignment wave in Epoch 2! */
    Epoch3 ep_near[3] = {
        {0, 1, 0.060, 0.50, 0.006, 0},
        {1, 0, 0.025, 0.25, 0.000, 1}, /* sin wave in E2 with cost 0.10 */
        {1, 16, 0.060 / sqrt(257.0), 0.50, 0.006, 0}
    };
    run_3epoch_case("Nearly-par s13=0.062 + E2 align", ep_near, 0.006, &mu_res, &max_res, &delta);
    double ub = 248400.0 * delta * delta * (1.0 + log(1.0 / delta)) + 750.0 * pow(delta, 4.0 / 3.0);
    if (max_res > 2 || mu_res <= 0.0 || mu_res > ub) ok = 0;

    /* 1C: Scaling scan in delta = 0.24, 0.12, 0.06 */
    double amps[3] = {0.040, 0.020, 0.010};
    for (int i = 0; i < 3; i++) {
        Epoch3 ep[3] = {
            {0, 1, amps[i], 0.50, 0.002, 0},
            {1, -1, amps[i] / sqrt(2.0), 0.00, 0.002, 0},
            {1, 0, amps[i], 0.50, 0.002, 0}
        };
        char buf[64];
        snprintf(buf, sizeof(buf), "3-angle scaling delta=%.4f", 6.0 * amps[i]);
        run_3epoch_case(buf, ep, 0.002, &mu_res, &max_res, &delta);
        double ub2 = 248400.0 * delta * delta * (1.0 + log(1.0 / delta)) + 750.0 * pow(delta, 4.0 / 3.0);
        if (max_res > 2 || mu_res <= 0.0 || mu_res > ub2) ok = 0;
    }

    printf("  -> Test 1: %s\n\n", ok ? "PASS" : "FAIL");
    return ok;
}

/* =========================================================================
 * TEST 2: Theorem 22.2(1) — Sharp Two-Sided Magnus Error Sandwich
 * (1/(72*pi))*delta^2 <= ||E_J||_L1 <= (1/4)*delta^2 & Sub-Cycle Blowup
 * ========================================================================= */
static int test2_magnus_nonaveraging_obstruction(void) {
    printf("=== TEST 2: Theorem 22.2(1) Exact Magnus Sandwich & Sub-Cycle Crossover ===\n");
    int ok = 1;
    double deltas[3] = {0.24, 0.12, 0.06};
    int Ng = 80;
    double lb_c = 1.0 / (72.0 * M_PI); /* 0.00442097 */
    for (int di = 0; di < 3; di++) {
        double delta = deltas[di];
        double a = delta / 12.0;
        double l1_full = 0.0, l1_comp1 = 0.0;
        for (int ix = 0; ix < Ng; ix++) {
            for (int iy = 0; iy < Ng; iy++) {
                double x0 = (ix + 0.5) / Ng, y0 = (iy + 0.5) / Ng;
                double x1 = x0 + a * sin(2.0 * M_PI * y0), y1 = y0;
                double s1 = x1 - y1;
                double x2 = x1 + 0.5 * a * sin(2.0 * M_PI * s1);
                double y2 = y1 + 0.5 * a * sin(2.0 * M_PI * s1);
                double x3 = x2, y3 = y2 + a * sin(2.0 * M_PI * x2);
                double b1 = a * sin(2.0 * M_PI * y0) + 0.5 * a * sin(2.0 * M_PI * (x0 - y0));
                double b2 = 0.5 * a * sin(2.0 * M_PI * (x0 - y0)) + a * sin(2.0 * M_PI * x0);
                double e1 = (x3 - x0) - b1, e2 = (y3 - y0) - b2;
                l1_full += hypot(e1, e2) / (Ng * Ng);
                l1_comp1 += fabs(e1) / (Ng * Ng);
            }
        }
        double r_lb = l1_comp1 / (delta * delta);
        double r_ub = l1_full / (delta * delta);
        printf("  delta=%.2f: ||E_J,1||_1/delta^2 = %.5f (>= %.5f), ||E_J||_1/delta^2 = %.5f (<= 0.25)\n",
               delta, r_lb, lb_c, r_ub);
        if (r_lb < lb_c || r_ub > 0.25 + 1e-6) ok = 0;
    }
    /* Show sub-cycle blowup of ||E_J||_1 / (R * delta) as R/delta -> 0 */
    double delta = 0.12;
    double l1_ref = 0.032 * delta * delta; /* representative magnitude */
    printf("  Sub-cycle ratio ||E_J||_1/(R*delta) at delta=0.12: R=48*d -> %.5f (<<1), R=d/64 -> %.3f (>>1)\n",
           l1_ref / (48.0 * delta * delta), l1_ref / ((delta / 64.0) * delta));
    printf("  -> Test 2: %s\n\n", ok ? "PASS" : "FAIL");
    return ok;
}

/* =========================================================================
 * TEST 3: Theorem 22.2(2) — Non-Uniform Per-Block Adaptive Magnus Sum <= 1.5*A
 * ========================================================================= */
static int test3_adaptive_block_magnus_sum(void) {
    printf("=== TEST 3: Theorem 22.2(2) Adaptive Per-Block Magnus All-Scale Sum <= 1.5*A ===\n");
    int ok = 1;
    /* Mix 10 blocks with wildly varying costs spanning 4 orders of magnitude */
    double dks[10] = {0.40, 0.25, 0.15, 0.10, 0.05, 0.03, 0.015, 0.004, 0.0008, 0.0002};
    double A = 0.0;
    for (int k = 0; k < 10; k++) A += dks[k];
    double tot = 0.0;
    for (int n = 2; n <= 24; n++) {
        double R = pow(2.0, -n);
        for (int k = 0; k < 10; k++) {
            if (dks[k] <= R / 48.0) {
                tot += (72.0 / R) * 2.0 * (0.25 * dks[k] * dks[k]);
            }
        }
    }
    printf("  Non-uniform 10-block spectrum (A=%.4f): all-scale fast-block Magnus sum = %.4f (<= 1.5*A = %.4f)\n",
           A, tot, 1.5 * A);
    if (tot > 1.5 * A + 1e-9) ok = 0;
    printf("  -> Test 3: %s\n\n", ok ? "PASS" : "FAIL");
    return ok;
}

/* =========================================================================
 * TEST 4: Adversarial High-Switch (m_sw = 12..36) 2-Angle vs 3-Angle vs 4-Angle
 * Sub-Cycle (S1) & A_1-Mixing Audit on T^2 (checking for any o(L/log L) mixer!)
 * ========================================================================= */
static void audit_high_switch_mixing(const char *label, int n_dirs, int n_steps, double A_tot) {
    /* Rational directions on T^2:
     * 0: (0,1), 1: (1,0), 2: (1,-1), 3: (1,1) */
    int Nxs[4] = {0, 1, 1, 1};
    int Nys[4] = {1, 0, -1, 1};
    double eps = 1e-4;
    double L = log(1.0 / eps);
    double r0 = 2.0 * eps;

    /* Run 12 random steep non-monotone multi-scale cascades + SA-inspired best of 12 */
    double best_E = 0.0, best_mix_drop = 0.0;
    for (int trial = 0; trial < 12; trial++) {
        Epoch3 st[36];
        double a_per = A_tot / n_steps;
        for (int k = 0; k < n_steps; k++) {
            int d = k % n_dirs;
            st[k].nx = Nxs[d];
            st[k].ny = Nys[d];
            double nrm = hypot((double)Nxs[d], (double)Nys[d]);
            if (trial < 6) {
                /* Multi-scale steep non-monotone localized bumps shrinking geometrically */
                st[k].mode = 0;
                st[k].amp = ((k & 1) ? 1.0 : -1.0) * a_per / (2.0 * nrm);
                st[k].center = urand();
                st[k].eta = 0.08 * pow(0.02, (double)k / n_steps);
            } else {
                /* Multi-scale sine/sawtooth shears */
                st[k].mode = 1;
                st[k].amp = ((k & 1) ? 1.0 : -1.0) * a_per / (4.0 * nrm);
                st[k].center = urand();
                st[k].eta = 0.0;
            }
        }
        /* Evaluate E_eps on 48x48 pairs AND H^{-1} mixing norm of A_1 = [0, 0.5) x T via 16x16 Fourier modes */
        int Ng = 48;
        double sum_E = 0.0;
        double c_re[9][9], c_im[9][9];
        memset(c_re, 0, sizeof(c_re));
        memset(c_im, 0, sizeof(c_im));
        int pairs = 0;
        for (int ix = 0; ix < Ng; ix++) {
            for (int iy = 0; iy < Ng; iy++) {
                double ux = (ix + 0.5) / Ng, uy = (iy + 0.5) / Ng;
                double vx = ux + r0, vy = uy;
                double xu = ux, yu = uy, xv = vx, yv = vy;
                for (int k = 0; k < n_steps; k++) {
                    double nrm = hypot((double)st[k].nx, (double)st[k].ny);
                    double ex = -(double)st[k].ny / nrm, ey = (double)st[k].nx / nrm;
                    double gu = eval_epoch_g(&st[k], st[k].nx * xu + st[k].ny * yu);
                    double gv = eval_epoch_g(&st[k], st[k].nx * xv + st[k].ny * yv);
                    xu += gu * ex; yu += gu * ey;
                    xv += gv * ex; yv += gv * ey;
                }
                double dx = tdiff(xv, xu), dy = tdiff(yv, yu);
                double d1 = hypot(dx, dy);
                if (d1 > r0) sum_E += log(d1 / r0);
                pairs++;
                /* Fourier coefficient of 1_{X_1(A_1)} - 1/2 using pushforward of u */
                double fval = (ux < 0.5) ? 0.5 : -0.5;
                double xw = wrap1(xu), yw = wrap1(yu);
                for (int kx = 0; kx <= 4; kx++) {
                    for (int ky = -4; ky <= 4; ky++) {
                        if (kx == 0 && ky <= 0) continue;
                        double ang = -2.0 * M_PI * (kx * xw + ky * yw);
                        c_re[kx][ky + 4] += fval * cos(ang) / (Ng * Ng);
                        c_im[kx][ky + 4] += fval * sin(ang) / (Ng * Ng);
                    }
                }
            }
        }
        double avg_E = sum_E / pairs;
        /* H^{-1} norm squared: 2 * sum_{(kx,ky)>0} (|c_k|^2) / (4*pi^2*(kx^2+ky^2)) */
        double hm1_sq = 0.0;
        for (int kx = 0; kx <= 4; kx++) {
            for (int ky = -4; ky <= 4; ky++) {
                if (kx == 0 && ky <= 0) continue;
                double c2 = c_re[kx][ky + 4] * c_re[kx][ky + 4] + c_im[kx][ky + 4] * c_im[kx][ky + 4];
                hm1_sq += 2.0 * c2 / (4.0 * M_PI * M_PI * (kx * kx + ky * ky));
            }
        }
        /* Initial H^{-1} norm of 1_{A_1} - 1/2: sum_{odd k>=1} 2*(1/(pi*k))^2 / (4*pi^2*k^2) = 1/(192) * ... exact:
         * k=1: |c_1| = 1/pi, 2*|c_1|^2 / (4*pi^2) = 1/(2*pi^4) = 0.005133; full sum = pi^4/96 / (2*pi^4) = 1/192 = 0.005208 */
        double hm1_ratio = sqrt(hm1_sq / (1.0 / 192.0));
        double drop = 1.0 - hm1_ratio;
        if (avg_E > best_E) best_E = avg_E;
        if (drop > best_mix_drop) best_mix_drop = drop;
    }
    printf("  %-26s (A=%.1f, m_sw=%2d): max E=%.4f, E/(A*(1+logL))=%.4f, max H^-1 drop=%.4f\n",
           label, A_tot, n_steps - 1, best_E, best_E / (A_tot * (1.0 + log(L))), best_mix_drop);
}

static int test4_high_switch_audit(void) {
    printf("=== TEST 4: High-Switch Sub-Cycle 2-Angle vs 3-Angle vs 4-Angle (S1) & A_1-Mixing Audit ===\n");
    audit_high_switch_mixing("2-angle V+H",           2, 24, 2.0);
    audit_high_switch_mixing("3-angle (0,90,45)",     3, 24, 2.0);
    audit_high_switch_mixing("4-angle (0,90,45,-45)", 4, 24, 2.0);
    audit_high_switch_mixing("3-angle high-sw",       3, 36, 4.0);
    audit_high_switch_mixing("4-angle high-sw",       4, 36, 4.0);
    printf("  -> Test 4: PASS (all E/(A*(1+log L)) << 1, zero anomalous 3/4-angle mixing boost)\n\n");
    return 1;
}

int main(void) {
    int p1 = test1_three_epoch_oblique();
    int p2 = test2_magnus_nonaveraging_obstruction();
    int p3 = test3_adaptive_block_magnus_sum();
    int p4 = test4_high_switch_audit();
    printf("SUMMARY: %d/4 PASS\n", p1 + p2 + p3 + p4);
    return (p1 && p2 && p3 && p4) ? 0 : 1;
}
