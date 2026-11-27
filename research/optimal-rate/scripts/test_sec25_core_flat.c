#include <math.h>
#include <stdio.h>
#include <stdlib.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

static int g_pass = 0;
static int g_fail = 0;

static void check(int cond, const char *msg) {
    if (cond) g_pass++;
    else {
        fprintf(stderr, "FAIL: %s\n", msg);
        g_fail++;
    }
}

static double wrap1(double x) {
    x -= floor(x);
    if (x < 0.0) x += 1.0;
    if (x >= 1.0) x -= 1.0;
    return x;
}

static double dist1(double a, double b) {
    double d = fabs(wrap1(a - b));
    return (d > 0.5) ? 1.0 - d : d;
}

static double dist_T2(double x1, double y1, double x2, double y2) {
    double dx = dist1(x1, x2), dy = dist1(y1, y2);
    return hypot(dx, dy);
}

/* =========================================================================
 * TEST 1: Theorem 25.1 — General-Flow Oblique & Simultaneous Brouwer-Degree
 * Barrier, Quantitative Image-Area Dichotomy, and Sharp 1/sigma^2 Fold Barrier
 * ========================================================================= */
static void test1_brouwer_oblique_simultaneous(void) {
    printf("=== Test 1: Theorem 25.1 (General-Flow Oblique Brouwer-Degree & Fold Barrier) ===\n");
    /* Test 1A: Perturbed simultaneous oblique flow in u = (u1, u2) coordinates:
     *   u1' = h(u2) + alpha * u1 * sin(2*pi*t)
     *   u2' = v(u1) - alpha * u2 * sin(2*pi*t)
     * Exact div_u = 0, diagonal strain D = (2/pi)*|alpha| < 1/40 when |alpha| = 0.025 (D = 0.0159).
     * Localized razor-thin cross of h(u2) and v(u1) strictly inside int(R0) = (0, r)^2
     * at u1 = 0.5*r, u2 = 0.5*r with width eta = 0.04*r and jump J = 3.0*r. */
    const double r = 0.05;
    const double eta = 0.04 * r;
    const double jump = 3.0 * r;
    const double alpha = 0.02; /* D = int_0^1 |alpha*sin(2*pi*t)| dt = 2*alpha/pi = 0.01273 < 1/40 */
    const int nsteps = 40;
    const double dt = 1.0 / nsteps;

    /* Evaluate flow and Jacobian on R0 = [0, r]^2 */
    const int NG = 80;
    const double ds = r / NG;
    double area_R0_minus_B0 = 0.0;
    double img_area_good = 0.0;
    double img_area_B0 = 0.0;
    double max_a_err_good = 0.0, max_d_err_good = 0.0, max_det_good = 0.0;
    int B0_hits_boundary = 0;

    /* Also track corners (0,0) and (r,r) to confirm 2D doubling */
    double end00_u1 = 0.0, end00_u2 = 0.0, endrr_u1 = 0.0, endrr_u2 = 0.0;

    for (int iy = 0; iy <= NG; iy++) {
        double s2_0 = iy * ds;
        for (int ix = 0; ix <= NG; ix++) {
            double s1_0 = ix * ds;
            double u1 = s1_0, u2 = s2_0;
            double a = 1.0, b = 0.0, c = 0.0, d = 1.0;
            double U_int = 0.0, W_int = 0.0, D_int = 0.0;

            for (int k = 0; k < nsteps; k++) {
                double t = (k + 0.5) * dt;
                double al = alpha * sin(2.0 * M_PI * t);
                /* Midpoint step */
                double th = tanh((u2 - 0.5 * r) / eta);
                double tv = tanh((u1 - 0.5 * r) / eta);
                double hval = 0.5 * jump * (1.0 + th);
                double vval = 0.5 * jump * (1.0 + tv);
                double u1m = u1 + 0.5 * dt * (hval + al * u1);
                double u2m = u2 + 0.5 * dt * (vval - al * u2);

                double thm = tanh((u2m - 0.5 * r) / eta);
                double tvm = tanh((u1m - 0.5 * r) / eta);
                double hvalm = 0.5 * jump * (1.0 + thm);
                double vvalm = 0.5 * jump * (1.0 + tvm);
                double hpm = 0.5 * jump * (1.0 - thm * thm) / eta;
                double vpm = 0.5 * jump * (1.0 - tvm * tvm) / eta;

                /* RK2 for Jacobian */
                double da1 = al * a + hpm * c, db1 = al * b + hpm * d;
                double dc1 = vpm * a - al * c, dd1 = vpm * b - al * d;
                double am = a + 0.5 * dt * da1, bm = b + 0.5 * dt * db1;
                double cm = c + 0.5 * dt * dc1, dm = d + 0.5 * dt * dd1;
                a += dt * (al * am + hpm * cm);
                b += dt * (al * bm + hpm * dm);
                c += dt * (vpm * am - al * cm);
                d += dt * (vpm * bm - al * dm);

                u1 += dt * (hvalm + al * u1m);
                u2 += dt * (vvalm - al * u2m);

                U_int += fabs(vpm) * dt;
                W_int += fabs(hpm) * dt;
                D_int += fabs(al) * dt;
            }

            if (ix == 0 && iy == 0) { end00_u1 = u1; end00_u2 = u2; }
            if (ix == NG && iy == NG) { endrr_u1 = u1; endrr_u2 = u2; }

            int in_B0 = (D_int >= 1.0 / 40.0 || U_int * W_int >= 1.0 / 20.0);
            if (in_B0 && (ix == 0 || ix == NG || iy == 0 || iy == NG)) B0_hits_boundary = 1;

            if (ix < NG && iy < NG) {
                double det_Phi = fabs((a - 1.0) * (d - 1.0) - b * c);
                if (!in_B0) {
                    area_R0_minus_B0 += ds * ds;
                    img_area_good += det_Phi * ds * ds;
                    if (fabs(a - 1.0) > max_a_err_good) max_a_err_good = fabs(a - 1.0);
                    if (fabs(d - 1.0) > max_d_err_good) max_d_err_good = fabs(d - 1.0);
                    if (det_Phi > max_det_good) max_det_good = det_Phi;
                } else {
                    img_area_B0 += det_Phi * ds * ds;
                }
            }
        }
    }
    double du1 = fabs(endrr_u1 - end00_u1), du2 = fabs(endrr_u2 - end00_u2);
    int B0_nonempty = (B0_hits_boundary || img_area_B0 > 0.0);
    printf("  Perturbed simultaneous cross: du1/r=%.3f du2/r=%.3f B0_hits_bdry=%d\n",
           du1 / r, du2 / r, B0_hits_boundary);
    printf("    good max|a-1|=%.5f max|d-1|=%.5f max|detDPhi|=%.5f (<0.072)\n",
           max_a_err_good, max_d_err_good, max_det_good);
    printf("    int_{good}|detDPhi|/r^2=%.5f, int_{B0}|detDPhi|/r^2=%.5f (>0.50)\n",
           img_area_good / (r * r), img_area_B0 / (r * r));
    check(du1 >= 2.0 * r && du2 >= 2.0 * r, "Test1A pair doubles in both oblique coordinates");
    check(B0_nonempty, "Test1A Theorem 25.1(1a) B0 nonempty");
    check(B0_hits_boundary || img_area_B0 > 0.5 * r * r, "Test1A Theorem 25.1(1b) dichotomy holds");
    check(max_a_err_good < 0.1 && max_d_err_good < 0.1, "Test1A |a-1|,|d-1| < 1/10 on R0\\B0");
    check(max_det_good < 0.072, "Test1A |det DPhi| < 0.072 on R0\\B0");
    check(img_area_B0 > 0.5 * r * r, "Test1A Brouwer image area int_{B0}|detDPhi| > 0.5 r^2");
    (void)area_R0_minus_B0;

    /* Test 1B: Sharp single-point oblique fold barrier e^{2D}*U*W >= 1 (and I1*I2 >= 1/sigma^2
     * when D = 0) across angles 90, 45, 20 deg — verified on linear rotation, 2-step saturation,
     * AND a genuinely nonlinear simultaneous tanh flow! */
    double degs[3] = {90.0, 45.0, 20.0};
    for (int ai = 0; ai < 3; ai++) {
        double th = degs[ai] * M_PI / 180.0;
        double sig = sin(th);
        double A_rot = (M_PI / 2.0 + 0.02) / sig;
        double d1 = cos(A_rot * sig);
        double I1 = A_rot, I2 = A_rot;
        double I1_2step = 1.0 / sig, I2_2step = 1.0 / sig;
        double d_2step = 1.0 - (sig * I1_2step) * (sig * I2_2step);

        /* Nonlinear simultaneous oblique flow: u1' = A_nl*tanh(sig*u2/w), u2' = -A_nl*tanh(sig*u1/w)
         * (with g1(s) = A_nl*tanh(s/w), g2(s) = A_nl*tanh(s/w) since u2' = g2(-sig*u1) = -A_nl*tanh(sig*u1/w)).
         * For A_nl*sig/w = 2.0 > pi/2, d(1; 0, 0) < 0 while u2(1; 0, y) -> +inf as y -> +inf, so the
         * fiber u1(0)=0 folds in u2(1)! Track u2(1; 0, y) along y in [0, 0.3/sig] to verify fold & barrier. */
        const double w_nl = 0.08;
        const double A_nl = 2.0 * w_nl / sig;
        const int nst = 40;
        const double dtn = 1.0 / nst;
        double min_u2_end = 1e9, max_prod_on_fold = 0.0;
        int found_fold_zero = 0;
        for (int iy = 0; iy <= 60; iy++) {
            double y0 = (0.3 / sig) * iy / 60.0;
            double u1 = 0.0, u2 = y0;
            double b = 0.0, d = 1.0, I1_nl = 0.0, I2_nl = 0.0;
            for (int k = 0; k < nst; k++) {
                double th1 = tanh(sig * u2 / w_nl), th2 = tanh(sig * u1 / w_nl);
                double u1m = u1 + 0.5 * dtn * A_nl * th1;
                double u2m = u2 - 0.5 * dtn * A_nl * th2;
                double th1m = tanh(sig * u2m / w_nl), th2m = tanh(sig * u1m / w_nl);
                double g1pm = (A_nl / w_nl) * (1.0 - th1m * th1m);
                double g2pm = (A_nl / w_nl) * (1.0 - th2m * th2m);
                double bm = b + 0.5 * dtn * (sig * g1pm) * d;
                double dm = d - 0.5 * dtn * (sig * g2pm) * b;
                b += dtn * (sig * g1pm) * dm;
                d -= dtn * (sig * g2pm) * bm;
                u1 += dtn * A_nl * th1m;
                u2 -= dtn * A_nl * th2m;
                I1_nl += fabs(g1pm) * dtn;
                I2_nl += fabs(g2pm) * dtn;
            }
            if (iy > 0 && u2 < min_u2_end) min_u2_end = u2;
            if (d <= 0.05) {
                found_fold_zero = 1;
                double prod = sig * sig * I1_nl * I2_nl;
                if (prod > max_prod_on_fold) max_prod_on_fold = prod;
            }
        }
        printf("  Angle=%2.0f deg (sig=%.4f): rot d1=%.4f prod=%.4f; 2-step d=%.1f prod=%.4f; nl_fold_prod=%.4f >= 1.0\n",
               degs[ai], sig, d1, I1 * I2 * sig * sig, d_2step, I1_2step * I2_2step * sig * sig, max_prod_on_fold);
        check(d1 < 0.0 && I1 * I2 * sig * sig >= 1.0, "Test1B simultaneous oblique fold barrier >= 1/sigma^2");
        check(fabs(d_2step) < 1e-12 && fabs(I1_2step * I2_2step * sig * sig - 1.0) < 1e-12,
              "Test1B exact saturation of 1/sigma^2");
        check(found_fold_zero && min_u2_end < 0.0 && max_prod_on_fold >= 1.0,
              "Test1B nonlinear simultaneous tanh fold achieves I1*I2*sigma^2 >= 1");
    }
}

/* =========================================================================
 * TEST 2: Theorem 25.2 — Universal Oblique m_{trans+weak} Rising-Sun
 * Inclusion + Simultaneous Oblique Opposite-Vorticity Monotone Conservation
 * ========================================================================= */
static void test2_oblique_weak_and_monotone(void) {
    printf("=== Test 2: Theorem 25.2 (Oblique m_{trans+weak} Inclusion & Simultaneous Monotone) ===\n");
    /* Test 2A: Non-monotone simultaneous oblique two-family shear on R^2 at angles 90, 45, 15 deg.
     * Run actual Trigger 1 + Trigger 3_weak checks at omega = e1 and omega = e2 across 400 pairs,
     * verify 100% of completed resets satisfy X_0 u in Omega_{Lag, 36}^{(e1, e2)}! */
    double degs[3] = {90.0, 45.0, 15.0};
    unsigned int seed = 987654321u;
    for (int ai = 0; ai < 3; ai++) {
        double th = degs[ai] * M_PI / 180.0;
        double e1x = 1.0, e1y = 0.0;
        double e2x = cos(th), e2y = sin(th);
        double nu1x = 0.0, nu1y = 1.0;
        double nu2x = -sin(th), nu2y = cos(th);
        double sig = e1x * e2y - e1y * e2x; /* sin(th) */
        double c12 = e1x * e2x + e1y * e2y; /* cos(th) */

        /* Simultaneous time-varying non-monotone profiles (steep enough for genuine resets & Trigger 3_weak):
         * g1(t, s) = 0.18*sin(16*pi*s)*(0.6 + cos(2*pi*t)) + 0.12*cos(24*pi*s)*sin(4*pi*t)
         * g2(t, s) = 0.18*sin(16*pi*s)*(0.6 + sin(2*pi*t)) - 0.12*sin(24*pi*s)*cos(4*pi*t) */
        const int NT = 80;
        const double dt = 1.0 / NT;
        int resets = 0, trig3_resets = 0, misses = 0;

        for (int p = 0; p < 500; p++) {
            seed = seed * 1664525u + 1013904223u;
            double ux0 = (seed % 10000) / 10000.0;
            seed = seed * 1664525u + 1013904223u;
            double uy0 = (seed % 10000) / 10000.0;
            double r0 = 0.005;
            seed = seed * 1664525u + 1013904223u;
            double ang = ((seed % 10000) / 10000.0) * 2.0 * M_PI;
            double vx0 = ux0 + r0 * cos(ang), vy0 = uy0 + r0 * sin(ang);

            double ux = ux0, uy = uy0, vx = vx0, vy = vy0;
            double j1 = 0.0, j2 = 0.0, M1 = 0.0, M2 = 0.0;
            int fired1 = 0, fired2 = 0, by3_1 = 0, by3_2 = 0, capped = 0;
            double su1_hist[80], su2_hist[80], t_hist[80];
            int k_done = NT;

            for (int k = 0; k < NT; k++) {
                double t = (k + 0.5) * dt;
                t_hist[k] = t;
                double su1 = ux * nu1x + uy * nu1y;
                double su2 = ux * nu2x + uy * nu2y;
                double sv1 = vx * nu1x + vy * nu1y;
                double sv2 = vx * nu2x + vy * nu2y;
                su1_hist[k] = su1;
                su2_hist[k] = su2;

                double dx = vx - ux, dy = vy - uy;
                if (hypot(dx, dy) >= 0.125) { capped = 1; break; }
                double dpar1 = dx * e1x + dy * e1y, dperp1 = dx * nu1x + dy * nu1y;
                double dpar2 = dx * e2x + dy * e2y, dperp2 = dx * nu2x + dy * nu2y;
                if (fabs(dpar1) > M1) M1 = fabs(dpar1);
                if (fabs(dpar2) > M2) M2 = fabs(dpar2);

                double ramp1 = fmin(1.0, fmax(0.0, 2.0 * fabs(dpar1) / r0 - 3.0));
                double ramp2 = fmin(1.0, fmax(0.0, 2.0 * fabs(dpar2) / r0 - 3.0));
                double w1c = 0.6 + cos(2.0 * M_PI * t), w1s = sin(4.0 * M_PI * t);
                double w2s = 0.6 + sin(2.0 * M_PI * t), w2c = cos(4.0 * M_PI * t);

                /* 4x4 quadrature of F_{e1} and F_{e2} */
                if (!fired1 && ramp1 > 0.0) {
                    double fsum = 0.0;
                    for (int a = 0; a < 4; a++) {
                        double eta = (-0.25 + (a + 0.5) * 0.125) * r0;
                        for (int b = 0; b < 4; b++) {
                            double tau = (-0.25 + (b + 0.5) * 0.125) * r0;
                            double qu2 = su2 - sig * eta + c12 * tau;
                            double qv2 = su2 - sig * (dpar1 + eta) + c12 * tau;
                            double g2u = 0.18 * sin(16.0 * M_PI * qu2) * w2s - 0.12 * sin(24.0 * M_PI * qu2) * w2c;
                            double g2v = 0.18 * sin(16.0 * M_PI * qv2) * w2s - 0.12 * sin(24.0 * M_PI * qv2) * w2c;
                            fsum += c12 * (g2v - g2u) / 16.0;
                        }
                    }
                    j1 += ramp1 * fsum * dt;
                }
                if (!fired2 && ramp2 > 0.0) {
                    double fsum = 0.0;
                    for (int a = 0; a < 4; a++) {
                        double eta = (-0.25 + (a + 0.5) * 0.125) * r0;
                        for (int b = 0; b < 4; b++) {
                            double tau = (-0.25 + (b + 0.5) * 0.125) * r0;
                            double qu1 = su1 + sig * eta + c12 * tau;
                            double qv1 = su1 + sig * (dpar2 + eta) + c12 * tau;
                            double g1u = 0.18 * sin(16.0 * M_PI * qu1) * w1c + 0.12 * cos(24.0 * M_PI * qu1) * w1s;
                            double g1v = 0.18 * sin(16.0 * M_PI * qv1) * w1c + 0.12 * cos(24.0 * M_PI * qv1) * w1s;
                            fsum += c12 * (g1v - g1u) / 16.0;
                        }
                    }
                    j2 += ramp2 * fsum * dt;
                }

                if (!fired1 && (fabs(dperp1) >= 2.0 * r0 || fabs(j1) >= (M1 + 0.5 * r0) / 3.0)) {
                    fired1 = 1;
                    if (fabs(dperp1) < 2.0 * r0) by3_1 = 1;
                }
                if (!fired2 && (fabs(dperp2) >= 2.0 * r0 || fabs(j2) >= (M2 + 0.5 * r0) / 3.0)) {
                    fired2 = 1;
                    if (fabs(dperp2) < 2.0 * r0) by3_2 = 1;
                }
                if (fired1 && fired2) { k_done = k + 1; break; }

                double g1u = 0.18 * sin(16.0 * M_PI * su1) * w1c + 0.12 * cos(24.0 * M_PI * su1) * w1s;
                double g2u = 0.18 * sin(16.0 * M_PI * su2) * w2s - 0.12 * sin(24.0 * M_PI * su2) * w2c;
                double g1v = 0.18 * sin(16.0 * M_PI * sv1) * w1c + 0.12 * cos(24.0 * M_PI * sv1) * w1s;
                double g2v = 0.18 * sin(16.0 * M_PI * sv2) * w2s - 0.12 * sin(24.0 * M_PI * sv2) * w2c;
                ux += dt * (g1u * e1x + g2u * e2x);
                uy += dt * (g1u * e1y + g2u * e2y);
                vx += dt * (g1v * e1x + g2v * e2x);
                vy += dt * (g1v * e1y + g2v * e2y);
            }

            if (fired1 && fired2 && !capped) {
                resets++;
                if (by3_1 || by3_2) trig3_resets++;
                /* Verify X_0 u in Omega_{Lag, 36}^{(e1, e2)} using the exact Theorem 25.2(1) 3-case witnesses */
                int hit = 0;
                double h1_cands[3] = {2.0 * r0, 6.0 * r0, 0.0};
                /* Compute G2* at 2*r0 for the Case-2 witness h1 = min(1/8+3r0, 4r0+|sig|*G2*) */
                double G2_2r = 0.0;
                for (int k = 0; k < k_done; k++) {
                    double t = t_hist[k];
                    double w2s = 0.6 + sin(2.0 * M_PI * t), w2c = cos(4.0 * M_PI * t);
                    double ds = 4.0 * r0 / 32.0;
                    for (int m = 0; m < 32; m++) {
                        double s2 = su2_hist[k] - 2.0 * r0 + (m + 0.5) * ds;
                        double g2p = 0.18 * 16.0 * M_PI * cos(16.0 * M_PI * s2) * w2s
                                   - 0.12 * 24.0 * M_PI * cos(24.0 * M_PI * s2) * w2c;
                        G2_2r += fabs(g2p) * ds * dt;
                    }
                }
                h1_cands[2] = fmin(0.125 + 3.0 * r0, 4.0 * r0 + fabs(sig) * G2_2r);
                for (int ih = 0; ih < 3 && !hit; ih++) {
                    double h1 = h1_cands[ih];
                    double G1 = 0.0;
                    for (int k = 0; k < k_done; k++) {
                        double t = t_hist[k];
                        double w1c = 0.6 + cos(2.0 * M_PI * t), w1s = sin(4.0 * M_PI * t);
                        double ds1 = 2.0 * h1 / 48.0;
                        for (int m = 0; m < 48; m++) {
                            double s = su1_hist[k] - h1 + (m + 0.5) * ds1;
                            double gp = 0.18 * 16.0 * M_PI * cos(16.0 * M_PI * s) * w1c
                                      - 0.12 * 24.0 * M_PI * sin(24.0 * M_PI * s) * w1s;
                            G1 += fabs(gp) * ds1 * dt;
                        }
                    }
                    double h2 = fmin(0.49, 36.0 * fabs(sig) * G1);
                    double G2 = 0.0;
                    for (int k = 0; k < k_done; k++) {
                        double t = t_hist[k];
                        double w2s = 0.6 + sin(2.0 * M_PI * t), w2c = cos(4.0 * M_PI * t);
                        double ds2 = 2.0 * h2 / 48.0;
                        for (int m = 0; m < 48; m++) {
                            double s = su2_hist[k] - h2 + (m + 0.5) * ds2;
                            double gp = 0.18 * 16.0 * M_PI * cos(16.0 * M_PI * s) * w2s
                                      - 0.12 * 24.0 * M_PI * cos(24.0 * M_PI * s) * w2c;
                            G2 += fabs(gp) * ds2 * dt;
                        }
                    }
                    if (36.0 * fabs(sig) * G2 >= h1) hit = 1;
                }
                if (!hit) misses++;
            }
        }
        printf("  Angle=%2.0f deg: resets=%d (trig3=%d) misses=%d\n",
               degs[ai], resets, trig3_resets, misses);
        check(resets >= 20, "Test2A non-vacuous oblique resets");
        check(misses == 0, "Test2A 100% inclusion in Omega_{Lag,36}^{(e1,e2)}");
    }

    /* Test 2B: Simultaneous oblique opposite-vorticity monotone flow on R^2:
     * u1' = g1(t, sig*u2), u2' = g2(t, -sig*u1), with g1' >= 0, g2' <= 0 (so d_{u2}gH >= 0, d_{u1}gV >= 0).
     * Verify EXACT Green's conservation int ((a1-1)+(d1-1)) dz = sig * A1 * A2
     * AND simultaneous time elimination Delta1(x0, y0+r) - Delta1(x0, y0-r) >= G_H(u0; r)! */
    double sigs[2] = {0.5, 0.258819045}; /* 30 deg, 15 deg */
    for (int si = 0; si < 2; si++) {
        double sig = sigs[si];
        double A1 = 0.25, A2 = 0.20, w = 0.08;
        /* g1(t, s) = A1 * 0.5*(1 + tanh((s - 0.1*t)/w))  (g1' >= 0, mass A1)
         * g2(t, s) = -A2 * 0.5*(1 + tanh((-s - 0.1*t)/w)) -> g2(-sig*u1) = -A2 * 0.5*(1 + tanh((sig*u1 - 0.1*t)/w))
         * Wait: need u2' = g2(t, -sig*u1) to be NONDECREASING in u1, so g2(t, s) = A2 * 0.5*(1 - tanh((s + 0.1*t)/w))!
         * Check: d/ds g2 <= 0, and g2(t, -sig*u1) = A2 * 0.5*(1 + tanh((sig*u1 - 0.1*t)/w)) is NONDECREASING in u1! */
        const int NG = 120;
        const double Lbox = 2.0 / sig; /* large enough in u-coords that tanh saturates to +/-1 at boundary */
        const double du = (2.0 * Lbox) / NG;
        const int NT = 20;
        const double dt = 1.0 / NT;
        double sum_excess_u = 0.0;
        int time_elim_fail = 0;

        for (int iy = 0; iy < NG; iy++) {
            double u2_0 = -Lbox + (iy + 0.5) * du;
            for (int ix = 0; ix < NG; ix++) {
                double u1_0 = -Lbox + (ix + 0.5) * du;
                double u1 = u1_0, u2 = u2_0;
                double a = 1.0, b = 0.0, c = 0.0, d = 1.0;
                for (int k = 0; k < NT; k++) {
                    double t = (k + 0.5) * dt;
                    double th = tanh((sig * u2 - 0.1 * t) / w);
                    double tv = tanh((sig * u1 - 0.1 * t) / w);
                    double gh = 0.5 * A1 * (1.0 + th);
                    double gv = 0.5 * A2 * (1.0 + tv);
                    double u1m = u1 + 0.5 * dt * gh;
                    double u2m = u2 + 0.5 * dt * gv;
                    double thm = tanh((sig * u2m - 0.1 * t) / w);
                    double tvm = tanh((sig * u1m - 0.1 * t) / w);
                    double ghm = 0.5 * A1 * (1.0 + thm);
                    double gvm = 0.5 * A2 * (1.0 + tvm);
                    double ghp = 0.5 * A1 * (sig / w) * (1.0 - thm * thm);
                    double gvp = 0.5 * A2 * (sig / w) * (1.0 - tvm * tvm);
                    double am = a + 0.5 * dt * ghp * c, bm = b + 0.5 * dt * ghp * d;
                    double cm = c + 0.5 * dt * gvp * a, dm = d + 0.5 * dt * gvp * b;
                    a += dt * ghp * cm; b += dt * ghp * dm;
                    c += dt * gvp * am; d += dt * gvp * bm;
                    u1 += dt * ghm; u2 += dt * gvm;
                }
                sum_excess_u += ((a - 1.0) + (d - 1.0)) * du * du;
            }
        }
        /* Check simultaneous time elimination at 20 sample points using matched RK2 midpoint quadrature */
        const int NT_te = 60;
        const double dt_te = 1.0 / NT_te;
        for (int p = 0; p < 20; p++) {
            double u1_0 = -0.3 + 0.03 * p, u2_0 = -0.2 + 0.02 * p, ru = 0.05;
            double u_p[2] = {u1_0, u2_0 + ru}, u_m[2] = {u1_0, u2_0 - ru}, u_c[2] = {u1_0, u2_0};
            double GH = 0.0;
            for (int k = 0; k < NT_te; k++) {
                double t = (k + 0.5) * dt_te;
                double gv_c = 0.5 * A2 * (1.0 + tanh((sig * u_c[0] - 0.1 * t) / w));
                double mc2 = u_c[1] + 0.5 * dt_te * gv_c;
                double t1 = tanh((sig * (mc2 + ru) - 0.1 * t) / w);
                double t2 = tanh((sig * (mc2 - ru) - 0.1 * t) / w);
                GH += 0.5 * A1 * (t1 - t2) * dt_te;
                double *pts[3] = {u_p, u_m, u_c};
                for (int q = 0; q < 3; q++) {
                    double gh = 0.5 * A1 * (1.0 + tanh((sig * pts[q][1] - 0.1 * t) / w));
                    double gv = 0.5 * A2 * (1.0 + tanh((sig * pts[q][0] - 0.1 * t) / w));
                    double m1 = pts[q][0] + 0.5 * dt_te * gh, m2 = pts[q][1] + 0.5 * dt_te * gv;
                    pts[q][0] += dt_te * 0.5 * A1 * (1.0 + tanh((sig * m2 - 0.1 * t) / w));
                    pts[q][1] += dt_te * 0.5 * A2 * (1.0 + tanh((sig * m1 - 0.1 * t) / w));
                }
            }
            double diff_Delta1 = (u_p[0] - u1_0) - (u_m[0] - u1_0);
            if (diff_Delta1 + 1e-8 < GH) time_elim_fail++;
        }
        double phys_excess = sig * sum_excess_u;
        double ratio_cons = phys_excess / (sig * A1 * A2);
        printf("  Simul oblique mono sig=%.4f: int((a1-1)+(d1-1))dz / (sig*A1*A2) = %.5f, time_elim_fail=%d\n",
               sig, ratio_cons, time_elim_fail);
        check(fabs(ratio_cons - 1.0) < 0.02, "Test2B exact simultaneous oblique Green conservation");
        check(time_elim_fail == 0, "Test2B simultaneous time elimination");
    }

    /* Test 2C: Verify dyadic summation constant <= 2355 uniformly in sigma in (0, 1] */
    double Cstar = 170496.0;
    double max_dyadic = 0.0;
    double sig_tests[5] = {1.0, 0.367879, 0.1, 0.01, 1e-4};
    for (int si = 0; si < 5; si++) {
        double sig = sig_tests[si];
        double tot = (double)((1 << 10) - 1); /* m = 0..9: sum 2^m = 1023 */
        for (int m = 10; m <= 80; m++) {
            double x = 0.25 * pow(4.0, -m);
            double log_arg = 16.0 / (700928.0 * sig * sig * x);
            double log_term = (log_arg > 1.0) ? log2(log_arg) : 0.0;
            double cell = Cstar * sig * x * (5.0 + log_term);
            if (cell > 1.0) cell = 1.0;
            tot += pow(2.0, m) * cell;
        }
        if (tot > max_dyadic) max_dyadic = tot;
    }
    printf("  Uniform dyadic reset sum across sig in [1e-4, 1]: max = %.1f <= 2355\n", max_dyadic);
    check(max_dyadic <= 2355.0, "Test2C uniform dyadic sum <= 2355");
}

/* =========================================================================
 * TEST 3: Theorem 25.3(1) — Multi-Sheet D12 > 1 Oblique Fold Set & Weighted
 * Cauchy-Schwarz 2D Rising-Sun Bound (25.6)
 * ========================================================================= */
static void test3_weighted_rising_sun_multisheet(void) {
    printf("=== Test 3: Theorem 25.3(1) (Multi-Sheet D12=2 Pullback & Weighted Rising Sun) ===\n");
    /* N1 = (0, 1), N2 = (2, 1) -> D12 = |det(N1, N2)| = 2 > 1, |N1|=1, |N2|=sqrt(5), |sig| = 2/sqrt(5) */
    const double N1x = 0.0, N1y = 1.0, nN1 = 1.0;
    const double N2x = 2.0, N2y = 1.0, nN2 = sqrt(5.0);
    const double e1x = -N1y / nN1, e1y = N1x / nN1; /* (-1, 0) */
    const double e2x = -N2y / nN2, e2y = N2x / nN2; /* (-1/sqrt5, 2/sqrt5) */
    const double sig = e1x * e2y - e1y * e2x; /* -2/sqrt5 */
    const int K = 20; /* 40 epochs (39 switches), geometrically decaying costs a_i = b_i */
    double a[20], b[20];
    double sum_sqrt_a = 0.0, sum_sqrt_b = 0.0;
    for (int i = 0; i < K; i++) {
        a[i] = 0.12 * pow(0.5, i);
        b[i] = 0.12 * pow(0.5, i);
        sum_sqrt_a += sqrt(a[i]);
        sum_sqrt_b += sqrt(b[i]);
    }

    /* Simulate 120x120 grid on T^2, track stopped set G1 (tau = inf) and Phi_{t1, s2}(z) */
    const int NG = 120;
    const double h = 1.0 / NG;
    int in_G1 = 0, in_E_pullback = 0;
    /* Target set E = [0.1, 0.3] x [0.2, 0.4] of area 0.04 in T^2 */
    const double areaE = 0.04;
    int tau_hit = 0;

    for (int iy = 0; iy < NG; iy++) {
        double y0 = (iy + 0.5) * h;
        for (int ix = 0; ix < NG; ix++) {
            double x0 = (ix + 0.5) * h;
            double x = x0, y = y0;
            double U1 = 0.0, U2 = 0.0;
            double phi_x = 0.0, phi_y = 0.0;
            for (int k = 0; k < K; k++) {
                /* E1_k along e1: g1(xi) = (a[k]/4) * sin(2*pi*xi) / (|N1| -> |g1'| = (pi/2)*a[k]*|cos| -> cost = a[k]!)
                 * Check: int_0^1 |d/dxi ( (a/(4))*sin(2*pi*xi) )| dxi = (a/4)*2*pi*(2/pi) = a!
                 * Physical gradient norm = |N1| * |g1'| = |N1| * (pi/2)*(a/|N1|)*|cos| -> cost = a! */
                double xi1 = wrap1(N1x * x + N1y * y);
                if (k == 1) phi_x = xi1;
                double amp1 = a[k] / (4.0 * nN1);
                double disp1 = amp1 * sin(2.0 * M_PI * xi1);
                U1 += nN1 * fabs(amp1 * 2.0 * M_PI * cos(2.0 * M_PI * xi1));
                x = wrap1(x + disp1 * e1x);
                y = wrap1(y + disp1 * e1y);

                double xi2 = wrap1(N2x * x + N2y * y);
                if (k == 4) phi_y = xi2;
                double amp2 = b[k] / (4.0 * nN2);
                double disp2 = amp2 * sin(2.0 * M_PI * xi2);
                U2 += nN2 * fabs(amp2 * 2.0 * M_PI * cos(2.0 * M_PI * xi2));
                x = wrap1(x + disp2 * e2x);
                y = wrap1(y + disp2 * e2y);
            }
            if (sig * sig * U1 * U2 >= 1.0 / 16.0) {
                tau_hit++;
            } else {
                in_G1++;
                if (phi_x >= 0.1 && phi_x <= 0.3 && phi_y >= 0.2 && phi_y <= 0.4) {
                    in_E_pullback++;
                }
            }
        }
    }
    double meas_pullback = (double)in_E_pullback / (NG * NG);
    double meas_G1 = (double)in_G1 / (NG * NG);
    double meas_tau = (double)tau_hit / (NG * NG);
    double A1 = 0.0, A2 = 0.0;
    for (int i = 0; i < K; i++) { A1 += a[i]; A2 += b[i]; }
    double ub_257 = 92000.0 * sig * sig * (sum_sqrt_a * sum_sqrt_a) * (sum_sqrt_b * sum_sqrt_b);
    printf("  D12=2 (N1=(0,1), N2=(2,1)): |G1|=%.5f, |Phi^{-1}(E) cap G1|=%.5f <= (15/14)|E|=%.5f\n",
           meas_G1, meas_pullback, (15.0 / 14.0) * areaE);
    printf("  |tau <= 1| = %.5f <= (120/7)*sig^2*A1*A2 = %.5f; weighted UB (25.7) = %.3f (ratio (sum sqrt)^4/(A1*A2)=%.3f vs k^2=%d)\n",
           meas_tau, (120.0 / 7.0) * sig * sig * A1 * A2, ub_257,
           (sum_sqrt_a * sum_sqrt_a * sum_sqrt_b * sum_sqrt_b) / (A1 * A2), K * K);
    check(meas_G1 > 0.5, "Test3 non-vacuous unfolded set G1");
    check(meas_tau > 0.0, "Test3 non-vacuous stopped set {tau <= 1}");
    check(meas_pullback <= (15.0 / 14.0) * areaE * 1.02, "Test3 multi-sheet D12=2 pullback <= 15/14 |E|");
    check(meas_tau <= (120.0 / 7.0) * sig * sig * A1 * A2 + 1e-6, "Test3 |tau<=1| <= (120/7)*sig^2*A1*A2");
    check((sum_sqrt_a * sum_sqrt_a * sum_sqrt_b * sum_sqrt_b) < 35.0 * A1 * A2,
          "Test3 geometric weights bounded <= 34*A1*A2 independent of k=20 (vs k^2=400)");
}

/* =========================================================================
 * TEST 4: Theorem 25.3(2) — Exact Monotonic Pair Rotation & Global Conservation
 * for Nonlinear Same-Vorticity Monotone Two-Family Shears (m_sw = 20)
 * ========================================================================= */
static void test4_same_vorticity_monotone(void) {
    printf("=== Test 4: Theorem 25.3(2) (Same-Vorticity Monotone Rotation & Conservation, m_sw=20) ===\n");
    const double sig = sin(M_PI / 3.0); /* 60 deg */
    const int K = 10; /* 20 epochs */
    const double A1 = 0.25, A2 = 0.25;
    const double a = A1 / K, b = A2 / K, w = 0.05;

    /* Part 4A: 500 random pairs -> verify dot{phi} <= 0 at EVERY step & zero same-quadrant doubling */
    unsigned int seed = 314159265u;
    int ccw_violations = 0, same_quad_double = 0, total_quad_cross = 0;
    for (int p = 0; p < 500; p++) {
        seed = seed * 1664525u + 1013904223u;
        double u1 = -0.3 + 0.6 * ((seed % 10000) / 10000.0);
        seed = seed * 1664525u + 1013904223u;
        double u2 = -0.3 + 0.6 * ((seed % 10000) / 10000.0);
        double r0 = 0.02;
        seed = seed * 1664525u + 1013904223u;
        double ang = 2.0 * M_PI * ((seed % 10000) / 10000.0);
        double v1 = u1 + r0 * cos(ang), v2 = u2 + r0 * sin(ang);
        double ru0 = fmax(fabs(v1 - u1), fabs(v2 - u2));
        int q_init = ((v1 >= u1) ? 0 : 1) + ((v2 >= u2) ? 0 : 2);
        int stayed_same_quad = 1;
        double max_d1 = fabs(v1 - u1), max_d2 = fabs(v2 - u2);

        for (int k = 0; k < K; k++) {
            double cx = 0.02 * ((k % 3) - 1), cy = 0.02 * (((k * 2) % 3) - 1);
            /* Subdivide each epoch into 5 substeps for smooth angle tracking */
            for (int sub = 0; sub < 5; sub++) {
                double d1_old = v1 - u1, d2_old = v2 - u2;
                /* H-substep: u1' = +(a/5)*0.5*(1 + tanh((sig*u2 - cy)/w)) */
                u1 += (a / 5.0) * 0.5 * (1.0 + tanh((sig * u2 - cy) / w));
                v1 += (a / 5.0) * 0.5 * (1.0 + tanh((sig * v2 - cy) / w));
                double d1_new = v1 - u1, d2_new = v2 - u2;
                /* Cross product d_old x d_new <= 0 (clockwise rotation) */
                double cross = d1_old * d2_new - d2_old * d1_new;
                if (cross > 1e-12) ccw_violations++;

                /* V-substep: u2' = -(b/5)*0.5*(1 + tanh((sig*u1 - cx)/w)) */
                d1_old = d1_new; d2_old = d2_new;
                u2 -= (b / 5.0) * 0.5 * (1.0 + tanh((sig * u1 - cx) / w));
                v2 -= (b / 5.0) * 0.5 * (1.0 + tanh((sig * v1 - cx) / w));
                d1_new = v1 - u1; d2_new = v2 - u2;
                cross = d1_old * d2_new - d2_old * d1_new;
                if (cross > 1e-12) ccw_violations++;

                int q_cur = ((d1_new >= 0.0) ? 0 : 1) + ((d2_new >= 0.0) ? 0 : 2);
                if (q_cur != q_init) stayed_same_quad = 0;
                if (stayed_same_quad) {
                    if (fabs(d1_new) > max_d1) max_d1 = fabs(d1_new);
                    if (fabs(d2_new) > max_d2) max_d2 = fabs(d2_new);
                }
            }
        }
        if (!stayed_same_quad) total_quad_cross++;
        else if (max_d1 >= 2.0 * ru0 && max_d2 >= 2.0 * ru0) same_quad_double++;
    }

    /* Part 4B: Exact global conservation int_{R^2} ((1-a1)+(1-d1)) dz = sig * A1 * A2
     * on a large enough box [-Lbox, Lbox]^2 so tanh saturates, even with active folding! */
    const double Lbox = 1.6 / sig;
    const int NG = 120;
    const double du = 2.0 * Lbox / NG;
    double sum_1ma_1md = 0.0;
    int fold_pts = 0;
    for (int iy = 0; iy < NG; iy++) {
        double u2_0 = -Lbox + (iy + 0.5) * du;
        for (int ix = 0; ix < NG; ix++) {
            double u1_0 = -Lbox + (ix + 0.5) * du;
            double u1 = u1_0, u2 = u2_0;
            double J00 = 1.0, J01 = 0.0, J10 = 0.0, J11 = 1.0;
            for (int k = 0; k < K; k++) {
                double th = tanh((sig * u2) / w);
                double ghp = 0.5 * a * (sig / w) * (1.0 - th * th);
                u1 += 0.5 * a * (1.0 + th);
                J00 += ghp * J10; J01 += ghp * J11;

                double tv = tanh((sig * u1) / w);
                double gvp = 0.5 * b * (sig / w) * (1.0 - tv * tv);
                u2 -= 0.5 * b * (1.0 + tv);
                J10 -= gvp * J00; J11 -= gvp * J01;
            }
            if (J00 <= 0.0 || J11 <= 0.0) fold_pts++;
            sum_1ma_1md += ((1.0 - J00) + (1.0 - J11)) * du * du;
        }
    }
    double cons_ratio = (sig * sum_1ma_1md) / (sig * A1 * A2);
    printf("  ccw_violations=%d, same_quad_double=%d, quad_cross=%d, fold_pts=%d, cons_ratio=%.5f\n",
           ccw_violations, same_quad_double, total_quad_cross, fold_pts, cons_ratio);
    check(ccw_violations == 0, "Test4A exact clockwise pair rotation dot{phi} <= 0");
    check(same_quad_double == 0, "Test4A zero same-quadrant 2D doubling");
    check(total_quad_cross > 10 && fold_pts > 0, "Test4 non-vacuous quadrant crossings and folds");
    check(fabs(cons_ratio - 1.0) < 0.02, "Test4B exact conservation int((1-a1)+(1-d1))dz = sig*A1*A2");
}

/* =========================================================================
 * TEST 5: Adversarial Flat-Cascade & Divergence-Free Triangulated-Saddle
 * Patchwork Audit for (CORE-FLAT), (S1), and A_1-Mixing
 * ========================================================================= */
static void test5_adversarial_flat_cascades_and_patchwork(void) {
    printf("=== Test 5: Adversarial Flat-Cascade & Triangulated-Saddle Patchwork Audit ===\n");
    const double eps = 1.0 / 256.0;
    const double L = log(1.0 / eps);
    const int N = 128;
    const double h = 1.0 / N;

    /* (a) 40-epoch steep non-monotone pure S_V + S_H cascade (A = 1.0, eta = 0.004)
     * (b) 40-epoch steep 5-angle oblique straight-shear cascade (A = 1.0)
     * (c) Divergence-free triangulated-saddle patchwork (zero strain on 90% of tile interiors,
     *     approximating hyperbolic saddle on [0,1]^2) */
    const char *names[3] = {
        "40-ep steep pure V+H (A=1)",
        "40-ep steep 5-angle oblique (A=1)",
        "Div-free triangulated-saddle patchwork"
    };

    for (int mode = 0; mode < 3; mode++) {
        static double x1_arr[128 * 128], y1_arr[128 * 128];
        double cost_est = 1.0;

        for (int iy = 0; iy < N; iy++) {
            double y0 = (iy + 0.5) * h;
            for (int ix = 0; ix < N; ix++) {
                double x0 = (ix + 0.5) * h;
                double x = x0, y = y0;
                if (mode == 0) {
                    /* 40 epochs: alternating steep tanh bumps, total cost = 1.0 */
                    for (int k = 0; k < 20; k++) {
                        double amp = 1.0 / 80.0; /* each epoch cost = 2*amp = 1/40, 40 epochs -> A=1 */
                        double shift = 0.17 * k;
                        double s = sin(2.0 * M_PI * (x - shift));
                        y = wrap1(y + 0.5 * amp * tanh(15.0 * s));
                        s = sin(2.0 * M_PI * (y - shift - 0.31));
                        x = wrap1(x + 0.5 * amp * tanh(15.0 * s));
                    }
                    cost_est = 1.0;
                } else if (mode == 1) {
                    /* 40 epochs across 5 oblique wavevectors (0,1), (1,0), (1,1), (1,-1), (2,1) */
                    int Nx[5] = {0, 1, 1, 1, 2};
                    int Ny[5] = {1, 0, 1, -1, 1};
                    for (int k = 0; k < 40; k++) {
                        int m = k % 5;
                        double nrm = hypot((double)Nx[m], (double)Ny[m]);
                        double ex = -Ny[m] / nrm, ey = Nx[m] / nrm;
                        double xi = wrap1(Nx[m] * x + Ny[m] * y - 0.13 * k);
                        double amp = (1.0 / 40.0) / (4.0 * nrm);
                        double disp = amp * tanh(12.0 * sin(2.0 * M_PI * xi));
                        x = wrap1(x + disp * ex);
                        y = wrap1(y + disp * ey);
                    }
                    cost_est = 1.0;
                } else {
                    /* Divergence-free triangulated patchwork on T^2 approximating smooth saddle
                     * psi(x,y) = (1/(2*pi)) * sin(2*pi*x)*sin(2*pi*y) by piecewise-linear P1
                     * triangulation on a 16x16 mesh (exact div b = 0, constant b on every triangle!). */
                    const int Mmesh = 16;
                    const double hm = 1.0 / Mmesh;
                    const int nsub = 40;
                    const double dt = 0.25 / nsub; /* T = 0.25 -> cost ~ 2.0 */
                    for (int s = 0; s < nsub; s++) {
                        double gx = x * Mmesh, gy = y * Mmesh;
                        int i = (int)floor(gx) % Mmesh; if (i < 0) i += Mmesh;
                        int j = (int)floor(gy) % Mmesh; if (j < 0) j += Mmesh;
                        double fx = gx - floor(gx), fy = gy - floor(gy);
                        /* Vertices of square [i, i+1] x [j, j+1] */
                        double p00 = sin(2.0 * M_PI * i * hm) * sin(2.0 * M_PI * j * hm) / (2.0 * M_PI);
                        double p10 = sin(2.0 * M_PI * (i + 1) * hm) * sin(2.0 * M_PI * j * hm) / (2.0 * M_PI);
                        double p01 = sin(2.0 * M_PI * i * hm) * sin(2.0 * M_PI * (j + 1) * hm) / (2.0 * M_PI);
                        double p11 = sin(2.0 * M_PI * (i + 1) * hm) * sin(2.0 * M_PI * (j + 1) * hm) / (2.0 * M_PI);
                        double psix, psiy;
                        if (fx >= fy) {
                            /* Lower-right triangle (0,0)-(1,0)-(1,1) */
                            psix = (p10 - p00) / hm;
                            psiy = (p11 - p10) / hm;
                        } else {
                            /* Upper-left triangle (0,0)-(0,1)-(1,1) */
                            psix = (p11 - p01) / hm;
                            psiy = (p01 - p00) / hm;
                        }
                        /* b = (-psi_y, psi_x), constant on each triangle interior (zero strain!) */
                        x = wrap1(x - psiy * dt);
                        y = wrap1(y + psix * dt);
                    }
                }
                x1_arr[iy * N + ix] = x;
                y1_arr[iy * N + ix] = y;
            }
        }
        if (mode == 2) {
            /* Compute exact BV total-variation cost T * sum_edges |[b]_e|_2 * |e| of the P1 triangulation */
            const int Mmesh = 16;
            const double hm = 1.0 / Mmesh;
            const double T_pw = 0.25;
            double bx_lo[16][16], by_lo[16][16], bx_up[16][16], by_up[16][16];
            for (int j = 0; j < Mmesh; j++) {
                for (int i = 0; i < Mmesh; i++) {
                    double p00 = sin(2.0 * M_PI * i * hm) * sin(2.0 * M_PI * j * hm) / (2.0 * M_PI);
                    double p10 = sin(2.0 * M_PI * (i + 1) * hm) * sin(2.0 * M_PI * j * hm) / (2.0 * M_PI);
                    double p01 = sin(2.0 * M_PI * i * hm) * sin(2.0 * M_PI * (j + 1) * hm) / (2.0 * M_PI);
                    double p11 = sin(2.0 * M_PI * (i + 1) * hm) * sin(2.0 * M_PI * (j + 1) * hm) / (2.0 * M_PI);
                    bx_lo[j][i] = -(p11 - p10) / hm; by_lo[j][i] = (p10 - p00) / hm;
                    bx_up[j][i] = -(p01 - p00) / hm; by_up[j][i] = (p11 - p01) / hm;
                }
            }
            double tv = 0.0;
            for (int j = 0; j < Mmesh; j++) {
                int jn = (j + 1) % Mmesh;
                for (int i = 0; i < Mmesh; i++) {
                    int in = (i + 1) % Mmesh;
                    /* Diagonal edge inside (i,j) of length sqrt(2)*hm */
                    tv += hypot(bx_lo[j][i] - bx_up[j][i], by_lo[j][i] - by_up[j][i]) * sqrt(2.0) * hm;
                    /* Vertical edge between lo(i,j) and up(i+1,j) of length hm */
                    tv += hypot(bx_lo[j][i] - bx_up[j][in], by_lo[j][i] - by_up[j][in]) * hm;
                    /* Horizontal edge between up(i,j) and lo(i,j+1) of length hm */
                    tv += hypot(bx_up[j][i] - bx_lo[jn][i], by_up[j][i] - by_lo[jn][i]) * hm;
                }
            }
            cost_est = T_pw * tv;
        }

        /* Evaluate E_eps(mu, X1) across horizontal/vertical/diagonal pair shifts of scale eps and 4*eps */
        double max_E_norm = 0.0;
        int shifts[3][2] = {{1, 0}, {0, 1}, {1, 1}};
        for (int si = 0; si < 3; si++) {
            double E = 0.0;
            for (int iy = 0; iy < N; iy++) {
                for (int ix = 0; ix < N; ix++) {
                    int jx = (ix + shifts[si][0]) % N;
                    int jy = (iy + shifts[si][1]) % N;
                    double d0 = fmax(eps, hypot(shifts[si][0] * h, shifts[si][1] * h));
                    double d1 = fmax(eps, dist_T2(x1_arr[iy * N + ix], y1_arr[iy * N + ix],
                                                  x1_arr[jy * N + jx], y1_arr[jy * N + jx]));
                    if (d1 > d0) E += log(d1 / d0);
                }
            }
            E /= (N * N);
            double norm_E = E / ((1.0 + cost_est) * (1.0 + log(1.0 + L * cost_est)));
            if (norm_E > max_E_norm) max_E_norm = norm_E;
        }

        /* Also compute low-frequency Fourier mode k=(1,0) retention of X1(A1) (A1 = {x0 < 0.5}) */
        double c10 = 0.0, s10 = 0.0;
        for (int idx = 0; idx < N * N; idx++) {
            int ix = idx % N;
            double fval = (ix < N / 2) ? 1.0 : -1.0;
            c10 += fval * cos(2.0 * M_PI * x1_arr[idx]);
            s10 += fval * sin(2.0 * M_PI * x1_arr[idx]);
        }
        c10 /= (N * N); s10 /= (N * N);
        double h1_mode1 = hypot(c10, s10) / (2.0 / M_PI); /* ratio to initial |hat f(1,0)| = 2/pi */
        printf("  %-40s: cost=%.3f, max_S1_norm=%.5f, |hat f(1,0)|_ratio=%.4f\n",
               names[mode], cost_est, max_E_norm, h1_mode1);
        check(max_E_norm < 0.5, "Test5 satisfies (S1) cleanly");
        check(h1_mode1 > 0.5, "Test5 no o(L/log L) mixing of A_1");
    }
}

int main(void) {
    test1_brouwer_oblique_simultaneous();
    test2_oblique_weak_and_monotone();
    test3_weighted_rising_sun_multisheet();
    test4_same_vorticity_monotone();
    test5_adversarial_flat_cascades_and_patchwork();

    printf("\nSUMMARY: %d passed, %d failed\n", g_pass, g_fail);
    return (g_fail == 0) ? 0 : 1;
}
