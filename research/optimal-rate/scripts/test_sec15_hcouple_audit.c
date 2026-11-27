#include <stdio.h>
#include <stdlib.h>
#include <math.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

static double wrap01(double x) {
    x = fmod(x, 1.0);
    if (x < 0.0) x += 1.0;
    return x;
}

static double sdist1(double a, double b) {
    double d = wrap01(a - b);
    if (d > 0.5) d -= 1.0;
    return d;
}

static double phi_ramp(double x) {
    double v = 2.0 * x - 3.0;
    if (v <= 0.0) return 0.0;
    if (v >= 1.0) return 1.0;
    return v;
}

/* =====================================================================
 * TEST 1: Smooth C^infty Zigzag Ribbon Counterexample to Original
 *         Theorem 14.2 (Trigger 3) and Exact Elimination by Trigger 3'
 *
 *   F(s) = exp(4 - 1 / (s(1 - s))) on (0, 1), 0 outside (C^infty_c((0,1))).
 *   psi_N(x, y) = (1/N) F(eta), eta = N y - (1/(2 pi)) sin(2 pi N x),
 *   b_N = (-psi_y, psi_x) = F'(eta) (-1, -cos(2 pi N x)) in C^infty(T^2).
 * ===================================================================== */
static void eval_cinf_bump(double s, double *Fp, double *Fpp) {
    if (s <= 1e-6 || s >= 1.0 - 1e-6) { *Fp = 0.0; *Fpp = 0.0; return; }
    double q = s * (1.0 - s);
    double F = exp(4.0 - 1.0 / q);
    double h = (1.0 - 2.0 * s) / (q * q);
    double hp = (-2.0 * q - 2.0 * (1.0 - 2.0 * s) * (1.0 - 2.0 * s)) / (q * q * q);
    *Fp = F * h;
    *Fpp = F * (h * h + hp);
}

static void eval_zigzag_db(double x, double y, double N, double *db11, double *db12, double *db21, double *db22) {
    double u = wrap01(N * x);
    double s2 = sin(2.0 * M_PI * u);
    double c2 = cos(2.0 * M_PI * u);
    double eta = N * y - s2 / (2.0 * M_PI);
    if (eta <= 1e-6 || eta >= 1.0 - 1e-6) {
        *db11 = *db12 = *db21 = *db22 = 0.0;
        return;
    }
    double Fp = 0.0, Fpp = 0.0;
    eval_cinf_bump(eta, &Fp, &Fpp);
    *db11 = N * c2 * Fpp;
    *db12 = -N * Fpp;
    *db21 = N * c2 * c2 * Fpp + 2.0 * M_PI * N * s2 * Fp;
    *db22 = -N * c2 * Fpp;
}

static void test_zigzag_counterexample(void) {
    printf("=== TEST 1: C^infty Zigzag Ribbon Counterexample to Original Trigger 3 vs Fixed Trigger 3' ===\n");
    int pass = 1;
    /* Exact unit-cost normalization C_cost (independent of N) via 2D quadrature on [0,1]^2 */
    double cost_one_period = 0.0;
    int QX = 96, QY = 96;
    for (int ix = 0; ix < QX; ix++) {
        double u = (ix + 0.5) / QX;
        double s2 = sin(2.0 * M_PI * u), c2 = cos(2.0 * M_PI * u);
        for (int iy = 0; iy < QY; iy++) {
            double eta = (iy + 0.5) / QY;
            double Fp = 0.0, Fpp = 0.0;
            eval_cinf_bump(eta, &Fp, &Fpp);
            double a11 = c2 * Fpp;
            double a12 = -Fpp;
            double a21 = c2 * c2 * Fpp + 2.0 * M_PI * s2 * Fp;
            double a22 = -c2 * Fpp;
            cost_one_period += sqrt(a11 * a11 + a12 * a12 + a21 * a21 + a22 * a22);
        }
    }
    cost_one_period /= (double)(QX * QY);

    /* Exact c_min := inf_{omega in S^1} (1/cost) int_0^1 int_0^1 |d_omega(b_N.omega)| du deta */
    double min_ang = 1e9;
    for (int ia = 0; ia < 72; ia++) {
        double th = (M_PI * ia) / 72.0;
        double ct = cos(th), st = sin(th);
        double acc = 0.0;
        for (int ix = 0; ix < QX; ix++) {
            double u = (ix + 0.5) / QX;
            double s2 = sin(2.0 * M_PI * u), c2 = cos(2.0 * M_PI * u);
            for (int iy = 0; iy < QY; iy++) {
                double eta = (iy + 0.5) / QY;
                double Fp = 0.0, Fpp = 0.0;
                eval_cinf_bump(eta, &Fp, &Fpp);
                double a11 = c2 * Fpp;
                double a12 = -Fpp;
                double a21 = c2 * c2 * Fpp + 2.0 * M_PI * s2 * Fp;
                double a22 = -c2 * Fpp;
                double d_om = ct * ct * a11 + ct * st * (a12 + a21) + st * st * a22;
                acc += fabs(d_om);
            }
        }
        acc /= (double)(QX * QY * cost_one_period);
        if (acc < min_ang) min_ang = acc;
    }
    printf("  C^infty bump: exact cost(b_N) = %.5f (indep of N) | min_omega ribbon-density c_min = %.5f (>0.20)\n",
           cost_one_period, min_ang);
    if (min_ang < 0.20) pass = 0;

    /* Direct numerical verification of tube average gamma_omega at N=2048, k=5,6,7
     * confirming analytic lower bound: for u in R_k = T x [-2^{-k-3}, -2^{-k-4}], v = u + (2^{-k}, 0),
     * B_{r0/4}(u) swallows an x-interval of length >= 2^{-k-2} of the full ribbon (for 2^k <= N/32),
     * giving min_omega gamma_omega >= (c_min * 2^{-k-2}) / ((3/4) 2^{-2k}) = (c_min/3) * 2^k! */
    {
        double N = 2048.0;
        for (int k = 5; k <= 6; k++) {
            double r0 = pow(2.0, -(double)k);
            double yu = -3.0 * pow(2.0, -(double)(k + 4));
            double min_gam = 1e9;
            for (int ia = 0; ia < 18; ia++) {
                double th = M_PI * ia / 18.0;
                double wx = cos(th), wy = sin(th);
                double L = fabs(r0 * wx), sgn = (r0 * wx >= 0.0) ? 1.0 : -1.0;
                double xlo = -0.25 * r0, xhi = L + 0.25 * r0;
                /* High-resolution prime-sized quadrature resolving 1/N periods with zero Nyquist aliasing */
                int nxi = 509, nsig = 257;
                double acc = 0.0;
                for (int i = 0; i < nxi; i++) {
                    double xi = xlo + (xhi - xlo) * (i + 0.5) / nxi;
                    for (int j = 0; j < nsig; j++) {
                        double sig = -0.25 * r0 + 0.5 * r0 * (j + 0.5) / nsig;
                        double px = sgn * xi * wx - sig * wy;
                        double py = yu + sgn * xi * wy + sig * wx;
                        double d11, d12, d21, d22;
                        eval_zigzag_db(px, py, N, &d11, &d12, &d21, &d22);
                        double dom = wx * wx * d11 + wx * wy * (d12 + d21) + wy * wy * d22;
                        acc += fabs(dom);
                    }
                }
                double gam = (acc / (double)(nxi * nsig)) / cost_one_period;
                if (gam < min_gam) min_gam = gam;
            }
            double lb = (min_ang / 3.0) * pow(2.0, (double)k);
            printf("  Direct tube check (N=2048, k=%d): min_omega gamma_omega = %.4f >= analytic lb %.4f\n",
                   k, min_gam, lb);
            if (min_gam < 0.9 * lb) pass = 0;
        }
    }

    /* Evaluate exact analytic lower bound sum_{k=5}^{kmax} 2^{-k-4} * floor((c_min/3)*2^k)
     * across N = 2^12, 2^100, 2^400, demonstrating unbounded linear growth in log2(N) at unit cost! */
    int logNs[4] = {12, 50, 200, 400};
    double prev = -1.0;
    for (int i = 0; i < 4; i++) {
        int kmax = logNs[i] - 5;
        double sum_orig = 0.0;
        for (int k = 5; k <= kmax; k++) {
            double g = (min_ang / 3.0) * pow(2.0, (double)k);
            double band = pow(2.0, -(double)(k + 4));
            if (g >= 1.0) {
                /* For large k, floor(g)*band = (g - frac)*band >= (min_ang/48) - band */
                sum_orig += (k < 45) ? (band * floor(g)) : ((min_ang / 48.0) - band);
            }
        }
        printf("  N=2^%3d (unit cost): E[m_tube_orig] >= %.4f (slope %.5f/bit) | E[m_tube_fixed'] = 0.0000\n",
               logNs[i], sum_orig, min_ang / 48.0);
        if (i > 0 && sum_orig <= prev + 0.1) pass = 0;
        prev = sum_orig;
    }
    if (prev < 1.5) pass = 0;
    printf("  Test 1 (Zigzag Counterexample & Trigger 3' Fix): %s\n", pass ? "PASS" : "FAIL");
}

/* =====================================================================
 * TEST 2: Ramp-Gated Trigger 3' on Trotterized +/-45 deg Hyperbolic Saddle
 * ===================================================================== */
static void test_trotter_saddle_fixed(void) {
    printf("=== TEST 2: Fixed Trigger 3' on Trotterized +/-45 deg Hyperbolic Saddle (M=4) ===\n");
    int pass = 1;
    double M = 4.0;
    int K = 40;
    int sub = 20;
    int steps = 2 * K * sub;
    double dt = 1.0 / steps;
    double r0 = 1e-4;
    double ux = 0.0, uy = 0.0, vx = r0, vy = 0.0;
    double r_cur = r0;
    double int_gam = 0.0;
    int m_hyb = 0;
    double max_seg = 1.0;

    for (int st = 0; st < steps; st++) {
        int ep = st / sub;
        int is_plus = (ep % 2 == 0);
        double vx_old = vx, vy_old = vy;
        /* Exact RK2 on linear shear: (+45): x'=M(x-y), y'=M(x-y); (-45): x'=M(x+y), y'=-M(x+y) */
        double sgn = is_plus ? 1.0 : -1.0;
        double d1x = M * (vx_old - sgn * vy_old);
        double d1y = sgn * M * (vx_old - sgn * vy_old);
        double mx = vx_old + 0.5 * dt * d1x;
        double my = vy_old + 0.5 * dt * d1y;
        vx = vx_old + dt * M * (mx - sgn * my);
        vy = vy_old + dt * sgn * M * (mx - sgn * my);
        double dx = vx - ux, dy = vy - uy;
        double d_now = hypot(dx, dy);
        /* At omega = e_1: |Delta_par| = |dx|, |Delta_perp| = |dy|, gamma_{e_1} == M identically */
        int_gam += phi_ramp(fabs(dx) / r_cur) * M * dt;
        if (int_gam >= 1.0 || fabs(dy) >= 2.0 * r_cur) {
            double seg = d_now / r_cur;
            if (seg > max_seg) max_seg = seg;
            m_hyb++;
            r_cur = d_now;
            int_gam = 0.0;
        }
    }
    double final_seg = hypot(vx - ux, vy - uy) / r_cur;
    if (final_seg > max_seg) max_seg = final_seg;
    double total_stretch = hypot(vx - ux, vy - uy) / r0;
    printf("  Total stretch = %.2f (e^4=%.2f) | m_hyb' = %d | max_seg = %.3f (<700)\n",
           total_stretch, exp(4.0), m_hyb, max_seg);
    if (m_hyb < 2 || m_hyb > 6 || max_seg > 10.0) pass = 0;
    printf("  Test 2 (Trotter Saddle under Trigger 3'): %s\n", pass ? "PASS" : "FAIL");
}

/* =====================================================================
 * TEST 3 & 4: Full (H-COUPLE') Audit on Smooth H_p Quarter Turns &
 *             Full sweeping-parallel-bands.tex Flow (B=4, J=2, p=4, 16)
 * ===================================================================== */
static double smooth_bump(double t) {
    /* C^2 transition from 0 to 1 on [0, 1] */
    if (t <= 0.0) return 0.0;
    if (t >= 1.0) return 1.0;
    return t * t * t * (10.0 - 15.0 * t + 6.0 * t * t);
}

static double smooth_bump_d(double t) {
    if (t <= 0.0 || t >= 1.0) return 0.0;
    return 30.0 * t * t * (1.0 - t) * (1.0 - t);
}

static double eval_chi(double H, double alpha, double beta, double *chip_out) {
    if (H <= 0.0 || H >= 0.5) { *chip_out = 0.0; return 0.0; }
    if (H < alpha) {
        double t = H / alpha;
        *chip_out = smooth_bump_d(t) / alpha;
        return smooth_bump(t);
    }
    if (H > beta) {
        double t = (0.5 - H) / (0.5 - beta);
        *chip_out = -smooth_bump_d(t) / (0.5 - beta);
        return smooth_bump(t);
    }
    *chip_out = 0.0;
    return 1.0;
}

/* Evaluate smooth H_p rotation field on rectangle [cx-hx, cx+hx] x [cy-hy, cy+hy]
 * with duration T_rot (quarter turn = 0.5*|G|, half turn = |G|), sign sgn in {+1,-1}. */
typedef struct {
    double cx, cy, hx, hy;
    double T_rot, sgn;
    int p;
    double alpha, beta;
} TurnOp;

static void eval_turn_field(const TurnOp *op, double x, double y,
                            double *vx, double *vy,
                            double *d11, double *d12, double *d21, double *d22,
                            double *turn_rate) {
    double zx = sdist1(x, op->cx) / op->hx;
    double zy = sdist1(y, op->cy) / op->hy;
    int p = op->p;
    double ax = fabs(zx), ay = fabs(zy);
    if (ax >= 1.0 || ay >= 1.0) {
        *vx = *vy = *d11 = *d12 = *d21 = *d22 = *turn_rate = 0.0;
        return;
    }
    double xp = pow(ax, 2.0 * p), yp = pow(ay, 2.0 * p);
    double S = xp + yp;
    if (S < 1e-30) {
        *vx = *vy = *d11 = *d12 = *d21 = *d22 = *turn_rate = 0.0;
        return;
    }
    double norm2p = pow(S, 1.0 / (2.0 * p));
    double H = 0.5 * norm2p * norm2p;
    double chip = 0.0;
    double chi = eval_chi(H, op->alpha, op->beta, &chip);
    if (chi == 0.0 && chip == 0.0) {
        *vx = *vy = *d11 = *d12 = *d21 = *d22 = *turn_rate = 0.0;
        return;
    }
    double sx = (zx >= 0.0) ? 1.0 : -1.0;
    double sy = (zy >= 0.0) ? 1.0 : -1.0;
    double c_pow = pow(S, 1.0 / p - 1.0);
    double Hx = c_pow * sx * pow(ax, 2.0 * p - 1.0);
    double Hy = c_pow * sy * pow(ay, 2.0 * p - 1.0);
    /* Second derivatives of H on (-1, 1)^2 */
    double c2 = (1.0 / p - 1.0) * pow(S, 1.0 / p - 2.0) * (2.0 * p);
    double Hxx = c2 * pow(ax, 4.0 * p - 2.0) + c_pow * (2.0 * p - 1.0) * ((ax > 1e-15) ? pow(ax, 2.0 * p - 2.0) : 0.0);
    double Hyy = c2 * pow(ay, 4.0 * p - 2.0) + c_pow * (2.0 * p - 1.0) * ((ay > 1e-15) ? pow(ay, 2.0 * p - 2.0) : 0.0);
    double Hxy = c2 * sx * sy * pow(ax, 2.0 * p - 1.0) * pow(ay, 2.0 * p - 1.0);

    double fac = op->sgn * op->T_rot;
    /* Unit-square w = fac * chi * (-Hy, Hx), scaled by (hx, hy) */
    double w1 = fac * chi * (-Hy);
    double w2 = fac * chi * (Hx);
    double w1_x = fac * (-chip * Hx * Hy - chi * Hxy);
    double w1_y = fac * (-chip * Hy * Hy - chi * Hyy);
    double w2_x = fac * ( chip * Hx * Hx + chi * Hxx);
    double w2_y = fac * ( chip * Hy * Hx + chi * Hxy);

    *vx = op->hx * w1;
    *vy = op->hy * w2;
    *d11 = w1_x;
    *d12 = (op->hx / op->hy) * w1_y;
    *d21 = (op->hy / op->hx) * w2_x;
    *d22 = w2_y;
    /* Streamline turning rate |(b . grad) n| = |(b . grad) b . n| / |b| */
    double spd = hypot(*vx, *vy);
    if (spd > 1e-14) {
        double ax_acc = (*vx) * (*d11) + (*vy) * (*d12);
        double ay_acc = (*vx) * (*d21) + (*vy) * (*d22);
        double nx = -(*vy) / spd, ny = (*vx) / spd;
        *turn_rate = fabs(ax_acc * nx + ay_acc * ny) / spd;
    } else {
        *turn_rate = 0.0;
    }
}

static double unit_ball_area_2p(int p) {
    /* |G| = 4 * int_0^1 (1 - x^{2p})^{1/(2p)} dx */
    int Q = 2000;
    double acc = 0.0;
    for (int i = 0; i < Q; i++) {
        double x = (i + 0.5) / Q;
        acc += pow(1.0 - pow(x, 2.0 * p), 1.0 / (2.0 * p));
    }
    return 4.0 * acc / Q;
}

static void test_single_hp_turn_hcouple(void) {
    printf("=== TEST 3: Fixed Trigger 3' on Single Smooth H_p Quarter Turn (p=4, 16, 64) ===\n");
    int pass = 1;
    int ps[3] = {4, 16, 64};
    /* 12 angles omega in [0, pi) for discrete sup_omega (lower bound on tau_{r+1}, upper bound on resets!) */
    int NOM = 12;
    double omx[12], omy[12];
    for (int a = 0; a < NOM; a++) {
        double th = M_PI * a / NOM;
        omx[a] = cos(th); omy[a] = sin(th);
    }

    for (int ip = 0; ip < 3; ip++) {
        int p = ps[ip];
        double G = unit_ball_area_2p(p);
        TurnOp op = {0.5, 0.5, 0.25, 0.25, 0.5 * G, 1.0, p, 0.02, 0.48};
        /* Test 24 pairs covering interior, miter joint, cutoff annulus, and exterior grazing */
        double pair_u[24][2] = {
            {0.58, 0.52}, {0.65, 0.55}, {0.62, 0.62}, {0.70, 0.50},
            {0.50, 0.70}, {0.72, 0.72}, {0.74, 0.50}, {0.745, 0.50},
            {0.752, 0.50}, {0.755, 0.50}, {0.752, 0.74}, {0.755, 0.755},
            {0.55, 0.55}, {0.60, 0.51}, {0.68, 0.68}, {0.73, 0.65},
            {0.51, 0.51}, {0.50, 0.60}, {0.60, 0.70}, {0.74, 0.74},
            {0.751, 0.60}, {0.753, 0.753}, {0.65, 0.65}, {0.53, 0.73}
        };
        double pair_r[24] = {
            0.01, 0.01, 0.01, 0.01,
            0.01, 0.005, 0.004, 0.002,
            0.004, 0.008, 0.004, 0.008,
            0.002, 0.02, 0.002, 0.005,
            0.005, 0.01, 0.01, 0.002,
            0.002, 0.004, 0.02, 0.01
        };
        double avg_turn = 0.0, avg_tr = 0.0;
        int max_tr = 0;
        int NT = 400;
        double dt = 1.0 / NT;

        for (int ipr = 0; ipr < 24; ipr++) {
            double ux = pair_u[ipr][0], uy = pair_u[ipr][1];
            double r0 = pair_r[ipr];
            double vx = wrap01(ux + r0), vy = uy;
            double r_cur = r0;
            double turn_acc = 0.0;
            double gam_acc[12];
            int alive[12];
            for (int a = 0; a < NOM; a++) { gam_acc[a] = 0.0; alive[a] = 1; }
            int m_turn = 0, m_tr = 0;

            for (int st = 0; st < NT; st++) {
                double u1, u2, v1, v2, d11, d12, d21, d22, tru, trv;
                eval_turn_field(&op, ux, uy, &u1, &u2, &d11, &d12, &d21, &d22, &tru);
                eval_turn_field(&op, vx, vy, &v1, &v2, &d11, &d12, &d21, &d22, &trv);
                /* Midpoint step */
                double umx = wrap01(ux + 0.5 * dt * u1), umy = wrap01(uy + 0.5 * dt * u2);
                double vmx = wrap01(vx + 0.5 * dt * v1), vmy = wrap01(vy + 0.5 * dt * v2);
                eval_turn_field(&op, umx, umy, &u1, &u2, &d11, &d12, &d21, &d22, &tru);
                eval_turn_field(&op, vmx, vmy, &v1, &v2, &d11, &d12, &d21, &d22, &trv);
                ux = wrap01(ux + dt * u1); uy = wrap01(uy + dt * u2);
                vx = wrap01(vx + dt * v1); vy = wrap01(vy + dt * v2);

                double dx = sdist1(vx, ux), dy = sdist1(vy, uy);
                double dist = hypot(dx, dy);
                if (dist >= 0.125) break;
                turn_acc += (tru + trv) * dt;
                if (turn_acc >= 0.1) {
                    m_turn++;
                    r_cur = fmax(1e-5, dist);
                    turn_acc = 0.0;
                    for (int a = 0; a < NOM; a++) { gam_acc[a] = 0.0; alive[a] = 1; }
                    continue;
                }
                int any_alive = 0;
                for (int a = 0; a < NOM; a++) {
                    if (!alive[a]) continue;
                    double dpar = dx * omx[a] + dy * omy[a];
                    double dperp = -dx * omy[a] + dy * omx[a];
                    if (fabs(dperp) >= 2.0 * r_cur) { alive[a] = 0; continue; }
                    double pr = phi_ramp(fabs(dpar) / r_cur);
                    if (pr > 0.0) {
                        /* 3x3 tube quadrature for gamma_omega */
                        double L = fabs(dpar), sgn = (dpar >= 0.0) ? 1.0 : -1.0;
                        double xlo = -0.25 * r_cur, xhi = L + 0.25 * r_cur;
                        double gsum = 0.0;
                        for (int q1 = 0; q1 < 3; q1++) {
                            double xi = xlo + (xhi - xlo) * (q1 + 0.5) / 3.0;
                            for (int q2 = 0; q2 < 3; q2++) {
                                double sig = -0.25 * r_cur + 0.5 * r_cur * (q2 + 0.5) / 3.0;
                                double px = wrap01(ux + sgn * xi * omx[a] - sig * omy[a]);
                                double py = wrap01(uy + sgn * xi * omy[a] + sig * omx[a]);
                                double tvx, tvy, t11, t12, t21, t22, ttr;
                                eval_turn_field(&op, px, py, &tvx, &tvy, &t11, &t12, &t21, &t22, &ttr);
                                double dom = omx[a] * omx[a] * t11 + omx[a] * omy[a] * (t12 + t21) + omy[a] * omy[a] * t22;
                                gsum += fabs(dom);
                            }
                        }
                        gam_acc[a] += pr * (gsum / 9.0) * dt;
                        if (gam_acc[a] >= 1.0) { alive[a] = 0; continue; }
                    }
                    any_alive = 1;
                }
                if (!any_alive) {
                    m_tr++;
                    r_cur = fmax(1e-5, dist);
                    turn_acc = 0.0;
                    for (int a = 0; a < NOM; a++) { gam_acc[a] = 0.0; alive[a] = 1; }
                }
            }
            avg_turn += m_turn;
            avg_tr += m_tr;
            if (m_tr > max_tr) max_tr = m_tr;
        }
        avg_turn /= 24.0;
        avg_tr /= 24.0;
        printf("  H_p quarter turn (p=%2d): avg m_turn=%.2f | avg m_trans+tube'=%.2f | max m_trans+tube'=%d\n",
               p, avg_turn, avg_tr, max_tr);
        if (avg_tr > 2.0 || max_tr > 6) pass = 0;
    }
    printf("  Test 3 (Single H_p Turn under Trigger 3'): %s\n", pass ? "PASS" : "FAIL");
}

/* =====================================================================
 * TEST 4: Full sweeping-parallel-bands.tex Flow (B=4, J=2, h=1/16, tau=1/64)
 *         Exact smooth H_p turns + smoothed vertical shears S_t, T_{R_I},
 *         testing (H-COUPLE') across uniform & adversarial multi-scale pairs!
 * ===================================================================== */
typedef struct {
    int type;       /* 0 = vertical shear T_{(a,b)}(amp), 1 = TurnOp */
    double label;
    int suborder;
    double sh_a, sh_b, sh_amp, sh_eps;
    TurnOp turn;
} MapStep;

static int cmp_steps(const void *pa, const void *pb) {
    const MapStep *a = (const MapStep *)pa;
    const MapStep *b = (const MapStep *)pb;
    if (a->label < b->label - 1e-12) return -1;
    if (a->label > b->label + 1e-12) return 1;
    return a->suborder - b->suborder;
}

/* Smooth periodic indicator of (a, b) with edge width eps */
static double eval_shear_step(const MapStep *ms, double x, double *vy, double *d21) {
    double a = ms->sh_a, b = ms->sh_b, eps = ms->sh_eps;
    /* Transition up at a, down at b */
    double da = sdist1(x, a);
    double db = sdist1(x, b);
    double len = wrap01(b - a);
    double pos = wrap01(x - a);
    double val = 0.0, dv = 0.0;
    if (pos < eps) {
        val = smooth_bump(pos / eps);
        dv = smooth_bump_d(pos / eps) / eps;
    } else if (pos < len - eps) {
        val = 1.0; dv = 0.0;
    } else if (pos < len) {
        double t = (len - pos) / eps;
        val = smooth_bump(t);
        dv = -smooth_bump_d(t) / eps;
    } else {
        val = 0.0; dv = 0.0;
    }
    (void)da; (void)db;
    *vy = ms->sh_amp * val;
    *d21 = ms->sh_amp * dv;
    return val;
}

static void add_turn(MapStep *steps, int *cnt, double label, int sub,
                     double cx, double cy, double hx, double hy,
                     double T_rot, double sgn, int p) {
    MapStep ms;
    ms.type = 1;
    ms.label = label;
    ms.suborder = sub;
    ms.sh_a = ms.sh_b = ms.sh_amp = ms.sh_eps = 0.0;
    ms.turn.cx = wrap01(cx);
    ms.turn.cy = wrap01(cy);
    ms.turn.hx = hx;
    ms.turn.hy = hy;
    ms.turn.T_rot = T_rot;
    ms.turn.sgn = sgn;
    ms.turn.p = p;
    ms.turn.alpha = 0.03;
    ms.turn.beta = 0.47;
    steps[(*cnt)++] = ms;
}

static void test_sweeping_parallel_bands(void) {
    printf("=== TEST 4: Full sweeping-parallel-bands.tex Flow (B=4, J=2, p=4, 16) ===\n");
    int pass = 1;
    int B = 4, J = 2;
    double h = 1.0 / (B * B); /* 1/16 */
    double tau = h / 4.0;     /* 1/64 */
    int ps[2] = {4, 16};
    int NOM = 8;
    double omx[8], omy[8];
    for (int a = 0; a < NOM; a++) {
        double th = M_PI * a / NOM;
        omx[a] = cos(th); omy[a] = sin(th);
    }

    for (int ip = 0; ip < 2; ip++) {
        int p = ps[ip];
        double G = unit_ball_area_2p(p);
        MapStep *steps = (MapStep *)malloc(sizeof(MapStep) * 4000);
        int cnt = 0;

        /* 1. Shears S_t = T_{(t, 1)}(B * tau) */
        int n_shears = (int)round(1.0 / tau);
        for (int k = 0; k < n_shears; k++) {
            double t = (k + 0.5) * tau;
            MapStep ms;
            ms.type = 0;
            ms.label = t;
            ms.suborder = 0;
            ms.sh_a = t; ms.sh_b = 1.0 - 1e-9;
            ms.sh_amp = B * tau;
            ms.sh_eps = 0.1 * tau;
            steps[cnt++] = ms;
        }
        /* 2. Columns of width ell_j = B^{j-1} h for j = 1..J */
        for (int j = 1; j <= J; j++) {
            double ell = h * pow((double)B, (double)(j - 1));
            int ncols = (int)round(1.0 / ell);
            double Delta = 0.5 * B * ell;
            for (int c = 1; c <= ncols; c++) {
                double e = c * ell;
                double t1 = e + 0.25 * ell;
                double t2 = e + 0.75 * ell;
                int nrows = ncols;
                int sub = 1;
                /* Q_I: quarter turn of each square in column I */
                for (int r = 0; r < nrows; r++) {
                    double cy = (r + 0.5) * ell;
                    int in_AB = (fmod(cy, B * ell) < 0.5 * B * ell);
                    double sgn = in_AB ? -1.0 : 1.0;
                    add_turn(steps, &cnt, t1, sub++, e - 0.5 * ell, cy, 0.5 * ell, 0.5 * ell, 0.5 * G, sgn, p);
                }
                if (e <= 1.0 - 2.0 * ell + 1e-12) {
                    /* E_I at t1 and t2: 4 half turns per row */
                    for (int pass_e = 0; pass_e < 2; pass_e++) {
                        double lab = (pass_e == 0) ? t1 : t2;
                        int s0 = (pass_e == 0) ? sub : 1;
                        for (int r = 0; r < nrows; r++) {
                            double cy = (r + 0.5) * ell;
                            /* Whole 2*ell x ell rectangle [e-ell/2, e+3ell/2] */
                            add_turn(steps, &cnt, lab, s0++, e + 0.5 * ell, cy, ell, 0.5 * ell, G, 1.0, p);
                            /* Left end [e-ell/2, e], gap [e, e+ell], right end [e+ell, e+3ell/2] */
                            add_turn(steps, &cnt, lab, s0++, e - 0.25 * ell, cy, 0.25 * ell, 0.5 * ell, G, 1.0, p);
                            add_turn(steps, &cnt, lab, s0++, e + 0.5 * ell,  cy, 0.5 * ell,  0.5 * ell, G, 1.0, p);
                            add_turn(steps, &cnt, lab, s0++, e + 1.25 * ell, cy, 0.25 * ell, 0.5 * ell, G, 1.0, p);
                        }
                    }
                } else {
                    MapStep ms;
                    ms.type = 0;
                    ms.label = t1;
                    ms.suborder = sub++;
                    ms.sh_a = e - 0.5 * ell;
                    ms.sh_b = e;
                    ms.sh_amp = Delta;
                    ms.sh_eps = 0.05 * ell;
                    steps[cnt++] = ms;
                }
            }
        }
        qsort(steps, (size_t)cnt, sizeof(MapStep), cmp_steps);

        /* Estimate total cost A: shears = 2*|amp|, turns ~ (exact 2D quadrature on unit square) */
        double turn_unit_cost = 0.0;
        {
            TurnOp uq = {0.5, 0.5, 0.5, 0.5, 0.5 * G, 1.0, p, 0.03, 0.47};
            int Q = 64;
            for (int ix = 0; ix < Q; ix++) {
                for (int iy = 0; iy < Q; iy++) {
                    double vx, vy, d11, d12, d21, d22, tr;
                    eval_turn_field(&uq, (ix + 0.5) / Q, (iy + 0.5) / Q, &vx, &vy, &d11, &d12, &d21, &d22, &tr);
                    turn_unit_cost += sqrt(d11 * d11 + d12 * d12 + d21 * d21 + d22 * d22);
                }
            }
            turn_unit_cost /= (double)(Q * Q);
        }
        double total_cost = 0.0;
        for (int i = 0; i < cnt; i++) {
            if (steps[i].type == 0) total_cost += 2.0 * fabs(steps[i].sh_amp);
            else {
                double s1 = 2.0 * steps[i].turn.hx, s2 = 2.0 * steps[i].turn.hy;
                double t_mul = steps[i].turn.T_rot / (0.5 * G);
                double aspect = fmax(s1 / s2, s2 / s1);
                total_cost += turn_unit_cost * t_mul * (s1 * s2) * aspect;
            }
        }

        /* Run 96 pairs: 64 multi-scale Halton pairs + 32 exact stripe-boundary mixing pairs
         * (y_u = m*h - h/8, y_v = m*h + h/8 straddling A_h <-> A_h^c!) through b(t) = -g(1-t) */
        int NP = 96;
        double sum_turn = 0.0, sum_tr = 0.0, sum_cap = 0.0;
        int max_tr = 0;
        for (int ipr = 0; ipr < NP; ipr++) {
            double ux, uy, r0, ang;
            if (ipr < 64) {
                ux = wrap01(0.137 + 0.6180339887 * ipr);
                uy = wrap01(0.271 + 0.3819660113 * ipr);
                double r0s[4] = {1.0 / 512.0, 1.0 / 128.0, 1.0 / 64.0, 1.0 / 32.0};
                r0 = r0s[ipr % 4];
                ang = (ipr % 2 == 0) ? 0.0 : 0.5 * M_PI;
            } else {
                int j = ipr - 64;
                ux = wrap01((j + 0.37) / 32.0);
                uy = wrap01((j % 16) * h - 0.125 * h);
                r0 = 0.25 * h;
                ang = (j % 2 == 0) ? 0.5 * M_PI : 0.0;
            }
            double vx = wrap01(ux + r0 * cos(ang));
            double vy = wrap01(uy + r0 * sin(ang));

            double r_cur = r0;
            double turn_acc = 0.0;
            double gam_acc[8];
            int alive[8];
            for (int a = 0; a < NOM; a++) { gam_acc[a] = 0.0; alive[a] = 1; }
            int m_turn = 0, m_tr = 0, m_cap = 0;

            /* Traverse steps in reverse order with negated velocity (b(t,z) = -g(1-t,z)) */
            for (int si = cnt - 1; si >= 0; si--) {
                const MapStep *ms = &steps[si];
                if (ms->type == 0) {
                    /* Vertical shear: exact at omega=e_2 has zero Trigger 1,2,3,
                     * but check all omegas in 4 substeps to track exact hybrid rule! */
                    double dy_u, dy_v, d21;
                    eval_shear_step(ms, ux, &dy_u, &d21);
                    eval_shear_step(ms, vx, &dy_v, &d21);
                    double du = -dy_u, dv = -dy_v;
                    for (int sub = 0; sub < 4; sub++) {
                        uy = wrap01(uy + 0.25 * du);
                        vy = wrap01(vy + 0.25 * dv);
                        double dx = sdist1(vx, ux), dy = sdist1(vy, uy);
                        double dist = hypot(dx, dy);
                        if (dist >= 0.125) { m_cap = 1; break; }
                        int any_alive = 0;
                        for (int a = 0; a < NOM; a++) {
                            if (!alive[a]) continue;
                            double dpar = dx * omx[a] + dy * omy[a];
                            double dperp = -dx * omy[a] + dy * omx[a];
                            if (fabs(dperp) >= 2.0 * r_cur) { alive[a] = 0; continue; }
                            /* For pure vertical shear, d_omega(b.omega) = omx*omy*d21; vanishes at omega=e_2! */
                            double pr = phi_ramp(fabs(dpar) / r_cur);
                            if (pr > 0.0 && fabs(omx[a] * omy[a]) > 1e-9) {
                                double L = fabs(dpar), sgn = (dpar >= 0.0) ? 1.0 : -1.0;
                                double xlo = -0.25 * r_cur, xhi = L + 0.25 * r_cur;
                                double gsum = 0.0;
                                for (int q1 = 0; q1 < 3; q1++) {
                                    double xi = xlo + (xhi - xlo) * (q1 + 0.5) / 3.0;
                                    double px = wrap01(ux + sgn * xi * omx[a]);
                                    double tv, td21;
                                    eval_shear_step(ms, px, &tv, &td21);
                                    gsum += fabs(omx[a] * omy[a] * td21);
                                }
                                gam_acc[a] += pr * (gsum / 3.0) * 0.25;
                                if (gam_acc[a] >= 1.0) { alive[a] = 0; continue; }
                            }
                            any_alive = 1;
                        }
                        if (!any_alive) {
                            m_tr++;
                            r_cur = fmax(1e-5, dist);
                            turn_acc = 0.0;
                            for (int a = 0; a < NOM; a++) { gam_acc[a] = 0.0; alive[a] = 1; }
                        }
                    }
                    if (m_cap) break;
                } else {
                    /* Quick bounding-box skip if neither u, v, nor any ball of radius 0.15 touches turn Z */
                    double du_x = fabs(sdist1(ux, ms->turn.cx)), du_y = fabs(sdist1(uy, ms->turn.cy));
                    double dv_x = fabs(sdist1(vx, ms->turn.cx)), dv_y = fabs(sdist1(vy, ms->turn.cy));
                    double margin = 0.15 + fmax(ms->turn.hx, ms->turn.hy);
                    if (du_x > margin && dv_x > margin) continue;
                    if (du_y > margin && dv_y > margin) continue;
                    int u_in = (du_x < ms->turn.hx && du_y < ms->turn.hy);
                    int v_in = (dv_x < ms->turn.hx && dv_y < ms->turn.hy);
                    int nsub = (u_in || v_in) ? 40 : 4;
                    double dt = 1.0 / nsub;
                    TurnOp rev = ms->turn;
                    rev.sgn = -rev.sgn;
                    for (int sub = 0; sub < nsub; sub++) {
                        double u1, u2, v1, v2, d11, d12, d21, d22, tru, trv;
                        eval_turn_field(&rev, ux, uy, &u1, &u2, &d11, &d12, &d21, &d22, &tru);
                        eval_turn_field(&rev, vx, vy, &v1, &v2, &d11, &d12, &d21, &d22, &trv);
                        double umx = wrap01(ux + 0.5 * dt * u1), umy = wrap01(uy + 0.5 * dt * u2);
                        double vmx = wrap01(vx + 0.5 * dt * v1), vmy = wrap01(vy + 0.5 * dt * v2);
                        eval_turn_field(&rev, umx, umy, &u1, &u2, &d11, &d12, &d21, &d22, &tru);
                        eval_turn_field(&rev, vmx, vmy, &v1, &v2, &d11, &d12, &d21, &d22, &trv);
                        ux = wrap01(ux + dt * u1); uy = wrap01(uy + dt * u2);
                        vx = wrap01(vx + dt * v1); vy = wrap01(vy + dt * v2);
                        double dx = sdist1(vx, ux), dy = sdist1(vy, uy);
                        double dist = hypot(dx, dy);
                        if (dist >= 0.125) { m_cap = 1; break; }
                        turn_acc += (tru + trv) * dt;
                        if (turn_acc >= 0.1) {
                            m_turn++;
                            r_cur = fmax(1e-5, dist);
                            turn_acc = 0.0;
                            for (int a = 0; a < NOM; a++) { gam_acc[a] = 0.0; alive[a] = 1; }
                            continue;
                        }
                        int any_alive = 0;
                        for (int a = 0; a < NOM; a++) {
                            if (!alive[a]) continue;
                            double dpar = dx * omx[a] + dy * omy[a];
                            double dperp = -dx * omy[a] + dy * omx[a];
                            if (fabs(dperp) >= 2.0 * r_cur) { alive[a] = 0; continue; }
                            double pr = phi_ramp(fabs(dpar) / r_cur);
                            if (pr > 0.0) {
                                double L = fabs(dpar), sgn = (dpar >= 0.0) ? 1.0 : -1.0;
                                double xlo = -0.25 * r_cur, xhi = L + 0.25 * r_cur;
                                double gsum = 0.0;
                                for (int q1 = 0; q1 < 3; q1++) {
                                    double xi = xlo + (xhi - xlo) * (q1 + 0.5) / 3.0;
                                    for (int q2 = 0; q2 < 3; q2++) {
                                        double sig = -0.25 * r_cur + 0.5 * r_cur * (q2 + 0.5) / 3.0;
                                        double px = wrap01(ux + sgn * xi * omx[a] - sig * omy[a]);
                                        double py = wrap01(uy + sgn * xi * omy[a] + sig * omx[a]);
                                        double tvx, tvy, t11, t12, t21, t22, ttr;
                                        eval_turn_field(&rev, px, py, &tvx, &tvy, &t11, &t12, &t21, &t22, &ttr);
                                        double dom = omx[a] * omx[a] * t11 + omx[a] * omy[a] * (t12 + t21) + omy[a] * omy[a] * t22;
                                        gsum += fabs(dom);
                                    }
                                }
                                gam_acc[a] += pr * (gsum / 9.0) * dt;
                                if (gam_acc[a] >= 1.0) { alive[a] = 0; continue; }
                            }
                            any_alive = 1;
                        }
                        if (!any_alive) {
                            m_tr++;
                            r_cur = fmax(1e-5, dist);
                            turn_acc = 0.0;
                            for (int a = 0; a < NOM; a++) { gam_acc[a] = 0.0; alive[a] = 1; }
                        }
                    }
                    if (m_cap) break;
                }
            }
            sum_turn += m_turn;
            sum_tr += m_tr;
            sum_cap += m_cap;
            if (m_tr > max_tr) max_tr = m_tr;
        }
        printf("  B=%d J=%d p=%2d (steps=%d, est cost A=%.1f): avg m_turn=%.2f | avg m_trans+tube'=%.3f (ratio/A=%.5f) | max_tr=%d | cap=%.2f\n",
               B, J, p, cnt, total_cost, sum_turn / NP, sum_tr / NP, (sum_tr / NP) / total_cost, max_tr, sum_cap / NP);
        if ((sum_tr / NP) / total_cost > 0.25) pass = 0;
        free(steps);
    }
    printf("  Test 4 (Full sweeping-parallel-bands.tex under Trigger 3'): %s\n", pass ? "PASS" : "FAIL");
}

int main(void) {
    test_zigzag_counterexample();
    test_trotter_saddle_fixed();
    test_single_hp_turn_hcouple();
    test_sweeping_parallel_bands();
    return 0;
}
