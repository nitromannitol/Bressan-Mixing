#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>

static uint64_t rng_s = 98765432101234567ULL;
static inline uint64_t xs64(void) {
    uint64_t x = rng_s;
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    return rng_s = x;
}
static inline double randu(void) {
    return (xs64() >> 11) * (1.0 / 9007199254740992.0);
}
static inline double mod1(double x) {
    x -= floor(x);
    return x < 0.0 ? x + 1.0 : x;
}
static inline double tdist(double x1, double y1, double x2, double y2) {
    double dx = fabs(x1 - x2); if (dx > 0.5) dx = 1.0 - dx;
    double dy = fabs(y1 - y2); if (dy > 0.5) dy = 1.0 - dy;
    return hypot(dx, dy);
}

/* ---------------------------------------------------------------
 * Test 1: Exact 3-turn Baker map beta and F_s = beta^-s o S_{2^-s} o beta^s
 * --------------------------------------------------------------- */
static void baker_3turn(double x, double y, double *ox, double *oy) {
    /* T1: CW quarter turn of (0,1)^2: (x,y) -> (y, 1-x) */
    double u = y, v = 1.0 - x;
    /* T2 on v > 0.5, T3 on v < 0.5 */
    double x1, y1;
    if (v > 0.5) {
        x1 = 2.0 - 2.0 * v;
        y1 = 0.5 * (u + 1.0);
    } else {
        x1 = 1.0 - 2.0 * v;
        y1 = 0.5 * u;
    }
    /* T4: vertical shift by 1/2 */
    *ox = mod1(x1);
    *oy = mod1(y1 + 0.5);
}

static void baker_inv(double x, double y, double *ox, double *oy) {
    int bit = (y >= 0.5) ? 1 : 0;
    *ox = 0.5 * (x + bit);
    *oy = mod1(2.0 * y);
}

static int rev_bits(int k, int s) {
    int r = 0;
    for (int i = 0; i < s; i++) {
        r = (r << 1) | (k & 1);
        k >>= 1;
    }
    return r;
}

static void test_baker_and_Fs(void) {
    double max_err_beta = 0.0;
    for (int i = 0; i < 10000; i++) {
        double x = 0.0001 + 0.9998 * randu();
        if (fabs(x - 0.5) < 1e-6) continue;
        double y = 0.0001 + 0.9998 * randu();
        double bx, by;
        baker_3turn(x, y, &bx, &by);
        double ex = mod1(2.0 * x);
        double ey = 0.5 * (y + floor(2.0 * x));
        double err = hypot(bx - ex, by - ey);
        if (err > max_err_beta) max_err_beta = err;
    }
    printf("[Test 1a] 3-turn Baker map max error = %.3e\n", max_err_beta);

    double max_err_y = 0.0, max_err_x = 0.0;
    for (int s = 1; s <= 6; s++) {
        double p2 = (double)(1 << s);
        for (int i = 0; i < 2000; i++) {
            double x = randu(), y = randu();
            /* Avoid dyadic boundaries */
            double x_sc = x * p2;
            if (fabs(x_sc - round(x_sc)) < 1e-6) continue;
            double xprime = mod1(x_sc);
            if (fabs(y + xprime - 1.0) < 1e-6) continue;
            double cx = x, cy = y;
            for (int t = 0; t < s; t++) baker_3turn(cx, cy, &cx, &cy);
            /* S_{2^-s} */
            cy = mod1(cy + cx / p2);
            for (int t = 0; t < s; t++) baker_inv(cx, cy, &cx, &cy);

            double ey = mod1(y + p2 * x);
            int k = (int)floor(x_sc);
            int c = (y + xprime >= 1.0) ? 1 : 0;
            int m = (rev_bits(k, s) + c) & ((1 << s) - 1);
            double ex = (rev_bits(m, s) + xprime) / p2;
            double err_y = fabs(cy - ey); if (err_y > 0.5) err_y = 1.0 - err_y;
            double err_x = fabs(cx - ex); if (err_x > 0.5) err_x = 1.0 - err_x;
            if (err_y > max_err_y) max_err_y = err_y;
            if (err_x > max_err_x) max_err_x = err_x;
        }
    }
    printf("[Test 1b] F_s exact closed-form (s=1..6): max_err_x = %.3e, max_err_y = %.3e\n",
           max_err_x, max_err_y);
}

/* ---------------------------------------------------------------
 * Test 2: Trace bound int_T |b1(x0, y)| dy <= (sqrt(5)/4) * ||Db||_1
 *         and essential crossing bound across moving curve x0(t)
 * --------------------------------------------------------------- */
static void test_trace_and_crossings(void) {
    const int N = 256;
    const double h = 1.0 / N;
    const double C_tr = sqrt(3.0) / 4.0;
    double max_ratio = 0.0;

    /* Test 4 mean-zero divergence-free fields: cellular, sharp spike, horizontal shear, mixed */
    for (int ftype = 0; ftype < 4; ftype++) {
        double cost = 0.0, max_line = 0.0;
        double line_int[256];
        for (int i = 0; i < N; i++) line_int[i] = 0.0;
        for (int i = 0; i < N; i++) {
            double x = (i + 0.5) * h;
            for (int j = 0; j < N; j++) {
                double y = (j + 0.5) * h;
                double b1, d11, d12, d21, d22;
                if (ftype == 0) {
                    /* psi = sin(2pi x) sin(2pi y) / (2pi) */
                    b1 = sin(2*M_PI*x) * cos(2*M_PI*y);
                    d11 = 2*M_PI * cos(2*M_PI*x) * cos(2*M_PI*y);
                    d12 = -2*M_PI * sin(2*M_PI*x) * sin(2*M_PI*y);
                    d21 = 2*M_PI * sin(2*M_PI*x) * sin(2*M_PI*y);
                    d22 = -d11;
                } else if (ftype == 1) {
                    /* Horizontal shear: b1 = tanh(20*sin(2pi y)) */
                    double s = sin(2*M_PI*y), c = cos(2*M_PI*y);
                    double th = tanh(20.0 * s);
                    b1 = th;
                    d11 = 0.0;
                    d12 = 20.0 * 2*M_PI * c * (1.0 - th * th);
                    d21 = 0.0; d22 = 0.0;
                } else if (ftype == 2) {
                    /* Concentrated vertical spike in x, sinusoidal in y:
                       psi = (exp(-40*(1-cos(2pi x))) - mean) * sin(2pi y)/(2pi) */
                    double ex = exp(-40.0 * (1.0 - cos(2*M_PI*x)));
                    double dex = -40.0 * 2*M_PI * sin(2*M_PI*x) * ex;
                    double d2ex = (-40.0 * 4*M_PI*M_PI * cos(2*M_PI*x)
                                   + 1600.0 * 4*M_PI*M_PI * sin(2*M_PI*x)*sin(2*M_PI*x)) * ex;
                    b1 = ex * cos(2*M_PI*y);
                    d11 = dex * cos(2*M_PI*y);
                    d12 = -2*M_PI * ex * sin(2*M_PI*y);
                    d21 = -d2ex * sin(2*M_PI*y) / (2*M_PI);
                    d22 = -d11;
                } else {
                    /* Combined sharp spike + shear */
                    double s = sin(2*M_PI*y), c = cos(2*M_PI*y);
                    double th = tanh(15.0 * s);
                    double ex = exp(-30.0 * (1.0 - cos(2*M_PI*x)));
                    double dex = -30.0 * 2*M_PI * sin(2*M_PI*x) * ex;
                    double d2ex = (-30.0 * 4*M_PI*M_PI * cos(2*M_PI*x)
                                   + 900.0 * 4*M_PI*M_PI * sin(2*M_PI*x)*sin(2*M_PI*x)) * ex;
                    b1 = 0.5 * th + 0.5 * ex * cos(2*M_PI*y);
                    d11 = 0.5 * dex * cos(2*M_PI*y);
                    d12 = 0.5 * (15.0 * 2*M_PI * c * (1.0 - th*th) - 2*M_PI * ex * sin(2*M_PI*y));
                    d21 = -0.5 * d2ex * sin(2*M_PI*y) / (2*M_PI);
                    d22 = -d11;
                }
                line_int[i] += fabs(b1) * h;
                cost += sqrt(d11*d11 + d12*d12 + d21*d21 + d22*d22) * h * h;
            }
            if (line_int[i] > max_line) max_line = line_int[i];
        }
        double ratio = max_line / (C_tr * cost);
        if (ratio > max_ratio) max_ratio = ratio;
        printf("[Test 2a] Trace field %d: max_line=%.5f, (sqrt(3)/4)*cost=%.5f, ratio=%.5f\n",
               ftype, max_line, C_tr * cost, ratio);
    }

    /* Crossing count verification for a steady cellular flow + moving front x0(t) = 0.7*t */
    const int G = 64, STEPS = 200;
    const double dt = 1.0 / STEPS;
    double amp = 0.8;
    double sum_cross = 0.0;
    for (int i = 0; i < G; i++) {
        for (int j = 0; j < G; j++) {
            double x = (i + 0.5) / G, y = (j + 0.5) / G;
            double prev_h = x - 0.0;
            int cross = 0;
            for (int st = 0; st < STEPS; st++) {
                double t = (st + 0.5) * dt;
                /* RK2 for b = amp*(sin(2pi x)cos(2pi y), -cos(2pi x)sin(2pi y)) */
                double vx1 = amp * sin(2*M_PI*x) * cos(2*M_PI*y);
                double vy1 = -amp * cos(2*M_PI*x) * sin(2*M_PI*y);
                double xm = x + 0.5*dt*vx1, ym = y + 0.5*dt*vy1;
                double vx2 = amp * sin(2*M_PI*xm) * cos(2*M_PI*ym);
                double vy2 = -amp * cos(2*M_PI*xm) * sin(2*M_PI*ym);
                x += dt * vx2;
                y += dt * vy2;
                double cur_h = x - 0.7 * (st + 1) * dt;
                /* Count integer crossings between prev_h and cur_h */
                int f0 = (int)floor(prev_h), f1 = (int)floor(cur_h);
                cross += abs(f1 - f0);
                prev_h = cur_h;
            }
            sum_cross += cross;
        }
    }
    double avg_cross = sum_cross / (G * G);
    /* Cost of amp*(sin cos, -cos sin) */
    double cell_cost = 0.0;
    for (int i = 0; i < N; i++) {
        double x = (i + 0.5) * h;
        for (int j = 0; j < N; j++) {
            double y = (j + 0.5) * h;
            double d11 = amp * 2*M_PI * cos(2*M_PI*x) * cos(2*M_PI*y);
            double d12 = -amp * 2*M_PI * sin(2*M_PI*x) * sin(2*M_PI*y);
            cell_cost += sqrt(2.0 * (d11*d11 + d12*d12)) * h * h;
        }
    }
    double rhs = 0.7 + C_tr * cell_cost;
    printf("[Test 2b] Moving-front crossing count: avg_cross=%.5f <= 0.7 + (sqrt(3)/4)*cost = %.5f (ratio=%.4f)\n",
           avg_cross, rhs, avg_cross / rhs);
}

/* ---------------------------------------------------------------
 * Test 3: Lemma 2.2 (Localized L log L and W^{1,p} pair-stretching
 *         on a non-symmetric dual-vortex flow in a square of side L_box)
 * --------------------------------------------------------------- */
static void dual_vortex_vel(double x, double y, double Lbox, double amp, double *vx, double *vy) {
    /* Supported in (-Lbox/2, Lbox/2)^2, non-symmetric stream function
       psi(u,v) = amp * Lbox^2 * (1-u^2)^3 (1-v^2)^3 * (u + 0.4*v^2), u=2x/Lbox, v=2y/Lbox */
    double u = 2.0 * x / Lbox, v = 2.0 * y / Lbox;
    if (fabs(u) >= 1.0 || fabs(v) >= 1.0) { *vx = 0.0; *vy = 0.0; return; }
    double fu = (1.0 - u*u), fv = (1.0 - v*v);
    double fu2 = fu*fu, fu3 = fu2*fu;
    double fv2 = fv*fv, fv3 = fv2*fv;
    double g = u + 0.4 * v * v;
    double dpsi_du = (-6.0 * u * fu2 * g + fu3 * 1.0) * fv3;
    double dpsi_dv = fu3 * (-6.0 * v * fv2 * g + fv3 * 0.8 * v);
    /* b = (-dpsi/dy, dpsi/dx) */
    *vx = -amp * (2.0 * Lbox) * dpsi_dv;
    *vy =  amp * (2.0 * Lbox) * dpsi_du;
}

static void test_localized_w1p(void) {
    double Lbox = 0.25, D = Lbox * sqrt(2.0), area = Lbox * Lbox;
    double amp = 0.35;
    /* Compute |Db|_F on a 128x128 grid over [-Lbox/2, Lbox/2]^2 via finite differences */
    const int G = 128;
    double dh = Lbox / G;
    double eps_fd = dh * 0.01;
    double norm1 = 0.0, norm15 = 0.0, norm2 = 0.0;
    double *grad = malloc(G * G * sizeof(double));
    for (int i = 0; i < G; i++) {
        double x = -0.5 * Lbox + (i + 0.5) * dh;
        for (int j = 0; j < G; j++) {
            double y = -0.5 * Lbox + (j + 0.5) * dh;
            double vxp, vyp, vxm, vym, vxup, vyup, vxdn, vydn;
            dual_vortex_vel(x + eps_fd, y, Lbox, amp, &vxp, &vyp);
            dual_vortex_vel(x - eps_fd, y, Lbox, amp, &vxm, &vym);
            dual_vortex_vel(x, y + eps_fd, Lbox, amp, &vxup, &vyup);
            dual_vortex_vel(x, y - eps_fd, Lbox, amp, &vxdn, &vydn);
            double d11 = (vxp - vxm) / (2 * eps_fd);
            double d21 = (vyp - vym) / (2 * eps_fd);
            double d12 = (vxup - vxdn) / (2 * eps_fd);
            double d22 = (vyup - vydn) / (2 * eps_fd);
            double fn = sqrt(d11*d11 + d12*d12 + d21*d21 + d22*d22);
            grad[i * G + j] = fn;
            norm1 += fn * dh * dh;
            norm15 += pow(fn, 1.5) * dh * dh;
            norm2 += fn * fn * dh * dh;
        }
    }
    norm15 = pow(norm15, 1.0 / 1.5);
    norm2 = sqrt(norm2);
    double llogl = 0.0;
    for (int k = 0; k < G * G; k++) {
        double val = area * grad[k] / norm1;
        if (val > 1.0) llogl += grad[k] * log(val) * dh * dh;
    }
    double rhs_llogl = 6.0 * D * D + 32.0 * norm1 + 288.0 * llogl;
    double rhs_p15 = 6.0 * D * D + 32.0 * pow(9.0 * 1.5 / 0.5, 1.0 / 1.5) * pow(area, 1.0 / 3.0) * norm15;
    double rhs_p20 = 6.0 * D * D + 32.0 * sqrt(9.0 * 2.0 / 1.0) * sqrt(area) * norm2;

    /* Monte Carlo pair-stretching for reversed flow Psi on Omega x Omega */
    const int K = 6000, STEPS = 40;
    double dt = 1.0 / STEPS;
    double sum_log = 0.0;
    for (int k = 0; k < K; k++) {
        double x1 = -0.5 * Lbox + randu() * Lbox;
        double y1 = -0.5 * Lbox + randu() * Lbox;
        double ang = 2.0 * M_PI * randu();
        double h0 = 0.002;
        double x2 = x1 + h0 * cos(ang), y2 = y1 + h0 * sin(ang);
        double d0 = hypot(x1 - x2, y1 - y2);
        for (int st = 0; st < STEPS; st++) {
            double vx, vy, vxm, vym;
            dual_vortex_vel(x1, y1, Lbox, -amp, &vx, &vy);
            dual_vortex_vel(x1 + 0.5*dt*vx, y1 + 0.5*dt*vy, Lbox, -amp, &vxm, &vym);
            x1 += dt * vxm; y1 += dt * vym;
            dual_vortex_vel(x2, y2, Lbox, -amp, &vx, &vy);
            dual_vortex_vel(x2 + 0.5*dt*vx, y2 + 0.5*dt*vy, Lbox, -amp, &vxm, &vym);
            x2 += dt * vxm; y2 += dt * vym;
        }
        double d1 = hypot(x1 - x2, y1 - y2);
        if (d1 > d0) sum_log += log(d1 / d0);
    }
    double lhs = area * (sum_log / K);
    printf("[Test 3] Non-symmetric dual vortex: LHS=%.5f, RHS(LlogL)=%.3f, RHS(W1,1.5)=%.3f, RHS(W1,2)=%.3f\n",
           lhs, rhs_llogl, rhs_p15, rhs_p20);
    free(grad);
}

/* ---------------------------------------------------------------
 * Test 4: Lemma 3.1 exact C^infty radial split & L^1 norm of v_in
 * --------------------------------------------------------------- */
static double smooth_chi(double u) {
    if (u <= 0.5) return 0.0;
    if (u >= 1.0) return 1.0;
    double t = 2.0 * (u - 0.5);
    return t * t * t * (10.0 - 15.0 * t + 6.0 * t * t);
}

static void test_radial_split(void) {
    /* Singular power-law circular vortex: Omega(r) = ((r^2+del^2)^-0.7 - (R0^2+del^2)^-0.7)_+ */
    double R0 = 0.20, del = 0.002;
    const int N = 20000;
    /* Nonuniform stretched grid r_i = R0 * (i/N)^2 for fine resolution near r=0 */
    double *rr = malloc((N + 1) * sizeof(double));
    double *om_in = calloc(N + 1, sizeof(double));
    double *om_out = calloc(N + 1, sizeof(double));
    for (int i = 0; i <= N; i++) {
        double u = (double)i / N;
        rr[i] = R0 * u * u;
    }
    double rstars[] = {0.08, 0.04, 0.01, 0.003};
    for (int idx = 0; idx < 4; idx++) {
        double rstar = rstars[idx];
        double l1_vin = 0.0, rhs_vin = 0.0, cost_v = 0.0;
        om_out[N] = 0.0; om_in[N] = 0.0;
        /* Trapezoid rule backward from R0 to 0 */
        for (int i = N - 1; i >= 0; i--) {
            double r0 = rr[i], r1 = rr[i + 1], dr = r1 - r0;
            double dOm0 = -1.4 * r0 * pow(r0*r0 + del*del, -1.7);
            double dOm1 = -1.4 * r1 * pow(r1*r1 + del*del, -1.7);
            double c0 = smooth_chi(r0 / rstar), c1 = smooth_chi(r1 / rstar);
            om_out[i] = om_out[i + 1] - 0.5 * (c0 * dOm0 + c1 * dOm1) * dr;
            om_in[i]  = om_in[i + 1]  - 0.5 * ((1.0 - c0) * dOm0 + (1.0 - c1) * dOm1) * dr;
            double rm = 0.5 * (r0 + r1);
            double dOmm = -1.4 * rm * pow(rm*rm + del*del, -1.7);
            double Omm = pow(rm*rm + del*del, -0.7) - pow(R0*R0 + del*del, -0.7);
            double db = sqrt((Omm + rm*dOmm)*(Omm + rm*dOmm) + Omm*Omm);
            cost_v += 2.0 * M_PI * rm * db * dr;
            if (rm < rstar) rhs_vin += (2.0 * M_PI / 3.0) * rm * rm * rm * fabs(dOmm) * dr;
        }
        double max_rel_err = 0.0;
        for (int i = 0; i < N; i++) {
            double r = rr[i];
            double Om = pow(r*r + del*del, -0.7) - pow(R0*R0 + del*del, -0.7);
            double err = fabs(om_in[i] + om_out[i] - Om) / (fabs(Om) + 1.0);
            if (err > max_rel_err) max_rel_err = err;
            double r1 = rr[i + 1], dr = r1 - r;
            l1_vin += 0.5 * (2.0 * M_PI * r * r * fabs(om_in[i]) + 2.0 * M_PI * r1 * r1 * fabs(om_in[i + 1])) * dr;
        }
        printf("[Test 4] Radial split r*=%.3f: ||v_in||_1=%.6f <= RHS=%.6f (ratio=%.4f), rel_sum_err=%.2e\n",
               rstar, l1_vin, rhs_vin, l1_vin / rhs_vin, max_rel_err);
    }
    /* Test Theorem 3.2 Q-band geometric weight bounds for Rb = 4, 10, 100 */
    double Rbs[] = {4.0, 10.0, 100.0};
    for (int bi = 0; bi < 3; bi++) {
        double Rb = Rbs[bi];
        int Q = 12;
        double eps = 1e-12;
        double max_push_w = 0.0, max_freeze_w = 0.0;
        for (int k = 0; k < 2000; k++) {
            double s = eps * pow(Rb, (double)Q * k / 2000.0);
            double pw = 0.0, fw = 0.0;
            for (int q = 1; q <= Q; q++) {
                double dq = eps * pow(Rb, q - 1);
                double rq = eps * pow(Rb, q);
                double rstar = sqrt(rq * dq);
                if (s > 0.5 * rstar && s < 2.0 * rq) pw += 6.0 * rq / s;
                if (s < rstar) fw += (2.0 / 3.0) * s / dq;
            }
            if (pw > max_push_w) max_push_w = pw;
            if (fw > max_freeze_w) max_freeze_w = fw;
        }
        printf("[Test 4b] Q-band weights Rb=%.1f: max_push=%.3f <= %.3f, max_freeze=%.3f <= %.3f\n",
               Rb, max_push_w, 16.0 * sqrt(Rb), max_freeze_w, (8.0 / 9.0) * sqrt(Rb));
    }
    free(rr); free(om_in); free(om_out);
}

/* ---------------------------------------------------------------
 * Test 5: Continuous global cat map on area m (fixing discrete grid bug)
 * --------------------------------------------------------------- */
static void test_continuous_cat_mini_m(void) {
    double ms[] = {1.0/64, 1.0/256, 1.0/1024};
    for (int idx = 0; idx < 3; idx++) {
        double m = ms[idx];
        int steps = 5 + 2 * idx;
        double c = 2.0 * steps; /* 2*steps unit-slope shears */
        double sum_log = 0.0;
        const int K = 10000;
        for (int k = 0; k < K; k++) {
            double x1 = randu() * m, y1 = randu();
            double x2 = mod1(x1 + 1e-7), y2 = y1;
            double d0 = tdist(x1, y1, x2, y2);
            for (int s = 0; s < steps; s++) {
                y1 = mod1(y1 + x1); y2 = mod1(y2 + x2);
                x1 = mod1(x1 + y1); x2 = mod1(x2 + y2);
            }
            double d1 = tdist(x1, y1, x2, y2);
            if (d1 > d0) sum_log += log(d1 / d0);
        }
        double E = m * (sum_log / K);
        double b1 = m * log(1.0 + c / m), b2 = c * sqrt(m);
        printf("[Test 5] Cont. cat map C^%d on m=%.5f (c=%.1f): E=%.6f <= m*log+c*sqrt(m)=%.6f (ratio=%.4f)\n",
               steps, m, c, E, b1 + b2, E / (b1 + b2));
    }
}

int main(void) {
    test_baker_and_Fs();
    test_trace_and_crossings();
    test_localized_w1p();
    test_radial_split();
    test_continuous_cat_mini_m();
    return 0;
}
