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

static void eval_cinf_bump(double s, double *Fp, double *Fpp) {
    if (s <= 1e-6 || s >= 1.0 - 1e-6) { *Fp = 0.0; *Fpp = 0.0; return; }
    double q = s * (1.0 - s);
    double F = exp(4.0 - 1.0 / q);
    double h = (1.0 - 2.0 * s) / (q * q);
    double hp = (-2.0 * q - 2.0 * (1.0 - 2.0 * s) * (1.0 - 2.0 * s)) / (q * q * q);
    *Fp = F * h;
    *Fpp = F * (h * h + hp);
}

static void eval_vert_ribbon(double x, double y, double xf, double N, double scale,
                             double *vx, double *vy,
                             double *d11, double *d12, double *d21, double *d22) {
    double u = wrap01(N * y);
    double s2 = sin(2.0 * M_PI * u), c2 = cos(2.0 * M_PI * u);
    double dx = sdist1(x, xf);
    double eta = N * dx - s2 / (2.0 * M_PI);
    if (eta <= 1e-6 || eta >= 1.0 - 1e-6) {
        *vx = *vy = *d11 = *d12 = *d21 = *d22 = 0.0;
        return;
    }
    double Fp = 0.0, Fpp = 0.0;
    eval_cinf_bump(eta, &Fp, &Fpp);
    *vx = scale * Fp * c2;
    *vy = scale * Fp;
    *d11 = scale * N * c2 * Fpp;
    *d12 = scale * (-N * c2 * c2 * Fpp - 2.0 * M_PI * N * s2 * Fp);
    *d21 = scale * N * Fpp;
    *d22 = scale * (-N * c2 * Fpp);
}

/* =====================================================================
 * TEST 1: Moving Vertical Ribbon Disproves Unsigned (H-COUPLE') by ~log2(B)
 *         AND Vanishes Identically under Signed Tube-End (H-COUPLE-END)!
 *   Modified sweeping-parallel-bands.tex: P_I = [e + 9*ell, e + 9.5*ell)
 *   u in L_I = [e - ell, e - 0.5*ell), v in P_I => r_init = 10*ell,
 *   r_init/4 = 2.5*ell > 1.75*ell >= |t - x_u| for ALL t in [t1, t2]!
 * ===================================================================== */
static void test_moving_ribbon_counterexample(void) {
    printf("=== TEST 1: Moving Vertical Ribbon Disproves (H-COUPLE') & Passes Signed (H-COUPLE-END) ===\n");
    int pass = 1;
    const double C_rib = 28.41145;
    const double C_amp = 200.0; /* >= 40 / c_min, absolute constant! */
    int Bs[4] = {512, 2048, 8192, 32768};
    int NOM = 12;
    double omx[12], omy[12];
    for (int a = 0; a < NOM; a++) {
        double th = M_PI * a / NOM;
        omx[a] = cos(th); omy[a] = sin(th);
    }

    int prev_uns = -1;
    for (int ib = 0; ib < 4; ib++) {
        int B = Bs[ib];
        double ell = 1.0 / (8.0 * B);
        double N = 256.0 / ell;
        double xu = 0.25 - 0.75 * ell, yu = 0.25;
        double xv = 0.25 + 9.25 * ell;
        double t1 = 0.25 + 0.25 * ell, t2 = 0.25 + 0.75 * ell;
        double r_init = 10.0 * ell;
        double scale = (C_amp * B) / C_rib;

        int NT = 4000;
        double dt = (t2 - t1) / NT;
        double r_uns = r_init, r_end = r_init;
        double gam_uns[12], gam_end = 0.0;
        int al_uns[12];
        for (int a = 0; a < NOM; a++) { gam_uns[a] = 0.0; al_uns[a] = 1; }
        int m_uns = 0, m_end = 0;
        double max_gam_end = 0.0;

        for (int st = 0; st < NT; st++) {
            double t = t1 + (st + 0.5) * dt;
            double dx = xv - xu;
            double dy = B * (t - t1);
            double dist = hypot(dx, dy);

            /* (A) Ramp-gated unsigned Trigger 3' */
            int any_u = 0;
            for (int a = 0; a < NOM; a++) {
                if (!al_uns[a]) continue;
                double dpar = dx * omx[a] + dy * omy[a];
                double dperp = -dx * omy[a] + dy * omx[a];
                if (fabs(dperp) >= 2.0 * r_uns) { al_uns[a] = 0; continue; }
                double pr = phi_ramp(fabs(dpar) / r_uns);
                if (pr > 0.0) {
                    double L = fabs(dpar);
                    double area_T = 0.5 * r_uns * (L + 0.5 * r_uns);
                    double dist_x = fabs(t - xu);
                    if (dist_x < 0.24 * r_uns) {
                        double half_ch = sqrt(0.0625 * r_uns * r_uns - dist_x * dist_x);
                        int qx = 17, qy = 31;
                        double xw = 2.0 / N;
                        double ylen = 2.0 * half_ch;
                        double sum_abs = 0.0;
                        for (int ix = 0; ix < qx; ix++) {
                            double px = (t - 0.5 / N) + xw * (ix + 0.5) / qx;
                            for (int iy = 0; iy < qy; iy++) {
                                double py = yu + (iy + 0.5) / (qy * N);
                                double tvx, tvy, d11, d12, d21, d22;
                                eval_vert_ribbon(px, py, t, N, scale, &tvx, &tvy, &d11, &d12, &d21, &d22);
                                double dom = omx[a] * omx[a] * d11 + omx[a] * omy[a] * (d12 + d21) + omy[a] * omy[a] * d22;
                                sum_abs += fabs(dom);
                            }
                        }
                        double int_T = (sum_abs / (double)(qx * qy)) * xw * ylen;
                        gam_uns[a] += pr * (int_T / area_T) * dt;
                        if (gam_uns[a] >= 1.0) { al_uns[a] = 0; continue; }
                    }
                }
                any_u = 1;
            }
            if (!any_u) {
                m_uns++;
                r_uns = dist;
                for (int a = 0; a < NOM; a++) { gam_uns[a] = 0.0; al_uns[a] = 1; }
            }

            /* (B) Ramp-gated signed tube-end Trigger 3^end at omega = e_2:
             * |Delta_perp| = 10*ell <= r_end < 2*r_end ALWAYS; check exact signed integral of b_rib.e_2
             * over x in [t - 0.5/N, t + 1.5/N] (entire ribbon support lies strictly inside Q_u, Q_v!) */
            double pr = phi_ramp(fabs(dy) / r_end);
            if (pr > 0.0 && st % 40 == 0) {
                int qx = 513, qy = 17;
                double xw = 2.0 / N;
                double s_u = 0.0, s_v = 0.0;
                for (int ix = 0; ix < qx; ix++) {
                    double px = (t - 0.5 / N) + xw * (ix + 0.5) / qx;
                    for (int iy = 0; iy < qy; iy++) {
                        double pyu = yu - 0.25 * r_end + 0.5 * r_end * (iy + 0.5) / qy;
                        double pyv = pyu + dy;
                        double tvx, tvy, d11, d12, d21, d22;
                        eval_vert_ribbon(px, pyu, t, N, scale, &tvx, &tvy, &d11, &d12, &d21, &d22);
                        s_u += tvy;
                        eval_vert_ribbon(px, pyv, t, N, scale, &tvx, &tvy, &d11, &d12, &d21, &d22);
                        s_v += tvy;
                    }
                }
                double avg_diff = fabs(s_v - s_u) / (double)(qx * qy) * (xw / (0.5 * r_end));
                double g_end = avg_diff / (fabs(dy) + 0.5 * r_end);
                if (g_end > max_gam_end) max_gam_end = g_end;
                gam_end += pr * g_end * (40.0 * dt);
                if (gam_end >= 1.0) { m_end++; r_end = dist; gam_end = 0.0; }
            }
        }
        printf("  B=%5d (log2 B=%2d): unsigned m_trans+tube' = %d (grows ~log2 B!) | signed m_trans+tube^end = %d (max gam_end=%.2e)\n",
               B, (int)round(log2((double)B)), m_uns, m_end, max_gam_end);
        if (ib > 0 && m_uns <= prev_uns) pass = 0;
        if (m_end != 0 || max_gam_end > 1e-6) pass = 0;
        prev_uns = m_uns;
    }
    if (prev_uns < 7) pass = 0;
    printf("  Test 1 (Moving-Ribbon Disproof of (H-COUPLE') & Signed Annihilation): %s\n", pass ? "PASS" : "FAIL");
}

/* =====================================================================
 * TEST 2: Signed Tube-End Trigger on Trotterized +/-45 deg Hyperbolic Saddle
 * ===================================================================== */
static void test_trotter_saddle_signed(void) {
    printf("=== TEST 2: Signed Tube-End Trigger on Trotterized +/-45 deg Hyperbolic Saddle (M=4) ===\n");
    int pass = 1;
    double M = 4.0;
    int K = 40, sub = 20, steps = 2 * K * sub;
    double dt = 1.0 / steps;
    double r0 = 1e-4;
    double vx = r0, vy = 0.0, r_cur = r0, int_gam = 0.0;
    int m_end = 0;
    double max_seg = 1.0;

    for (int st = 0; st < steps; st++) {
        int ep = st / sub;
        double sgn = (ep % 2 == 0) ? 1.0 : -1.0;
        double d1x = M * (vx - sgn * vy), d1y = sgn * M * (vx - sgn * vy);
        double mx = vx + 0.5 * dt * d1x, my = vy + 0.5 * dt * d1y;
        vx += dt * M * (mx - sgn * my);
        vy += dt * sgn * M * (mx - sgn * my);
        double d_now = hypot(vx, vy);
        double g_end = M * fabs(vx) / (fabs(vx) + 0.5 * r_cur);
        int_gam += phi_ramp(fabs(vx) / r_cur) * g_end * dt;
        if (int_gam >= 1.0 || fabs(vy) >= 2.0 * r_cur) {
            double seg = d_now / r_cur;
            if (seg > max_seg) max_seg = seg;
            m_end++;
            r_cur = d_now;
            int_gam = 0.0;
        }
    }
    double final_seg = hypot(vx, vy) / r_cur;
    if (final_seg > max_seg) max_seg = final_seg;
    printf("  Total stretch = %.2f | m_hyb^end = %d | max_seg = %.3f (<700)\n",
           hypot(vx, vy) / r0, m_end, max_seg);
    if (m_end < 2 || m_end > 6 || max_seg > 10.0) pass = 0;
    printf("  Test 2 (Trotter Saddle under Signed Trigger): %s\n", pass ? "PASS" : "FAIL");
}

/* =====================================================================
 * TEST 3: Upgraded Theorem 15.1 Part 1 (Pointwise Tile-Relative Low-Drift)
 *         Strictly Improves Over Tile-TV a_V(i), a_H(j) on DenseNestedTimeSep
 * ===================================================================== */
#define NG 256
#define MAXM 8

static double eval_pl(const double *g, double x) {
    x = wrap01(x) * NG;
    int i = (int)floor(x);
    double f = x - i;
    return g[i % NG] * (1.0 - f) + g[(i + 1) % NG] * f;
}

static void build_cdf(const double *g, double *cdf, double *tv_out) {
    cdf[0] = 0.0;
    for (int i = 0; i < 2 * NG; i++) {
        int k = i % NG;
        cdf[i + 1] = cdf[i] + fabs(g[(k + 1) % NG] - g[k]);
    }
    *tv_out = cdf[NG];
}

static double ball_int(const double *cdf, double x, double r) {
    if (r >= 0.5) return cdf[NG];
    double a = wrap01(x - r) * NG, b = a + 2.0 * r * NG;
    int ia = (int)floor(a), ib = (int)floor(b);
    return (cdf[ib] + (b - ib) * (cdf[ib + 1] - cdf[ib])) - (cdf[ia] + (a - ia) * (cdf[ia + 1] - cdf[ia]));
}

static double interval_int(const double *cdf, double lo, double hi) {
    double len = hi - lo;
    if (len >= 1.0) return cdf[NG];
    double a = wrap01(lo) * NG, b = a + len * NG;
    int ia = (int)floor(a), ib = (int)floor(b);
    return (cdf[ib] + (b - ib) * (cdf[ib + 1] - cdf[ib])) - (cdf[ia] + (a - ia) * (cdf[ia + 1] - cdf[ia]));
}

static void test_pointwise_tile_upgrade(void) {
    printf("=== TEST 3: Pointwise Tile-Relative Upgrade (delta_V(z)<=r or delta_H(z)<=D) on DenseNestedTimeSep ===\n");
    int pass = 1;
    int M = 8, P = 96;
    double delta = 0.04;
    double gV[MAXM][NG], gH[MAXM][NG];
    double cdfV[MAXM][2 * NG + 1], cdfH[MAXM][2 * NG + 1];
    /* Big plateaus (+/- 0.25*delta) + 32 tiny bumps per side (height 0.0012*delta, width 1/128),
     * so multiple bumps sit inside every tile (making tile TV a_V(i), a_H(j) >> bump scale)
     * while pointwise tile-relative drift delta_V(z), delta_H(z) <= bump scale! */
    double AV = 0.0, AH = 0.0;
    for (int m = 0; m < M; m++) {
        for (int k = 0; k < NG; k++) {
            double x = (double)k / NG;
            double plat = ((x < 0.5) ? -0.25 * delta : 0.25 * delta) / M;
            double v_val = plat, h_val = plat;
            double sh = -0.25 * delta * (m + 0.5) / M;
            if (m < M / 2) {
                for (int j = 0; j < 32; j++) {
                    double c = wrap01(j / 32.0 + sh);
                    if (wrap01(x - c) < 1.0 / 128.0) h_val += (0.0012 * delta) / (M / 2);
                }
            } else {
                for (int j = 0; j < 32; j++) {
                    double c = wrap01(j / 32.0 + sh);
                    if (wrap01(x - c) < 1.0 / 128.0) v_val += (0.0012 * delta) / (M / 2);
                }
            }
            gV[m][k] = v_val; gH[m][k] = h_val;
        }
        double mV = 0.0, mH = 0.0;
        for (int k = 0; k < NG; k++) { mV += gV[m][k]; mH += gH[m][k]; }
        mV /= NG; mH /= NG;
        for (int k = 0; k < NG; k++) { gV[m][k] -= mV; gH[m][k] -= mH; }
        double tV = 0.0, tH = 0.0;
        build_cdf(gV[m], cdfV[m], &tV);
        build_cdf(gH[m], cdfH[m], &tH);
        AV += tV; AH += tH;
    }
    double A = AV + AH;
    double d1 = 0.0, d2 = 0.0;
    for (int ix = 0; ix < P; ix++) {
        for (int iy = 0; iy < P; iy++) {
            double x0 = (ix + 0.5) / P, y0 = (iy + 0.5) / P;
            double x = x0, y = y0;
            for (int m = 0; m < M; m++) {
                y = wrap01(y + eval_pl(gV[m], x));
                double dv = fabs(sdist1(y, y0)); if (dv > d2) d2 = dv;
                x = wrap01(x + eval_pl(gH[m], y));
                double dh = fabs(sdist1(x, x0)); if (dh > d1) d1 = dh;
            }
        }
    }
    int Nx = (int)floor(1.0 / (4.0 * d1)), Ny = (int)floor(1.0 / (4.0 * d2));
    if (Nx < 4) Nx = 4;
    if (Ny < 4) Ny = 4;
    if (Nx > 128) Nx = 128;
    if (Ny > 128) Ny = 128;
    double hx = 1.0 / Nx, hy = 1.0 / Ny;
    double bar_x[128][128][MAXM], bar_y[128][128][MAXM];
    double aV_tile[128], aH_tile[128];
    for (int i = 0; i < Nx; i++) {
        double s = 0.0;
        for (int m = 0; m < M; m++) s += interval_int(cdfV[m], (i - 0.25) * hx, (i + 1.25) * hx);
        aV_tile[i] = s;
    }
    for (int j = 0; j < Ny; j++) {
        double s = 0.0;
        for (int m = 0; m < M; m++) s += interval_int(cdfH[m], (j - 0.25) * hy, (j + 1.25) * hy);
        aH_tile[j] = s;
    }
    for (int i = 0; i < Nx; i++) {
        for (int j = 0; j < Ny; j++) {
            double cx0 = i * hx, cy0 = j * hy;
            double cx = cx0, cy = cy0;
            for (int m = 0; m < M; m++) {
                cy = wrap01(cy + eval_pl(gV[m], cx));
                bar_y[i][j][m] = sdist1(cy, cy0);
                cx = wrap01(cx + eval_pl(gH[m], cy));
                bar_x[i][j][m] = sdist1(cx, cx0);
            }
        }
    }
    double rads[36];
    for (int k = 0; k < 36; k++) rads[k] = 0.5 * pow(0.68, (double)k);
    long h_all = 0, h_res_old = 0, h_res_pt = 0;
    for (int ix = 0; ix < P; ix++) {
        double x0 = (ix + 0.5) / P;
        int ti = (int)floor(x0 * Nx); if (ti >= Nx) ti = Nx - 1;
        for (int iy = 0; iy < P; iy++) {
            double y0 = (iy + 0.5) / P;
            int tj = (int)floor(y0 * Ny); if (tj >= Ny) tj = Ny - 1;
            double xs[MAXM], ys[MAXM];
            double x = x0, y = y0;
            double V1 = 0.0, V2 = 0.0, delV = 0.0, delH = 0.0;
            for (int m = 0; m < M; m++) {
                xs[m] = x;
                y = wrap01(y + eval_pl(gV[m], x));
                double dv = fabs(sdist1(y, y0)); if (dv > V2) V2 = dv;
                double rv = fabs(sdist1(y, wrap01(y0 + bar_y[ti][tj][m]))); if (rv > delV) delV = rv;
                ys[m] = y;
                x = wrap01(x + eval_pl(gH[m], y));
                double dh = fabs(sdist1(x, x0)); if (dh > V1) V1 = dh;
                double rh = fabs(sdist1(x, wrap01(x0 + bar_x[ti][tj][m]))); if (rh > delH) delH = rh;
            }
            int ok_all = 0, ok_old = 0, ok_pt = 0;
            for (int kr = 0; kr < 36; kr++) {
                double r = rads[kr];
                double GH = 0.0;
                for (int m = 0; m < M; m++) GH += ball_int(cdfH[m], ys[m], r);
                double D = fmin(0.5, 2.0 * GH);
                if (D < 1e-12) continue;
                double GV = 0.0;
                for (int m = 0; m < M; m++) GV += ball_int(cdfV[m], xs[m], D);
                if (2.0 * GV >= r - 1e-12) {
                    ok_all = 1;
                    int is_ld = (V2 <= r + 1e-12 || V1 <= D + 1e-12);
                    if (is_ld || r >= aV_tile[ti] - 1e-12 || D >= aH_tile[tj] - 1e-12) ok_old = 1;
                    if (is_ld || r >= delV - 1e-12 || D >= delH - 1e-12) ok_pt = 1;
                }
            }
            if (ok_all) {
                h_all++;
                if (!ok_old) h_res_old++;
                if (!ok_pt) h_res_pt++;
            }
        }
    }
    double inv = 1.0 / ((double)P * P);
    printf("  DenseNestedTimeSep (A=%.4f, N=%dx%d): all=%.5f | res(aV/aH)=%.5f | res(pointwise delta)=%.5f | all/(AV*AH)=%.2f\n",
           A, Nx, Ny, h_all * inv, h_res_old * inv, h_res_pt * inv, (h_all * inv) / (AV * AH));
    if (h_res_pt > h_res_old || h_res_pt * inv > 2304.0 * AV * AH) pass = 0;
    printf("  Test 3 (Pointwise Tile-Relative Upgrade): %s\n", pass ? "PASS" : "FAIL");
}

/* =====================================================================
 * TEST 4: Full Smooth sweeping-parallel-bands.tex (B=4, J=2, 2196 steps)
 *         under Signed Tube-End Trigger gamma_omega^end!
 * ===================================================================== */
static double smooth_bump(double t) {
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

typedef struct {
    double cx, cy, hx, hy, T_rot, sgn, alpha, beta;
    int p;
} TurnOp;

typedef struct {
    int type;
    double label;
    int suborder;
    double sh_a, sh_b, sh_amp, sh_eps;
    TurnOp turn;
} MapStep;

static int cmp_steps(const void *pa, const void *pb) {
    const MapStep *a = (const MapStep *)pa, *b = (const MapStep *)pb;
    if (a->label < b->label - 1e-12) return -1;
    if (a->label > b->label + 1e-12) return 1;
    return a->suborder - b->suborder;
}

static double unit_ball_area_2p(int p) {
    int Q = 2000;
    double acc = 0.0;
    for (int i = 0; i < Q; i++) {
        double x = (i + 0.5) / Q;
        acc += pow(1.0 - pow(x, 2.0 * p), 1.0 / (2.0 * p));
    }
    return 4.0 * acc / Q;
}

static void eval_turn_v(const TurnOp *op, double x, double y, double *vx, double *vy, double *tr_out) {
    double zx = sdist1(x, op->cx) / op->hx, zy = sdist1(y, op->cy) / op->hy;
    int p = op->p;
    double ax = fabs(zx), ay = fabs(zy);
    if (ax >= 1.0 || ay >= 1.0) { *vx = *vy = 0.0; if (tr_out) *tr_out = 0.0; return; }
    double xp = pow(ax, 2.0 * p), yp = pow(ay, 2.0 * p), S = xp + yp;
    if (S < 1e-30) { *vx = *vy = 0.0; if (tr_out) *tr_out = 0.0; return; }
    double norm2p = pow(S, 1.0 / (2.0 * p));
    double H = 0.5 * norm2p * norm2p, chip = 0.0;
    double chi = eval_chi(H, op->alpha, op->beta, &chip);
    if (chi == 0.0 && chip == 0.0) { *vx = *vy = 0.0; if (tr_out) *tr_out = 0.0; return; }
    double sx = (zx >= 0.0) ? 1.0 : -1.0, sy = (zy >= 0.0) ? 1.0 : -1.0;
    double c_pow = pow(S, 1.0 / p - 1.0);
    double Hx = c_pow * sx * pow(ax, 2.0 * p - 1.0), Hy = c_pow * sy * pow(ay, 2.0 * p - 1.0);
    double fac = op->sgn * op->T_rot;
    *vx = op->hx * fac * chi * (-Hy);
    *vy = op->hy * fac * chi * Hx;
    if (tr_out) {
        double c2 = (1.0 / p - 1.0) * pow(S, 1.0 / p - 2.0) * (2.0 * p);
        double Hxx = c2 * pow(ax, 4.0 * p - 2.0) + c_pow * (2.0 * p - 1.0) * ((ax > 1e-15) ? pow(ax, 2.0 * p - 2.0) : 0.0);
        double Hyy = c2 * pow(ay, 4.0 * p - 2.0) + c_pow * (2.0 * p - 1.0) * ((ay > 1e-15) ? pow(ay, 2.0 * p - 2.0) : 0.0);
        double Hxy = c2 * sx * sy * pow(ax, 2.0 * p - 1.0) * pow(ay, 2.0 * p - 1.0);
        double d11 = fac * (-chip * Hx * Hy - chi * Hxy);
        double d12 = (op->hx / op->hy) * fac * (-chip * Hy * Hy - chi * Hyy);
        double d21 = (op->hy / op->hx) * fac * (chip * Hx * Hx + chi * Hxx);
        double d22 = fac * (chip * Hy * Hx + chi * Hxy);
        double spd = hypot(*vx, *vy);
        if (spd > 1e-14) {
            double axa = (*vx) * d11 + (*vy) * d12, aya = (*vx) * d21 + (*vy) * d22;
            *tr_out = fabs(axa * (-(*vy) / spd) + aya * ((*vx) / spd)) / spd;
        } else {
            *tr_out = 0.0;
        }
    }
}

static double eval_shear_v(const MapStep *ms, double x) {
    double len = wrap01(ms->sh_b - ms->sh_a), pos = wrap01(x - ms->sh_a), eps = ms->sh_eps;
    double val = 0.0;
    if (pos < eps) val = smooth_bump(pos / eps);
    else if (pos < len - eps) val = 1.0;
    else if (pos < len) val = smooth_bump((len - pos) / eps);
    return ms->sh_amp * val;
}

static void add_turn(MapStep *steps, int *cnt, double label, int sub,
                     double cx, double cy, double hx, double hy, double T_rot, double sgn, int p) {
    MapStep ms;
    ms.type = 1; ms.label = label; ms.suborder = sub;
    ms.sh_a = ms.sh_b = ms.sh_amp = ms.sh_eps = 0.0;
    ms.turn.cx = wrap01(cx); ms.turn.cy = wrap01(cy);
    ms.turn.hx = hx; ms.turn.hy = hy;
    ms.turn.T_rot = T_rot; ms.turn.sgn = sgn; ms.turn.p = p;
    ms.turn.alpha = 0.03; ms.turn.beta = 0.47;
    steps[(*cnt)++] = ms;
}

static void test_spb_signed(void) {
    printf("=== TEST 4: Full sweeping-parallel-bands.tex (B=4, J=2, 2196 steps) under Signed (H-COUPLE-END) ===\n");
    int pass = 1;
    int B = 4, J = 2;
    double h = 1.0 / (B * B), tau = h / 4.0;
    int ps[2] = {4, 16};
    int NOM = 8;
    double omx[8], omy[8];
    for (int a = 0; a < NOM; a++) { omx[a] = cos(M_PI * a / NOM); omy[a] = sin(M_PI * a / NOM); }

    for (int ip = 0; ip < 2; ip++) {
        int p = ps[ip];
        double G = unit_ball_area_2p(p);
        MapStep *steps = (MapStep *)malloc(sizeof(MapStep) * 4000);
        int cnt = 0;
        int n_shears = (int)round(1.0 / tau);
        for (int k = 0; k < n_shears; k++) {
            MapStep ms;
            ms.type = 0; ms.label = (k + 0.5) * tau; ms.suborder = 0;
            ms.sh_a = ms.label; ms.sh_b = 1.0 - 1e-9; ms.sh_amp = B * tau; ms.sh_eps = 0.1 * tau;
            steps[cnt++] = ms;
        }
        for (int j = 1; j <= J; j++) {
            double ell = h * pow((double)B, (double)(j - 1));
            int ncols = (int)round(1.0 / ell);
            for (int c = 1; c <= ncols; c++) {
                double e = c * ell, t1 = e + 0.25 * ell, t2 = e + 0.75 * ell;
                int sub = 1;
                for (int r = 0; r < ncols; r++) {
                    double cy = (r + 0.5) * ell;
                    double sgn = (fmod(cy, B * ell) < 0.5 * B * ell) ? -1.0 : 1.0;
                    add_turn(steps, &cnt, t1, sub++, e - 0.5 * ell, cy, 0.5 * ell, 0.5 * ell, 0.5 * G, sgn, p);
                }
                if (e <= 1.0 - 2.0 * ell + 1e-12) {
                    for (int pe = 0; pe < 2; pe++) {
                        double lab = (pe == 0) ? t1 : t2;
                        int s0 = (pe == 0) ? sub : 1;
                        for (int r = 0; r < ncols; r++) {
                            double cy = (r + 0.5) * ell;
                            add_turn(steps, &cnt, lab, s0++, e + 0.5 * ell, cy, ell, 0.5 * ell, G, 1.0, p);
                            add_turn(steps, &cnt, lab, s0++, e - 0.25 * ell, cy, 0.25 * ell, 0.5 * ell, G, 1.0, p);
                            add_turn(steps, &cnt, lab, s0++, e + 0.5 * ell, cy, 0.5 * ell, 0.5 * ell, G, 1.0, p);
                            add_turn(steps, &cnt, lab, s0++, e + 1.25 * ell, cy, 0.25 * ell, 0.5 * ell, G, 1.0, p);
                        }
                    }
                } else {
                    MapStep ms;
                    ms.type = 0; ms.label = t1; ms.suborder = sub++;
                    ms.sh_a = e - 0.5 * ell; ms.sh_b = e; ms.sh_amp = 0.5 * B * ell; ms.sh_eps = 0.05 * ell;
                    steps[cnt++] = ms;
                }
            }
        }
        qsort(steps, (size_t)cnt, sizeof(MapStep), cmp_steps);

        int NP = 96;
        double sum_turn = 0.0, sum_end = 0.0;
        int max_end = 0;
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
            double vx = wrap01(ux + r0 * cos(ang)), vy = wrap01(uy + r0 * sin(ang));
            double r_cur = r0, turn_acc = 0.0, gam_acc[8];
            int alive[8];
            for (int a = 0; a < NOM; a++) { gam_acc[a] = 0.0; alive[a] = 1; }
            int m_turn = 0, m_end = 0, m_cap = 0;

            for (int si = cnt - 1; si >= 0; si--) {
                const MapStep *ms = &steps[si];
                if (ms->type == 0) {
                    double du = -eval_shear_v(ms, ux), dv = -eval_shear_v(ms, vx);
                    for (int sub = 0; sub < 4; sub++) {
                        uy = wrap01(uy + 0.25 * du); vy = wrap01(vy + 0.25 * dv);
                        double dx = sdist1(vx, ux), dy = sdist1(vy, uy), dist = hypot(dx, dy);
                        if (dist >= 0.125) { m_cap = 1; break; }
                        int any_a = 0;
                        for (int a = 0; a < NOM; a++) {
                            if (!alive[a]) continue;
                            double dpar = dx * omx[a] + dy * omy[a], dperp = -dx * omy[a] + dy * omx[a];
                            if (fabs(dperp) >= 2.0 * r_cur) { alive[a] = 0; continue; }
                            double pr = phi_ramp(fabs(dpar) / r_cur);
                            if (pr > 0.0 && fabs(omx[a] * omy[a]) > 1e-9) {
                                /* Signed tube-end average of (b(q_v) - b(q_u)).omega */
                                double sdiff = 0.0;
                                for (int q1 = 0; q1 < 3; q1++) {
                                    double eta = -0.25 * r_cur + 0.5 * r_cur * (q1 + 0.5) / 3.0;
                                    for (int q2 = 0; q2 < 3; q2++) {
                                        double sig = -0.25 * r_cur + 0.5 * r_cur * (q2 + 0.5) / 3.0;
                                        double qux = wrap01(ux + eta * omx[a] - sig * omy[a]);
                                        double qvx = wrap01(qux + dpar * omx[a]);
                                        double bdiff = (-eval_shear_v(ms, qvx)) - (-eval_shear_v(ms, qux));
                                        sdiff += bdiff * omy[a];
                                    }
                                }
                                double g_end = fabs(sdiff / 9.0) / (fabs(dpar) + 0.5 * r_cur);
                                gam_acc[a] += pr * g_end * 0.25;
                                if (gam_acc[a] >= 1.0) { alive[a] = 0; continue; }
                            }
                            any_a = 1;
                        }
                        if (!any_a) {
                            m_end++; r_cur = fmax(1e-5, dist); turn_acc = 0.0;
                            for (int a = 0; a < NOM; a++) { gam_acc[a] = 0.0; alive[a] = 1; }
                        }
                    }
                    if (m_cap) break;
                } else {
                    double dux = fabs(sdist1(ux, ms->turn.cx)), duy = fabs(sdist1(uy, ms->turn.cy));
                    double dvx = fabs(sdist1(vx, ms->turn.cx)), dvy = fabs(sdist1(vy, ms->turn.cy));
                    double marg = 0.15 + fmax(ms->turn.hx, ms->turn.hy);
                    if ((dux > marg && dvx > marg) || (duy > marg && dvy > marg)) continue;
                    int uin = (dux < ms->turn.hx && duy < ms->turn.hy);
                    int vin = (dvx < ms->turn.hx && dvy < ms->turn.hy);
                    int nsub = (uin || vin) ? 40 : 4;
                    double dt = 1.0 / nsub;
                    TurnOp rev = ms->turn; rev.sgn = -rev.sgn;
                    for (int sub = 0; sub < nsub; sub++) {
                        double u1, u2, v1, v2, tru, trv;
                        eval_turn_v(&rev, ux, uy, &u1, &u2, &tru);
                        eval_turn_v(&rev, vx, vy, &v1, &v2, &trv);
                        double umx = wrap01(ux + 0.5 * dt * u1), umy = wrap01(uy + 0.5 * dt * u2);
                        double vmx = wrap01(vx + 0.5 * dt * v1), vmy = wrap01(vy + 0.5 * dt * v2);
                        eval_turn_v(&rev, umx, umy, &u1, &u2, &tru);
                        eval_turn_v(&rev, vmx, vmy, &v1, &v2, &trv);
                        ux = wrap01(ux + dt * u1); uy = wrap01(uy + dt * u2);
                        vx = wrap01(vx + dt * v1); vy = wrap01(vy + dt * v2);
                        double dx = sdist1(vx, ux), dy = sdist1(vy, uy), dist = hypot(dx, dy);
                        if (dist >= 0.125) { m_cap = 1; break; }
                        turn_acc += (tru + trv) * dt;
                        if (turn_acc >= 0.1) {
                            m_turn++; r_cur = fmax(1e-5, dist); turn_acc = 0.0;
                            for (int a = 0; a < NOM; a++) { gam_acc[a] = 0.0; alive[a] = 1; }
                            continue;
                        }
                        int any_a = 0;
                        for (int a = 0; a < NOM; a++) {
                            if (!alive[a]) continue;
                            double dpar = dx * omx[a] + dy * omy[a], dperp = -dx * omy[a] + dy * omx[a];
                            if (fabs(dperp) >= 2.0 * r_cur) { alive[a] = 0; continue; }
                            double pr = phi_ramp(fabs(dpar) / r_cur);
                            if (pr > 0.0) {
                                double sdiff = 0.0;
                                for (int q1 = 0; q1 < 3; q1++) {
                                    double eta = -0.25 * r_cur + 0.5 * r_cur * (q1 + 0.5) / 3.0;
                                    for (int q2 = 0; q2 < 3; q2++) {
                                        double sig = -0.25 * r_cur + 0.5 * r_cur * (q2 + 0.5) / 3.0;
                                        double qux = wrap01(ux + eta * omx[a] - sig * omy[a]);
                                        double quy = wrap01(uy + eta * omy[a] + sig * omx[a]);
                                        double qvx = wrap01(qux + dpar * omx[a]);
                                        double qvy = wrap01(quy + dpar * omy[a]);
                                        double bu1, bu2, bv1, bv2;
                                        eval_turn_v(&rev, qux, quy, &bu1, &bu2, NULL);
                                        eval_turn_v(&rev, qvx, qvy, &bv1, &bv2, NULL);
                                        sdiff += (bv1 - bu1) * omx[a] + (bv2 - bu2) * omy[a];
                                    }
                                }
                                double g_end = fabs(sdiff / 9.0) / (fabs(dpar) + 0.5 * r_cur);
                                gam_acc[a] += pr * g_end * dt;
                                if (gam_acc[a] >= 1.0) { alive[a] = 0; continue; }
                            }
                            any_a = 1;
                        }
                        if (!any_a) {
                            m_end++; r_cur = fmax(1e-5, dist); turn_acc = 0.0;
                            for (int a = 0; a < NOM; a++) { gam_acc[a] = 0.0; alive[a] = 1; }
                        }
                    }
                    if (m_cap) break;
                }
            }
            sum_turn += m_turn; sum_end += m_end;
            if (m_end > max_end) max_end = m_end;
        }
        printf("  B=%d J=%d p=%2d (steps=%d): avg m_turn=%.2f | avg m_trans+tube^end=%.4f | max_end=%d\n",
               B, J, p, cnt, sum_turn / NP, sum_end / NP, max_end);
        if (sum_end / NP > 0.25) pass = 0;
        free(steps);
    }
    printf("  Test 4 (Full sweeping-parallel-bands.tex under Signed (H-COUPLE-END)): %s\n", pass ? "PASS" : "FAIL");
}

int main(void) {
    test_moving_ribbon_counterexample();
    test_trotter_saddle_signed();
    test_pointwise_tile_upgrade();
    test_spb_signed();
    return 0;
}
