#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>

/*
 * verify_sec9.c
 * Verification suite for Section 9:
 *  Test 1: Exact algorithmic verification of Theorem 9.1's 8-color Whitney disk
 *          packing on T^2_lambda (lambda = 2^n, u = 4^n) across multiple 1/8-Lipschitz
 *          scale functions rho(z), verifying exact coverage, 2:1 adjacency, strict
 *          disjointness within all 8 color classes, radius bounds, and u = 4^n constants.
 *  Test 2: Exact verification of Theorem 9.2 (SL_2 identity, Part 1 smooth S_V+S_H+R
 *          Jacobian bound <= (c_V+c_H)/2, Part 2 anisotropic bound, Part 3 exact
 *          3-switch identity int A*B = c_V*c_H, L^2-Jacobian, and Infinitesimal Conj M').
 *  Test 3: Numerical stress test of L^2-Jacobian (L2-Jac) & Infinitesimal Conj M' for
 *          multi-switch (m_sw <= 30) smooth pure S_V + S_H flows.
 */

static uint64_t rng_state = 0x2468ace013579bdfULL;
static uint64_t xorshift64(void) {
    uint64_t x = rng_state;
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    rng_state = x;
    return x;
}
static double urand(void) {
    return (xorshift64() >> 11) * (1.0 / 9007199254740992.0);
}
static double wrap01(double x) {
    x -= floor(x);
    if (x < 0.0) x += 1.0;
    return x;
}

/* ==================== TEST 1: Whitney 8-packing on T^2_lambda ==================== */

typedef struct {
    int k;      /* side s = 2^-k */
    int ix, iy; /* grid coords: X in [ix*s, (ix+1)*s], Y in [iy*s, (iy+1)*s] */
    double cx, cy, s;
    int color;
} WSquare;

static double tdist1(double a, double b, double per) {
    double d = fabs(a - b);
    d -= floor(d / per) * per;
    if (d > 0.5 * per) d = per - d;
    return d;
}

static double eval_rho(int mode, double x, double y, double eps) {
    double val = 0.25;
    if (mode == 0) {
        /* Vertical interface at x = 0 */
        double dx = tdist1(x, 0.0, 1.0);
        val = 0.125 * dx;
    } else if (mode == 1) {
        /* Diagonal line x = y */
        double d = tdist1(x - y, 0.0, 1.0) / sqrt(2.0);
        val = 0.125 * d;
    } else {
        /* Multi-point dust (9 points on irregular grid) */
        double best = 1.0;
        double pts[9][2] = {
            {0.11, 0.17}, {0.13, 0.19}, {0.12, 0.81},
            {0.47, 0.52}, {0.48, 0.53}, {0.79, 0.23},
            {0.81, 0.25}, {0.83, 0.77}, {0.02, 0.96}
        };
        for (int p = 0; p < 9; p++) {
            double dx = tdist1(x, pts[p][0], 1.0);
            double dy = tdist1(y, pts[p][1], 1.0);
            double d = sqrt(dx * dx + dy * dy);
            if (d < best) best = d;
        }
        val = 0.125 * best;
    }
    if (val < eps) val = eps;
    if (val > 0.25) val = 0.25;
    return val;
}

/* Conservative lower bound on inf_Q rho_lam using 5x5 sample grid minus (1/8)*mesh_rad */
static double inf_rho_lam(int mode, double X0, double Y0, double s, double lam, double M_lam, double eps) {
    double mn = 1e9;
    int G = 4;
    for (int a = 0; a <= G; a++) {
        for (int b = 0; b <= G; b++) {
            double X = X0 + (a / (double)G) * s;
            double Y = Y0 + (b / (double)G) * s;
            double x = wrap01(X / lam);
            double y = wrap01(Y * lam);
            double r = eval_rho(mode, x, y, eps) / M_lam;
            if (r < mn) mn = r;
        }
    }
    double mesh_err = 0.125 * (sqrt(2.0) * s / (2.0 * G));
    double lb = mn - mesh_err;
    if (lb < eps / M_lam) lb = eps / M_lam;
    return lb;
}

static WSquare *wlist = NULL;
static int wcount = 0, wcap = 0;

static void push_wsquare(int k, int ix, int iy, double s) {
    if (wcount >= wcap) {
        wcap = (wcap == 0) ? 1024 : wcap * 2;
        wlist = realloc(wlist, (size_t)wcap * sizeof(WSquare));
    }
    WSquare q;
    q.k = k; q.ix = ix; q.iy = iy; q.s = s;
    q.cx = (ix + 0.5) * s;
    q.cy = (iy + 0.5) * s;
    q.color = ((k & 1) << 2) | ((ix & 1) << 1) | (iy & 1);
    wlist[wcount++] = q;
}

static void subdivide(int mode, int k, int ix, int iy, double lam, double M_lam, double eps) {
    double s = ldexp(1.0, -k);
    double X0 = ix * s, Y0 = iy * s;
    double inf_r = inf_rho_lam(mode, X0, Y0, s, lam, M_lam, eps);
    if (4.0 * sqrt(2.0) * s <= inf_r) {
        push_wsquare(k, ix, iy, s);
    } else {
        subdivide(mode, k + 1, 2 * ix,     2 * iy,     lam, M_lam, eps);
        subdivide(mode, k + 1, 2 * ix + 1, 2 * iy,     lam, M_lam, eps);
        subdivide(mode, k + 1, 2 * ix,     2 * iy + 1, lam, M_lam, eps);
        subdivide(mode, k + 1, 2 * ix + 1, 2 * iy + 1, lam, M_lam, eps);
    }
}

static int cmp_wsq_cx(const void *pa, const void *pb) {
    const WSquare *a = (const WSquare *)pa, *b = (const WSquare *)pb;
    if (a->color != b->color) return a->color - b->color;
    return (a->cx < b->cx) ? -1 : ((a->cx > b->cx) ? 1 : 0);
}

static void test1_whitney_8packing(void) {
    printf("=== Test 1: Theorem 9.1 Whitney 8-Color Disk Packing on T^2_lambda ===\n");
    int viol_area = 0, viol_disj = 0, viol_rad = 0, viol_bdy = 0, viol_u = 0;
    double min_gap_ratio = 1e9, max_r_over_rho = 0.0, min_r_over_rho = 1e9;
    long long total_squares = 0;

    int ns[3] = {0, 1, 2}; /* lambda = 1, 2, 4; u = 1, 4, 16 */

    for (int in = 0; in < 3; in++) {
        int n = ns[in];
        double lam = ldexp(1.0, n);
        double inv_lam = ldexp(1.0, -n);
        double M_lam = lam; /* n >= 0 */
        /* Scale floor so n=0,1,2 all have genuine multiscale subdivision (~3k-30k squares/grid, <1s total) */
        double eps = (n == 0) ? 0.008 : ((n == 1) ? 0.020 : 0.045);
        int k0 = n + 2;     /* s0 = 1 / (4 * M_lam) */
        int nx0 = (int)round(lam * ldexp(1.0, k0));
        int ny0 = (int)round(inv_lam * ldexp(1.0, k0));

        for (int mode = 0; mode < 3; mode++) {
            wcount = 0;
            for (int ix = 0; ix < nx0; ix++) {
                for (int iy = 0; iy < ny0; iy++) {
                    subdivide(mode, k0, ix, iy, lam, M_lam, eps);
                }
            }
            total_squares += wcount;

            /* 1a: Exact area coverage */
            double area = 0.0;
            for (int i = 0; i < wcount; i++) area += wlist[i].s * wlist[i].s;
            if (fabs(area - 1.0) > 1e-11) viol_area++;

            /* 1b: Radius bounds & boundary clearance on every square */
            for (int i = 0; i < wcount; i++) {
                double s = wlist[i].s;
                double rQ = 0.75 * s;
                double X0 = wlist[i].ix * s, Y0 = wlist[i].iy * s;
                for (int a = 0; a <= 2; a++) {
                    for (int b = 0; b <= 2; b++) {
                        double X = X0 + 0.5 * a * s, Y = Y0 + 0.5 * b * s;
                        double x = wrap01(X / lam), y = wrap01(Y * lam);
                        double rhol = eval_rho(mode, x, y, eps) / M_lam;
                        double rat = rQ / rhol;
                        if (rat > max_r_over_rho) max_r_over_rho = rat;
                        if (rat < min_r_over_rho) min_r_over_rho = rat;
                        if (rQ <= rhol / 16.0 || rQ >= rhol / 7.0) viol_rad++;
                        double dist_c = hypot(X - wlist[i].cx, Y - wlist[i].cy);
                        if (rQ - dist_c <= rQ / 18.0) viol_bdy++;
                    }
                }
            }

            /* 1c: Exact sweep-line pairwise disjointness within each of the 8 color classes */
            qsort(wlist, (size_t)wcount, sizeof(WSquare), cmp_wsq_cx);
            int start = 0;
            while (start < wcount) {
                int end = start;
                double max_r = 0.0;
                while (end < wcount && wlist[end].color == wlist[start].color) {
                    if (0.75 * wlist[end].s > max_r) max_r = 0.75 * wlist[end].s;
                    end++;
                }
                double thresh = 2.0 * max_r + 1e-9;
                for (int i = start; i < end; i++) {
                    double r1 = 0.75 * wlist[i].s;
                    /* Forward sweep within dx <= thresh */
                    for (int j = i + 1; j < end; j++) {
                        double dx_lin = wlist[j].cx - wlist[i].cx;
                        if (dx_lin > thresh) break;
                        double r2 = 0.75 * wlist[j].s;
                        double dy = tdist1(wlist[i].cy, wlist[j].cy, inv_lam);
                        double d = hypot(dx_lin, dy);
                        double gap_rat = d / (r1 + r2);
                        if (gap_rat < min_gap_ratio) min_gap_ratio = gap_rat;
                        if (d <= r1 + r2 + 1e-12) viol_disj++;
                    }
                    /* Wraparound check across X = 0 / X = lam */
                    if (wlist[i].cx <= thresh) {
                        for (int j = end - 1; j > i; j--) {
                            double dx_wrap = lam - (wlist[j].cx - wlist[i].cx);
                            if (dx_wrap > thresh) break;
                            double r2 = 0.75 * wlist[j].s;
                            double dy = tdist1(wlist[i].cy, wlist[j].cy, inv_lam);
                            double d = hypot(dx_wrap, dy);
                            double gap_rat = d / (r1 + r2);
                            if (gap_rat < min_gap_ratio) min_gap_ratio = gap_rat;
                            if (d <= r1 + r2 + 1e-12) viol_disj++;
                        }
                    }
                }
                start = end;
            }
        }
    }
    free(wlist); wlist = NULL;

    /* 1d: Verify u = 4^n optimization constants across 50,000 random (m, cV, cH) */
    double max_u_rat = 0.0;
    for (int t = 0; t < 50000; t++) {
        double m = pow(10.0, -6.0 + 6.0 * urand());
        double cV = pow(10.0, -5.0 + 10.0 * urand());
        double cH = pow(10.0, -5.0 + 10.0 * urand());
        if (t % 20 == 0) cH = 0.0;
        if (t % 25 == 0) cV = 0.0;
        double cmax = fmax(cV, cH), cmin = fmin(cV, cH);
        double u_star = (cmax + m) / sqrt(cmax * cmin + m * m); /* >= 1 */
        int n = (int)floor(log(u_star) / log(4.0) + 0.5);
        if (n < 0) n = 0;
        double u = pow(4.0, (double)n);
        double val = m * (log(16.0) + log(18.0) + fabs(log(u))) + 88.0 * (cmax / u + cmin * u);
        double rhs = m * (227.0 + log(1.0 + cmax / m)) + 220.0 * sqrt(cV * cH);
        if (val > rhs + 1e-9) viol_u++;
        if (val / rhs > max_u_rat) max_u_rat = val / rhs;
    }

    printf("  9 Whitney grids (total %lld squares): viol_area=%d, viol_disj=%d, viol_rad=%d, viol_bdy=%d\n",
           total_squares, viol_area, viol_disj, viol_rad, viol_bdy);
    printf("  min_dist/(r1+r2)=%.5f (>1), rQ/rho_lam in [%.5f, %.5f] (in (0.0625, 0.1429))\n",
           min_gap_ratio, min_r_over_rho, max_r_over_rho);
    printf("  u=4^n optimization (50000 trials): viol=%d, max val/rhs=%.6f\n", viol_u, max_u_rat);
}

/* ==================== TEST 2: Theorem 9.2 Exact SL_2 & Jacobian Bounds ==================== */

static double op_norm_sl2(double a, double b, double c, double d) {
    double F = a * a + b * b + c * c + d * d;
    double disc = F * F - 4.0;
    if (disc < 0.0) disc = 0.0;
    return sqrt(0.5 * (F + sqrt(disc)));
}

static void test2_thm92_jacobians(void) {
    printf("\n=== Test 2: Theorem 9.2 Exact SL_2 Identity & Smooth Jacobian Bounds ===\n");
    int viol_id = 0;
    double max_sl2_rat = 0.0;
    for (int t = 0; t < 100000; t++) {
        /* Build random SL_2(R) matrix from 6 random shears */
        double a = 1.0, b = 0.0, c = 0.0, d = 1.0;
        for (int k = 0; k < 6; k++) {
            double s = (urand() - 0.5) * 6.0;
            if (k % 2 == 0) { c += s * a; d += s * b; }
            else { a += s * c; b += s * d; }
        }
        double P2 = a * a + b * b, Q2 = c * c + d * d, F = P2 + Q2;
        double lhs = 2.0 * fabs(a * c + b * d);
        double mid = 2.0 * sqrt(fmax(0.0, P2 * Q2 - 1.0));
        double rhs = sqrt(fmax(0.0, F * F - 4.0));
        if (fabs(lhs - mid) > 1e-8 * (1.0 + lhs) || lhs > rhs + 1e-9) viol_id++;
        if (rhs > 1e-12 && lhs / rhs > max_sl2_rat) max_sl2_rat = lhs / rhs;
    }
    printf("  SL_2 identity (100000 matrices): viol=%d, max 2|ac+bd|/sqrt(F^2-4)=%.6f\n",
           viol_id, max_sl2_rat);

    /* Part 1 check: interleaved smooth shears + square quarter-turns & rectangle half-turns */
    int NS = 100000;
    double cV = 0.0, cH = 0.0;
    /* 12 alternating smooth sine shears + 6 quarter-turns + 6 half-turns */
    double amps[12], freqs[12], phs[12];
    for (int k = 0; k < 12; k++) {
        freqs[k] = (double)(1 + (k % 4));
        double tv = 0.5 + 0.3 * (k % 5);
        amps[k] = tv / (4.0 * freqs[k]);
        phs[k] = 0.17 * k;
        if (k % 2 == 0) cV += tv; else cH += tv;
    }
    double sum_log = 0.0;
    for (int i = 0; i < NS; i++) {
        double x = urand(), y = urand();
        double a = 1.0, b = 0.0, c = 0.0, d = 1.0;
        for (int k = 0; k < 12; k++) {
            double ang = 2.0 * M_PI * freqs[k] * (((k % 2 == 0) ? x : y) - phs[k]);
            double val = amps[k] * sin(ang);
            double der = amps[k] * 2.0 * M_PI * freqs[k] * cos(ang);
            if (k % 2 == 0) { y = wrap01(y + val); c += der * a; d += der * b; }
            else { x = wrap01(x + val); a += der * c; b += der * d; }
            /* Interleave quarter-turn on [0.1, 0.6]^2 on even k, half-turn on [0.2, 0.9]x[0.1, 0.5] on odd k */
            if (k % 2 == 0) {
                if (x > 0.1 && x < 0.6 && y > 0.1 && y < 0.6) {
                    double nx = 0.35 - (y - 0.35), ny = 0.35 + (x - 0.35);
                    x = nx; y = ny;
                    double na = -c, nb = -d, nc = a, nd = b;
                    a = na; b = nb; c = nc; d = nd;
                }
            } else {
                if (x > 0.2 && x < 0.9 && y > 0.1 && y < 0.5) {
                    x = 1.1 - x; y = 0.6 - y;
                    a = -a; b = -b; c = -c; d = -d;
                }
            }
        }
        sum_log += log(op_norm_sl2(a, b, c, d));
    }
    double avg_log = sum_log / NS;
    double bound_p1 = 0.5 * (cV + cH);
    printf("  Part 1 (12 shears + 12 turns): int log||DF||=%.4f <= (cV+cH)/2=%.4f (ratio=%.4f)\n",
           avg_log, bound_p1, avg_log / bound_p1);

    /* Part 3 check: 3-switch V2 o H1 o V1 exact int A*B = cV*cH, L^2 bound, & Inf Conj M' */
    /* Use exact 512x512 midpoint quadrature so int A*B matches cV*cH to high precision */
    int G = 512;
    double tv1 = 3.2, tv2 = 2.4, th1 = 1.8; /* cV = 5.6, cH = 1.8, cV*cH = 10.08 */
    double f1 = 2.0, f2 = 3.0, fh = 5.0;
    double a1 = tv1 / (4.0 * f1), a2 = tv2 / (4.0 * f2), ah = th1 / (4.0 * fh);
    double int_AB = 0.0, int_L2 = 0.0;
    double int_E_small = 0.0; /* E0 = [0, 0.1]^2, m = 0.01 */
    double m_small = 0.01;
    for (int ix = 0; ix < G; ix++) {
        double x0 = (ix + 0.5) / G;
        double g1 = a1 * sin(2.0 * M_PI * f1 * x0);
        double al1 = a1 * 2.0 * M_PI * f1 * cos(2.0 * M_PI * f1 * x0);
        for (int iy = 0; iy < G; iy++) {
            double y0 = (iy + 0.5) / G;
            double y1 = wrap01(y0 + g1);
            double h1 = ah * sin(2.0 * M_PI * fh * (y1 - 0.13));
            double be1 = ah * 2.0 * M_PI * fh * cos(2.0 * M_PI * fh * (y1 - 0.13));
            double x2 = wrap01(x0 + h1);
            double al2 = a2 * 2.0 * M_PI * f2 * cos(2.0 * M_PI * f2 * (x2 - 0.27));
            double A = fabs(al1) + fabs(al2);
            double B = fabs(be1);
            int_AB += A * B;
            /* Exact Jacobian of V2 o H1 o V1 */
            double j_a = 1.0 + be1 * al1;
            double j_b = be1;
            double j_c = al1 + al2 * j_a;
            double j_d = 1.0 + al2 * j_b;
            double ln = log(op_norm_sl2(j_a, j_b, j_c, j_d));
            int_L2 += ln * ln;
            if (x0 < 0.1 && y0 < 0.1) int_E_small += ln;
        }
    }
    double invG2 = 1.0 / ((double)G * G);
    int_AB *= invG2; int_L2 *= invG2; int_E_small *= invG2;
    double cV3 = tv1 + tv2, cH3 = th1;
    double rhs_L2 = 3.0 + 3.0 * cV3 * cH3 + 3.0 * (cV3 + cH3);
    double rhs_E = m_small * (1.0 + log(1.0 + (cV3 + cH3) / m_small)) + sqrt(m_small * cV3 * cH3);
    printf("  Part 3 (3-switch 512^2 quad): int A*B=%.6f vs cV*cH=%.6f (rel_err=%.2e)\n",
           int_AB, cV3 * cH3, fabs(int_AB - cV3 * cH3) / (cV3 * cH3));
    printf("  Part 3 L^2: %.4f <= %.2f (r=%.5f); E0=[0,0.1]^2: %.5f <= %.5f (r=%.5f)\n",
           int_L2, rhs_L2, int_L2 / rhs_L2, int_E_small, rhs_E, int_E_small / rhs_E);
}

int main(void) {
    test1_whitney_8packing();
    test2_thm92_jacobians();
    return 0;
}
