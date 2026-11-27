#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
#include <string.h>

static inline double wrap_unit(double x) {
    x = fmod(x, 1.0);
    if (x < 0.0) x += 1.0;
    return x;
}

static inline double dist_1d(double a, double b) {
    double d = fabs(a - b);
    if (d > 0.5) d = 1.0 - d;
    return d;
}

static inline double dist_inf(double x1, double y1, double x2, double y2) {
    double dx = dist_1d(x1, x2);
    double dy = dist_1d(y1, y2);
    return dx > dy ? dx : dy;
}

static inline double dist_euc(double x1, double y1, double x2, double y2) {
    double dx = dist_1d(x1, x2);
    double dy = dist_1d(y1, y2);
    return sqrt(dx * dx + dy * dy);
}

static uint64_t rng_state = 0x123456789abcdef0ULL;
static inline uint64_t xorshift64(void) {
    uint64_t x = rng_state;
    x ^= x >> 12;
    x ^= x << 25;
    x ^= x >> 27;
    rng_state = x;
    return x * 2685821657736338717ULL;
}
static inline double rand_u01(void) {
    return (xorshift64() >> 11) * (1.0 / 9007199254740992.0);
}

/* =====================================================================
 * TEST 1: Pure S_V + S_H (m_sw = infinity) adversarial test of (Q0)
 * and Theorem 11.1 Part 2 pair-reset count m_bar = E[m_sh(u, v)] / A_S
 * ===================================================================== */

typedef struct {
    int dir;      /* 0 = vertical, 1 = horizontal */
    int type;     /* 0 = linear box, 1 = step bump, 2 = sawtooth, 3 = single step */
    double a, b;
    double amp;
    int period_n;
    double cost;
} ShearStep;

static inline double eval_shear(const ShearStep *s, double coord) {
    coord = wrap_unit(coord);
    if (s->type == 0) {
        double w = s->b - s->a;
        double rel = wrap_unit(coord - s->a);
        if (rel < w) {
            return s->amp * rel;
        } else {
            double h = s->amp * w;
            return h * (1.0 - (rel - w) / (1.0 - w));
        }
    } else if (s->type == 1) {
        double w = s->b - s->a;
        double rel = wrap_unit(coord - s->a);
        return (rel < w) ? s->amp : 0.0;
    } else if (s->type == 2) {
        double t = wrap_unit(coord * s->period_n);
        return (t < 0.5) ? (2.0 * s->amp * t) : (2.0 * s->amp * (1.0 - t));
    } else {
        double rel = wrap_unit(coord - s->a);
        return (rel < 0.5) ? s->amp : 0.0;
    }
}

static void run_sv_sh_family(const char *name, const ShearStep *steps, int nsteps,
                             double eps, int n_pairs, int pair_mode) {
    double total_cost = 0.0;
    for (int i = 0; i < nsteps; i++) total_cost += steps[i].cost;

    double sum_log_stretch = 0.0;
    double sum_resets_2 = 0.0;
    double sum_resets_L = 0.0;
    double L = log(1.0 / eps);
    double max_stretch = 0.0;

    for (int p = 0; p < n_pairs; p++) {
        double ux, uy, vx, vy;
        if (pair_mode == 0) {
            ux = rand_u01();
            uy = rand_u01();
            int maxk = (int)(L / log(2.0));
            int k = (int)(xorshift64() % (uint64_t)(maxk + 1));
            double r = pow(2.0, -(double)k) * 0.25;
            if (r < eps) r = eps;
            double ang = rand_u01() * 2.0 * M_PI;
            vx = wrap_unit(ux + r * cos(ang));
            vy = wrap_unit(uy + r * sin(ang));
        } else if (pair_mode == 1) {
            ux = rand_u01();
            uy = rand_u01();
            vx = wrap_unit(ux + eps);
            vy = wrap_unit(uy + eps);
        } else {
            ux = rand_u01();
            uy = rand_u01();
            double d0 = fmin(dist_1d(ux, 0.0), dist_1d(uy, 0.0));
            if (d0 < eps) d0 = eps;
            if (d0 > 0.25) d0 = 0.25;
            vx = wrap_unit(ux + ((ux < 0.5) ? -2.0 * d0 : 2.0 * d0));
            vy = wrap_unit(uy + ((uy < 0.5) ? -2.0 * d0 : 2.0 * d0));
        }

        double d0_euc = fmax(dist_euc(ux, uy, vx, vy), eps);
        double d0_inf = fmax(dist_inf(ux, uy, vx, vy), eps);

        double r_cur_2 = d0_inf;
        double sup_dx_2 = dist_1d(ux, vx);
        double sup_dy_2 = dist_1d(uy, vy);
        int resets_2 = 0;

        double r_cur_L = d0_inf;
        double sup_dx_L = dist_1d(ux, vx);
        double sup_dy_L = dist_1d(uy, vy);
        int resets_L = 0;

        for (int s = 0; s < nsteps; s++) {
            const ShearStep *st = &steps[s];
            if (st->dir == 0) {
                uy = wrap_unit(uy + eval_shear(st, ux));
                vy = wrap_unit(vy + eval_shear(st, vx));
            } else {
                ux = wrap_unit(ux + eval_shear(st, uy));
                vx = wrap_unit(vx + eval_shear(st, vy));
            }
            double dx = dist_1d(ux, vx);
            double dy = dist_1d(uy, vy);
            if (dx > sup_dx_2) sup_dx_2 = dx;
            if (dy > sup_dy_2) sup_dy_2 = dy;
            if (sup_dx_2 >= 2.0 * r_cur_2 && sup_dy_2 >= 2.0 * r_cur_2) {
                resets_2++;
                r_cur_2 = fmax(fmax(dx, dy), eps);
                sup_dx_2 = dx;
                sup_dy_2 = dy;
            }
            if (dx > sup_dx_L) sup_dx_L = dx;
            if (dy > sup_dy_L) sup_dy_L = dy;
            if (sup_dx_L >= L * r_cur_L && sup_dy_L >= L * r_cur_L) {
                resets_L++;
                r_cur_L = fmax(fmax(dx, dy), eps);
                sup_dx_L = dx;
                sup_dy_L = dy;
            }
        }

        double d1_euc = fmax(dist_euc(ux, uy, vx, vy), eps);
        double ls = log(d1_euc / d0_euc);
        if (ls < 0.0) ls = 0.0;
        sum_log_stretch += ls;
        if (ls > max_stretch) max_stretch = ls;
        sum_resets_2 += (double)resets_2;
        sum_resets_L += (double)resets_L;
    }

    double E = sum_log_stretch / n_pairs;
    double m2 = sum_resets_2 / n_pairs;
    double mL = sum_resets_L / n_pairs;
    printf("  %-34s | cost=%6.3f | E=%7.4f | E/cost=%7.4f | m2/cost=%7.4f | mL/cost=%7.4f | max_ls=%6.2f\n",
           name, total_cost, E, E / total_cost, m2 / total_cost, mL / total_cost, max_stretch);
}

/* =====================================================================
 * TEST 2: Global Cooperman tooth-parabola blowup (Delta F >= (1/4) ell^{3/2})
 * ===================================================================== */
static void test_cooperman_tooth_parabola(void) {
    printf("\n=== TEST 2: Global Cooperman tooth-parabola blowup (Delta F >= (1/4) ell^1.5) ===\n");
    double ells[5] = {1e-2, 2.5e-3, 6.25e-4, 1.5625e-4, 3.90625e-5};
    int pass = 1;
    for (int i = 0; i < 5; i++) {
        double ell = ells[i];
        int Nx = 4000, Ny = 400;
        double total = 0.0;
        double umin = log(ell), umax = log(0.25);
        double du = (umax - umin) / Nx;
        for (int ix = 0; ix < Nx; ix++) {
            double u = umin + (ix + 0.5) * du;
            double x = exp(u);
            double dx = x * du;
            double y_edge = sqrt(2.0 * ell * x - ell * ell);
            double int_y = ell * log(x / (x - ell));
            double ds = y_edge / Ny;
            double sum_b = 0.0;
            for (int iy = 0; iy < Ny; iy++) {
                double s = (iy + 0.5) * ds;
                double d_w = sqrt((x - ell) * (x - ell) + s * s);
                if (d_w < x) sum_b += log(x / d_w) * ds;
            }
            int_y += 2.0 * sum_b;
            total += int_y * dx;
        }
        double ratio15 = total / pow(ell, 1.5);
        if (ratio15 < 0.25) pass = 0;
        printf("  ell=%10.6f | DeltaF_parabola=%11.6e | DeltaF/ell^1.5=%8.4f | DeltaF/ell^2=%9.2f\n",
               ell, total, ratio15, total / (ell * ell));
    }
    printf("  Test 2 assertion (DeltaF/ell^1.5 >= 0.25): %s\n", pass ? "PASS" : "FAIL");
}

/* =====================================================================
 * TEST 3: Bianchini-Seis exact turn bound (<= 12 D^2) vs tiny step shear
 * ===================================================================== */
static void test_bianchini_turn_vs_shear(void) {
    printf("\n=== TEST 3: Bianchini-Seis turn integral (<= 12 D^2) vs tiny step shear (>= (s/(64pi))log(1/(8s))) ===\n");
    int Nz = 40;
    double eps_reg = 1e-4;
    double ell_list[3] = {0.1, 0.02, 0.004};
    int pass = 1;
    for (int ie = 0; ie < 3; ie++) {
        double ell = ell_list[ie];
        double D_sq = 2.0 * ell * ell;
        double sum = 0.0;
        double dz = ell / Nz;
        int Nth = 64, Nr = 80;
        double rmax = 0.5;
        for (int izx = 0; izx < Nz; izx++) {
            double zx = -0.5 * ell + (izx + 0.5) * dz;
            for (int izy = 0; izy < Nz; izy++) {
                double zy = -0.5 * ell + (izy + 0.5) * dz;
                double d_bdry = fmin(0.5 * ell - fabs(zx), 0.5 * ell - fabs(zy));
                double rmin = fmax(d_bdry, eps_reg * ell);
                double lmin = log(rmin), lmax = log(rmax);
                double dl = (lmax - lmin) / Nr;
                double inner = 0.0;
                for (int ir = 0; ir < Nr; ir++) {
                    double r = exp(lmin + (ir + 0.5) * dl);
                    double rdr = r * r * dl;
                    for (int it = 0; it < Nth; it++) {
                        double th = (it + 0.5) * (2.0 * M_PI / Nth);
                        double wx = zx + r * cos(th);
                        double wy = zy + r * sin(th);
                        if (fabs(wx) <= 0.5 * ell && fabs(wy) <= 0.5 * ell) continue;
                        double d1_sq = r * r;
                        double d2_sq = (wx + zx) * (wx + zx) + (wy + zy) * (wy + zy);
                        if (d2_sq < (eps_reg * ell) * (eps_reg * ell)) d2_sq = (eps_reg * ell) * (eps_reg * ell);
                        double diff = fabs(1.0 / d2_sq - 1.0 / d1_sq);
                        inner += diff * rdr * (2.0 * M_PI / Nth);
                    }
                }
                sum += (inner / (2.0 * M_PI)) * dz * dz;
            }
        }
        double ratio = sum / D_sq;
        if (ratio > 12.0) pass = 0;
        printf("  Turn ell=%.4f | bound/D^2 = %8.4f <= 12.0\n", ell, ratio);
    }

    double eps = 1e-6;
    double s_list[4] = {1e-1, 1e-2, 1e-3, 1e-4};
    for (int is = 0; is < 4; is++) {
        double s = s_list[is];
        int Nrho = 4000;
        double lmin = log(eps), lmax = log(0.5);
        double dl = (lmax - lmin) / Nrho;
        double sum = 0.0;
        for (int i = 0; i < Nrho; i++) {
            double rho = exp(lmin + (i + 0.5) * dl);
            double drho = rho * dl;
            double wt = (rho <= 0.25) ? rho : (0.5 - rho);
            double I_exact = (2.0 / rho) * atan(s / (2.0 * rho));
            sum += wt * I_exact * drho;
        }
        double scaled = sum / (4.0 * M_PI);
        double lb = (s / (64.0 * M_PI)) * log(1.0 / (8.0 * s));
        if (scaled < lb) pass = 0;
        printf("  Step shear s=%.4e | (1/4pi)*pos_int=%10.6e | analytic_lb=%10.6e | ratio=%6.2f\n",
               s, scaled, lb, scaled / lb);
    }
    printf("  Test 3 assertions: %s\n", pass ? "PASS" : "FAIL");
}

/* =====================================================================
 * TEST 4: Smooth C^infty box mixer (psi'(x) = 2(eta-eta_bar)/(1-eta_bar))
 *         checking (psi' * phi_sigma)(y) > 0 for all sigma <= 1/16, y in Q_tilde
 * ===================================================================== */
static double smooth_bump_eta(double x, double alpha) {
    /* Smooth C^infty bump supported in (0, alpha), == 1 on [alpha/4, 3*alpha/4] */
    x = wrap_unit(x);
    if (x <= 0.0 || x >= alpha) return 0.0;
    if (x >= 0.25 * alpha && x <= 0.75 * alpha) return 1.0;
    double t = (x < 0.25 * alpha) ? (x / (0.25 * alpha)) : ((alpha - x) / (0.25 * alpha));
    double a = exp(-1.0 / t);
    double b = exp(-1.0 / (1.0 - t));
    return a / (a + b);
}

static void test_smooth_zero_rank2_box_mixer(void) {
    printf("\n=== TEST 4: Smooth C^infty S_V + S_H box mixer (s2=0, E=0 on Q_tilde at all sigma <= 1/16) ===\n");
    double alphas[3] = {0.0625, 0.02, 0.005};
    int pass = 1;
    for (int ia = 0; ia < 3; ia++) {
        double alpha = alphas[ia];
        /* Compute eta_bar and cost = int |psi'| by high-res quadrature */
        int Nq = 40000;
        double eta_bar = 0.0;
        for (int i = 0; i < Nq; i++) {
            double x = ((i + 0.5) / Nq) * alpha;
            eta_bar += smooth_bump_eta(x, alpha) * (alpha / Nq);
        }
        double cost1 = 0.0;
        for (int i = 0; i < Nq; i++) {
            double x = ((i + 0.5) / Nq) * alpha;
            double v = smooth_bump_eta(x, alpha);
            cost1 += fabs(2.0 * (v - eta_bar) / (1.0 - eta_bar)) * (alpha / Nq);
        }
        cost1 += (1.0 - alpha) * (2.0 * eta_bar / (1.0 - eta_bar));
        if (cost1 > 4.0 * alpha + 1e-9) pass = 0;

        /* Test convolution (psi' * phi_sigma)(y) using phi_sigma approximated by flat disk (16/9pi) on B_{sigma/2}
         * and 1D marginal of exact radial nonincreasing kernel (uniform on B_{3/4} * B_{1/4}).
         * Even simpler: test exact flat-top kernel phi_sigma(r) = (16/(9pi*sigma^2)) * max(0, min(1, 2*(1 - r/sigma)))
         * normalized to integral 1, across 25 log-spaced sigma in [alpha/16, 1/16] at worst-case y = 3*alpha/8. */
        double min_conv = 1e9;
        double y0 = 0.375 * alpha;
        for (int is = 0; is < 25; is++) {
            double sigma = (alpha / 16.0) * pow((0.0625 / (alpha / 16.0)), (double)is / 24.0);
            /* 2D polar quadrature of (psi' * phi_sigma)(y0) */
            int Nr = 120, Nth = 120;
            double num = 0.0, den = 0.0;
            for (int ir = 0; ir < Nr; ir++) {
                double rho = ((ir + 0.5) / Nr) * sigma;
                double w_r = (rho <= 0.5 * sigma) ? 1.0 : (2.0 * (1.0 - rho / sigma));
                double wt = w_r * rho * (sigma / Nr) * (2.0 * M_PI / Nth);
                for (int it = 0; it < Nth; it++) {
                    double th = (it + 0.5) * (2.0 * M_PI / Nth);
                    double z1 = wrap_unit(y0 + rho * cos(th));
                    double eta_v = smooth_bump_eta(z1, alpha);
                    double psi_p = 2.0 * (eta_v - eta_bar) / (1.0 - eta_bar);
                    num += psi_p * wt;
                    den += wt;
                }
            }
            double conv = num / den;
            if (conv < min_conv) min_conv = conv;
        }
        if (min_conv <= 0.0) pass = 0;
        int K = (int)floor(1.0 / (8.0 * alpha));
        double eig = 3.0 + 2.0 * sqrt(2.0);
        printf("  alpha=%.4f | eta_bar=%.5f | cost1=%.5f<=%.5f | K=%2d | stretch_log=%6.2f | min_conv=%+.5f > 0\n",
               alpha, eta_bar, cost1, 4.0 * alpha, K, K * log(eig), min_conv);
    }
    printf("  Test 4 assertions: %s\n", pass ? "PASS" : "FAIL");
}

/* =====================================================================
 * TEST 5: Theorem 11.1 constants (2*asinh(1) > 3/2, layer-cake monotonicity,
 *         Riesz-slice exactness on synthetic discrete distributions)
 * ===================================================================== */
static void test_theorem_11_1_constants(void) {
    printf("\n=== TEST 5: Theorem 11.1 constants & layer-cake inequality ===\n");
    double c_slice = 2.0 * asinh(1.0);
    int pass = (c_slice > 1.5);
    /* Verify layer-cake bound across 10,000 random (M_pair, A, N_eps) tuples with worst-case Pareto tail */
    double max_ratio = 0.0;
    for (int t = 0; t < 10000; t++) {
        double M_pair = 0.01 + 50.0 * rand_u01();
        double A = 0.01 + 50.0 * rand_u01();
        int N_eps = 4 + (int)(xorshift64() % 1000);
        double B = 16.0 * M_PI * N_eps * A;
        double lam0 = B / M_pair;
        /* Exact integral of min(M_pair, B/lam) / (1 + lam) from 0 to inf:
         * = M_pair * log(1 + lam0) + B * log(1 + 1/lam0) */
        double exact = M_pair * log(1.0 + lam0) + B * log(1.0 + 1.0 / lam0);
        double bound = M_pair * (1.0 + log(1.0 + lam0));
        double ratio = exact / bound;
        if (ratio > max_ratio) max_ratio = ratio;
        if (exact > bound + 1e-12) pass = 0;
    }
    printf("  2*asinh(1) = %.6f > 1.5 | 10000 layer-cake tuples max(exact/bound) = %.6f <= 1.0 | %s\n",
           c_slice, max_ratio, pass ? "PASS" : "FAIL");
}

int main(void) {
    printf("=== TEST 1: Pure S_V + S_H (m_sw = infinity) adversarial test of (Q0) and pair resets ===\n");
    double eps = 1e-5;
    int n_pairs = 40000;

    {
        double alpha = 0.02;
        int K = 6;
        ShearStep steps[64];
        int n = 0;
        for (int k = 0; k < K; k++) {
            steps[n++] = (ShearStep){0, 0, 0.0, alpha, 2.0, 0, 4.0 * alpha};
            steps[n++] = (ShearStep){1, 0, 0.0, alpha, 2.0, 0, 4.0 * alpha};
        }
        run_sv_sh_family("Box mixer alpha=0.02 K=6 (mode0)", steps, n, eps, n_pairs, 0);
        run_sv_sh_family("Box mixer alpha=0.02 K=6 (mode1)", steps, n, eps, n_pairs, 1);
    }

    {
        ShearStep steps[64];
        int n = 0;
        int J = 12;
        double alpha = 1.0 / (4.0 * J);
        for (int j = J - 1; j >= 0; j--) {
            int per = 1 << j;
            double amp = 0.5 / per;
            steps[n++] = (ShearStep){0, 2, 0.0, 1.0, amp * alpha, per, 2.0 * per * (amp * alpha)};
            steps[n++] = (ShearStep){1, 2, 0.0, 1.0, amp * alpha, per, 2.0 * per * (amp * alpha)};
        }
        run_sv_sh_family("Dyadic sawtooth J=12 (mode0)", steps, n, eps, n_pairs, 0);
        run_sv_sh_family("Dyadic sawtooth J=12 (mode1)", steps, n, eps, n_pairs, 1);
    }

    {
        ShearStep steps[64];
        int n = 0;
        int k = 32, r = 4;
        for (int j = 0; j < r; j++) {
            steps[n++] = (ShearStep){0, 2, 0.0, 1.0, (double)k * 0.5, 1, (double)k};
            steps[n++] = (ShearStep){1, 2, 0.0, 1.0, 0.5 / (double)k, 1, 1.0 / (double)k};
        }
        run_sv_sh_family("Unbalanced cat k=32 r=4 (mode0)", steps, n, eps, n_pairs, 0);
        run_sv_sh_family("Unbalanced cat k=32 r=4 (mode1)", steps, n, eps, n_pairs, 1);
    }

    {
        ShearStep steps[200];
        int n = 200;
        for (int i = 0; i < n; i++) {
            int dir = i & 1;
            int typ = (int)(xorshift64() % 3);
            double a = rand_u01();
            double w = pow(2.0, -(double)(1 + (xorshift64() % 12)));
            if (w > 0.5) w = 0.5;
            double c_i = 1.0 / n;
            if (typ == 0) {
                double amp = c_i / (2.0 * w);
                steps[i] = (ShearStep){dir, 0, a, a + w, amp, 0, c_i};
            } else if (typ == 1) {
                double amp = 0.5 * c_i;
                steps[i] = (ShearStep){dir, 1, a, a + w, amp, 0, c_i};
            } else {
                int per = 1 << (xorshift64() % 8);
                double amp = c_i / (2.0 * per);
                steps[i] = (ShearStep){dir, 2, 0.0, 1.0, amp, per, c_i};
            }
        }
        run_sv_sh_family("Random 200-step V+H (mode0)", steps, n, eps, n_pairs, 0);
        run_sv_sh_family("Random 200-step V+H (mode2)", steps, n, eps, n_pairs, 2);
    }

    {
        ShearStep steps[2];
        steps[0] = (ShearStep){1, 3, 0.0, 0.5, 0.5, 0, 1.0};
        steps[1] = (ShearStep){0, 3, 0.0, 0.5, 0.005, 0, 0.01};
        run_sv_sh_family("Big H + tiny V jump (mode2)", steps, 2, eps, n_pairs, 2);
    }

    {
        ShearStep steps[200];
        int n = 0;
        int J = 10;
        for (int j = 1; j <= J; j++) {
            double alpha = pow(2.0, -(double)j);
            int K = (int)fmax(1.0, floor((1.0 / J) / (8.0 * alpha)));
            if (n + 2 * K > 200) K = (200 - n) / 2;
            double slope = (K > 0) ? ((1.0 / J) / (4.0 * K * alpha)) : 0.0;
            for (int k = 0; k < K; k++) {
                steps[n++] = (ShearStep){0, 0, 0.0, alpha, slope, 0, 2.0 * slope * alpha};
                steps[n++] = (ShearStep){1, 0, 0.0, alpha, slope, 0, 2.0 * slope * alpha};
            }
        }
        run_sv_sh_family("Nested 10-scale boxes (mode0)", steps, n, eps, n_pairs, 0);
        run_sv_sh_family("Nested 10-scale boxes (mode2)", steps, n, eps, n_pairs, 2);
    }

    test_cooperman_tooth_parabola();
    test_bianchini_turn_vs_shear();
    test_smooth_zero_rank2_box_mixer();
    test_theorem_11_1_constants();
    return 0;
}
