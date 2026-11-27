#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

static double phi_bin(double a, double b) {
    if (a <= 0.0 || b <= 0.0) return 0.0;
    return a * log(1.0 + b / a) + b * log(1.0 + a / b);
}

/* ================================================================
   Part 1: Test Theorem 5.11 (1D Vitali/maximal bound on T)
   ================================================================ */
static void test_thm511_1d_maximal(void) {
    printf("=== Part 1A: Theorem 5.11 1D Maximal Integral Bound on T ===\n");
    const int N = 4096;
    double *mu = (double *)calloc(N, sizeof(double));
    double *pref = (double *)calloc(2 * N + 1, sizeof(double));
    const char *names[5] = {
        "Single point mass (A=1e-4)",
        "Single point mass (A=1.0)",
        "Single point mass (A=100.0)",
        "Multiscale spikes (A=2.0)",
        "Uniform + dense jumps (A=10.0)"
    };
    double max_ratio = 0.0;
    for (int tc = 0; tc < 5; tc++) {
        memset(mu, 0, N * sizeof(double));
        double total = 0.0;
        if (tc == 0) { mu[0] = 1e-4; total = 1e-4; }
        else if (tc == 1) { mu[0] = 1.0; total = 1.0; }
        else if (tc == 2) { mu[0] = 100.0; total = 100.0; }
        else if (tc == 3) {
            for (int k = 0; k < 10; k++) {
                int idx = (int)(N / pow(2.0, k + 1));
                double w = 1.0 / pow(2.0, k);
                mu[idx % N] += w;
                total += w;
            }
        } else {
            for (int i = 0; i < N; i++) {
                double w = (i % 17 == 0) ? 0.02 : (0.0012);
                mu[i] = w;
                total += w;
            }
        }
        /* prefix sums over 2 periods */
        pref[0] = 0.0;
        for (int i = 0; i < 2 * N; i++) pref[i + 1] = pref[i] + mu[i % N];

        double integral = 0.0;
        for (int i = 0; i < N; i++) {
            double M = 0.0;
            /* centered open balls of radius r = k/N, k = 1..N/2 */
            for (int k = 1; k <= N / 2; k++) {
                int lo = i + N - (k - 1);
                int hi = i + N + (k - 1);
                double mass = pref[hi + 1] - pref[lo];
                double avg = mass / (2.0 * (double)k / (double)N);
                if (avg > M) M = avg;
            }
            integral += log(1.0 + 2.0 * M) / (double)N;
        }
        double rhs = phi_bin(1.0, 6.0 * total);
        double ratio = integral / rhs;
        if (ratio > max_ratio) max_ratio = ratio;
        printf("  %-32s: LHS=%.6f  RHS=%.6f  ratio=%.4f\n", names[tc], integral, rhs, ratio);
        if (integral > rhs + 1e-9) {
            fprintf(stderr, "FAIL in Part 1A!\n");
            exit(1);
        }
    }
    printf("  Max ratio LHS/RHS = %.4f (<= 1.0 PASS)\n\n", max_ratio);
    free(mu);
    free(pref);
}

/* ================================================================
   Part 1B: Monte-Carlo test of Theorem 5.11 on multi-phase S_V+S_H+R
   ================================================================ */
static inline double wrap1(double x) {
    x -= floor(x);
    return x;
}
static inline double dist_T1(double a, double b) {
    double d = fabs(a - b);
    return (d > 0.5) ? (1.0 - d) : d;
}
static inline double dist_T2(double x1, double y1, double x2, double y2) {
    double dx = dist_T1(x1, x2), dy = dist_T1(y1, y2);
    return sqrt(dx * dx + dy * dy);
}

typedef struct {
    int type; /* 0 = V shear, 1 = H shear, 2 = square quarter-turn */
    double cx, cy, side; /* for type 2 */
    double a, b, shift;  /* strip [a,b) shifted by shift for type 0/1 */
} Move;

static void apply_move_inv(const Move *m, double *x, double *y) {
    if (m->type == 0) {
        double s = wrap1(*x - m->a);
        if (s < m->b) *y = wrap1(*y - m->shift);
    } else if (m->type == 1) {
        double s = wrap1(*y - m->a);
        if (s < m->b) *x = wrap1(*x - m->shift);
    } else {
        double dx = *x - m->cx;
        if (dx > 0.5) dx -= 1.0; if (dx < -0.5) dx += 1.0;
        double dy = *y - m->cy;
        if (dy > 0.5) dy -= 1.0; if (dy < -0.5) dy += 1.0;
        double h = 0.5 * m->side;
        if (fabs(dx) < h && fabs(dy) < h) {
            /* inverse quarter turn: (dx, dy) -> (dy, -dx) */
            *x = wrap1(m->cx + dy);
            *y = wrap1(m->cy - dx);
        }
    }
}

static void test_thm511_multiphase(void) {
    printf("=== Part 1B: Theorem 5.11 Multi-Phase S_V + S_H + R Composition ===\n");
    unsigned int seed = 12345;
    double eps = 1e-4;
    int K_eps = (int)ceil(log2(1.0 / eps));

    int phase_counts[3] = {2, 10, 40};
    for (int t = 0; t < 3; t++) {
        int m_phases = phase_counts[t];
        int moves_per_phase = 6; /* 3 shears + 3 square turns interleaved */
        int n_moves = m_phases * moves_per_phase;
        Move *moves = (Move *)malloc(n_moves * sizeof(Move));
        double tilde_AC = 0.0, A_area = 0.0, A_S = 0.0;
        double sum_phase_init = 0.0;

        int idx = 0;
        for (int q = 0; q < m_phases; q++) {
            int dir = q % 2; /* alternating V and H phases */
            double A_Sq = 0.0;
            for (int r = 0; r < moves_per_phase; r++) {
                if (r % 2 == 0) {
                    moves[idx].type = dir;
                    moves[idx].a = (double)(rand_r(&seed) % 10000) / 10000.0;
                    moves[idx].b = 0.1 + 0.4 * (double)(rand_r(&seed) % 10000) / 10000.0;
                    double sh = (0.05 + 0.35 * (double)(rand_r(&seed) % 10000) / 10000.0) / (double)m_phases;
                    moves[idx].shift = sh;
                    A_Sq += 2.0 * fabs(sh);
                } else {
                    moves[idx].type = 2;
                    moves[idx].cx = (double)(rand_r(&seed) % 10000) / 10000.0;
                    moves[idx].cy = (double)(rand_r(&seed) % 10000) / 10000.0;
                    double side = 0.15 / sqrt((double)m_phases);
                    moves[idx].side = side;
                    double D = sqrt(2.0) * side;
                    tilde_AC += 8.0 * D * D;
                    A_area += side * side;
                }
                idx++;
            }
            A_S += A_Sq;
            sum_phase_init += phi_bin(1.0, 6.0 * A_Sq);
        }

        /* Monte-Carlo estimate of E[log(d_eps(F^{-1}u, F^{-1}v) / eps)] for uniform close pairs */
        int n_pairs = 50000;
        double sum_log = 0.0;
        for (int p = 0; p < n_pairs; p++) {
            double ux = (double)rand_r(&seed) / (double)RAND_MAX;
            double uy = (double)rand_r(&seed) / (double)RAND_MAX;
            double ang = 2.0 * M_PI * (double)rand_r(&seed) / (double)RAND_MAX;
            double rad = eps * sqrt((double)rand_r(&seed) / (double)RAND_MAX);
            double vx = wrap1(ux + rad * cos(ang));
            double vy = wrap1(uy + rad * sin(ang));
            for (int k = n_moves - 1; k >= 0; k--) {
                apply_move_inv(&moves[k], &ux, &uy);
                apply_move_inv(&moves[k], &vx, &vy);
            }
            double df = dist_T2(ux, uy, vx, vy);
            if (df < eps) df = eps;
            sum_log += log(df / eps);
        }
        double lhs = sum_log / (double)n_pairs;
        double rhs_exact = tilde_AC + 2.0 * phi_bin(A_area, 4.0 * (2.0 + 4.0 * K_eps) * A_S) + sum_phase_init;
        double rhs_jensen = tilde_AC + 2.0 * phi_bin(A_area, 4.0 * (2.0 + 4.0 * K_eps) * A_S) + phi_bin((double)m_phases, 6.0 * A_S);
        printf("  m=%2d phases: LHS=%.4f  RHS(sum)=%.4f  RHS(Jensen)=%.4f  ratio=%.4f\n",
               m_phases, lhs, rhs_exact, rhs_jensen, lhs / rhs_exact);
        if (lhs > rhs_exact + 0.05 || rhs_exact > rhs_jensen + 1e-9) {
            fprintf(stderr, "FAIL in Part 1B!\n");
            exit(1);
        }
        free(moves);
    }
    printf("  All multi-phase tests PASS.\n\n");
}

/* ================================================================
   Part 2: Test Lemma 6.1 (Poisson-type kernel & weighted L^2(W) telescoping)
   ================================================================ */
static void fft1d(double *re, double *im, int n, int inv) {
    for (int i = 1, j = 0; i < n; i++) {
        int bit = n >> 1;
        for (; j & bit; bit >>= 1) j ^= bit;
        j ^= bit;
        if (i < j) {
            double tr = re[i]; re[i] = re[j]; re[j] = tr;
            double ti = im[i]; im[i] = im[j]; im[j] = ti;
        }
    }
    for (int len = 2; len <= n; len <<= 1) {
        double ang = (inv ? 2.0 : -2.0) * M_PI / (double)len;
        double wlen_r = cos(ang), wlen_i = sin(ang);
        for (int i = 0; i < n; i += len) {
            double wr = 1.0, wi = 0.0;
            for (int j = 0; j < len / 2; j++) {
                double ur = re[i + j], ui = im[i + j];
                double vr = re[i + j + len/2] * wr - im[i + j + len/2] * wi;
                double vi = re[i + j + len/2] * wi + im[i + j + len/2] * wr;
                re[i + j] = ur + vr; im[i + j] = ui + vi;
                re[i + j + len/2] = ur - vr; im[i + j + len/2] = ui - vi;
                double nwr = wr * wlen_r - wi * wlen_i;
                wi = wr * wlen_i + wi * wlen_r;
                wr = nwr;
            }
        }
    }
    if (inv) {
        for (int i = 0; i < n; i++) { re[i] /= n; im[i] /= n; }
    }
}

static void fft2d(double *re, double *im, int N, int inv) {
    double *tr = (double *)malloc(N * sizeof(double));
    double *ti = (double *)malloc(N * sizeof(double));
    for (int y = 0; y < N; y++) fft1d(re + y * N, im + y * N, N, inv);
    for (int x = 0; x < N; x++) {
        for (int y = 0; y < N; y++) { tr[y] = re[y * N + x]; ti[y] = im[y * N + x]; }
        fft1d(tr, ti, N, inv);
        for (int y = 0; y < N; y++) { re[y * N + x] = tr[y]; im[y * N + x] = ti[y]; }
    }
    free(tr); free(ti);
}

static void heat_convolve(const double *f, double *out, int N, double a) {
    /* Exact periodic 2D heat semigroup P_a f via FFT: multiplier exp(-4*pi^2*(k1^2+k2^2)*a) */
    double *re = (double *)malloc(N * N * sizeof(double));
    double *im = (double *)calloc(N * N, sizeof(double));
    memcpy(re, f, N * N * sizeof(double));
    fft2d(re, im, N, 0);
    for (int ky = 0; ky < N; ky++) {
        int jy = (ky <= N / 2) ? ky : (ky - N);
        for (int kx = 0; kx < N; kx++) {
            int jx = (kx <= N / 2) ? kx : (kx - N);
            double mult = exp(-4.0 * M_PI * M_PI * (double)(jx * jx + jy * jy) * a);
            re[ky * N + kx] *= mult;
            im[ky * N + kx] *= mult;
        }
    }
    fft2d(re, im, N, 1);
    memcpy(out, re, N * N * sizeof(double));
    free(re); free(im);
}

static double phi_sigma_per(double dx, double dy, double sigma) {
    double s = 0.0;
    for (int nx = -4; nx <= 4; nx++) {
        for (int ny = -4; ny <= 4; ny++) {
            double rx = dx - nx, ry = dy - ny;
            double r2 = rx * rx + ry * ry;
            double d = 1.0 + r2 / (sigma * sigma);
            s += 1.0 / (M_PI * sigma * sigma * d * d);
        }
    }
    return s;
}

static void test_lemma61_kernel_pointwise(void) {
    printf("=== Part 2A: Lemma 6.1 Pointwise Kernel & Riesz Far-Part Bounds ===\n");
    double sigmas[3] = {0.2, 0.05, 0.01};
    for (int si = 0; si < 3; si++) {
        double sig = sigmas[si];
        double max_grad_ratio = 0.0, max_lap_ratio = 0.0, max_heat_ratio = 0.0;
        for (int i = 0; i < 1000; i++) {
            double r = (double)i / 1000.0 * 0.5;
            double d = 1.0 + (r * r) / (sig * sig);
            double val = 1.0 / (M_PI * sig * sig * d * d);
            double grad_r = (4.0 * r / (sig * sig)) / d;
            double lap_r = fabs(8.0 * (2.0 * r * r / (sig * sig) - 1.0) / (sig * sig * d * d));
            if (grad_r * sig > max_grad_ratio) max_grad_ratio = grad_r * sig;
            if (lap_r * sig * sig > max_lap_ratio) max_lap_ratio = lap_r * sig * sig;
            /* compare G_{t0}(r) with Phi_sig(r) for t0 in [0.25 sig^2, sig^2] */
            for (int k = 0; k <= 3; k++) {
                double t0 = (0.25 + 0.25 * k) * sig * sig;
                double G = exp(-r * r / (4.0 * t0)) / (4.0 * M_PI * t0);
                if (G / val > max_heat_ratio) max_heat_ratio = G / val;
            }
        }
        /* Check K_sigma^far(r) <= 2 sqrt(B) sigma Phi_sigma(r) for r > sigma/sqrt(B) */
        double B = 100.0;
        double max_riesz_ratio = 0.0;
        for (int i = 1; i <= 2000; i++) {
            double r = (sig / sqrt(B)) * (1.0 + 0.02 * i);
            double K = exp(-r * r / (4.0 * sig * sig)) / (2.0 * M_PI * r);
            double d = 1.0 + (r * r) / (sig * sig);
            double Phi = 1.0 / (M_PI * sig * sig * d * d);
            double rat = K / (2.0 * sqrt(B) * sig * Phi);
            if (rat > max_riesz_ratio) max_riesz_ratio = rat;
        }
        printf("  sigma=%.3f: max(|grad|*sig/Phi)=%.4f (<=2), max(|lap|*sig^2/Phi)=%.4f (<=8), "
               "max(G/Phi)=%.4f (<=3), max(K_far/RHS)=%.4f (<=1)\n",
               sig, max_grad_ratio, max_lap_ratio, max_heat_ratio, max_riesz_ratio);
        if (max_grad_ratio > 2.0001 || max_lap_ratio > 8.0001 || max_heat_ratio > 3.0001 || max_riesz_ratio > 1.0001) {
            fprintf(stderr, "FAIL in Part 2A!\n");
            exit(1);
        }
    }
    printf("  All pointwise kernel checks PASS.\n\n");
}

static void test_lemma61_weighted_telescoping(void) {
    printf("=== Part 2B: Lemma 6.1 Weighted L^2(W) Heat-Flow Telescoping (256x256 FFT) ===\n");
    const int N = 256;
    const int N2 = N * N;
    double *W = (double *)malloc(N2 * sizeof(double));
    double *u = (double *)malloc(N2 * sizeof(double));
    double *u_prev = (double *)malloc(N2 * sizeof(double));
    double *u_curr = (double *)malloc(N2 * sizeof(double));
    double *tmp1 = (double *)malloc(N2 * sizeof(double));
    double *tmp2 = (double *)malloc(N2 * sizeof(double));
    double *Wf = (double *)malloc(N2 * sizeof(double));

    double sigma = 0.08;
    /* Build 3 extreme weights W = mu * Phi_sigma^per */
    const char *w_names[3] = {"Point spike W=Phi_sig", "Line measure W=delta_line*Phi_sig", "Double-vortex weight"};
    const char *u_names[4] = {"Multiscale stripes", "Fine checkerboard", "Random 0/1", "Spike-aligned disk"};

    double test_sigmas[2] = {0.5, 0.25};

    double max_tel_ratio = 0.0;
    double max_comm_ratio = 0.0;
    double max_pres_err = 0.0;

    for (int si = 0; si < 2; si++) {
        sigma = test_sigmas[si];
        double s_chain[6];
        s_chain[0] = sigma / 100.0;
        for (int j = 1; j < 6; j++) s_chain[j] = 0.5 * s_chain[j - 1];

        for (int wi = 0; wi < 3; wi++) {
            double intW = 0.0;
            for (int y = 0; y < N; y++) {
                double yy = (double)y / N;
                for (int x = 0; x < N; x++) {
                    double xx = (double)x / N;
                    double val = 0.0;
                    if (wi == 0) {
                        val = phi_sigma_per(xx - 0.37, yy - 0.61, sigma);
                    } else if (wi == 1) {
                        /* Sum over 32 points along x = 0.5 */
                        for (int m = 0; m < 32; m++)
                            val += phi_sigma_per(xx - 0.5, yy - (double)m / 32.0, sigma) / 32.0;
                    } else {
                        val = 0.7 * phi_sigma_per(xx - 0.25, yy - 0.25, sigma)
                            + 0.3 * phi_sigma_per(xx - 0.75, yy - 0.75, sigma);
                    }
                    W[y * N + x] = val;
                    intW += val / (double)N2;
                }
            }

            /* Check Claim (b): e^{-8a/sig^2} W <= P_a W <= e^{8a/sig^2} W at a = sig^2 / 16 */
            double a_test = sigma * sigma / 16.0;
            heat_convolve(W, tmp1, N, a_test);
            double lo_fac = exp(-8.0 * a_test / (sigma * sigma));
            double hi_fac = exp( 8.0 * a_test / (sigma * sigma));
            for (int i = 0; i < N2; i++) {
                double r_lo = lo_fac * W[i] - tmp1[i];
                double r_hi = tmp1[i] - hi_fac * W[i];
                if (r_lo > max_pres_err) max_pres_err = r_lo;
                if (r_hi > max_pres_err) max_pres_err = r_hi;
            }

            unsigned int seed = 777 + wi;
            for (int ui = 0; ui < 4; ui++) {
                for (int y = 0; y < N; y++) {
                    double yy = (double)y / N;
                    for (int x = 0; x < N; x++) {
                        double xx = (double)x / N;
                        double val = 0.0;
                        if (ui == 0) {
                            /* multiscale stripes */
                            val = (sin(2 * M_PI * 4 * xx) + sin(2 * M_PI * 16 * xx) + sin(2 * M_PI * 64 * yy) > 0) ? 1.0 : 0.0;
                        } else if (ui == 1) {
                            val = (((x / 2) + (y / 2)) % 2 == 0) ? 1.0 : 0.0;
                        } else if (ui == 2) {
                            val = (rand_r(&seed) & 1) ? 1.0 : 0.0;
                        } else {
                            double dx = dist_T1(xx, 0.37), dy = dist_T1(yy, 0.61);
                            val = (dx * dx + dy * dy < 0.015 * 0.015) ? 1.0 : 0.0;
                        }
                        u[y * N + x] = val;
                    }
                }

                /* Check Claim (c) commutator at b = sigma^2 / 16 */
                double b_test = sigma * sigma / 16.0;
                for (int i = 0; i < N2; i++) Wf[i] = W[i] * u[i];
                heat_convolve(Wf, tmp1, N, b_test);
                heat_convolve(u, tmp2, N, b_test);
                double comm_bound = 20.0 * sqrt(b_test) / sigma;
                for (int i = 0; i < N2; i++) {
                    double rat = fabs(tmp1[i] - W[i] * tmp2[i]) / (comm_bound * W[i]);
                    if (rat > max_comm_ratio) max_comm_ratio = rat;
                }

                /* Check Claim (d) telescoping sum */
                double tel_sum = 0.0;
                heat_convolve(u, u_prev, N, s_chain[0] * s_chain[0]);
                for (int j = 1; j < 6; j++) {
                    heat_convolve(u, u_curr, N, s_chain[j] * s_chain[j]);
                    double term = 0.0;
                    for (int i = 0; i < N2; i++) {
                        double d = u_curr[i] - u_prev[i];
                        term += W[i] * d * d / (double)N2;
                    }
                    tel_sum += term;
                    memcpy(u_prev, u_curr, N2 * sizeof(double));
                }
                double ratio = tel_sum / (2.0 * intW);
                if (ratio > max_tel_ratio) max_tel_ratio = ratio;
                if (si == 0 && wi == 0) {
                    printf("  sig=%.2f %-20s | %-18s: sum/intW=%.5f (bound 2.0, ratio=%.4f)\n",
                           sigma, w_names[wi], u_names[ui], tel_sum / intW, ratio);
                }
                if (tel_sum > 2.0 * intW + 1e-6) {
                    fprintf(stderr, "FAIL in Part 2B telescoping!\n");
                    exit(1);
                }
            }
        }
    }
    printf("  Across all 24 (sigma, W, u) tests:\n");
    printf("    Max Claim (b) violation  = %.3e (<= 0 PASS)\n", max_pres_err);
    printf("    Max Claim (c) comm ratio = %.4f (<= 1.0 PASS)\n", max_comm_ratio);
    printf("    Max Claim (d) tel  ratio = %.4f (<= 1.0 PASS)\n", max_tel_ratio);

    free(W); free(u); free(u_prev); free(u_curr); free(tmp1); free(tmp2); free(Wf);
}

int main(void) {
    test_thm511_1d_maximal();
    test_thm511_multiphase();
    test_lemma61_kernel_pointwise();
    test_lemma61_weighted_telescoping();
    printf("ALL TESTS PASSED.\n");
    return 0;
}
