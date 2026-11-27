#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>

static uint64_t rng_s = 777123456789ULL;
static inline uint64_t xs64(void) {
    uint64_t x = rng_s;
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    return rng_s = x;
}
static inline double randu(void) { return (xs64() >> 11) * (1.0 / 9007199254740992.0); }
static inline double mod1(double x) { x -= floor(x); return x < 0.0 ? x + 1.0 : x; }
static inline double tdist(double x1, double y1, double x2, double y2) {
    double dx = fabs(x1 - x2); if (dx > 0.5) dx = 1.0 - dx;
    double dy = fabs(y1 - y2); if (dy > 0.5) dy = 1.0 - dy;
    return hypot(dx, dy);
}

/* Test 1: Exact 45-degree-tilted counterexample to raw eq. (1.6) when c << m */
static void test_counterexample_16(void) {
    printf("=== Test 1: Counterexample to raw eq. (1.6) when c << m ===\n");
    double m = 0.25;
    double cs[] = {1e-2, 1e-3, 1e-4, 1e-5, 1e-6};
    for (int idx = 0; idx < 5; idx++) {
        double c = cs[idx];
        /* Single vertical jump shear: F(x, y) = (x, y + (c/2)*1_{[0, 1/2)}(x)) mod 1, TV = c */
        /* Integrate exact analytical pair-stretching over s in (c, m/2), u=(-s,y), v=(+s, y+2s) */
        const int N = 20000;
        double sum = 0.0;
        /* Log-spaced quadrature on [c, m/2] */
        double a = log(c), b = log(0.5 * m), du = (b - a) / N;
        for (int i = 0; i < N; i++) {
            double s = exp(a + (i + 0.5) * du);
            double ds = s * du;
            double d0 = sqrt(8.0) * s;
            double d1 = sqrt(4.0 * s * s + (2.0 * s + 0.5 * c) * (2.0 * s + 0.5 * c));
            sum += log(d1 / d0) * ds;
        }
        double mass_actual = 0.5 * m - c;
        double rhs_raw = m * log(1.0 + c / m) + c * sqrt(m);
        double rhs_corr = m * log(1.0 + c / m) + c * log(1.0 + m / c) + c * sqrt(m);
        double anal_lb = (c / 16.0) * log(m / (2.0 * c));
        printf("m=%.2f c=%.0e: E=%.6e (anal_lb=%.6e) | E/raw16=%.3f | E/corr16=%.4f (mass=%.4f)\n",
               m, c, sum, anal_lb, sum / rhs_raw, sum / rhs_corr, mass_actual);
    }
}

/* Test 2: Adversarial test of corrected Mini-Problem M' across ALL regimes (c<<m, m<c<sqrt(m), c>>sqrt(m))
   using alternating V+H shears (jumps, staircases, anisotropic local cat maps, multi-scale combs) */
static void test_corrected_mini_m(void) {
    printf("\n=== Test 2: Adversarial Test of Corrected M': m*log(1+c/m) + c*log(1+m/c) + c*sqrt(m) ===\n");
    double ms[] = {0.25, 1.0/64.0, 1.0/1024.0};
    double cs[] = {1e-4, 1e-2, 0.25, 2.0, 10.0};
    double max_ratio_all = 0.0;

    for (int mi = 0; mi < 3; mi++) {
        double m = ms[mi];
        double sm = sqrt(m);
        for (int ci = 0; ci < 5; ci++) {
            double c = cs[ci];
            double rhs = m * log(1.0 + c / m) + c * log(1.0 + m / c) + c * sm;

            /* Family A: Optimal local square cat map on [0, sqrt(m)]^2 */
            int K = (int)floor(c / (4.0 * sm));
            double E_cat = 0.0;
            if (K >= 1) {
                /* Each step uses sawtooth of period sm on [0, sm], cost 4*sm */
                const int P = 4000;
                double s_log = 0.0;
                for (int p = 0; p < P; p++) {
                    double x1 = randu() * sm, y1 = randu() * sm;
                    double h = 1e-8;
                    double x2 = x1 + h * 0.618, y2 = y1 + h * 0.786;
                    if (x2 >= sm || y2 >= sm) continue;
                    double d0 = hypot(x1 - x2, y1 - y2);
                    for (int k = 0; k < K; k++) {
                        y1 = fmod(y1 + x1, sm); y2 = fmod(y2 + x2, sm);
                        x1 = fmod(x1 + y1, sm); x2 = fmod(x2 + y2, sm);
                    }
                    double d1 = hypot(x1 - x2, y1 - y2);
                    if (d1 > d0) s_log += log(d1 / d0);
                }
                E_cat = m * (s_log / P);
            }

            /* Family B: 45-degree tilted pairs straddling a single V jump of cost c */
            double E_tilt = 0.0;
            {
                double lo = fmin(0.25 * m, 1e-8);
                double hi = 0.5 * m;
                const int N = 4000;
                double a = log(lo), b = log(hi), du = (b - a) / N;
                for (int i = 0; i < N; i++) {
                    double s = exp(a + (i + 0.5) * du);
                    double ds = s * du;
                    double d0 = sqrt(8.0) * s;
                    double dy = fmin(0.5, 2.0 * s + 0.5 * c);
                    double d1 = hypot(2.0 * s, dy);
                    if (d1 > d0) E_tilt += log(d1 / d0) * ds;
                }
            }

            /* Family C: Anisotropic local cat map on [0, a] x [0, b] (a*b = m, a = sm/4, b = 4*sm) */
            double E_aniso = 0.0;
            {
                double ax = sm / 4.0, by = fmin(1.0, 4.0 * sm);
                ax = m / by;
                int Ka = (int)floor(c / (2.0 * (ax + by)));
                if (Ka >= 1) {
                    const int P = 4000;
                    double s_log = 0.0;
                    for (int p = 0; p < P; p++) {
                        double x1 = randu() * ax, y1 = randu() * by;
                        double h = 1e-8;
                        double x2 = x1 + h * (ax / by), y2 = y1 + h;
                        if (x2 >= ax || y2 >= by) continue;
                        double d0 = hypot(x1 - x2, y1 - y2);
                        for (int k = 0; k < Ka; k++) {
                            y1 = fmod(y1 + (by / ax) * x1, by);
                            y2 = fmod(y2 + (by / ax) * x2, by);
                            x1 = fmod(x1 + (ax / by) * y1, ax);
                            x2 = fmod(x2 + (ax / by) * y2, ax);
                        }
                        double d1 = hypot(x1 - x2, y1 - y2);
                        if (d1 > d0) s_log += log(d1 / d0);
                    }
                    E_aniso = m * (s_log / P);
                }
            }

            double emax = fmax(E_cat, fmax(E_tilt, E_aniso));
            double ratio = emax / rhs;
            if (ratio > max_ratio_all) max_ratio_all = ratio;
            printf("m=%8.5f c=%6.4f: E_cat=%.5f E_tilt=%.5f E_aniso=%.5f | max/RHS=%.4f\n",
                   m, c, E_cat, E_tilt, E_aniso, ratio);
        }
    }
    printf("Max ratio across all 15 regimes = %.4f\n", max_ratio_all);
}

/* Test 3: Check exact T_2 and T_3 commutators on an N x N grid! */
static void test_commutators_grid(void) {
    printf("\n=== Test 3: Exact Grid Verification of T_2 and T_3 Commutators ===\n");
    /* T_2: B=4, ell = 1/B^2 = 1/16, N = 32 (so ell = 2 cells, ell/2 = 1 cell) */
    {
        int B = 4, N = 32, ell = 2; /* B*ell = 8, B^2*ell/2 = 16 = N/2 */
        int bad = 0;
        for (int x = 0; x < N; x++) {
            for (int y = 0; y < N; y++) {
                int cx = x, cy = y;
                /* H_ell: shift x by B*ell/2 = 4 if y mod ell >= ell/2 */
                int sig = ((cy % ell) >= ell / 2) ? 1 : 0;
                cx = (cx + sig * (B * ell / 2)) % N;
                /* S_stair: y += ell * floor(B * cx / ell) */
                cy = (cy + ell * ((B * cx) / ell)) % N;
                /* H_ell^-1 */
                sig = ((cy % ell) >= ell / 2) ? 1 : 0;
                cx = (cx - sig * (B * ell / 2) + N) % N;
                /* S_stair^-1 */
                cy = (cy - ell * ((B * cx) / ell) % N + N) % N;

                int ey = (y + (((y % ell) >= ell / 2) ? (N / 2) : 0)) % N;
                if (cx != x || cy != ey) bad++;
            }
        }
        printf("T_2 (B=4, N=32, ell=1/16): mismatches = %d / %d (exact shift N/2 on odd half-rows, cost 6B=24)\n",
               bad, N * N);
    }
    /* T_3: B=4, ell = 1/B^3 = 1/64, N = 128 (ell = 2 cells, B^3*ell/2 = 64 = N/2) */
    {
        int B = 4, N = 128, ell = 2;
        int bad = 0;
        for (int x = 0; x < N; x++) {
            for (int y = 0; y < N; y++) {
                int cx = x, cy = y;
                /* T_2^H: x += (B^2*ell/2) * 1_{x mod ell >= ell/2} */
                int sig = ((cx % ell) >= ell / 2) ? 1 : 0;
                cx = (cx + sig * (B * B * ell / 2)) % N;
                /* S_stair^V: y += ell * floor(B * cx / ell) */
                cy = (cy + ell * ((B * cx) / ell)) % N;
                /* (T_2^H)^-1 */
                sig = ((cx % ell) >= ell / 2) ? 1 : 0;
                cx = (cx - sig * (B * B * ell / 2) + N) % N;
                /* (S_stair^V)^-1 */
                cy = (cy - ell * ((B * cx) / ell) % N + N) % N;

                int ey = (y + (((x % ell) >= ell / 2) ? (N / 2) : 0)) % N;
                if (cx != x || cy != ey) bad++;
            }
        }
        printf("T_3 (B=4, N=128, ell=1/64): mismatches = %d / %d (exact shift N/2 on odd half-cols, cost 16B=64)\n",
               bad, N * N);
    }
}

int main(void) {
    test_counterexample_16();
    test_corrected_mini_m();
    test_commutators_grid();
    return 0;
}
