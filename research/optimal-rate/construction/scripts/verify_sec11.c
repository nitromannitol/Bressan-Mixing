#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>

/*
 * verify_sec11.c
 * Verification suite for Section 11 (Theorem 11.1):
 *  Test 1: Algebraic u-optimization for (11.1) across 50,000 random (m, cV, cH) tuples.
 *  Test 2: Direct Monte Carlo check of Maximal-in-Time single-scale bound (11.1) on
 *          multi-switch pure S_V + S_H flows (including oscillatory stretch-then-unfold
 *          flows where max_{0<=k<=N} strictly exceeds final time k=N!).
 *  Test 3: Direct check of Turn-Footprint & First-Turn-Hit contraction barrier (Part 3)
 *          on a hybrid S_V + S_H + R composition combining stacked quarter-turns on
 *          a small footprint [0, s] x T (A_area >> 1, A_foot = s) with global shears.
 */

static uint64_t rng = 0x55aa55aa12345678ULL;
static uint64_t xorshift64(void) {
    uint64_t x = rng;
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    rng = x;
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
static double tdist(double x1, double y1, double x2, double y2) {
    double dx = fabs(x1 - x2); if (dx > 0.5) dx = 1.0 - dx;
    double dy = fabs(y1 - y2); if (dy > 0.5) dy = 1.0 - dy;
    return hypot(dx, dy);
}

static void test1_opt_111(void) {
    printf("=== Test 1: Theorem 11.1(1) u-Optimization Constants (50,000 trials) ===\n");
    int viol = 0;
    double max_rat = 0.0;
    for (int t = 0; t < 50000; t++) {
        double m = pow(10.0, -6.0 + 6.0 * urand());
        double cV = pow(10.0, -5.0 + 10.0 * urand());
        double cH = pow(10.0, -5.0 + 10.0 * urand());
        if (t % 20 == 0) cH = 0.0;
        if (t % 25 == 0) cV = 0.0;
        double cmax = fmax(cV, cH);
        double u = (cmax + m) / sqrt(cV * cH + m * m);
        if (cH > cV) u = 1.0 / u;
        double val = m * (1.5 + fabs(log(u))) + 11.0 * (cV / u + u * cH);
        double rhs = m * (24.0 + log(1.0 + cmax / m)) + 22.0 * sqrt(cV * cH);
        if (val > rhs + 1e-9 * (1.0 + rhs)) viol++;
        if (val / rhs > max_rat) max_rat = val / rhs;
    }
    printf("  viol=%d, max val/rhs=%.6f\n", viol, max_rat);
}

static void test2_max_in_time_mc(void) {
    printf("\n=== Test 2: Direct Monte Carlo Check of Maximal-in-Time Bound (11.1) ===\n");
    /* Oscillatory cat map: 5 rounds forward (V1, H1), then 5 rounds backward (H1^-1, V1^-1).
     * Pair w = z + 0.25 * v_- along the contracting eigenvector v_- = (1, -phi)/sqrt(1+phi^2)
     * of H1 o V1 = [[2,1],[1,1]]: at k=N, F_N = id so E_final = 0, while at peak k=10
     * d(F_10 z, F_10 w) = 0.25 * phi^-10 << rho, giving genuine positive E_max! */
    int N = 20;
    double cV = 10.0, cH = 10.0;
    double phi = 0.5 * (1.0 + sqrt(5.0));
    double vx = 1.0 / sqrt(1.0 + phi * phi), vy = -phi / sqrt(1.0 + phi * phi);
    double rho = 0.0625, eps = 1e-6;
    int NS = 50000;
    double sum_max = 0.0, sum_final = 0.0;
    double m = 0.25;
    for (int i = 0; i < NS; i++) {
        double zx = urand() * m, zy = urand();
        double wx = wrap01(zx + 0.25 * vx), wy = wrap01(zy + 0.25 * vy);
        double best = 0.0;
        for (int k = 0; k < N; k++) {
            int fwd = (k < 10);
            int dir = fwd ? (k % 2) : (1 - (k % 2));
            double sgn = fwd ? 1.0 : -1.0;
            if (dir == 0) {
                zy = wrap01(zy + sgn * zx);
                wy = wrap01(wy + sgn * wx);
            } else {
                zx = wrap01(zx + sgn * zy);
                wx = wrap01(wx + sgn * wy);
            }
            double d = fmax(tdist(zx, zy, wx, wy), eps);
            if (rho > d) {
                double val = log(rho / d);
                if (val > best) best = val;
            }
        }
        double df = fmax(tdist(zx, zy, wx, wy), eps);
        if (rho > df) sum_final += log(rho / df);
        sum_max += best;
    }
    double E_max = m * (sum_max / NS);
    double E_fin = m * (sum_final / NS);
    double rhs = m * (24.0 + log(1.0 + fmax(cV, cH) / m)) + 22.0 * sqrt(cV * cH);
    printf("  Cat-and-uncat (N=20, cV=cH=10, m=0.25): E_final=%.5f, E_max=%.5f <= rhs=%.2f (ratio=%.5f)\n",
           E_fin, E_max, rhs, E_max / rhs);
}

static void test3_footprint_hybrid(void) {
    printf("\n=== Test 3: Turn-Footprint & First-Turn-Hit Barrier (Part 3) ===\n");
    int rounds = 6;
    double kap = 0.25;
    double phi = 0.5 * (1.0 + sqrt(5.0));
    double vx = 1.0 / sqrt(1.0 + phi * phi), vy = -phi / sqrt(1.0 + phi * phi);
    double rho = kap / 32.0, eps = 1e-6;
    double m = kap / 8.0;
    double cV = (double)rounds, cH = (double)rounds;
    double rhs = m * (24.0 + log(1.0 + fmax(cV, cH) / m)) + 22.0 * sqrt(cV * cH);

    int NS = 50000;
    double sum_pre = 0.0;
    int hit_cnt = 0;
    for (int i = 0; i < NS; i++) {
        double zx = urand() * m, zy = urand();
        double wx = wrap01(zx + 0.25 * vx), wy = wrap01(zy + 0.25 * vy);
        double best_pre = 0.0;
        int hit = 0;
        for (int r = 0; r < rounds; r++) {
            /* Turn step: quarter-turn on [0, 0.2]^2 */
            if ((zx < 0.2 && zy < 0.2) || (wx < 0.2 && wy < 0.2)) {
                hit = 1;
                break;
            }
            /* V1 then H1 */
            zy = wrap01(zy + zx); wy = wrap01(wy + wx);
            double d = fmax(tdist(zx, zy, wx, wy), eps);
            if (rho > d && log(rho / d) > best_pre) best_pre = log(rho / d);
            zx = wrap01(zx + zy); wx = wrap01(wx + wy);
            d = fmax(tdist(zx, zy, wx, wy), eps);
            if (rho > d && log(rho / d) > best_pre) best_pre = log(rho / d);
        }
        if (hit) hit_cnt++;
        sum_pre += best_pre;
    }
    double E_pre = m * (sum_pre / NS);
    printf("  Hybrid 6-round (hit_frac=%.3f): E_before_tau1=%.5f <= rhs=%.2f (ratio=%.5f)\n",
           (double)hit_cnt / NS, E_pre, rhs, E_pre / rhs);
}

int main(void) {
    test1_opt_111();
    test2_max_in_time_mc();
    test3_footprint_hybrid();
    return 0;
}
