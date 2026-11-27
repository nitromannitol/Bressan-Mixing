#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdint.h>

/* ---------------------------------------------------------------
 * Exact Discrete Grid Explorer for S_V + S_H + R on (Z/NZ)^2
 *
 * Tests:
 * 1) Exact verification of sweeping-parallel-bands baseline on N = B^J
 * 2) 2D hybrid / commutator / alternating-shear-plus-turn constructions
 * 3) Stochastic beam/annealing search on N = 8, 16 for minimum-cost
 *    compositions carrying A_1 to mixed sets (scale 1/N) in S_V + S_H + R.
 * --------------------------------------------------------------- */

static uint64_t rng_s = 12345678987654321ULL;
static inline uint64_t xs64(void) {
    uint64_t x = rng_s;
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    return rng_s = x;
}
static inline int randi(int n) { return (int)(xs64() % (uint64_t)n); }
static inline double randu(void) { return (xs64() >> 11) * (1.0 / 9007199254740992.0); }

/* State: grid[x * N + y] in {0, 1}, where A_1 is y < N/2 */
static void init_A1(uint8_t *g, int N) {
    for (int x = 0; x < N; x++)
        for (int y = 0; y < N; y++)
            g[x * N + y] = (y < N / 2) ? 1 : 0;
}

/* Measure mixing quality at block scale b: max deviation from 1/2 over all b x b periodic squares,
   plus fraction of cells differing from checkerboard / stripes A_h */
static double mix_defect_box(const uint8_t *g, int N, int b) {
    double max_dev = 0.0;
    for (int x0 = 0; x0 < N; x0++) {
        for (int y0 = 0; y0 < N; y0++) {
            int cnt = 0;
            for (int dx = 0; dx < b; dx++) {
                int x = (x0 + dx) % N;
                for (int dy = 0; dy < b; dy++) {
                    int y = (y0 + dy) % N;
                    cnt += g[x * N + y];
                }
            }
            double dev = fabs((double)cnt / (b * b) - 0.5);
            if (dev > max_dev) max_dev = dev;
        }
    }
    return max_dev;
}

/* Average squared deviation over all b x b boxes (smooth objective for search) */
static double mix_energy(const uint8_t *g, int N, int b) {
    double sum = 0.0;
    for (int x0 = 0; x0 < N; x0++) {
        for (int y0 = 0; y0 < N; y0++) {
            int cnt = 0;
            for (int dx = 0; dx < b; dx++) {
                int x = (x0 + dx) % N;
                for (int dy = 0; dy < b; dy++) {
                    int y = (y0 + dy) % N;
                    cnt += g[x * N + y];
                }
            }
            double dev = (double)cnt / (b * b) - 0.5;
            sum += dev * dev;
        }
    }
    return sum / (N * N);
}

/* Move types:
 * 0: Vertical step shear: shift [x0, x0+w) vertically by s (cost = 2 * min(|s|, N-|s|) / N)
 * 1: Horizontal step shear: shift [y0, y0+w) horizontally by s (cost = 2 * min(|s|, N-|s|) / N)
 * 2: Square quarter turn (CW or CCW): s x s square at (x0, y0), cost = (s/N)^2
 * 3: Rectangle half turn: w x h rectangle at (x0, y0), cost = (max(w,h)/N)^2
 * 4: Vertical linear/sawtooth shear: g(x) = slope * (x mod p) mod N
 * 5: Horizontal linear/sawtooth shear: h(y) = slope * (y mod p) mod N
 */
typedef struct {
    int type;
    int a, b, c, d;
} Move;

static double apply_move(uint8_t *g, int N, Move m) {
    static uint8_t buf[64 * 64];
    if (m.type == 0) {
        /* Vertical strip shear on x in [a, a+b) mod N by shift c */
        int x0 = m.a, w = m.b, s = ((m.c % N) + N) % N;
        if (w <= 0 || w >= N || s == 0) return 0.0;
        int eff_s = (s <= N - s) ? s : (N - s);
        for (int dx = 0; dx < w; dx++) {
            int x = (x0 + dx) % N;
            for (int y = 0; y < N; y++) buf[y] = g[x * N + ((y - s + N) % N)];
            for (int y = 0; y < N; y++) g[x * N + y] = buf[y];
        }
        return 2.0 * (double)eff_s / N;
    } else if (m.type == 1) {
        /* Horizontal strip shear on y in [a, a+b) mod N by shift c */
        int y0 = m.a, w = m.b, s = ((m.c % N) + N) % N;
        if (w <= 0 || w >= N || s == 0) return 0.0;
        int eff_s = (s <= N - s) ? s : (N - s);
        for (int dy = 0; dy < w; dy++) {
            int y = (y0 + dy) % N;
            for (int x = 0; x < N; x++) buf[x] = g[((x - s + N) % N) * N + y];
            for (int x = 0; x < N; x++) g[x * N + y] = buf[x];
        }
        return 2.0 * (double)eff_s / N;
    } else if (m.type == 2) {
        /* Square quarter turn of side c at (a, b), dir d in {0:CW, 1:CCW} */
        int x0 = m.a, y0 = m.b, s = m.c, dir = m.d;
        for (int i = 0; i < s; i++)
            for (int j = 0; j < s; j++)
                buf[i * s + j] = g[((x0 + i) % N) * N + ((y0 + j) % N)];
        for (int i = 0; i < s; i++) {
            for (int j = 0; j < s; j++) {
                int ni = dir ? (s - 1 - j) : j;
                int nj = dir ? i : (s - 1 - i);
                g[((x0 + ni) % N) * N + ((y0 + nj) % N)] = buf[i * s + j];
            }
        }
        return ((double)s * s) / (N * N);
    } else if (m.type == 3) {
        /* Rectangle half turn of size c x d at (a, b) */
        int x0 = m.a, y0 = m.b, w = m.c, h = m.d;
        for (int i = 0; i < w; i++)
            for (int j = 0; j < h; j++)
                buf[i * h + j] = g[((x0 + i) % N) * N + ((y0 + j) % N)];
        for (int i = 0; i < w; i++)
            for (int j = 0; j < h; j++)
                g[((x0 + w - 1 - i) % N) * N + ((y0 + h - 1 - j) % N)] = buf[i * h + j];
        int mx = (w > h) ? w : h;
        return ((double)mx * mx) / (N * N);
    } else if (m.type == 4) {
        /* Periodic vertical comb: shift even strips of width a by c */
        int w = m.a, s = ((m.c % N) + N) % N;
        if (w <= 0 || 2 * w > N || s == 0) return 0.0;
        int eff_s = (s <= N - s) ? s : (N - s);
        int strips = N / (2 * w);
        for (int k = 0; k < strips; k++) {
            for (int dx = 0; dx < w; dx++) {
                int x = (2 * k * w + dx) % N;
                for (int y = 0; y < N; y++) buf[y] = g[x * N + ((y - s + N) % N)];
                for (int y = 0; y < N; y++) g[x * N + y] = buf[y];
            }
        }
        return 2.0 * strips * (double)eff_s / N;
    } else if (m.type == 5) {
        /* Periodic horizontal comb: shift even rows of height a by c */
        int w = m.a, s = ((m.c % N) + N) % N;
        if (w <= 0 || 2 * w > N || s == 0) return 0.0;
        int eff_s = (s <= N - s) ? s : (N - s);
        int strips = N / (2 * w);
        for (int k = 0; k < strips; k++) {
            for (int dy = 0; dy < w; dy++) {
                int y = (2 * k * w + dy) % N;
                for (int x = 0; x < N; x++) buf[x] = g[((x - s + N) % N) * N + y];
                for (int x = 0; x < N; x++) g[x * N + y] = buf[x];
            }
        }
        return 2.0 * strips * (double)eff_s / N;
    }
    return 0.0;
}

/* Test 1: Pure S_V + S_H exact checkerboard / stripe refinements via commutators vs sweeps */
static void test_structured_2d(void) {
    printf("=== Structured S_V + S_H + R Comparisons ===\n");
    int Ns[] = {8, 16, 32, 64};
    for (int idx = 0; idx < 4; idx++) {
        int N = Ns[idx];
        uint8_t *g = malloc(N * N);

        /* Method A: Pure V + H alternating halving combs (refines by factor 2 per shear pair):
           Starting from A_1 (period N), shift even x-strips of width N/4 by N/4? No, shift
           x in [0, N/2) by N/4, then y in ... Wait: exact cat-map halving!
           To halve period P -> P/2 using 1 V-comb + 1 H-comb? Wait:
           With V-comb of strip width w and shift P/2: turns horizontal stripes of period P into
           checkerboard of w x (P/2); then H-comb of row height P/2 and shift w turns checkerboard
           into vertical stripes of width w? No, turns checkerboard into stripes of period P/2!
           WAIT: let's check cost of V-comb(width=w, shift=P/2) + H-comb(height=P/2, shift=w)!
           Cost(V) = (N / (2w)) * (P / N) = P / (2w). Cost(H) = (N / P) * (2w / N) = 2w / P.
           At w = P/2: Cost(V) = 1, Cost(H) = 1, total cost = 2 per factor-2 halving -> 2*log2(N/2)! */
        init_A1(g, N);
        double cost_vh = 0.0;
        for (int P = N; P >= 4; P /= 2) {
            /* V-comb: shift even strips of width P/2? Wait: if P=N, 2w = N => w = N/2!
               Let's check: shift x in [0, N/2) by N/2 => checkerboard of (N/2) x (N/2).
               Then shift y in even rows of height N/2... wait: to get horizontal stripes of period P/2
               from checkerboard of (P/2) x (P/2): wait, shifting even rows of height P/2 by P/2
               undoes it! Shifting even rows of height P/4 by P/2 gives checkerboard of (P/2) x (P/4)! */
            /* Actually: to halve A_P -> A_{P/2} by pure shears:
               1) V-comb width = P/4, shift = P/2 (cost = N/(P/2) * P/N = 2) -> checkerboard (P/4) x (P/2)
               Wait: let's test the exact commutator [H, S_stair] for B = 2, 4! */
            int w = P / 4;
            if (w < 1) w = 1;
            cost_vh += apply_move(g, N, (Move){4, w, 0, P / 2, 0});
            /* Now shift odd-in-P/4 rows horizontally by w */
            cost_vh += apply_move(g, N, (Move){5, P / 4, 0, w, 0});
        }
        double dev_vh = mix_defect_box(g, N, 2);

        /* Method B: Pure Arnold Cat Map C^k (cost = 2 per step) */
        init_A1(g, N);
        double cost_cat = 0.0;
        int best_k = 0;
        double best_cat_dev = 1.0;
        for (int k = 1; k <= 20; k++) {
            /* Vertical shear y -> y + x mod N (cost 2, sawtooth of slope 1) */
            static uint8_t tmp[64 * 64];
            for (int x = 0; x < N; x++)
                for (int y = 0; y < N; y++)
                    tmp[x * N + ((y + x) % N)] = g[x * N + y];
            memcpy(g, tmp, N * N);
            /* Horizontal shear x -> x + y mod N (cost 2) */
            for (int x = 0; x < N; x++)
                for (int y = 0; y < N; y++)
                    tmp[((x + y) % N) * N + y] = g[x * N + y];
            memcpy(g, tmp, N * N);
            cost_cat += 4.0;
            double d = mix_defect_box(g, N, 2);
            if (d <= 0.25 && best_k == 0) {
                best_k = k;
                best_cat_dev = d;
                break;
            }
        }
        printf("N=%2d (L=log N=%.2f, L/log L=%.2f): VH-comb cost=%.2f (2x2 dev=%.3f) | Cat map C^%d cost=%.2f (2x2 dev=%.3f)\n",
               N, log((double)N), log((double)N) / log(log((double)N)),
               cost_vh, dev_vh, best_k, cost_cat, best_cat_dev);
        free(g);
    }
}

/* Test 2: Stochastic greedy/beam search on N=8 and N=16 allowing ALL moves in S_V + S_H + R
   (strip shears V & H, periodic combs V & H, square quarter turns, rectangle half turns)
   measuring cost-to-mix (2x2 defect <= 0.25) */
static void search_low_cost(int N, int box_b) {
    uint8_t cur[64 * 64], cand[64 * 64], best_g[64 * 64];
    double global_best_cost = 1e9;
    int global_best_steps = 0;

    for (int trial = 0; trial < 30; trial++) {
        init_A1(cur, N);
        double total_cost = 0.0;
        double cur_E = mix_energy(cur, N, box_b);
        int steps = 0;
        while (steps < 40 && mix_defect_box(cur, N, box_b) > 0.25 + 1e-9 && total_cost < global_best_cost) {
            double best_score = -1e9;
            Move best_m = {0, 0, 0, 0, 0};
            double best_mc = 0.0;
            double best_new_E = cur_E;
            /* Sample 400 random candidate moves (V/H strip shears, combs, square/rect turns) */
            for (int s = 0; s < 400; s++) {
                Move m;
                int t = randi(6);
                m.type = t;
                if (t == 0 || t == 1) {
                    m.a = randi(N);
                    m.b = 1 + randi(N - 1);
                    m.c = 1 + randi(N - 1);
                    m.d = 0;
                } else if (t == 2) {
                    int sz = 2 + randi(N - 1);
                    m.a = randi(N); m.b = randi(N); m.c = sz; m.d = randi(2);
                } else if (t == 3) {
                    int w = 1 + randi(N), h = 1 + randi(N);
                    if (w == 1 && h == 1) w = 2;
                    m.a = randi(N); m.b = randi(N); m.c = w; m.d = h;
                } else {
                    /* Periodic comb: power of 2 or divisor of N/2 */
                    int divs[] = {1, 2, 4, 8, 16};
                    int nd = 0;
                    while (nd < 5 && 2 * divs[nd] <= N) nd++;
                    m.a = divs[randi(nd)];
                    m.b = 0;
                    m.c = 1 + randi(N - 1);
                    m.d = 0;
                }
                memcpy(cand, cur, N * N);
                double mc = apply_move(cand, N, m);
                if (mc <= 1e-12) continue;
                double new_E = mix_energy(cand, N, box_b);
                double dE = cur_E - new_E;
                /* Efficiency score: energy drop per unit cost (with tiny noise for exploration) */
                double score = dE / (mc + 0.02) + 0.002 * (randu() - 0.5);
                if (mix_defect_box(cand, N, box_b) <= 0.25 + 1e-9) score += 100.0 / (mc + 0.05);
                if (score > best_score) {
                    best_score = score;
                    best_m = m;
                    best_mc = mc;
                    best_new_E = new_E;
                    memcpy(best_g, cand, N * N);
                }
            }
            if (best_score <= -1e8) break;
            memcpy(cur, best_g, N * N);
            total_cost += best_mc;
            cur_E = best_new_E;
            steps++;
        }
        if (mix_defect_box(cur, N, box_b) <= 0.25 + 1e-9 && total_cost < global_best_cost) {
            global_best_cost = total_cost;
            global_best_steps = steps;
        }
    }
    printf("[Search N=%2d, box=%dx%d] Best cost found = %.4f in %d steps (L=log(N/b)=%.3f)\n",
           N, box_b, box_b, global_best_cost, global_best_steps, log((double)N / box_b));
}

int main(void) {
    test_structured_2d();
    printf("\n=== Stochastic S_V + S_H + R Cost Minimization ===\n");
    search_low_cost(8, 2);
    search_low_cost(16, 2);
    search_low_cost(32, 2);
    return 0;
}
