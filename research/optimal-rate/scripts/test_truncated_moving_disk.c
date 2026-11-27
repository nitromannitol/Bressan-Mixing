#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>

#define G 256
#define PI 3.14159265358979323846

typedef struct { double x, y; } Pt;

static inline double wrap1(double a) {
    a = fmod(a, 1.0);
    if (a < 0.0) a += 1.0;
    return a;
}

static inline double d1(double a, double b) {
    double d = fabs(a - b);
    return d > 0.5 ? 1.0 - d : d;
}

static inline double d2(Pt a, Pt b) {
    double dx = d1(a.x, b.x), dy = d1(a.y, b.y);
    return sqrt(dx * dx + dy * dy);
}

enum MoveType { V_SHEAR = 0, H_SHEAR = 1, RECT_HALF = 2, SQ_QUARTER = 3 };

typedef struct {
    int type;
    /* For shear: piecewise linear/step profile */
    double a, b, shift; /* strip [a, b] shifted by shift, or ramp if ramp=1 */
    int ramp;
    /* For rect: [x0, x0+w] x [y0, y0+h] */
    double x0, y0, w, h;
    int dir; /* +1 or -1 for quarter turn */
    double D, area, cost;
} Move;

static Pt apply_move(const Move *m, Pt p, int inv) {
    double s = inv ? -m->shift : m->shift;
    if (m->type == V_SHEAR) {
        if (!m->ramp) {
            double u = wrap1(p.x - m->a);
            if (u < m->b - m->a) p.y = wrap1(p.y + s);
        } else {
            double u = wrap1(p.x - m->a);
            double L = m->b - m->a;
            if (u < L) {
                /* triangle tent: rises from 0 to s on [0, L/2], falls back to 0 on [L/2, L] */
                double val = (u < 0.5 * L) ? (2.0 * u / L) : (2.0 * (L - u) / L);
                p.y = wrap1(p.y + s * val);
            }
        }
        return p;
    } else if (m->type == H_SHEAR) {
        if (!m->ramp) {
            double u = wrap1(p.y - m->a);
            if (u < m->b - m->a) p.x = wrap1(p.x + s);
        } else {
            double u = wrap1(p.y - m->a);
            double L = m->b - m->a;
            if (u < L) {
                double val = (u < 0.5 * L) ? (2.0 * u / L) : (2.0 * (L - u) / L);
                p.x = wrap1(p.x + s * val);
            }
        }
        return p;
    } else if (m->type == RECT_HALF) {
        double dx = wrap1(p.x - m->x0), dy = wrap1(p.y - m->y0);
        if (dx > 0.0 && dx < m->w && dy > 0.0 && dy < m->h) {
            p.x = wrap1(m->x0 + m->w - dx);
            p.y = wrap1(m->y0 + m->h - dy);
        }
        return p;
    } else {
        double dx = wrap1(p.x - m->x0), dy = wrap1(p.y - m->y0);
        if (dx > 0.0 && dx < m->w && dy > 0.0 && dy < m->h) {
            int d = inv ? -m->dir : m->dir;
            if (d > 0) {
                p.x = wrap1(m->x0 + m->w - dy);
                p.y = wrap1(m->y0 + dx);
            } else {
                p.x = wrap1(m->x0 + dy);
                p.y = wrap1(m->y0 + m->h - dx);
            }
        }
        return p;
    }
}

static Pt apply_seq(const Move *ms, int nm, Pt p, int inv, double rho_cut) {
    if (!inv) {
        for (int i = 0; i < nm; i++) {
            if ((ms[i].type == RECT_HALF || ms[i].type == SQ_QUARTER) && ms[i].D < rho_cut)
                continue;
            p = apply_move(&ms[i], p, 0);
        }
    } else {
        for (int i = nm - 1; i >= 0; i--) {
            if ((ms[i].type == RECT_HALF || ms[i].type == SQ_QUARTER) && ms[i].D < rho_cut)
                continue;
            p = apply_move(&ms[i], p, 1);
        }
    }
    return p;
}

/* Exact 1D periodic squared-distance transform on length G */
static void edt1d_periodic(const double *f, double *out, int n) {
    /* Duplicate to 3n and take middle n using Felzenszwalb-Huttenlocher */
    static int v[3 * G];
    static double z[3 * G + 1];
    static double f3[3 * G];
    for (int i = 0; i < n; i++) f3[i] = f3[i + n] = f3[i + 2 * n] = f[i];
    int m = 3 * n;
    int k = 0;
    v[0] = 0;
    z[0] = -1e30;
    z[1] = 1e30;
    for (int q = 1; q < m; q++) {
        double s;
        while (1) {
            int p = v[k];
            s = ((f3[q] + (double)q * q) - (f3[p] + (double)p * p)) / (2.0 * (q - p));
            if (s <= z[k]) {
                k--;
            } else {
                break;
            }
        }
        k++;
        v[k] = q;
        z[k] = s;
        z[k + 1] = 1e30;
    }
    k = 0;
    for (int q = n; q < 2 * n; q++) {
        while (z[k + 1] < q) k++;
        int p = v[k];
        double dq = (double)(q - p);
        out[q - n] = dq * dq + f3[p];
    }
}

static double dist_grid[G][G];
static double tmp_grid[G][G];
static uint8_t in_D[G][G];

/* Compute Euclidean distance to D^c on GxG torus grid */
static void compute_dist_to_Dc(void) {
    double col[G], out[G];
    const double INF = 1e12;
    for (int ix = 0; ix < G; ix++) {
        for (int iy = 0; iy < G; iy++) col[iy] = in_D[ix][iy] ? INF : 0.0;
        edt1d_periodic(col, out, G);
        for (int iy = 0; iy < G; iy++) tmp_grid[ix][iy] = out[iy];
    }
    for (int iy = 0; iy < G; iy++) {
        for (int ix = 0; ix < G; ix++) col[ix] = tmp_grid[ix][iy];
        edt1d_periodic(col, out, G);
        for (int ix = 0; ix < G; ix++) dist_grid[ix][iy] = sqrt(out[ix]) / (double)G;
    }
}

static uint64_t rng_state = 123456789ULL;
static double urand(void) {
    rng_state = rng_state * 6364136223846793005ULL + 1442695040888963407ULL;
    return (double)(rng_state >> 11) * (1.0 / (double)(1ULL << 53));
}

static void run_test(const char *name, const Move *ms, int nm, double rho, double delta, int nc_grid) {
    double AS = 0.0, AC_big = 0.0, fine_log = 0.0;
    for (int i = 0; i < nm; i++) {
        if (ms[i].type == V_SHEAR || ms[i].type == H_SHEAR) {
            AS += ms[i].cost;
        } else if (ms[i].D >= rho) {
            AC_big += ms[i].D * ms[i].D;
        } else {
            fine_log += ms[i].area * log(1.0 + ms[i].D / delta);
        }
    }
    double RHS = 1.5 + 11.0 * AS + 15.0 * AC_big + fine_log;

    /* Precompute F_N(u) and tilde_F_N^{-1}(z) on GxG grid */
    static Pt F_fwd[G][G], Ft_inv[G][G];
    for (int ix = 0; ix < G; ix++) {
        for (int iy = 0; iy < G; iy++) {
            Pt p = { (ix + 0.5) / G, (iy + 0.5) / G };
            F_fwd[ix][iy] = apply_seq(ms, nm, p, 0, 0.0);
            Ft_inv[ix][iy] = apply_seq(ms, nm, p, 1, rho);
        }
    }

    double sum_phi = 0.0;
    int nc = nc_grid * nc_grid;
    for (int cx = 0; cx < nc_grid; cx++) {
        for (int cy = 0; cy < nc_grid; cy++) {
            Pt c = { (cx + 0.5) / nc_grid, (cy + 0.5) / nc_grid };
            for (int ix = 0; ix < G; ix++) {
                for (int iy = 0; iy < G; iy++) {
                    in_D[ix][iy] = (d2(Ft_inv[ix][iy], c) < rho) ? 1 : 0;
                }
            }
            compute_dist_to_Dc();
            double phi = 0.0;
            for (int ix = 0; ix < G; ix++) {
                for (int iy = 0; iy < G; iy++) {
                    Pt u = { (ix + 0.5) / G, (iy + 0.5) / G };
                    if (d2(u, c) < rho) {
                        Pt z = F_fwd[ix][iy];
                        int jx = (int)(z.x * G) % G;
                        int jy = (int)(z.y * G) % G;
                        double r = dist_grid[jx][jy];
                        double m = r > delta ? r : delta;
                        if (m < rho) phi += log(rho / m);
                    }
                }
            }
            sum_phi += phi / ((double)G * G);
        }
    }
    double LHS = (sum_phi / nc) / (PI * rho * rho);
    printf("  %-34s rho=%.3f del=%.4f | LHS=%6.3f RHS=%7.3f (AS=%.2f ACb=%.2f fine=%.2f) ratio=%.4f %s\n",
           name, rho, delta, LHS, RHS, AS, AC_big, fine_log, LHS / RHS, LHS <= RHS ? "OK" : "FAIL!");
}

int main(void) {
    printf("=== Testing Theorem 5.1 (Truncated Moving-Disk Bound) on %dx%d grid ===\n", G, G);

    /* Test 1: Random interleaved V-shears, H-shears, big & tiny turns */
    for (int trial = 0; trial < 3; trial++) {
        Move ms[120];
        int nm = 80 + 20 * trial;
        for (int i = 0; i < nm; i++) {
            double r = urand();
            if (r < 0.25) {
                ms[i].type = V_SHEAR;
                ms[i].ramp = (urand() < 0.5);
                ms[i].a = urand();
                ms[i].b = ms[i].a + 0.1 + 0.4 * urand();
                ms[i].shift = (urand() - 0.5) * 0.2;
                ms[i].cost = 2.0 * fabs(ms[i].shift);
            } else if (r < 0.50) {
                ms[i].type = H_SHEAR;
                ms[i].ramp = (urand() < 0.5);
                ms[i].a = urand();
                ms[i].b = ms[i].a + 0.1 + 0.4 * urand();
                ms[i].shift = (urand() - 0.5) * 0.2;
                ms[i].cost = 2.0 * fabs(ms[i].shift);
            } else if (r < 0.65) {
                ms[i].type = RECT_HALF;
                ms[i].x0 = urand(); ms[i].y0 = urand();
                ms[i].w = 0.08 + 0.14 * urand();
                ms[i].h = 0.08 + 0.14 * urand();
                ms[i].D = sqrt(ms[i].w * ms[i].w + ms[i].h * ms[i].h);
                ms[i].area = ms[i].w * ms[i].h;
            } else {
                ms[i].type = SQ_QUARTER;
                ms[i].x0 = urand(); ms[i].y0 = urand();
                ms[i].w = ms[i].h = 0.015 + 0.04 * urand();
                ms[i].dir = (urand() < 0.5) ? 1 : -1;
                ms[i].D = sqrt(2.0) * ms[i].w;
                ms[i].area = ms[i].w * ms[i].h;
            }
        }
        char buf[64];
        snprintf(buf, sizeof(buf), "random_mix_trial_%d", trial);
        run_test(buf, ms, nm, 0.15, 0.01, 8);
        run_test(buf, ms, nm, 0.10, 0.005, 8);
    }

    /* Test 2: Adversarial local cat map on [0,0.25]^2 + 20 layers of tiny turns inside [0,0.25]^2 */
    {
        Move ms[500];
        int nm = 0;
        for (int it = 0; it < 3; it++) {
            ms[nm++] = (Move){ V_SHEAR, 0.0, 0.25, 0.125, 1, 0, 0, 0, 0, 0, 0, 0, 0.25 };
            ms[nm++] = (Move){ H_SHEAR, 0.0, 0.25, 0.125, 1, 0, 0, 0, 0, 0, 0, 0, 0.25 };
        }
        for (int layer = 0; layer < 8; layer++) {
            for (int ix = 0; ix < 5; ix++) {
                for (int iy = 0; iy < 5; iy++) {
                    double s = 0.05;
                    ms[nm++] = (Move){ SQ_QUARTER, 0, 0, 0, 0, ix * s, iy * s, s, s, 1, sqrt(2.0)*s, s*s, 0 };
                }
            }
        }
        run_test("adversarial_local_cat+tiny_turns", ms, nm, 0.20, 0.005, 8);
        run_test("adversarial_local_cat+tiny_turns", ms, nm, 0.15, 0.002, 8);
    }

    /* Test 3: Global Arnold cat map (2 steps) + dense tiny turns (1 layer of 16x16 squares) */
    {
        Move ms[300];
        int nm = 0;
        /* Full-torus tent shears (TV = 1.0 each) */
        for (int it = 0; it < 2; it++) {
            ms[nm++] = (Move){ V_SHEAR, 0.0, 1.0, 0.5, 1, 0, 0, 0, 0, 0, 0, 0, 1.0 };
            ms[nm++] = (Move){ H_SHEAR, 0.0, 1.0, 0.5, 1, 0, 0, 0, 0, 0, 0, 0, 1.0 };
        }
        double s = 1.0 / 16.0;
        for (int ix = 0; ix < 16; ix++) {
            for (int iy = 0; iy < 16; iy++) {
                ms[nm++] = (Move){ SQ_QUARTER, 0, 0, 0, 0, ix * s, iy * s, s, s, ((ix+iy)&1)?1:-1, sqrt(2.0)*s, s*s, 0 };
            }
        }
        run_test("global_cat2+256_tiny_turns", ms, nm, 0.20, 0.005, 8);
        run_test("global_cat2+256_tiny_turns", ms, nm, 0.15, 0.002, 8);
    }

    return 0;
}
