#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>

/* Fast xorshift64 RNG */
static uint64_t rng_state = 12345678901234567ULL;
static inline uint64_t xorshift64(void) {
    uint64_t x = rng_state;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    return rng_state = x;
}
static inline double randu(void) {
    return (xorshift64() >> 11) * (1.0 / 9007199254740992.0);
}

static inline double mod1(double x) {
    x -= floor(x);
    return x < 0.0 ? x + 1.0 : x;
}

static inline double torus_dist(double x1, double y1, double x2, double y2) {
    double dx = fabs(x1 - x2);
    if (dx > 0.5) dx = 1.0 - dx;
    double dy = fabs(y1 - y2);
    if (dy > 0.5) dy = 1.0 - dy;
    return hypot(dx, dy);
}

#define M_GRID 4096
#define MAX_SHEARS 64

typedef struct {
    int kind; /* 0 = V, 1 = H */
    double g[M_GRID];
} Shear;

static double shear_tv(const double *g) {
    double tv = 0.0;
    for (int i = 0; i < M_GRID; i++) {
        int j = (i + 1) % M_GRID;
        tv += fabs(g[j] - g[i]);
    }
    return tv;
}

static void eval_pairs(int K, const double *ux, const double *uy,
                       const double *vx, const double *vy,
                       int n_shears, const Shear *sh,
                       double m, double eps, double *out_E, double *out_c) {
    double c = 0.0;
    for (int s = 0; s < n_shears; s++) c += shear_tv(sh[s].g);
    double sum_log = 0.0;
    for (int k = 0; k < K; k++) {
        double x1 = ux[k], y1 = uy[k], x2 = vx[k], y2 = vy[k];
        double d0 = torus_dist(x1, y1, x2, y2);
        if (d0 < eps) d0 = eps;
        for (int s = 0; s < n_shears; s++) {
            if (sh[s].kind == 0) {
                int i1 = ((int)(x1 * M_GRID)) & (M_GRID - 1);
                int i2 = ((int)(x2 * M_GRID)) & (M_GRID - 1);
                y1 = mod1(y1 + sh[s].g[i1]);
                y2 = mod1(y2 + sh[s].g[i2]);
            } else {
                int i1 = ((int)(y1 * M_GRID)) & (M_GRID - 1);
                int i2 = ((int)(y2 * M_GRID)) & (M_GRID - 1);
                x1 = mod1(x1 + sh[s].g[i1]);
                x2 = mod1(x2 + sh[s].g[i2]);
            }
        }
        double d1 = torus_dist(x1, y1, x2, y2);
        if (d1 < eps) d1 = eps;
        if (d1 > d0) sum_log += log(d1 / d0);
    }
    *out_E = m * (sum_log / K);
    *out_c = c;
}

int main(void) {
    const int K = 16000;
    double *ux = malloc(K * sizeof(double));
    double *uy = malloc(K * sizeof(double));
    double *vx = malloc(K * sizeof(double));
    double *vy = malloc(K * sizeof(double));
    Shear *sh = calloc(MAX_SHEARS, sizeof(Shear));

    printf("%-34s %8s %8s %10s %12s %10s %8s\n",
           "Test", "m", "c", "E", "m*log(1+c/m)", "c*sqrt(m)", "E/(b1+b2)");
    printf("------------------------------------------------------------------------------------------------\n");

    /* Test 1: Single V-jump on thin vertical strip of width m */
    double ms1[] = {1.0/64, 1.0/256, 1.0/1024};
    double Bs1[] = {8.0, 16.0, 64.0};
    for (int t = 0; t < 3; t++) {
        double m = ms1[t], B = Bs1[t], c_tgt = B * m;
        for (int k = 0; k < K; k++) {
            ux[k] = randu() * (m * 0.5);
            uy[k] = randu();
            vx[k] = ux[k] + m * 0.5;
            vy[k] = uy[k];
        }
        sh[0].kind = 0;
        for (int i = 0; i < M_GRID; i++) {
            double x = (double)i / M_GRID;
            sh[0].g[i] = (x >= m * 0.5 && x < m) ? c_tgt * 0.5 : 0.0;
        }
        double E, c;
        eval_pairs(K, ux, uy, vx, vy, 1, sh, m, 1e-7, &E, &c);
        double b1 = m * log(1.0 + c / m), b2 = c * sqrt(m);
        printf("%-34s %8.5f %8.5f %10.6f %12.6f %10.6f %8.4f\n",
               "1. Single V-jump on strip", m, c, E, b1, b2, E / (b1 + b2));
    }

    /* Test 2: Localized checkerboard on [0, s]^2, reversed to unmix */
    double ss2[] = {1.0/4, 1.0/8, 1.0/16};
    int dep2[] = {6, 8, 8};
    for (int t = 0; t < 3; t++) {
        double s = ss2[t], m = s * s;
        int d_max = dep2[t];
        int n_sh = 0;
        double w_finest = s;
        for (int lv = 1; lv <= d_max; lv++) {
            double w = s / (double)(1 << lv);
            int wi = (int)(w * M_GRID);
            if (wi < 1) break;
            w_finest = w;
            sh[n_sh].kind = 0;
            for (int i = 0; i < M_GRID; i++) {
                int idx_s = (int)(s * M_GRID);
                sh[n_sh].g[i] = (i < idx_s && ((i / wi) & 1)) ? w : 0.0;
            }
            n_sh++;
            sh[n_sh].kind = 1;
            for (int i = 0; i < M_GRID; i++) {
                int idx_s = (int)(s * M_GRID);
                sh[n_sh].g[i] = (i < idx_s && ((i / wi) & 1)) ? w : 0.0;
            }
            n_sh++;
        }
        /* Reverse shears */
        for (int a = 0; a < n_sh / 2; a++) {
            Shear tmp = sh[a];
            sh[a] = sh[n_sh - 1 - a];
            sh[n_sh - 1 - a] = tmp;
        }
        for (int a = 0; a < n_sh; a++)
            for (int i = 0; i < M_GRID; i++) sh[a].g[i] = -sh[a].g[i];
        for (int k = 0; k < K; k++) {
            ux[k] = randu() * (s - w_finest);
            uy[k] = randu() * (s - w_finest);
            vx[k] = ux[k] + w_finest * 0.5;
            vy[k] = uy[k] + w_finest * 0.5;
        }
        double E, c;
        eval_pairs(K, ux, uy, vx, vy, n_sh, sh, m, 1e-7, &E, &c);
        double b1 = m * log(1.0 + c / m), b2 = c * sqrt(m);
        printf("%-34s %8.5f %8.5f %10.6f %12.6f %10.6f %8.4f\n",
               "2. Local checkerboard [0,s]^2", m, c, E, b1, b2, E / (b1 + b2));
    }

    /* Test 3: Global cat map on area m */
    for (int t = 0; t < 3; t++) {
        double m = ms1[t];
        int steps = 5 + 2 * t;
        int n_sh = 2 * steps;
        for (int a = 0; a < steps; a++) {
            sh[2*a].kind = 0;
            sh[2*a+1].kind = 1;
            for (int i = 0; i < M_GRID; i++) {
                sh[2*a].g[i] = (double)i / M_GRID;
                sh[2*a+1].g[i] = (double)i / M_GRID;
            }
        }
        for (int k = 0; k < K; k++) {
            ux[k] = randu() * m;
            uy[k] = randu();
            vx[k] = mod1(ux[k] + 1e-5);
            vy[k] = uy[k];
        }
        double E, c;
        eval_pairs(K, ux, uy, vx, vy, n_sh, sh, m, 1e-7, &E, &c);
        double b1 = m * log(1.0 + c / m), b2 = c * sqrt(m);
        printf("%-34s %8.5f %8.5f %10.6f %12.6f %10.6f %8.4f\n",
               "3. Global cat map on area m", m, c, E, b1, b2, E / (b1 + b2));
    }

    /* Test 4: Commutator T_2 = S_stair^-1 H^-1 S_stair H on [0, m) x T */
    for (int t = 0; t < 2; t++) {
        double m = (t == 0) ? 1.0/64 : 1.0/256;
        double B = (t == 0) ? 16.0 : 32.0;
        double c_tot = B * m;
        int n_steps = 8;
        double step_h = c_tot / (8.0 * n_steps); /* 2*step_h*n_steps = c_tot/4 */
        double dx = c_tot * step_h / 4.0;
        sh[0].kind = 1;
        sh[1].kind = 0;
        sh[2].kind = 1;
        sh[3].kind = 0;
        for (int i = 0; i < M_GRID; i++) {
            double y = (double)i / M_GRID;
            double x = (double)i / M_GRID;
            double valH = (fmod(y, 2.0 * step_h) >= step_h) ? dx : 0.0;
            double valS = (x < m) ? (2.0 * step_h) * floor(n_steps * x / m) : 0.0;
            sh[0].g[i] = valH;
            sh[1].g[i] = valS;
            sh[2].g[i] = -valH;
            sh[3].g[i] = -valS;
        }
        for (int k = 0; k < K; k++) {
            ux[k] = randu() * m;
            uy[k] = randu();
            vx[k] = ux[k];
            vy[k] = mod1(uy[k] + step_h);
        }
        double E, c;
        eval_pairs(K, ux, uy, vx, vy, 4, sh, m, 1e-7, &E, &c);
        double b1 = m * log(1.0 + c / m), b2 = c * sqrt(m);
        printf("%-34s %8.5f %8.5f %10.6f %12.6f %10.6f %8.4f\n",
               "4. Commutator T2 on strip", m, c, E, b1, b2, E / (b1 + b2));
    }

    /* Test 5: Random adversarial search over 400 V+H compositions */
    double best_r = 0.0, best_m = 0, best_c = 0, best_E = 0, best_b1 = 0, best_b2 = 0;
    for (int trial = 0; trial < 400; trial++) {
        double m = pow(2.0, -(4 + (int)(randu() * 7))); /* 1/16 to 1/1024 */
        int n_sh = 2 + (int)(randu() * 15);
        for (int a = 0; a < n_sh; a++) {
            sh[a].kind = a & 1;
            int mode = (int)(randu() * 3);
            double amp = pow(10.0, -3.5 + randu() * 3.0);
            for (int i = 0; i < M_GRID; i++) sh[a].g[i] = 0.0;
            if (mode == 0) {
                int w = 1 + (int)(M_GRID * pow(10.0, -3.0 + randu() * 2.5));
                if (w >= M_GRID) w = M_GRID / 2;
                int p0 = (int)(randu() * M_GRID);
                for (int j = 0; j < w; j++) sh[a].g[(p0 + j) & (M_GRID - 1)] = amp;
            } else if (mode == 1) {
                int per = 2 + (int)(M_GRID * pow(10.0, -3.0 + randu() * 2.5));
                if (per > M_GRID) per = M_GRID;
                double sc = amp * ((double)per / M_GRID);
                for (int i = 0; i < M_GRID; i++)
                    sh[a].g[i] = ((i % per) < per / 2) ? sc : 0.0;
            } else {
                int w = 2 + (int)(M_GRID * pow(10.0, -3.0 + randu() * 2.5));
                if (w >= M_GRID) w = M_GRID / 2;
                int p0 = (int)(randu() * M_GRID);
                for (int j = 0; j < w; j++)
                    sh[a].g[(p0 + j) & (M_GRID - 1)] = amp * ((double)j / w);
            }
        }
        int shape = trial & 1;
        double delta = pow(10.0, -5.0 + randu() * 3.5);
        int K_fast = 2000;
        for (int k = 0; k < K_fast; k++) {
            if (shape == 0) {
                ux[k] = randu() * m;
                uy[k] = randu();
            } else {
                double s = sqrt(m);
                ux[k] = randu() * s;
                uy[k] = randu() * s;
            }
            vx[k] = mod1(ux[k] + delta);
            vy[k] = mod1(uy[k] + delta);
        }
        double E, c;
        eval_pairs(K_fast, ux, uy, vx, vy, n_sh, sh, m, 1e-6, &E, &c);
        if (c > 1e-9) {
            double b1 = m * log(1.0 + c / m), b2 = c * sqrt(m);
            double r = E / (b1 + b2);
            if (r > best_r) {
                best_r = r; best_m = m; best_c = c; best_E = E; best_b1 = b1; best_b2 = b2;
            }
        }
    }
    printf("%-34s %8.5f %8.5f %10.6f %12.6f %10.6f %8.4f\n",
           "5. Best random V+H (400 trials)", best_m, best_c, best_E, best_b1, best_b2, best_r);

    free(ux); free(uy); free(vx); free(vy); free(sh);
    return 0;
}
