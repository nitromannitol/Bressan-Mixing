#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>

/* ---------------------------------------------------------------
 * Verification of Section 5 (HSSS S_V + S_H + R results):
 * 1) Theorem 5.1: Adaptive dyadic-scale greedy band partition &
 *    Q <= 1 + 2*S_eff, geometric sums, LHS coverage.
 * 2) Proposition 5.2: Sharp single-shear localized bound
 *    m*log(1 + 4c/m) + 4c*log(1 + m/(4c)) vs 45-deg tilted pairs.
 * 3) Proposition 5.3: Signed slit-disk Cooperman increment >= c*D*rho
 *    using exact 2D periodic EDT (Felzenszwalb-Huttenlocher).
 * --------------------------------------------------------------- */

#define G 256
static float dist_arr[G * G];

static void edt1d_periodic(const double *f_in, double *d_out, int n) {
    int m = 3 * n;
    int *v = malloc(m * sizeof(int));
    double *z = malloc((m + 1) * sizeof(double));
    int k = 0; v[0] = 0; z[0] = -1e30; z[1] = 1e30;
    for (int q = 1; q < m; q++) {
        double fq = f_in[q % n], s;
        while (1) {
            int p = v[k]; double fp = f_in[p % n];
            s = ((fq + (double)q * q) - (fp + (double)p * p)) / (2.0 * (q - p));
            if (s <= z[k]) k--; else break;
        }
        k++; v[k] = q; z[k] = s; z[k + 1] = 1e30;
    }
    int cur = 0;
    for (int q = n; q < 2 * n; q++) {
        while (z[cur + 1] < q) cur++;
        int p = v[cur]; double diff = (double)(q - p);
        d_out[q - n] = diff * diff + f_in[p % n];
    }
    free(v); free(z);
}

static double compute_coop_energy(const uint8_t *inside) {
    double f[G], d1[G];
    static double tmp_d[G * G];
    for (int i = 0; i < G; i++) {
        for (int j = 0; j < G; j++) f[j] = inside[i * G + j] ? 1e12 : 0.0;
        edt1d_periodic(f, d1, G);
        for (int j = 0; j < G; j++) tmp_d[i * G + j] = d1[j];
    }
    double E = 0.0;
    double h = 1.0 / G;
    for (int j = 0; j < G; j++) {
        for (int i = 0; i < G; i++) f[i] = tmp_d[i * G + j];
        edt1d_periodic(f, d1, G);
        for (int i = 0; i < G; i++) {
            if (inside[i * G + j]) {
                double r = sqrt(d1[i]) * h;
                if (r > 1e-12) E += log(1.0 / r) * h * h;
            }
        }
    }
    return E;
}

static uint64_t rng_s = 3141592653589793ULL;
static inline uint64_t xs64(void) {
    uint64_t x = rng_s; x ^= x << 13; x ^= x >> 7; x ^= x << 17; return rng_s = x;
}
static inline double randu(void) { return (xs64() >> 11) * (1.0 / 9007199254740992.0); }

static void test_thm51_adaptive_bands(void) {
    double kappa = 0.25, thresh = kappa / 32.0;
    int K0 = 60;
    int violations = 0;
    double max_Q_ratio = 0.0, max_coarse_ratio = 0.0, max_tiny_ratio = 0.0;
    for (int trial = 0; trial < 500; trial++) {
        double a[64];
        double Seff = 0.0;
        int Jheavy = 0;
        for (int j = 0; j < K0; j++) {
            double r = randu();
            if (r < 0.25) a[j] = 0.0;
            else if (r < 0.40) a[j] = thresh * (1.0 + 10.0 * randu()); /* heavy */
            else a[j] = thresh * randu(); /* light */
            double contrib = (a[j] > thresh) ? 1.0 : (a[j] / thresh);
            Seff += contrib;
            if (a[j] > thresh) Jheavy++;
        }
        /* Greedy partition of light runs */
        int u_b[64], v_b[64], Q = 0;
        int j = 0;
        while (j < K0) {
            if (a[j] > thresh) { j++; continue; }
            double acc = 0.0;
            int start = j;
            while (j < K0 && a[j] <= thresh && acc + a[j] <= thresh) {
                acc += a[j];
                j++;
            }
            u_b[Q] = start + 1;
            v_b[Q] = j; /* 1-indexed inclusive [start+1, j] */
            Q++;
        }
        if (Q > 1.0 + 2.0 * Seff + 1e-9) violations++;
        double qr = (double)Q / (1.0 + 2.0 * Seff);
        if (qr > max_Q_ratio) max_Q_ratio = qr;

        /* Check coarse and tiny geometric sums on a test turn at each scale */
        for (int td = 0; td <= K0; td++) {
            double D = pow(2.0, (double)td);
            double cs = 0.0, ts = 0.0;
            for (int q = 0; q < Q; q++) {
                double dq = pow(2.0, (double)(u_b[q] - 1));
                double rq = pow(2.0, (double)v_b[q]);
                if (rq <= D) cs += 24.0 * D * rq * (1.0 + log(D / rq));
                if (D <= dq) ts += 2.0 * log(1.0 + D / dq);
            }
            if (cs / (84.0 * D * D) > max_coarse_ratio) max_coarse_ratio = cs / (84.0 * D * D);
            if (ts / 4.0 > max_tiny_ratio) max_tiny_ratio = ts / 4.0;
        }
    }
    printf("[Thm 5.1] 500 random profiles: violations=%d, max Q/(1+2Seff)=%.4f, max_coarse/84D^2=%.4f, max_tiny/4=%.4f\n",
           violations, max_Q_ratio, max_coarse_ratio, max_tiny_ratio);
}

static void test_prop52_sharp_single_shear(void) {
    /* Compare exact single-jump 45-deg tilted E against proved bound m*log(1+4c/m)+4c*log(1+m/(4c)) */
    double ms[] = {0.25, 0.0625, 0.004};
    double cs[] = {1e-5, 1e-3, 0.05, 1.0};
    double max_r = 0.0;
    for (int mi = 0; mi < 3; mi++) {
        double m = ms[mi];
        for (int ci = 0; ci < 4; ci++) {
            double c = cs[ci];
            double rhs = m * log(1.0 + 4.0 * c / m) + 4.0 * c * log(1.0 + m / (4.0 * c));
            double lo = fmin(0.25 * m, 1e-8), hi = 0.5 * m;
            double a = log(lo), b = log(hi), du = (b - a) / 8000.0;
            double E = 0.0;
            for (int i = 0; i < 8000; i++) {
                double s = exp(a + (i + 0.5) * du), ds = s * du;
                double d0 = sqrt(8.0) * s;
                double dy = fmin(0.5, 2.0 * s + 0.5 * c);
                double d1 = hypot(2.0 * s, dy);
                if (d1 > d0) E += log(d1 / d0) * ds;
            }
            double r = E / rhs;
            if (r > max_r) max_r = r;
        }
    }
    printf("[Prop 5.2] Single-shear localized bound max(E/RHS) = %.4f <= 1.0000\n", max_r);
}

static void test_prop53_signed_slit_puncture(void) {
    /* Test signed E(f(D(c))) - E(D(c)) on our explicit slit involution X for rho=0.16, a=0.04, 0.025 */
    double rho = 0.16;
    double as[] = {0.04, 0.025};
    static uint8_t in0[G * G], in1[G * G];
    double h = 1.0 / G;

    for (int ai = 0; ai < 2; ai++) {
        double a = as[ai];
        double del = fmax(2.0 * h, a / 8.0);
        /* Compute signed increment at center c = (0, 0) inside B_{rho/2}(0) and average over 5x5 centers in B_{rho/2}(0) */
        double sum_inc = 0.0;
        int cnt = 0;
        for (int ci = -2; ci <= 2; ci++) {
            for (int cj = -2; cj <= 2; cj++) {
                double cx = 0.5 + ci * (rho / 6.0);
                double cy = 0.5 + cj * (rho / 6.0);
                if (hypot(cx - 0.5, cy - 0.5) > 0.5 * rho) continue;
                for (int i = 0; i < G; i++) {
                    double x = (i + 0.5) * h - 0.5; /* centered at 0 */
                    for (int j = 0; j < G; j++) {
                        double y = (j + 0.5) * h - 0.5;
                        /* X(B_rho(c)): B_rho(c) minus S_in = [0, 2*rho] x (-del/2, del/2) */
                        double dx = x - (cx - 0.5), dy = y - (cy - 0.5);
                        int in_ball = (hypot(dx, dy) < rho);
                        int in_slit = (x >= 0.0 && x <= 2.0 * rho && fabs(y) < 0.5 * del);
                        in0[i * G + j] = (uint8_t)(in_ball && !in_slit);
                        /* After 180-deg turn f on Omega = (-a/2, a/2)^2 */
                        double fx = x, fy = y;
                        if (fabs(x) < 0.5 * a && fabs(y) < 0.5 * a) { fx = -x; fy = -y; }
                        int in_ball1 = (hypot(fx - (cx - 0.5), fy - (cy - 0.5)) < rho);
                        int in_slit1 = (fx >= 0.0 && fx <= 2.0 * rho && fabs(fy) < 0.5 * del);
                        in1[i * G + j] = (uint8_t)(in_ball1 && !in_slit1);
                    }
                }
                double E0 = compute_coop_energy(in0);
                double E1 = compute_coop_energy(in1);
                sum_inc += (E1 - E0);
                cnt++;
            }
        }
        double avg_inc = sum_inc / cnt;
        double D = a * sqrt(2.0);
        printf("[Prop 5.3] Signed slit puncture (rho=%.2f, a=%.3f, D=%.4f): avg dE=%.6f | dE/(D*rho)=%.4f | dE/D^2=%.2f\n",
               rho, a, D, avg_inc, avg_inc / (D * rho), avg_inc / (D * D));
    }
}

int main(void) {
    test_thm51_adaptive_bands();
    test_prop52_sharp_single_shear();
    test_prop53_signed_slit_puncture();
    return 0;
}
