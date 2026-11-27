#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <complex.h>

#define PI 3.14159265358979323846

/* Simple radix-2 1D FFT */
static void fft1d(double complex *a, int n, int inv) {
    for (int i = 1, j = 0; i < n; i++) {
        int bit = n >> 1;
        for (; j & bit; bit >>= 1) j ^= bit;
        j ^= bit;
        if (i < j) { double complex t = a[i]; a[i] = a[j]; a[j] = t; }
    }
    for (int len = 2; len <= n; len <<= 1) {
        double ang = (inv ? 2.0 : -2.0) * PI / len;
        double complex wlen = cos(ang) + I * sin(ang);
        for (int i = 0; i < n; i += len) {
            double complex w = 1.0;
            for (int j = 0; j < len / 2; j++) {
                double complex u = a[i + j];
                double complex v = a[i + j + len / 2] * w;
                a[i + j] = u + v;
                a[i + j + len / 2] = u - v;
                w *= wlen;
            }
        }
    }
    if (inv) {
        for (int i = 0; i < n; i++) a[i] /= n;
    }
}

static void fft2d(double complex *a, int n, int inv) {
    double complex *buf = malloc(n * sizeof(double complex));
    for (int i = 0; i < n; i++) fft1d(a + i * n, n, inv);
    for (int j = 0; j < n; j++) {
        for (int i = 0; i < n; i++) buf[i] = a[i * n + j];
        fft1d(buf, n, inv);
        for (int i = 0; i < n; i++) a[i * n + j] = buf[i];
    }
    free(buf);
}

static double smooth_cut(double r, double r0, double r1) {
    if (r <= r0) return 1.0;
    if (r >= r1) return 0.0;
    double t = (r - r0) / (r1 - r0);
    return 0.5 * (1.0 + cos(PI * t));
}

static void test_sl2(void) {
    srand(42);
    double max_err = 0.0, max_ratio = 0.0;
    int trials = 5000, tested = 0;
    for (int t = 0; t < trials; t++) {
        double a = ((double)rand() / RAND_MAX) * 2.0 - 1.0;
        double b = ((double)rand() / RAND_MAX) * 2.0 - 1.0;
        double c = ((double)rand() / RAND_MAX) * 2.0 - 1.0;
        double nrm = sqrt(2*a*a + b*b + c*c);
        a /= nrm; b /= nrm; c /= nrm;
        double det = -a*a - b*c;
        if (fabs(det) < 1e-6) continue;
        tested++;
        double lam = sqrt(fabs(det));
        double P00, P01, P10, P11, T00, T01, T10, T11;
        if (det < 0) {
            /* Eigenvector for +lam: (a - lam)x + b y = 0 */
            double v1x, v1y;
            if (fabs(b) >= fabs(a - lam)) { v1x = b; v1y = lam - a; }
            else { v1x = a + lam; v1y = c; }
            double vn = hypot(v1x, v1y);
            v1x /= vn; v1y /= vn;
            double v2x = -v1y, v2y = v1x;
            /* R = [v1, v2], MR = R^T M R */
            double Mv2x = a*v2x + b*v2y, Mv2y = c*v2x - a*v2y;
            double s = v1x*Mv2x + v1y*Mv2y;
            double alpha = -s / (2.0 * lam);
            P00 = v1x; P10 = v1y;
            P01 = alpha*v1x + v2x; P11 = alpha*v1y + v2y;
            T00 = lam; T01 = 0; T10 = 0; T11 = -lam;
        } else {
            double best_d = 0.0, best_th = 0.0;
            for (int k = 0; k < 720; k++) {
                double th = k * PI / 720.0;
                double vx = cos(th), vy = sin(th);
                double Mvx = a*vx + b*vy, Mvy = c*vx - a*vy;
                double d = vx*Mvy - vy*Mvx;
                if (fabs(d) > fabs(best_d)) { best_d = d; best_th = th; }
            }
            double v1x = cos(best_th), v1y = sin(best_th);
            double Mv1x = a*v1x + b*v1y, Mv1y = c*v1x - a*v1y;
            double sgn = (best_d > 0) ? 1.0 : -1.0;
            double v2x = sgn * Mv1x / lam, v2y = sgn * Mv1y / lam;
            double D = fabs(best_d) / lam;
            double invsD = 1.0 / sqrt(D);
            P00 = v1x * invsD; P10 = v1y * invsD;
            P01 = sgn * v2x * invsD; P11 = sgn * v2y * invsD;
            T00 = 0; T01 = -lam; T10 = lam; T11 = 0;
        }
        double dP = P00*P11 - P01*P10;
        double Q00 = P11/dP, Q01 = -P01/dP, Q10 = -P10/dP, Q11 = P00/dP;
        /* Compute Q M P */
        double MP00 = a*P00 + b*P10, MP01 = a*P01 + b*P11;
        double MP10 = c*P00 - a*P10, MP11 = c*P01 - a*P11;
        double R00 = Q00*MP00 + Q01*MP10, R01 = Q00*MP01 + Q01*MP11;
        double R10 = Q10*MP00 + Q11*MP10, R11 = Q10*MP01 + Q11*MP11;
        double err = sqrt((R00-T00)*(R00-T00) + (R01-T01)*(R01-T01)
                        + (R10-T10)*(R10-T10) + (R11-T11)*(R11-T11));
        if (err > max_err) max_err = err;
        double froP = sqrt(P00*P00 + P01*P01 + P10*P10 + P11*P11);
        double ratio = froP * lam;
        if (ratio > max_ratio) max_ratio = ratio;
    }
    printf("SL2 test (%d trials): max_err=%.2e, max(|P|_F * sqrt(|det|))=%.4f (bound <= 2.0)\n",
           tested, max_err, max_ratio);
}

static void test_scheffe(void) {
    const int N = 256;
    const double L = 8.0, dx = L / N, dA = dx * dx;
    double complex *w = malloc(N * N * sizeof(double complex));
    double complex *wb = malloc(N * N * sizeof(double complex));
    double complex *wz = malloc(N * N * sizeof(double complex));
    double complex *tmp = malloc(N * N * sizeof(double complex));
    double *chi = malloc(N * N * sizeof(double));
    double *R = malloc(N * N * sizeof(double));
    double *X = malloc(N * N * sizeof(double));
    double *Y = malloc(N * N * sizeof(double));
    double *K = malloc(N * sizeof(double));

    for (int i = 0; i < N; i++) {
        K[i] = 2.0 * PI * (i <= N / 2 ? i : i - N) / L;
    }
    for (int i = 0; i < N; i++) {
        double x = (i - N / 2) * dx;
        for (int j = 0; j < N; j++) {
            double y = (j - N / 2) * dx;
            int idx = i * N + j;
            X[idx] = x; Y[idx] = y;
            R[idx] = hypot(x, y);
            chi[idx] = smooth_cut(R[idx], 1.5, 2.0);
        }
    }

    const char *names[5] = {
        "affine+tiny_bump",
        "spike_r0.1",
        "strip_r0.08",
        "antihol+osc",
        "multi_spikes"
    };
    for (int c = 0; c < 5; c++) {
        for (int idx = 0; idx < N * N; idx++) {
            double x = X[idx], y = Y[idx], r2 = R[idx] * R[idx];
            double complex z = x + I * y, zb = x - I * y;
            /* smooth window at r in [3, 3.8] so w is periodic on [-4, 4]^2 */
            double win = smooth_cut(R[idx], 2.8, 3.8);
            if (c == 0) w[idx] = win * (zb + 0.05 * exp(-r2 / 0.02));
            else if (c == 1) w[idx] = win * (zb / (0.01 + r2));
            else if (c == 2) w[idx] = win * tanh(x / 0.08);
            else if (c == 3) w[idx] = win * (zb + 0.01 * sin(10*x) * cos(10*y) + 0.01*I*cos(8*x));
            else {
                double complex z1 = z - 0.3, z2 = z + 0.2*I;
                w[idx] = win * (zb + 0.02*conj(z1)/(0.005 + cabs(z1)*cabs(z1))
                                   + 0.02*conj(z2)/(0.005 + cabs(z2)*cabs(z2)));
            }
        }
        /* Compute dzbar(w) and dz(w) */
        for (int idx = 0; idx < N * N; idx++) tmp[idx] = w[idx];
        fft2d(tmp, N, 0);
        for (int i = 0; i < N; i++) {
            for (int j = 0; j < N; j++) {
                int idx = i * N + j;
                double kx = K[i], ky = K[j];
                wb[idx] = 0.5 * I * (kx + I * ky) * tmp[idx];
                wz[idx] = 0.5 * I * (kx - I * ky) * tmp[idx];
            }
        }
        fft2d(wb, N, 1);
        fft2d(wz, N, 1);

        double m = 0.0, eps = 0.0;
        for (int idx = 0; idx < N * N; idx++) {
            double f = creal(wb[idx]) > 0 ? creal(wb[idx]) : 0.0;
            double complex E1 = wb[idx] - f;
            double complex E2 = wz[idx];
            if (R[idx] < 2.0) {
                m += f * dA;
                eps += (cabs(E1) + cabs(E2)) * dA;
            }
            tmp[idx] = chi[idx] * E2;
        }
        /* Apply T to chi*E2: mult = (kx + i ky)/(kx - i ky) */
        fft2d(tmp, N, 0);
        for (int i = 0; i < N; i++) {
            for (int j = 0; j < N; j++) {
                int idx = i * N + j;
                double kx = K[i], ky = K[j];
                if (kx == 0 && ky == 0) tmp[idx] = 0.0;
                else tmp[idx] *= (kx + I * ky) / (kx - I * ky);
            }
        }
        fft2d(tmp, N, 1);

        double phi_linf = 0.0, l1_err = 0.0;
        for (int idx = 0; idx < N * N; idx++) {
            double complex Phi = chi[idx] * wb[idx] - tmp[idx];
            if (R[idx] < 1.0 && cabs(Phi) > phi_linf) phi_linf = cabs(Phi);
            if (R[idx] < 0.5) {
                double f = creal(wb[idx]) > 0 ? creal(wb[idx]) : 0.0;
                l1_err += fabs(f - creal(Phi)) * dA;
            }
        }
        double log_term = (eps > 1e-15 && m > eps) ? log(m / eps) : 0.0;
        double bound = 145.0 * eps * (1.0 + log_term);
        printf("%-18s: m=%.4f eps=%.4f |Phi|_inf=%.4f (<= %.4f) L1_err=%.4f bound=%.4f ratio=%.4f\n",
               names[c], m, eps, phi_linf, m + eps, l1_err, bound, l1_err / (bound + 1e-15));
    }

    free(w); free(wb); free(wz); free(tmp);
    free(chi); free(R); free(X); free(Y); free(K);
}

int main(void) {
    test_sl2();
    test_scheffe();
    return 0;
}
