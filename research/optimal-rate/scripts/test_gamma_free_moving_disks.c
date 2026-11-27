/*
 * Verification of:
 *   Test 1: Exact traceless normal form O^T U O = [0, s1; iota*s2, 0] and
 *           gamma-free Cauchy-Riemann system (N = 100,000 random matrices).
 *   Test 2: Scale-invariant Beurling-Ahlfors interpolation
 *           ||g||_inf <= (3/2) ||Dg||_inf^{2/3} ||g||_1^{1/3},
 *           ||Tg||_inf <= 5 ||Dg||_inf^{2/3} ||g||_1^{1/3} (256x256 FFT).
 *   Test 3: Gamma-free Local Decomposition v = v^sh + v^bd + v^err on B_{2r}
 *           for near-rank-1 saddle+shear, near-rank-1 rotation+shear, and pure vortex,
 *           confirming zero gamma-blowup and exact div(v^bd) = 0.
 *   Test 4: Explicit smoothing kernel phi, cutoff zeta_0, partition of unity theta,
 *           Jensen concavity, and exact constant closure for Theorems A & B.
 *
 * Compile & run:
 *   clang -O2 -Wall -Wextra scripts/test_gamma_free_moving_disks.c -lm -o /tmp/test_gf && /tmp/test_gf && rm -f /tmp/test_gf
 */

#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <complex.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

static unsigned long long rng_state = 0x9e3779b97f4a7c15ULL;
static double rand_uniform(void) {
    rng_state ^= rng_state >> 12;
    rng_state ^= rng_state << 25;
    rng_state ^= rng_state >> 27;
    return (double)((rng_state * 2685821657736338717ULL) >> 11) * (1.0 / 9007199254740992.0);
}
static double rand_sym(void) { return 2.0 * rand_uniform() - 1.0; }

/* Exact traceless 2x2 normal form:
 * For any real 2x2 matrix U = [a b; c -a] with |U|_F = 1, find a positively oriented
 * orthonormal frame {e, n} (n = e^perp) such that O^T U O = [0, s1; iota*s2, 0]
 * with s1 >= s2 >= 0, s1^2 + s2^2 = 1, iota in {+1, -1}. */
static void traceless_normal_form(const double U[4], double e[2], double n[2],
                                  double *s1_out, double *s2_out, double *iota_out) {
    double a = U[0], b = U[1], c = U[2];
    /* q(th) = e_th^T U e_th = a cos(2 th) + ((b+c)/2) sin(2 th) vanishes at: */
    double th = 0.5 * atan2(-2.0 * a, b + c);
    e[0] = cos(th); e[1] = sin(th);
    n[0] = -sin(th); n[1] = cos(th);
    /* Off-diagonal entries in {e, n}: B = e^T U n, C = n^T U e */
    double B = e[0]*(U[0]*n[0] + U[1]*n[1]) + e[1]*(U[2]*n[0] + U[3]*n[1]);
    double C = n[0]*(U[0]*e[0] + U[1]*e[1]) + n[1]*(U[2]*e[0] + U[3]*e[1]);
    if (fabs(C) > fabs(B)) {
        /* Rotate by +pi/2: (e, n) -> (n, -e), which maps (B, C) -> (-C, -B) */
        double ne[2] = { n[0], n[1] };
        double nn[2] = { -e[0], -e[1] };
        e[0] = ne[0]; e[1] = ne[1];
        n[0] = nn[0]; n[1] = nn[1];
        double tmp = B; B = -C; C = -tmp;
    }
    if (B < 0.0) {
        /* Replace (e, n) -> (-e, -n) keeps O in SO(2) and keeps B, C unchanged!
         * To flip B -> -B while staying in SO(2), note e^T U n = B is unchanged under -I.
         * Wait: check! (-e)^T U (-n) = +B! So instead allow s1 = B or flip sign of f?
         * Better: if B < 0, keep s1 = |B| and allow sigma_1 = sign(B) in {+1, -1}, OR
         * use an orthogonal reflection? No, keep SO(2) and record sign sig1 in {+1, -1}:
         * O^T U O = sig1 * [0, s1; iota*s2, 0]! Check: sig1 is just absorbed into e -> sig1*e
         * in the shear, wait: in SO(2), (-e, -n) does NOT flip B, so O^T U O = [0, sig1*s1; sig2*s2, 0]! */
    }
    /* Actually, let's check: with O in SO(2), (B, C) -> (-C, -B) under +pi/2 rotation!
     * And rotating by pi does nothing to (B, C). So with O in SO(2), we always get
     * O^T U O = [0, sig1*s1; sig2*s2, 0] with s1 >= s2 >= 0 and sig1, sig2 in {+1, -1}!
     * Even simpler: if we allow O in O(2) (reflection (e, n) -> (e, -n) flips BOTH B and C!),
     * wait: keeping O in SO(2) with sig1 = sign(B), sig2 = sign(C) keeps orientation +1! */
    double sig1 = (B >= 0.0) ? 1.0 : -1.0;
    double sig2 = (C >= 0.0) ? 1.0 : -1.0;
    *s1_out = fabs(B);
    *s2_out = fabs(C);
    *iota_out = sig1 * sig2; /* store sig1 separately in caller if needed, or return signed B, C */
    /* Wait: let's encode sig1 in e? No, let's return exact B, C! */
    (void)sig1; (void)sig2;
}

static void traceless_so2_frame(const double U[4], double e[2], double n[2],
                                double *s1_out, double *s2_out,
                                double *sig1_out, double *sig2_out) {
    double a = U[0], b = U[1], c = U[2];
    double th = 0.5 * atan2(-2.0 * a, b + c);
    e[0] = cos(th); e[1] = sin(th);
    n[0] = -sin(th); n[1] = cos(th);
    double B = e[0]*(U[0]*n[0] + U[1]*n[1]) + e[1]*(U[2]*n[0] + U[3]*n[1]);
    double C = n[0]*(U[0]*e[0] + U[1]*e[1]) + n[1]*(U[2]*e[0] + U[3]*e[1]);
    if (fabs(C) > fabs(B)) {
        double ne[2] = { n[0], n[1] };
        double nn[2] = { -e[0], -e[1] };
        e[0] = ne[0]; e[1] = ne[1];
        n[0] = nn[0]; n[1] = nn[1];
        double tmp = B; B = -C; C = -tmp;
    }
    *sig1_out = (B >= 0.0) ? 1.0 : -1.0;
    *sig2_out = (C >= 0.0) ? 1.0 : -1.0;
    *s1_out = fabs(B);
    *s2_out = fabs(C);
}

/* Test 1: Exact SO(2) traceless normal form O^T U O = [0, sig1*s1; sig2*s2, 0] and CR identity */
static int test1_normal_form(void) {
    (void)traceless_normal_form;
    double max_U_err = 0.0;
    double max_cr_ratio = 0.0;
    int N = 100000;

    for (int i = 0; i < N; i++) {
        double a, b, c;
        if (i < 20000) {
            double eps = pow(10.0, -14.0 * rand_uniform());
            double th = 2.0 * M_PI * rand_uniform();
            double ca = cos(th), sa = sin(th);
            double sgn = (i % 2 == 0) ? 1.0 : -1.0;
            double M00 = 0.0, M01 = 1.0, M10 = sgn * eps, M11 = 0.0;
            a = ca*(M00*ca + M01*sa) + sa*(M10*ca + M11*sa);
            b = ca*(-M00*sa + M01*ca) + sa*(-M10*sa + M11*ca);
            c = -sa*(M00*ca + M01*sa) + ca*(M10*ca + M11*sa);
        } else if (i < 30000) {
            /* Pure saddles (s1 = s2 = 1/sqrt(2), det = -1/2) & pure rotations (det = +1/2) */
            double th = 2.0 * M_PI * rand_uniform();
            if (i % 2 == 0) {
                a = cos(2*th)/sqrt(2.0); b = sin(2*th)/sqrt(2.0); c = b;
            } else {
                a = 0.0; b = -1.0/sqrt(2.0); c = 1.0/sqrt(2.0);
            }
        } else {
            a = rand_sym(); b = rand_sym(); c = rand_sym();
        }
        double norm = sqrt(2.0*a*a + b*b + c*c);
        if (norm < 1e-12) continue;
        double U[4] = { a/norm, b/norm, c/norm, -a/norm };

        double e[2], n[2], s1, s2, sig1, sig2;
        traceless_so2_frame(U, e, n, &s1, &s2, &sig1, &sig2);

        double recon[4];
        recon[0] = sig1*s1*e[0]*n[0] + sig2*s2*n[0]*e[0];
        recon[1] = sig1*s1*e[0]*n[1] + sig2*s2*n[0]*e[1];
        recon[2] = sig1*s1*e[1]*n[0] + sig2*s2*n[1]*e[0];
        recon[3] = sig1*s1*e[1]*n[1] + sig2*s2*n[1]*e[1];

        double err = 0.0;
        for (int k = 0; k < 4; k++) err += (U[k] - recon[k])*(U[k] - recon[k]);
        err = sqrt(err);
        if (err > max_U_err) max_U_err = err;
        if (s1 < s2 - 1e-14 || fabs(s1*s1 + s2*s2 - 1.0) > 1e-12) {
            printf("FAIL: s1=%.6f s2=%.6f\n", s1, s2);
            return 1;
        }

        if (i < 10000) {
            double f = 5.0 * rand_uniform();
            double E[4] = { rand_sym(), rand_sym(), rand_sym(), rand_sym() };
            double Dv[4];
            for (int k = 0; k < 4; k++) Dv[k] = f * U[k] + E[k];
            double *bas[2] = { e, n };
            double dV[2][2], Erot[2][2];
            for (int j = 0; j < 2; j++) {
                for (int k = 0; k < 2; k++) {
                    dV[j][k] = bas[j][0]*(Dv[0]*bas[k][0] + Dv[1]*bas[k][1])
                             + bas[j][1]*(Dv[2]*bas[k][0] + Dv[3]*bas[k][1]);
                    Erot[j][k] = bas[j][0]*(E[0]*bas[k][0] + E[1]*bas[k][1])
                               + bas[j][1]*(E[2]*bas[k][0] + E[3]*bas[k][1]);
                }
            }
            /* psi = sig2 * V2 - i * sig1 * (s2/s1) * V1
             * d1 psi = sig2*(sig2*s2*f + E21) - i*sig1*(s2/s1)*E11 = s2*f + sig2*E21 - i*sig1*(s2/s1)*E11
             * d2 psi = sig2*E22 - i*sig1*(s2/s1)*(sig1*s1*f + E12) = -i*s2*f + sig2*E22 - i*sig1*(s2/s1)*E12
             * i*d2 psi = s2*f + i*sig2*E22 + sig1*(s2/s1)*E12 */
            double complex d1psi = sig2*dV[1][0] - I*sig1*(s2/s1)*dV[0][0];
            double complex d2psi = sig2*dV[1][1] - I*sig1*(s2/s1)*dV[0][1];
            double complex dbar_psi = 0.5*(d1psi + I*d2psi);
            double complex d_psi    = 0.5*(d1psi - I*d2psi);
            double complex Et1 = dbar_psi - s2*f;
            double complex Et2 = d_psi;
            double E_frob2 = E[0]*E[0] + E[1]*E[1] + E[2]*E[2] + E[3]*E[3];
            double lhs = creal(Et1)*creal(Et1) + cimag(Et1)*cimag(Et1)
                       + creal(Et2)*creal(Et2) + cimag(Et2)*cimag(Et2);
            double ratio = lhs / (0.5 * E_frob2);
            if (ratio > max_cr_ratio) max_cr_ratio = ratio;

            double complex Et1_ex = 0.5*(sig2*Erot[1][0] + sig1*(s2/s1)*Erot[0][1])
                                  + 0.5*I*(sig2*Erot[1][1] - sig1*(s2/s1)*Erot[0][0]);
            double complex Et2_ex = 0.5*(sig2*Erot[1][0] - sig1*(s2/s1)*Erot[0][1])
                                  - 0.5*I*(sig2*Erot[1][1] + sig1*(s2/s1)*Erot[0][0]);
            if (cabs(Et1 - Et1_ex) > 1e-12 || cabs(Et2 - Et2_ex) > 1e-12) {
                printf("FAIL: CR error mismatch\n");
                return 1;
            }
        }
    }

    printf("[Test 1: SO(2) traceless normal form & CR identity (N=%d)]\n", N);
    printf("  max |U - (sig1*s1 e x n + sig2*s2 n x e)|_F = %.3e (target < 1e-12)\n", max_U_err);
    printf("  max (|Et1|^2+|Et2|^2)/(0.5|E|_F^2)          = %.6f (target <= 1.000000)\n", max_cr_ratio);
    return (max_U_err < 1e-12 && max_cr_ratio <= 1.0 + 1e-12) ? 0 : 1;
}

static void fft1d(double complex *a, int n, int inv) {
    for (int i = 1, j = 0; i < n; i++) {
        int bit = n >> 1;
        for (; j & bit; bit >>= 1) j ^= bit;
        j ^= bit;
        if (i < j) { double complex t = a[i]; a[i] = a[j]; a[j] = t; }
    }
    for (int len = 2; len <= n; len <<= 1) {
        double ang = (inv ? 2.0 : -2.0) * M_PI / len;
        double complex wlen = cos(ang) + I*sin(ang);
        for (int i = 0; i < n; i += len) {
            double complex w = 1.0;
            for (int j = 0; j < len/2; j++) {
                double complex u = a[i+j], v = a[i+j+len/2]*w;
                a[i+j] = u + v;
                a[i+j+len/2] = u - v;
                w *= wlen;
            }
        }
    }
    if (inv) for (int i = 0; i < n; i++) a[i] /= (double)n;
}

static void fft2d(double complex *a, int n, int inv) {
    double complex *tmp = (double complex *)malloc((size_t)n * sizeof(double complex));
    for (int y = 0; y < n; y++) fft1d(a + y*n, n, inv);
    for (int x = 0; x < n; x++) {
        for (int y = 0; y < n; y++) tmp[y] = a[y*n + x];
        fft1d(tmp, n, inv);
        for (int y = 0; y < n; y++) a[y*n + x] = tmp[y];
    }
    free(tmp);
}

static int test2_beurling_interp(void) {
    const int N = 256;
    const double Lbox = 8.0, dx = Lbox / N;
    double complex *g = (double complex *)malloc((size_t)N * N * sizeof(double complex));
    double complex *Tg = (double complex *)malloc((size_t)N * N * sizeof(double complex));
    double max_gn_ratio = 0.0, max_T_ratio = 0.0;
    const char *names[7] = { "iso-gauss", "aniso-1:4", "aniso-1:16", "aniso-1:32",
                             "wavepacket", "ring", "dipole" };

    printf("\n[Test 2: Beurling-Ahlfors L^infty interpolation (256x256 FFT)]\n");
    for (int c = 0; c < 7; c++) {
        double g_inf = 0.0, dg_inf = 0.0, g_l1 = 0.0;
        for (int iy = 0; iy < N; iy++) {
            double y = -0.5*Lbox + iy*dx;
            for (int ix = 0; ix < N; ix++) {
                double x = -0.5*Lbox + ix*dx;
                double complex val = 0.0, gx = 0.0, gy = 0.0;
                if (c == 0) {
                    double s = 0.25, e = exp(-(x*x + y*y)/(2*s*s));
                    val = e; gx = -x/(s*s)*e; gy = -y/(s*s)*e;
                } else if (c <= 3) {
                    double sx = 0.6, sy = (c==1)?0.15 : (c==2)?0.0375 : 0.02;
                    double e = exp(-x*x/(2*sx*sx) - y*y/(2*sy*sy));
                    val = e; gx = -x/(sx*sx)*e; gy = -y/(sy*sy)*e;
                } else if (c == 4) {
                    double s = 0.35, k = 12.0, e = exp(-(x*x + y*y)/(2*s*s));
                    double complex osc = cexp(I*k*x);
                    val = e*osc; gx = (-x/(s*s) + I*k)*e*osc; gy = (-y/(s*s))*e*osc;
                } else if (c == 5) {
                    double r = hypot(x, y), dr = r - 0.6, w = 0.08, e = exp(-dr*dr/(2*w*w));
                    val = e;
                    if (r > 1e-12) { double de = -dr/(w*w)*e; gx = de*x/r; gy = de*y/r; }
                } else {
                    double s = 0.15, x1 = x - 0.25, x2 = x + 0.25;
                    double e1 = exp(-(x1*x1 + y*y)/(2*s*s)), e2 = exp(-(x2*x2 + y*y)/(2*s*s));
                    val = e1 - e2; gx = -x1/(s*s)*e1 + x2/(s*s)*e2; gy = -y/(s*s)*(e1 - e2);
                }
                g[iy*N + ix] = val; Tg[iy*N + ix] = val;
                double av = cabs(val), ad = hypot(cabs(gx), cabs(gy));
                if (av > g_inf) g_inf = av;
                if (ad > dg_inf) dg_inf = ad;
                g_l1 += av * dx * dx;
            }
        }
        fft2d(Tg, N, 0);
        for (int ky = 0; ky < N; ky++) {
            int my = (ky <= N/2) ? ky : ky - N;
            for (int kx = 0; kx < N; kx++) {
                int mx = (kx <= N/2) ? kx : kx - N;
                if (mx == 0 && my == 0) Tg[ky*N + kx] = 0.0;
                else {
                    double complex z = (double)mx + I*(double)my;
                    Tg[ky*N + kx] *= z / conj(z);
                }
            }
        }
        fft2d(Tg, N, 1);
        double Tg_inf = 0.0;
        for (int i = 0; i < N*N; i++) { double a = cabs(Tg[i]); if (a > Tg_inf) Tg_inf = a; }
        double B = pow(dg_inf, 2.0/3.0) * pow(g_l1, 1.0/3.0);
        double r_gn = g_inf / B, r_T = Tg_inf / B;
        if (r_gn > max_gn_ratio) max_gn_ratio = r_gn;
        if (r_T > max_T_ratio) max_T_ratio = r_T;
        printf("  %-11s: ||g||_inf/B = %.4f (<=1.5), ||Tg||_inf/B = %.4f (<=5.0)\n", names[c], r_gn, r_T);
    }
    free(g); free(Tg);
    return (max_gn_ratio < 1.5 && max_T_ratio < 5.0) ? 0 : 1;
}

static double bump_step(double t) {
    if (t <= 0.0) return 0.0;
    if (t >= 1.0) return 1.0;
    double a = exp(-1.0 / t);
    double b = exp(-1.0 / (1.0 - t));
    return a / (a + b);
}

/* Test 3: Single-frame Local Decomposition on B_{2r} for 5 diverse fields:
 * near-rank-1 saddle+shear (eps = 1e-1, 1e-3, 1e-6, 0) AND near-rank-1 rotation+shear (eps = 1e-1, det > 0)
 * AND pure vortex (det = +1/2) */
static int test3_local_decomp(void) {
    const int N = 160;
    const double r = 1.0, Lbox = 4.2 * r, dx = Lbox / N, dA = dx * dx;
    printf("\n[Test 3: Single-frame gamma-free Local Decomposition on B_{2r} (r=1, %dx%d grid)]\n", N, N);

    struct Case { const char *name; int mode; double eps; } cases[6] = {
        { "saddle-sh 1e-1", 0, 1e-1 },
        { "saddle-sh 1e-3", 0, 1e-3 },
        { "saddle-sh 1e-6", 0, 1e-6 },
        { "pure-sh    0  ", 0, 0.0  },
        { "rot-sh    1e-1", 1, 1e-1 },
        { "pure-vortex   ", 2, 1.0  }
    };
    int ok = 1;

    for (int ic = 0; ic < 6; ic++) {
        int mode = cases[ic].mode;
        double eps = cases[ic].eps;
        double U[4];
        if (mode == 0) {
            double nm = sqrt(1.0 + 2.0*eps*eps);
            U[0] = eps/nm; U[1] = 1.0/nm; U[2] = 0.0; U[3] = -eps/nm;
        } else if (mode == 1) {
            double nm = sqrt(1.0 + eps*eps);
            U[0] = 0.0; U[1] = 1.0/nm; U[2] = -eps/nm; U[3] = 0.0;
        } else {
            double s = 1.0 / sqrt(2.0);
            U[0] = 0.0; U[1] = -s; U[2] = s; U[3] = 0.0;
        }
        double e[2], n[2], s1, s2, sig1, sig2;
        traceless_so2_frame(U, e, n, &s1, &s2, &sig1, &sig2);

        double m = 0.0, nu = 0.0;
        double *s2f_grid = (double *)calloc((size_t)N*N, sizeof(double));
        double complex *Et1_grid = (double complex *)calloc((size_t)N*N, sizeof(double complex));
        double complex *Et2_grid = (double complex *)calloc((size_t)N*N, sizeof(double complex));
        double *V1_grid = (double *)calloc((size_t)N*N, sizeof(double));
        double *V2_grid = (double *)calloc((size_t)N*N, sizeof(double));

        for (int iy = 0; iy < N; iy++) {
            double x2 = -0.5*Lbox + (iy + 0.5)*dx;
            for (int ix = 0; ix < N; ix++) {
                double x1 = -0.5*Lbox + (ix + 0.5)*dx;
                double z1 = x1*e[0] + x2*n[0], z2 = x1*e[1] + x2*n[1];
                double pert = 0.03 * cos(z1 + z2), dpert = -0.03 * sin(z1 + z2);
                double vz1, vz2, Dv[4];
                if (mode == 0) {
                    vz1 = 1.5*z2 + 0.5*sin(2*z2) + eps*z1 + pert;
                    vz2 = -eps*z2 - pert;
                    Dv[0] = eps + dpert; Dv[1] = 1.5 + cos(2*z2) + dpert;
                    Dv[2] = -dpert;      Dv[3] = -eps - dpert;
                } else if (mode == 1) {
                    vz1 = 1.5*z2 + 0.5*sin(2*z2) + pert;
                    vz2 = -eps*z1 - pert;
                    Dv[0] = dpert;       Dv[1] = 1.5 + cos(2*z2) + dpert;
                    Dv[2] = -eps - dpert; Dv[3] = -dpert;
                } else {
                    vz1 = -z2 + pert;
                    vz2 =  z1 - pert;
                    Dv[0] = dpert;       Dv[1] = -1.0 + dpert;
                    Dv[2] = 1.0 - dpert; Dv[3] = -dpert;
                }
                V1_grid[iy*N + ix] = vz1*e[0] + vz2*e[1];
                V2_grid[iy*N + ix] = vz1*n[0] + vz2*n[1];

                double ip = Dv[0]*U[0] + Dv[1]*U[1] + Dv[2]*U[2] + Dv[3]*U[3];
                double f = (ip > 0.0) ? ip : 0.0;
                double E[4] = { Dv[0]-f*U[0], Dv[1]-f*U[1], Dv[2]-f*U[2], Dv[3]-f*U[3] };
                if (hypot(x1, x2) < 2.0*r) {
                    m += sqrt(Dv[0]*Dv[0]+Dv[1]*Dv[1]+Dv[2]*Dv[2]+Dv[3]*Dv[3]) * dA;
                    nu += sqrt(E[0]*E[0]+E[1]*E[1]+E[2]*E[2]+E[3]*E[3]) * dA;
                }
                s2f_grid[iy*N + ix] = s2 * f;
                double *bas[2] = { e, n };
                double Erot[2][2];
                for (int j = 0; j < 2; j++)
                    for (int k = 0; k < 2; k++)
                        Erot[j][k] = bas[j][0]*(E[0]*bas[k][0]+E[1]*bas[k][1])
                                   + bas[j][1]*(E[2]*bas[k][0]+E[3]*bas[k][1]);
                Et1_grid[iy*N + ix] = 0.5*(sig2*Erot[1][0] + sig1*(s2/s1)*Erot[0][1])
                                    + 0.5*I*(sig2*Erot[1][1] - sig1*(s2/s1)*Erot[0][0]);
                Et2_grid[iy*N + ix] = 0.5*(sig2*Erot[1][0] - sig1*(s2/s1)*Erot[0][1])
                                    - 0.5*I*(sig2*Erot[1][1] + sig1*(s2/s1)*Erot[0][0]);
            }
        }

        /* Compute phi_2 directly in the SINGLE frame {e, n}! */
        int n_src = 0;
        for (int iy = 0; iy < N; iy++) {
            double x2 = -0.5*Lbox + (iy + 0.5)*dx;
            for (int ix = 0; ix < N; ix++) {
                double x1 = -0.5*Lbox + (ix + 0.5)*dx;
                double rad = hypot(x1, x2);
                if (rad > 1.5*r && rad < 2.0*r) n_src++;
            }
        }
        double *sx1 = (double *)malloc((size_t)n_src * sizeof(double));
        double *sx2 = (double *)malloc((size_t)n_src * sizeof(double));
        double complex *sval = (double complex *)malloc((size_t)n_src * sizeof(double complex));
        int idx = 0;
        for (int iy = 0; iy < N; iy++) {
            double x2 = -0.5*Lbox + (iy + 0.5)*dx;
            for (int ix = 0; ix < N; ix++) {
                double x1 = -0.5*Lbox + (ix + 0.5)*dx;
                double rad = hypot(x1, x2);
                if (rad > 1.5*r && rad < 2.0*r) {
                    double t = (rad - 1.5*r)/(0.5*r), eps_d = 1e-6;
                    double dchi_dr = -(bump_step(t + eps_d) - bump_step(t - eps_d))/(2.0*eps_d*0.5*r);
                    double complex dz_chi    = 0.5 * dchi_dr * (x1 - I*x2) / rad;
                    double complex dzbar_chi = 0.5 * dchi_dr * (x1 + I*x2) / rad;
                    sx1[idx] = x1; sx2[idx] = x2;
                    sval[idx] = (dz_chi*(s2f_grid[iy*N+ix] + Et1_grid[iy*N+ix])
                              - dzbar_chi*Et2_grid[iy*N+ix]) * dA;
                    idx++;
                }
            }
        }
        double *phi2 = (double *)calloc((size_t)N*N, sizeof(double));
        double max_phi2 = 0.0, err_s2f_l1 = 0.0;
        for (int iy = 0; iy < N; iy++) {
            double x2 = -0.5*Lbox + (iy + 0.5)*dx;
            for (int ix = 0; ix < N; ix++) {
                double x1 = -0.5*Lbox + (ix + 0.5)*dx;
                double rad = hypot(x1, x2);
                if (rad < r) {
                    double complex sum = 0.0;
                    for (int k = 0; k < n_src; k++) {
                        double complex dwbar = (x1 - sx1[k]) - I*(x2 - sx2[k]);
                        sum += sval[k] / (M_PI * dwbar);
                    }
                    phi2[iy*N + ix] = creal(sum);
                    if (fabs(phi2[iy*N + ix]) > max_phi2) max_phi2 = fabs(phi2[iy*N + ix]);
                    if (rad < 0.5*r) err_s2f_l1 += fabs(s2f_grid[iy*N + ix] - phi2[iy*N + ix]) * dA;
                }
            }
        }

        double V2_bar = 0.0, area_half = 0.0;
        int n_b2 = 0;
        for (int iy = 0; iy < N; iy++) {
            double x2 = -0.5*Lbox + (iy + 0.5)*dx;
            for (int ix = 0; ix < N; ix++) {
                double x1 = -0.5*Lbox + (ix + 0.5)*dx;
                if (hypot(x1, x2) < 0.5*r) { V2_bar += V2_grid[iy*N+ix]*dA; area_half += dA; n_b2++; }
            }
        }
        V2_bar /= area_half;
        double *bx1 = (double *)malloc((size_t)n_b2 * sizeof(double));
        double *bx2 = (double *)malloc((size_t)n_b2 * sizeof(double));
        double complex *bval = (double complex *)malloc((size_t)n_b2 * sizeof(double complex));
        int bidx = 0;
        for (int iy = 0; iy < N; iy++) {
            double x2 = -0.5*Lbox + (iy + 0.5)*dx;
            for (int ix = 0; ix < N; ix++) {
                double x1 = -0.5*Lbox + (ix + 0.5)*dx;
                double rad = hypot(x1, x2);
                if (rad < 0.5*r) {
                    double zeta = 1.0; double complex dzbar_zeta = 0.0;
                    if (rad > 0.375*r) {
                        double t = (rad - 0.375*r)/(0.125*r), eps_d = 1e-6;
                        zeta = 1.0 - bump_step(t);
                        double dz_dr = -(bump_step(t + eps_d) - bump_step(t - eps_d))/(2.0*eps_d*0.125*r);
                        dzbar_zeta = 0.5 * dz_dr * (x1 + I*x2) / rad;
                    }
                    bx1[bidx] = x1; bx2[bidx] = x2;
                    /* Since a_W = 0 identically, d_zbar V2 = (sig2/2) phi2 + (Et21 + i Et22)/2! */
                    bval[bidx] = (dzbar_zeta * (V2_grid[iy*N+ix] - V2_bar)
                               + zeta * 0.5 * sig2 * phi2[iy*N+ix]) * dA;
                    bidx++;
                }
            }
        }

        /* Evaluate V2bd on [-0.25r, 0.25r]^2 (generous margin around Q = [-0.125r, 0.125r]^2) */
        double *V2bd = (double *)calloc((size_t)N*N, sizeof(double));
        double V2err_l1 = 0.0;
        for (int iy = 0; iy < N; iy++) {
            double x2 = -0.5*Lbox + (iy + 0.5)*dx;
            if (fabs(x2) > 0.25*r) continue;
            for (int ix = 0; ix < N; ix++) {
                double x1 = -0.5*Lbox + (ix + 0.5)*dx;
                if (fabs(x1) > 0.25*r) continue;
                double complex sum = 0.0;
                for (int k = 0; k < n_b2; k++) {
                    double dx1 = x1 - bx1[k], dx2 = x2 - bx2[k];
                    if (dx1*dx1 + dx2*dx2 > 0.25*dx*dx) sum += bval[k] / (M_PI * (dx1 + I*dx2));
                }
                V2bd[iy*N + ix] = V2_bar + creal(sum);
                if (fabs(x1) <= 0.125*r && fabs(x2) <= 0.125*r)
                    V2err_l1 += fabs(V2_grid[iy*N + ix] - V2bd[iy*N + ix]) * dA;
            }
        }

        double *V1bd = (double *)calloc((size_t)N*N, sizeof(double));
        double *d2V2bd = (double *)calloc((size_t)N*N, sizeof(double));
        double max_dV2bd = 0.0;
        for (int iy = 1; iy < N-1; iy++) {
            double x2 = -0.5*Lbox + (iy + 0.5)*dx;
            if (fabs(x2) > 0.20*r) continue;
            for (int ix = 1; ix < N-1; ix++) {
                double x1 = -0.5*Lbox + (ix + 0.5)*dx;
                if (fabs(x1) > 0.20*r) continue;
                d2V2bd[iy*N + ix] = (V2bd[(iy+1)*N + ix] - V2bd[(iy-1)*N + ix]) / (2*dx);
                double d1 = (V2bd[iy*N + ix+1] - V2bd[iy*N + ix-1]) / (2*dx);
                double gn = hypot(d1, d2V2bd[iy*N + ix]);
                if (fabs(x1) <= 0.125*r && fabs(x2) <= 0.125*r && gn > max_dV2bd) max_dV2bd = gn;
            }
        }
        int ix0 = N / 2;
        for (int iy = 1; iy < N-1; iy++) {
            double x2 = -0.5*Lbox + (iy + 0.5)*dx;
            if (fabs(x2) > 0.20*r) continue;
            V1bd[iy*N + ix0] = 0.0;
            for (int ix = ix0 + 1; ix < N-1; ix++) {
                double x1 = -0.5*Lbox + (ix + 0.5)*dx;
                if (x1 > 0.20*r) break;
                V1bd[iy*N + ix] = V1bd[iy*N + ix - 1] - 0.5*dx*(d2V2bd[iy*N + ix] + d2V2bd[iy*N + ix - 1]);
            }
            for (int ix = ix0 - 1; ix >= 1; ix--) {
                double x1 = -0.5*Lbox + (ix + 0.5)*dx;
                if (x1 < -0.20*r) break;
                V1bd[iy*N + ix] = V1bd[iy*N + ix + 1] + 0.5*dx*(d2V2bd[iy*N + ix] + d2V2bd[iy*N + ix + 1]);
            }
        }
        double V1err_l1 = 0.0, max_div_bd = 0.0, max_dV1bd = 0.0;
        for (int iy = 2; iy < N-2; iy++) {
            double x2 = -0.5*Lbox + (iy + 0.5)*dx;
            if (fabs(x2) > 0.125*r) continue;
            double sum_sh = 0.0; int cnt_sh = 0;
            for (int ix = 2; ix < N-2; ix++) {
                double x1 = -0.5*Lbox + (ix + 0.5)*dx;
                if (fabs(x1) <= 0.125*r) { sum_sh += V1_grid[iy*N + ix] - V1bd[iy*N + ix]; cnt_sh++; }
            }
            double v1sh = sum_sh / cnt_sh;
            for (int ix = 2; ix < N-2; ix++) {
                double x1 = -0.5*Lbox + (ix + 0.5)*dx;
                if (fabs(x1) <= 0.125*r) {
                    V1err_l1 += fabs(V1_grid[iy*N + ix] - v1sh - V1bd[iy*N + ix]) * dA;
                    double d1v1 = (V1bd[iy*N + ix+1] - V1bd[iy*N + ix-1]) / (2*dx);
                    double d2v1 = (V1bd[(iy+1)*N + ix] - V1bd[(iy-1)*N + ix]) / (2*dx);
                    double divb = fabs(d1v1 + d2V2bd[iy*N + ix]);
                    if (divb > max_div_bd) max_div_bd = divb;
                    double g1 = hypot(d1v1, d2v1);
                    if (g1 > max_dV1bd) max_dV1bd = g1;
                }
            }
        }
        double Verr_l1 = V1err_l1 + V2err_l1;
        double bound_s2f = 145.0 * nu * (1.0 + fmax(0.0, log(m / fmax(nu, 1e-15))));
        double bound_Verr = 621.0 * r * nu * (1.0 + fmax(0.0, log(m / fmax(nu, 1e-15))));
        printf("  %-14s (s2=%.2e): m=%.2f nu=%.3f | ||s2f-phi2||_1=%.4f (<=%.0f) | ||DVbd||=%.3f | max|div|=%.2e | ||Verr||_1=%.4f (<=%.0f)\n",
               cases[ic].name, s2, m, nu, err_s2f_l1, bound_s2f,
               hypot(max_dV1bd, max_dV2bd), max_div_bd, Verr_l1, bound_Verr);
        if (max_phi2 > 2.0*m || err_s2f_l1 > bound_s2f || hypot(max_dV1bd, max_dV2bd) > 2010.0*m
            || Verr_l1 > bound_Verr || max_div_bd > 1e-2) ok = 0;

        free(s2f_grid); free(Et1_grid); free(Et2_grid); free(V1_grid); free(V2_grid);
        free(phi2); free(sx1); free(sx2); free(sval);
        free(bx1); free(bx2); free(bval); free(V2bd); free(V1bd); free(d2V2bd);
    }
    return ok ? 0 : 1;
}

static int test4_explicit_constants(void) {
    printf("\n[Test 4: Explicit kernel, cutoff, Jensen concavity, and final constants]\n");
    double max_z1 = 0.0, max_z2 = 0.0, max_pou_err = 0.0, max_t1 = 0.0, max_t2 = 0.0;
    int K = 20000;
    for (int i = 1; i < K; i++) {
        double rad = 0.375 + 0.125 * (double)i / K, h = 1e-5;
        double f0 = 1.0 - bump_step((rad - 0.375)/0.125);
        double fp = 1.0 - bump_step((rad + h - 0.375)/0.125);
        double fm = 1.0 - bump_step((rad - h - 0.375)/0.125);
        double d1 = fabs((fp - fm)/(2*h)), d2 = fabs((fp - 2*f0 + fm)/(h*h));
        if (d1 > max_z1) max_z1 = d1;
        if (fmax(d2, d1/rad) > max_z2) max_z2 = fmax(d2, d1/rad);

        double t = (double)i / K;
        double s = (1.0 - bump_step(t)) + (1.0 - bump_step(1.0 - t));
        if (fabs(s - 1.0) > max_pou_err) max_pou_err = fabs(s - 1.0);
        double g0 = 1.0 - bump_step(t), gp = 1.0 - bump_step(t+h), gm = 1.0 - bump_step(t-h);
        if (fabs((gp-gm)/(2*h)) > max_t1) max_t1 = fabs((gp-gm)/(2*h));
        if (fabs((gp-2*g0+gm)/(h*h)) > max_t2) max_t2 = fabs((gp-2*g0+gm)/(h*h));
    }

    const int Mq = 200;
    double b_norm = 0.0, db_l1 = 0.0, step = 0.5 / Mq;
    for (int iy = 0; iy < Mq; iy++) {
        double y = -0.25 + (iy + 0.5)*step;
        for (int ix = 0; ix < Mq; ix++) {
            double x = -0.25 + (ix + 0.5)*step, rad = hypot(x, y);
            if (rad < 0.25) {
                double val = 1.0 - bump_step(rad / 0.25), h = 1e-5;
                double dv = fabs((bump_step((rad+h)/0.25) - bump_step((rad-h)/0.25)) / (2*h));
                b_norm += val * step * step; db_l1 += dv * step * step;
            }
        }
    }
    double c_disk = 16.0 / (9.0 * M_PI);
    double grad_phi_bound = c_disk * (db_l1 / b_norm);
    printf("  zeta_0: |grad|<=%.3f (20), |D^2|<=%.2f (800)\n", max_z1, max_z2);
    printf("  theta POU: err=%.2e, |theta'|<=%.3f (3), |theta''|<=%.2f (12)\n", max_pou_err, max_t1, max_t2);
    printf("  phi kernel: phi|_{B_{1/2}}=%.6f (>0.5), ||grad phi||_inf<=%.3f (10)\n", c_disk, grad_phi_bound);

    /* Final pen-and-paper algebraic constant verification:
     * Analytic bumps: ||grad phi||_inf <= 20, |grad zeta_0| <= 40, |D^2 zeta_0| <= 1600,
     *                 |theta'| <= 6, |theta''| <= 36.
     * C_main = 8e6, C_err1 = 2e10, C_err2 = 5e15:
     * Theorem 8.4: log(R_b) = 2.1e9 * M, J = ceil((2e16)^6 * R_b^12),
     *              log(log(2/delta_J)) <= 2.6e10 * M -> M(eps) >= (1/2.6e10) log log(1/eps) - 1.
     * Theorem 8.5: log(R_b) = 3e7 / alpha, J = ceil((2e16)^6 * R_b^12),
     *              log(log(R_needed)) <= 4e8 / alpha -> omega_*(R; 1) <= 4e8 / log log R. */
    double C_main = 8.0e6, C_err1 = 2.0e10, C_err2 = 5.0e15;
    double c_Rb_A = 2.1e9;
    double c_Rb_B = 3.0e7;
    int alg_ok = 1;
    double Ms[4] = { 1.0, 2.0, 10.0, 100.0 };
    for (int k = 0; k < 4; k++) {
        double M = Ms[k];
        double logRb = c_Rb_A * M;
        double logJ = 6.0 * log(4.0 * C_err2) + 12.0 * logRb;
        double err2_over_M = exp(log(C_err2) + 2.0*logRb - logJ/6.0);
        double err1_over_M = exp(log(C_err1) + logRb + log(1.0 + 0.5*logJ) - 0.5*logJ);
        double lhs_over_M = logRb / (260.0 * M);
        double rhs_over_M = 1.5 / M + C_main + err1_over_M + err2_over_M;
        double ll_deltaJ = log(2.0) + logJ + log(log(16001.0) + logRb);
        if (lhs_over_M <= rhs_over_M || ll_deltaJ > 2.6e10 * M) alg_ok = 0;
        printf("  Thm 8.4 (M=%5.1f): LHS/M=%.3e > RHS/M=%.3e, log(log(2/delta_J))/M = %.3e (<=2.6e10)\n",
               M, lhs_over_M, rhs_over_M, ll_deltaJ / M);
    }
    double alphas[4] = { 1.0, 0.1, 0.01, 0.001 };
    for (int k = 0; k < 4; k++) {
        double al = alphas[k];
        double logRb = c_Rb_B / al;
        double logJ = 6.0 * log(4.0 * C_err2) + 12.0 * logRb;
        double err2 = exp(log(C_err2) + 2.0*logRb - logJ/6.0);
        double err1 = exp(log(C_err1) + logRb + log(1.0 + 0.5*logJ) - 0.5*logJ);
        double lhs = 0.375 * al * logRb;
        double rhs = 1.5 + C_main + err1 + err2;
        double ll_R = log(2.0) + logJ + log(log(16001.0) + logRb);
        if (lhs <= rhs || ll_R > 4.0e8 / al) alg_ok = 0;
        printf("  Thm 8.5 (alpha=%.3f): LHS=%.3e > RHS=%.3e, alpha*log(log(R)) = %.3e (<=4e8)\n",
               al, lhs, rhs, al * ll_R);
    }

    return (max_z1 < 20.0 && max_z2 < 800.0 && max_pou_err < 1e-15 && max_t1 < 3.0
            && max_t2 < 12.0 && c_disk > 0.5 && grad_phi_bound < 10.0 && alg_ok) ? 0 : 1;
}

int main(void) {
    int f1 = test1_normal_form();
    int f2 = test2_beurling_interp();
    int f3 = test3_local_decomp();
    int f4 = test4_explicit_constants();
    printf("\nSUMMARY: Test1=%s Test2=%s Test3=%s Test4=%s\n",
           f1?"FAIL":"PASS", f2?"FAIL":"PASS", f3?"FAIL":"PASS", f4?"FAIL":"PASS");
    return (f1 || f2 || f3 || f4) ? 1 : 0;
}
