#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>

#define G 192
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

/* Smooth K=2 shear flow v(t, z) + high-frequency cellular perturbation w(t, z) */
static double A_sh = 0.25;
static double A_cell = 0.03;
static int Lam = 6;

static Pt vel_v(double t, Pt p) {
    /* Alternating smooth V-shear and H-shear (K=2 simultaneous) */
    double vx = A_sh * sin(2.0 * PI * p.y) * cos(2.0 * PI * t);
    double vy = A_sh * sin(2.0 * PI * p.x) * sin(2.0 * PI * t);
    return (Pt){ vx, vy };
}

static Pt vel_w(double t, Pt p) {
    /* psi = (A_cell / (2*pi*Lam)) * sin(2*pi*Lam*x) * sin(2*pi*Lam*y) * (1 + 0.5*cos(2*pi*t)) */
    /* w = (-d_y psi, d_x psi), Fourier modes at (+-Lam, +-Lam), so |xi| = sqrt(2)*Lam >= Lam */
    double c = A_cell * (1.0 + 0.5 * cos(2.0 * PI * t));
    double wx = -c * sin(2.0 * PI * Lam * p.x) * cos(2.0 * PI * Lam * p.y);
    double wy =  c * cos(2.0 * PI * Lam * p.x) * sin(2.0 * PI * Lam * p.y);
    return (Pt){ wx, wy };
}

static Pt vel_b(double t, Pt p) {
    Pt a = vel_v(t, p), w = vel_w(t, p);
    return (Pt){ a.x + w.x, a.y + w.y };
}

/* RK4 integration from t=0 to t=1 (dir=+1) or t=1 to t=0 (dir=-1) */
static Pt integrate_flow(Pt p, int use_b, int dir, int steps) {
    double dt = (double)dir / steps;
    double t = (dir > 0) ? 0.0 : 1.0;
    for (int s = 0; s < steps; s++) {
        Pt k1 = use_b ? vel_b(t, p) : vel_v(t, p);
        Pt p2 = { wrap1(p.x + 0.5 * dt * k1.x), wrap1(p.y + 0.5 * dt * k1.y) };
        Pt k2 = use_b ? vel_b(t + 0.5 * dt, p2) : vel_v(t + 0.5 * dt, p2);
        Pt p3 = { wrap1(p.x + 0.5 * dt * k2.x), wrap1(p.y + 0.5 * dt * k2.y) };
        Pt k3 = use_b ? vel_b(t + 0.5 * dt, p3) : vel_v(t + 0.5 * dt, p3);
        Pt p4 = { wrap1(p.x + dt * k3.x), wrap1(p.y + dt * k3.y) };
        Pt k4 = use_b ? vel_b(t + dt, p4) : vel_v(t + dt, p4);
        p.x = wrap1(p.x + (dt / 6.0) * (k1.x + 2.0 * k2.x + 2.0 * k3.x + k4.x));
        p.y = wrap1(p.y + (dt / 6.0) * (k1.y + 2.0 * k2.y + 2.0 * k3.y + k4.y));
        t += dt;
    }
    return p;
}

static void edt1d_periodic(const double *f, double *out, int n) {
    static int v[3 * G];
    static double z[3 * G + 1], f3[3 * G];
    for (int i = 0; i < n; i++) f3[i] = f3[i + n] = f3[i + 2 * n] = f[i];
    int m = 3 * n, k = 0;
    v[0] = 0; z[0] = -1e30; z[1] = 1e30;
    for (int q = 1; q < m; q++) {
        double s;
        while (1) {
            int p = v[k];
            s = ((f3[q] + (double)q * q) - (f3[p] + (double)p * p)) / (2.0 * (q - p));
            if (s <= z[k]) k--; else break;
        }
        k++; v[k] = q; z[k] = s; z[k + 1] = 1e30;
    }
    k = 0;
    for (int q = n; q < 2 * n; q++) {
        while (z[k + 1] < q) k++;
        int p = v[k]; double dq = (double)(q - p);
        out[q - n] = dq * dq + f3[p];
    }
}

static double dist_grid[G][G], tmp_grid[G][G];
static uint8_t in_D[G][G];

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

int main(void) {
    printf("=== Testing Theorem 5.5 & Corollary 5.6 (Continuous K-shear Stability) ===\n");
    double Lams[2] = { 4, 8 };
    double Acells[2] = { 0.04, 0.02 };
    for (int tc = 0; tc < 2; tc++) {
        Lam = (int)Lams[tc];
        A_cell = Acells[tc];
        /* Compute exact cost(v), cost(w), and ||w||_{L^1} by quadrature */
        double cost_v = 0.0, cost_w = 0.0, norm_w = 0.0;
        int NT = 32, NX = 64;
        for (int it = 0; it < NT; it++) {
            double t = (it + 0.5) / NT;
            double c_t = A_cell * (1.0 + 0.5 * cos(2.0 * PI * t));
            for (int ix = 0; ix < NX; ix++) {
                double x = (ix + 0.5) / NX;
                for (int iy = 0; iy < NX; iy++) {
                    double y = (iy + 0.5) / NX;
                    double dv_xy = 2.0 * PI * A_sh * cos(2.0 * PI * y) * cos(2.0 * PI * t);
                    double dv_yx = 2.0 * PI * A_sh * cos(2.0 * PI * x) * sin(2.0 * PI * t);
                    cost_v += sqrt(dv_xy * dv_xy + dv_yx * dv_yx);

                    double wx = -c_t * sin(2.0 * PI * Lam * x) * cos(2.0 * PI * Lam * y);
                    double wy =  c_t * cos(2.0 * PI * Lam * x) * sin(2.0 * PI * Lam * y);
                    norm_w += sqrt(wx * wx + wy * wy);

                    double s2 = 2.0 * PI * Lam * c_t;
                    double dw_xx = -s2 * cos(2.0 * PI * Lam * x) * cos(2.0 * PI * Lam * y);
                    double dw_xy =  s2 * sin(2.0 * PI * Lam * x) * sin(2.0 * PI * Lam * y);
                    double dw_yx = -s2 * sin(2.0 * PI * Lam * x) * sin(2.0 * PI * Lam * y);
                    double dw_yy =  s2 * cos(2.0 * PI * Lam * x) * cos(2.0 * PI * Lam * y);
                    cost_w += sqrt(dw_xx*dw_xx + dw_xy*dw_xy + dw_yx*dw_yx + dw_yy*dw_yy);
                }
            }
        }
        double inv = 1.0 / ((double)NT * NX * NX);
        cost_v *= inv; cost_w *= inv; norm_w *= inv;
        double hf_bound = (2.0 * sqrt(log(exp(1.0) + Lam)) / Lam) * cost_w;
        printf("  Case Lam=%d A_cell=%.3f: cost(v)=%.3f, cost(w)=%.3f, ||w||_L1=%.4f <= %.4f (Cor 5.6 HF Lemma: %s)\n",
               Lam, A_cell, cost_v, cost_w, norm_w, hf_bound, norm_w <= hf_bound ? "OK" : "FAIL");

        static Pt X1[G][G], Xt_inv[G][G];
        for (int ix = 0; ix < G; ix++) {
            for (int iy = 0; iy < G; iy++) {
                Pt p = { (ix + 0.5) / G, (iy + 0.5) / G };
                X1[ix][iy] = integrate_flow(p, 1, +1, 24);
                Xt_inv[ix][iy] = integrate_flow(p, 0, -1, 24);
            }
        }
        double rhos[2] = { 0.20, 0.12 };
        double dels[2] = { 0.02, 0.01 };
        for (int ri = 0; ri < 2; ri++) {
            double rho = rhos[ri], delta = dels[ri];
            int nc_g = 6;
            double sum_phi = 0.0;
            for (int cx = 0; cx < nc_g; cx++) {
                for (int cy = 0; cy < nc_g; cy++) {
                    Pt c = { (cx + 0.5) / nc_g, (cy + 0.5) / nc_g };
                    for (int ix = 0; ix < G; ix++)
                        for (int iy = 0; iy < G; iy++)
                            in_D[ix][iy] = (d2(Xt_inv[ix][iy], c) < rho) ? 1 : 0;
                    compute_dist_to_Dc();
                    double phi = 0.0;
                    for (int ix = 0; ix < G; ix++) {
                        for (int iy = 0; iy < G; iy++) {
                            Pt u = { (ix + 0.5) / G, (iy + 0.5) / G };
                            if (d2(u, c) < rho) {
                                Pt z = X1[ix][iy];
                                int jx = (int)(z.x * G) % G, jy = (int)(z.y * G) % G;
                                double r = dist_grid[jx][jy];
                                double m = r > delta ? r : delta;
                                if (m < rho) phi += log(rho / m);
                            }
                        }
                    }
                    sum_phi += phi / ((double)G * G);
                }
            }
            double LHS = (sum_phi / (nc_g * nc_g)) / (PI * rho * rho);
            double RHS = 1.5 + 11.0 * 2.0 * cost_v + norm_w / delta;
            printf("    rho=%.2f del=%.3f | LHS=%.3f <= RHS=%.3f (ratio=%.4f) %s\n",
                   rho, delta, LHS, RHS, LHS / RHS, LHS <= RHS ? "OK" : "FAIL!");
        }
    }
    return 0;
}
