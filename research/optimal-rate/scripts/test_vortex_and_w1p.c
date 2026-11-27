#include <stdio.h>
#include <stdlib.h>
#include <math.h>

#define N 256
#define PI 3.14159265358979323846

/* Periodic 1D squared distance transform tracking argmin index.
   Input f[0..N-1], output d[0..N-1] and arg[0..N-1] in 0..N-1. */
static void edt1d_periodic(const double *f, double *d, int *arg) {
    /* Tile f over 3*N to handle torus wraparound cleanly. */
    static double g[3*N];
    static int v[3*N];
    static double z[3*N + 1];
    for (int i = 0; i < 3*N; i++) g[i] = f[i % N];

    int k = 0;
    v[0] = 0;
    z[0] = -1e30;
    z[1] = 1e30;
    for (int q = 1; q < 3*N; q++) {
        double s;
        while (1) {
            int p = v[k];
            s = ((g[q] + (double)q*q) - (g[p] + (double)p*p)) / (2.0*(q - p));
            if (s <= z[k]) {
                k--;
            } else {
                break;
            }
        }
        k++;
        v[k] = q;
        z[k] = s;
        z[k+1] = 1e30;
    }
    k = 0;
    for (int q = N; q < 2*N; q++) {
        while (z[k+1] < q) k++;
        int p = v[k];
        double diff = (double)(q - p);
        d[q - N] = diff*diff + g[p];
        arg[q - N] = p % N;
    }
}

/* Periodic 2D EDT returning distance r and closest boundary pixel (px, py) */
static void edt2d_periodic(const unsigned char *inD, double *dist, int *px_out, int *py_out) {
    static double tmp_f[N], tmp_d[N];
    static int tmp_arg[N];
    static double pass1_d[N*N];
    static int pass1_x[N*N];
    const double INF = 1e20;

    /* Pass 1: along x for each y */
    for (int y = 0; y < N; y++) {
        for (int x = 0; x < N; x++) tmp_f[x] = inD[y*N + x] ? INF : 0.0;
        edt1d_periodic(tmp_f, tmp_d, tmp_arg);
        for (int x = 0; x < N; x++) {
            pass1_d[y*N + x] = tmp_d[x];
            pass1_x[y*N + x] = tmp_arg[x];
        }
    }
    /* Pass 2: along y for each x */
    for (int x = 0; x < N; x++) {
        for (int y = 0; y < N; y++) tmp_f[y] = pass1_d[y*N + x];
        edt1d_periodic(tmp_f, tmp_d, tmp_arg);
        for (int y = 0; y < N; y++) {
            int best_y = tmp_arg[y];
            dist[y*N + x] = sqrt(tmp_d[y]) / (double)N;
            py_out[y*N + x] = best_y;
            px_out[y*N + x] = pass1_x[best_y*N + x];
        }
    }
}

static double torus_diff(double a, double b) {
    double d = a - b;
    while (d > 0.5) d -= 1.0;
    while (d < -0.5) d += 1.0;
    return d;
}

/* Smooth bump transitions */
static double smoothstep(double t) {
    if (t <= 0.0) return 0.0;
    if (t >= 1.0) return 1.0;
    return t*t*t*(10.0 + t*(-15.0 + 6.0*t));
}

static double smoothstep_d(double t) {
    if (t <= 0.0 || t >= 1.0) return 0.0;
    return 30.0*t*t*(1.0 - t)*(1.0 - t);
}

/* Radial vortex profiles */
static void eval_vortex(int vtype, double R, double eta, double rho_val, double *omega, double *domega) {
    if (vtype == 0) {
        /* Sharp-collar rigid rotation: omega = 1 on [0, (1-eta)R], smooth drop to 0 on [(1-eta)R, R] */
        double a = (1.0 - eta) * R;
        if (rho_val <= a) { *omega = 1.0; *domega = 0.0; }
        else if (rho_val >= R) { *omega = 0.0; *domega = 0.0; }
        else {
            double t = (rho_val - a) / (R - a);
            *omega = 1.0 - smoothstep(t);
            *domega = -smoothstep_d(t) / (R - a);
        }
    } else if (vtype == 1) {
        /* Oscillatory annular circular shear on [R/2, R], 5 oscillations */
        if (rho_val <= 0.5*R || rho_val >= R) { *omega = 0.0; *domega = 0.0; }
        else {
            double t = (rho_val - 0.5*R) / (0.5*R);
            double env = sin(PI * t); env = env * env;
            double denv = (2.0 * PI / (0.5*R)) * sin(PI * t) * cos(PI * t);
            double osc = sin(10.0 * PI * t);
            double dosc = (10.0 * PI / (0.5*R)) * cos(10.0 * PI * t);
            *omega = env * osc;
            *domega = denv * osc + env * dosc;
        }
    } else {
        /* Small inner jump at rho0 = 0.03 < rho = 0.15 */
        double a = 0.02, b = 0.04;
        if (rho_val <= a) { *omega = 1.0; *domega = 0.0; }
        else if (rho_val >= b) { *omega = 0.0; *domega = 0.0; }
        else {
            double t = (rho_val - a) / (b - a);
            *omega = 1.0 - smoothstep(t);
            *domega = -smoothstep_d(t) / (b - a);
        }
    }
}

/* Build test domain D(c) of area ~ pi * rho^2 centered at (cx, cy) */
static void build_domain(int dtype, double cx, double cy, double rho, unsigned char *inD) {
    double h = 1.0 / N;
    for (int j = 0; j < N; j++) {
        double y = (j + 0.5) * h;
        for (int i = 0; i < N; i++) {
            double x = (i + 0.5) * h;
            double dx = torus_diff(x, cx);
            double dy = torus_diff(y, cy);
            int inside = 0;
            if (dtype == 0) {
                /* Round disk */
                inside = (dx*dx + dy*dy < rho*rho);
            } else if (dtype == 1) {
                /* 6:1 sheared ellipse */
                double u = dx * cos(0.4) + dy * sin(0.4);
                double v = -dx * sin(0.4) + dy * cos(0.4);
                double uu = u / 2.5;
                double vv = v * 2.5;
                inside = (uu*uu + vv*vv < rho*rho);
            } else if (dtype == 2) {
                /* Disk with sharp needle slit poking almost to center */
                inside = (dx*dx + dy*dy < rho*rho);
                if (dx > 0.005 && fabs(dy) < 0.004) inside = 0;
            } else {
                /* Cat-map deformed disk: apply C^{-1} = [[1,-1],[-1,2]] to (dx, dy) */
                double x0 = x - cx, y0 = y - cy;
                double a = x0 - y0; a -= floor(a + 0.5);
                double b = -x0 + 2.0*y0; b -= floor(b + 0.5);
                inside = (a*a + b*b < rho*rho);
            }
            inD[j*N + i] = (unsigned char)inside;
        }
    }
}

int main(void) {
    unsigned char *inD = malloc(N*N);
    double *dist = malloc(N*N * sizeof(double));
    int *px = malloc(N*N * sizeof(int));
    int *py = malloc(N*N * sizeof(int));
    double h = 1.0 / N;
    double area_cell = h * h;

    printf("=== TEST 1: Radial Vortex Static Cooperman Estimate ===\n");
    double rho = 0.12;
    const char *dnames[4] = {"Disk", "ShearedEllipse", "SlitDisk", "CatDisk"};
    const char *vnames[3] = {"SharpCollar(eta=0.04,R=0.20)", "OscShear(5waves,R=0.20)", "TinyCore(r0=0.03<rho)"};
    double c0x = 0.5, c0y = 0.5;

    for (int vt = 0; vt < 3; vt++) {
        double R = (vt == 2) ? 0.05 : 0.20;
        double eta = 0.04;
        /* Compute exact L1 cost and weighted radial integral of vortex */
        double Dv_L1 = 0.0, rhs_exact = 0.0;
        int NR = 4000;
        double dr = R / NR;
        for (int k = 0; k < NR; k++) {
            double rr = (k + 0.5) * dr;
            double om, dom;
            eval_vortex(vt, R, eta, rr, &om, &dom);
            /* g = r*om, g' = om + r*dom, |Dv|_F = sqrt((om+r*dom)^2 + om^2) */
            double DvF = sqrt((om + rr*dom)*(om + rr*dom) + om*om);
            Dv_L1 += 2.0 * PI * rr * DvF * dr;
            double wt = 42.0 * rr * rr + ((rr < 2.0*rho) ? 3.0 * rho * rr : 0.0);
            rhs_exact += 2.0 * PI * fabs(dom) * wt * dr;
        }

        /* Average over 6x6 centers c for each domain type */
        int NC = 6;
        for (int dt = 0; dt < 4; dt++) {
            double avg_lhs = 0.0;
            double avg_area = 0.0;
            for (int cy_i = 0; cy_i < NC; cy_i++) {
                for (int cx_i = 0; cx_i < NC; cx_i++) {
                    double cx = (cx_i + 0.5) / NC;
                    double cy = (cy_i + 0.5) / NC;
                    build_domain(dt, cx, cy, rho, inD);
                    edt2d_periodic(inD, dist, px, py);
                    double lhs = 0.0;
                    int cnt = 0;
                    for (int j = 0; j < N; j++) {
                        double zy = (j + 0.5) * h;
                        for (int i = 0; i < N; i++) {
                            if (!inD[j*N + i]) continue;
                            cnt++;
                            double r = dist[j*N + i];
                            if (r <= 1e-12) continue;
                            double zx = (i + 0.5) * h;
                            double bx = (px[j*N + i] + 0.5) * h;
                            double by = (py[j*N + i] + 0.5) * h;
                            double dzx = torus_diff(zx, c0x), dzy = torus_diff(zy, c0y);
                            double dbx = torus_diff(bx, c0x), dby = torus_diff(by, c0y);
                            double rz = hypot(dzx, dzy), rp = hypot(dbx, dby);
                            if (rz >= R && rp >= R) continue;
                            double omz, domz, omp, domp;
                            eval_vortex(vt, R, eta, rz, &omz, &domz);
                            eval_vortex(vt, R, eta, rp, &omp, &domp);
                            double vzx = -omz * dzy, vzy = omz * dzx;
                            double vpx = -omp * dby, vpy = omp * dbx;
                            double dpx = torus_diff(bx, zx), dpy = torus_diff(by, zy);
                            double num = fabs((vpx - vzx)*dpx + (vpy - vzy)*dpy);
                            lhs += (num / (r * r)) * area_cell;
                        }
                    }
                    avg_lhs += lhs;
                    avg_area += cnt * area_cell;
                }
            }
            avg_lhs /= (NC * NC);
            avg_area /= (NC * NC);
            double norm_lhs = avg_lhs / avg_area;
            double bound_L1 = (vt == 2) ? rhs_exact : 68.0 * Dv_L1;
            printf("  %-28s %-14s | avgLHS=%.5f | RHS_rad=%.5f (ratio=%.4f) | 68*L1=%.5f\n",
                   vnames[vt], dnames[dt], norm_lhs, rhs_exact, norm_lhs / rhs_exact, bound_L1);
            if (norm_lhs > rhs_exact) {
                printf("  *** VIOLATION! ***\n");
                return 1;
            }
        }
    }

    printf("\n=== TEST 2: Morrey W^{1,p} (p>2) Static Cooperman Estimate ===\n");
    double ps[4] = {2.2, 2.5, 3.0, 4.0};
    /* Two fields: (0) cellular k=4, (1) localized sharp Gaussian vortex sigma=0.03 */
    const char *wnames[2] = {"Cellular(k=4)", "GaussianSpike(sigma=0.03)"};
    double *wx = malloc(N*N*sizeof(double));
    double *wy = malloc(N*N*sizeof(double));
    double *DwF = malloc(N*N*sizeof(double));

    for (int wt = 0; wt < 2; wt++) {
        for (int j = 0; j < N; j++) {
            double y = (j + 0.5) * h;
            for (int i = 0; i < N; i++) {
                double x = (i + 0.5) * h;
                if (wt == 0) {
                    double K = 4.0 * 2.0 * PI;
                    /* psi = sin(Kx)sin(Ky) / K */
                    wx[j*N+i] = -sin(K*x)*cos(K*y);
                    wy[j*N+i] =  cos(K*x)*sin(K*y);
                    double wxx = -K*cos(K*x)*cos(K*y);
                    double wxy =  K*sin(K*x)*sin(K*y);
                    double wyx = -K*sin(K*x)*sin(K*y);
                    double wyy =  K*cos(K*x)*cos(K*y);
                    DwF[j*N+i] = sqrt(wxx*wxx + wxy*wxy + wyx*wyx + wyy*wyy);
                } else {
                    double dx = torus_diff(x, 0.5), dy = torus_diff(y, 0.5);
                    double s = 0.03, s2 = s*s;
                    double r2 = dx*dx + dy*dy;
                    double e = exp(-r2 / (2.0*s2));
                    /* psi = s * exp(-r^2/(2s^2)), w = (-psi_y, psi_x) = (dy/s * e, -dx/s * e) */
                    wx[j*N+i] = (dy / s) * e;
                    wy[j*N+i] = -(dx / s) * e;
                    double wxx = -(dx*dy/(s*s2)) * e;
                    double wxy = (1.0/s - dy*dy/(s*s2)) * e;
                    double wyx = (-1.0/s + dx*dx/(s*s2)) * e;
                    double wyy = (dx*dy/(s*s2)) * e;
                    DwF[j*N+i] = sqrt(wxx*wxx + wxy*wxy + wyx*wyx + wyy*wyy);
                }
            }
        }
        /* Compute avgLHS over 6x6 centers on SlitDisk (hardest domain: spike tip!) */
        int NC = 6;
        double avg_lhs = 0.0, avg_area = 0.0;
        for (int cy_i = 0; cy_i < NC; cy_i++) {
            for (int cx_i = 0; cx_i < NC; cx_i++) {
                double cx = (cx_i + 0.5) / NC;
                double cy = (cy_i + 0.5) / NC;
                build_domain(2, cx, cy, rho, inD);
                edt2d_periodic(inD, dist, px, py);
                double lhs = 0.0;
                int cnt = 0;
                for (int j = 0; j < N; j++) {
                    for (int i = 0; i < N; i++) {
                        if (!inD[j*N+i]) continue;
                        cnt++;
                        double r = dist[j*N+i];
                        if (r <= 1e-12) continue;
                        int pi = px[j*N+i], pj = py[j*N+i];
                        double dwx = wx[pj*N+pi] - wx[j*N+i];
                        double dwy = wy[pj*N+pi] - wy[j*N+i];
                        double dpx = torus_diff((pi+0.5)*h, (i+0.5)*h);
                        double dpy = torus_diff((pj+0.5)*h, (j+0.5)*h);
                        double num = fabs(dwx*dpx + dwy*dpy);
                        lhs += (num / (r*r)) * area_cell;
                    }
                }
                avg_lhs += lhs;
                avg_area += cnt * area_cell;
            }
        }
        double norm_lhs = avg_lhs / avg_area;
        for (int ip = 0; ip < 4; ip++) {
            double p = ps[ip];
            double sum_p = 0.0;
            for (int k = 0; k < N*N; k++) sum_p += pow(DwF[k], p) * area_cell;
            double norm_p = pow(sum_p, 1.0/p);
            double rhs = (34.0 * p / (p - 2.0)) * norm_p;
            printf("  %-26s p=%.1f | avgLHS=%.4f | ||Dw||_p=%.4f | RHS=%.4f | ratio=%.5f\n",
                   wnames[wt], p, norm_lhs, norm_p, rhs, norm_lhs / rhs);
            if (norm_lhs > rhs) {
                printf("  *** VIOLATION! ***\n");
                return 1;
            }
        }
    }

    free(inD); free(dist); free(px); free(py); free(wx); free(wy); free(DwF);
    printf("ALL TESTS PASSED!\n");
    return 0;
}
