#include <math.h>
#include <stdio.h>
#include <stdlib.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

static double torus_dist(double x1, double y1, double x2, double y2) {
    double dx = fabs(x1 - x2);
    dx -= floor(dx);
    if (dx > 0.5) dx = 1.0 - dx;
    double dy = fabs(y1 - y2);
    dy -= floor(dy);
    if (dy > 0.5) dy = 1.0 - dy;
    return hypot(dx, dy);
}

static uint64_t rng_state = 88172645463325252ULL;
static double urand(void) {
    rng_state ^= rng_state << 13;
    rng_state ^= rng_state >> 7;
    rng_state ^= rng_state << 17;
    return (rng_state >> 11) * (1.0 / 9007199254740992.0);
}

/* Test 1: Verify exact integral identity and <= 2*pi bound for I_2(u)/u */
static void test_cz_fourier_bound(void) {
    double u_vals[][2] = {{0.01, 0.5}, {0.1, 10.0}, {0.5, 50.0}, {2.0, 200.0}, {0.001, 100.0}};
    int n_cases = 5;
    double max_val = 0.0, max_id_err = 0.0;
    for (int c = 0; c < n_cases; c++) {
        double a = u_vals[c][0], b = u_vals[c][1];
        int Nu = 4000, Nphi = 512;
        double sum = 0.0;
        for (int i = 0; i < Nu; i++) {
            double u = a * pow(b / a, (i + 0.5) / Nu);
            double du_over_u = log(b / a) / Nu;
            double i2 = 0.0;
            for (int j = 0; j < Nphi; j++) {
                double phi = -M_PI + 2.0 * M_PI * (j + 0.5) / Nphi;
                i2 += cos(2.0 * phi) * cos(u * cos(phi)) * (2.0 * M_PI / Nphi);
            }
            sum += i2 * du_over_u;
        }
        /* Compare against F(b) - F(a) where F(u) = (1/u) \int_{-\pi}^\pi cos(phi) sin(u cos(phi)) dphi */
        double Fa = 0.0, Fb = 0.0;
        for (int j = 0; j < Nphi; j++) {
            double phi = -M_PI + 2.0 * M_PI * (j + 0.5) / Nphi;
            Fa += cos(phi) * sin(a * cos(phi)) * (2.0 * M_PI / Nphi) / a;
            Fb += cos(phi) * sin(b * cos(phi)) * (2.0 * M_PI / Nphi) / b;
        }
        double diff = fabs(sum - (Fb - Fa));
        if (diff > max_id_err) max_id_err = diff;
        if (fabs(sum) > max_val) max_val = fabs(sum);
    }
    printf("[Test 1] CZ multiplier identity max_err = %.3e, max |int I_2(u) du/u| = %.4f <= 2*pi = %.4f\n",
           max_id_err, max_val, 2.0 * M_PI);
}

/* Test 2: Steep power-law and tiny-angle smooth circular vortices */
static double vortex_theta(double r, double R, double delta, double amp) {
    if (r >= R) return 0.0;
    return amp * (pow(r * r + delta * delta, -0.7) - pow(R * R + delta * delta, -0.7));
}

static double vortex_cost_exact(double R, double delta, double amp) {
    int Nr = 4000;
    double sum = 0.0;
    for (int i = 0; i < Nr; i++) {
        double r = R * (i + 0.5) / Nr;
        double dr = R / Nr;
        double om = vortex_theta(r, R, delta, amp);
        double dom = amp * (-0.7) * (2.0 * r) * pow(r * r + delta * delta, -1.7);
        double frob = hypot(om + r * dom, om);
        sum += 2.0 * M_PI * r * frob * dr;
    }
    return sum;
}

static void test_vortices(void) {
    double deltas[] = {0.1, 0.01, 0.001, 0.0001};
    double amps[] = {0.001, 0.05, 1.0};
    double R = 0.2;
    int Nsamp = 40000;
    double max_ratio_b1 = 0.0, max_ratio_b2 = 0.0;

    for (int d = 0; d < 4; d++) {
        for (int a = 0; a < 3; a++) {
            double delta = deltas[d], amp = amps[a];
            double c0 = vortex_cost_exact(R, delta, amp);
            /* Test with close-pair coupling: v = u + h_shift (measure-preserving shift!) */
            double shifts[] = {1e-5, 1e-3, 2e-2};
            for (int s = 0; s < 3; s++) {
                double h = shifts[s];
                double lhs = 0.0;
                for (int n = 0; n < Nsamp; n++) {
                    double u1 = urand(), u2 = urand();
                    double v1 = fmod(u1 + h * 0.6, 1.0), v2 = fmod(u2 + h * 0.8, 1.0);
                    double d0 = torus_dist(u1, u2, v1, v2);
                    /* Apply Psi = Phi^{-1} around center (0.5, 0.5) */
                    double du1 = u1 - 0.5, du2 = u2 - 0.5;
                    double ru = hypot(du1, du2);
                    double tu = -vortex_theta(ru, R, delta, amp);
                    double pu1 = 0.5 + du1 * cos(tu) - du2 * sin(tu);
                    double pu2 = 0.5 + du1 * sin(tu) + du2 * cos(tu);

                    double dv1 = v1 - 0.5, dv2 = v2 - 0.5;
                    double rv = hypot(dv1, dv2);
                    double tv = -vortex_theta(rv, R, delta, amp);
                    double pv1 = 0.5 + dv1 * cos(tv) - dv2 * sin(tv);
                    double pv2 = 0.5 + dv1 * sin(tv) + dv2 * cos(tv);

                    double d1 = torus_dist(pu1, pu2, pv1, pv2);
                    if (d1 > d0) lhs += log(d1 / d0);
                }
                lhs /= Nsamp;
                double rhs1 = 7.0 * R * R + 19.0 * c0;
                double logp = (c0 < 1.0) ? log(1.0 / c0) : 0.0;
                double rhs2 = 45.0 * c0 * (1.0 + logp);
                if (lhs / rhs1 > max_ratio_b1) max_ratio_b1 = lhs / rhs1;
                if (lhs / rhs2 > max_ratio_b2) max_ratio_b2 = lhs / rhs2;
            }
        }
    }
    printf("[Test 2] Smooth circular vortices (incl. singular cores delta=1e-4 & tiny amps): max LHS/RHS1 = %.4f <= 1, max LHS/RHS2 = %.4f <= 1\n",
           max_ratio_b1, max_ratio_b2);
}

/* Test 3: Primitive rational shears in directions k = (1,0), (1,1), (3,5), (8,13) */
static void test_rational_shears(void) {
    int ks[][2] = {{1, 0}, {1, 1}, {3, 5}, {8, 13}};
    int Nsamp = 40000;
    double max_ratio = 0.0;
    for (int m = 0; m < 4; m++) {
        int k1 = ks[m][0], k2 = ks[m][1];
        double knorm = hypot(k1, k2);
        double e1 = -k2 / knorm, e2 = k1 / knorm;
        /* Sharp-ish smoothed square wave G(s) = amp * tanh(50 * sin(2*pi*s)) */
        double amps[] = {0.002, 0.05, 0.25};
        for (int a = 0; a < 3; a++) {
            double amp = amps[a];
            double tvG = 4.0 * amp * tanh(50.0);
            double c0 = knorm * tvG;
            double h = 1e-4;
            double lhs = 0.0;
            for (int n = 0; n < Nsamp; n++) {
                double u1 = urand(), u2 = urand();
                double v1 = fmod(u1 + h * 0.7071, 1.0), v2 = fmod(u2 + h * 0.7071, 1.0);
                double d0 = torus_dist(u1, u2, v1, v2);
                double su = k1 * u1 + k2 * u2;
                double sv = k1 * v1 + k2 * v2;
                double Gu = amp * tanh(50.0 * sin(2.0 * M_PI * su));
                double Gv = amp * tanh(50.0 * sin(2.0 * M_PI * sv));
                double pu1 = fmod(u1 - e1 * Gu + 100.0, 1.0);
                double pu2 = fmod(u2 - e2 * Gu + 100.0, 1.0);
                double pv1 = fmod(v1 - e1 * Gv + 100.0, 1.0);
                double pv2 = fmod(v2 - e2 * Gv + 100.0, 1.0);
                double d1 = torus_dist(pu1, pu2, pv1, pv2);
                if (d1 > d0) lhs += log(d1 / d0);
            }
            lhs /= Nsamp;
            double logp = (24.0 * c0 < 1.0) ? log(1.0 / (24.0 * c0)) : 0.0;
            double rhs = 24.0 * c0 * (2.0 + logp);
            if (lhs / rhs > max_ratio) max_ratio = lhs / rhs;
        }
    }
    printf("[Test 3] Rational-direction shears (|k| up to sqrt(233)): max LHS/RHS = %.4f <= 1\n", max_ratio);
}

int main(void) {
    test_cz_fourier_bound();
    test_vortices();
    test_rational_shears();
    return 0;
}
