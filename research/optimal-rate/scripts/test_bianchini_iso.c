#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>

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

/* Test Step 2 of Theorem 5.7: int_{del0}^{1/4} (1/(r*|B_r|)) int |u(B_r(z)) \Delta B_r(u(z))| dz dr <= 26 D^2 */
/* Compute by Monte Carlo over z and y in B_r(0) for rotated rectangles, rotated squares, and disks */
static uint64_t rng = 987654321ULL;
static double urand(void) {
    rng = rng * 6364136223846793005ULL + 1442695040888963407ULL;
    return (double)(rng >> 11) * (1.0 / (double)(1ULL << 53));
}

typedef struct {
    int kind; /* 0 = rotated rect half-turn, 1 = rotated square quarter-turn, 2 = disk rotation */
    double cx, cy, a, b, theta, phi; /* half-sides a,b or radius a, angle theta, rotation phi */
    double D;
} Iso;

static Pt apply_iso(const Iso *m, Pt p, int inv) {
    double dx = p.x - m->cx, dy = p.y - m->cy;
    if (dx > 0.5) dx -= 1.0; else if (dx < -0.5) dx += 1.0;
    if (dy > 0.5) dy -= 1.0; else if (dy < -0.5) dy += 1.0;
    if (m->kind == 2) {
        if (dx * dx + dy * dy < m->a * m->a) {
            double ang = inv ? -m->phi : m->phi;
            double c = cos(ang), s = sin(ang);
            return (Pt){ wrap1(m->cx + c * dx - s * dy), wrap1(m->cy + s * dx + c * dy) };
        }
        return p;
    }
    double ct = cos(m->theta), st = sin(m->theta);
    double u = ct * dx + st * dy;
    double v = -st * dx + ct * dy;
    if (fabs(u) < m->a && fabs(v) < m->b) {
        double nu, nv;
        if (m->kind == 0) {
            nu = -u; nv = -v;
        } else {
            nu = inv ? v : -v;
            nv = inv ? -u : u;
        }
        return (Pt){ wrap1(m->cx + ct * nu - st * nv), wrap1(m->cy + st * nu + ct * nv) };
    }
    return p;
}

static void test_iso(const char *label, Iso m) {
    double del0 = 0.002;
    int NR = 36, NZ = 2000, NY = 48;
    double log_lo = log(del0), log_hi = log(0.25);
    double dlog = (log_hi - log_lo) / NR;
    double total = 0.0;
    for (int ir = 0; ir < NR; ir++) {
        double r = exp(log_lo + (ir + 0.5) * dlog);
        double sym_avg = 0.0;
        for (int iz = 0; iz < NZ; iz++) {
            Pt z = { urand(), urand() };
            Pt uz = apply_iso(&m, z, 0);
            int diff_cnt = 0;
            for (int iy = 0; iy < NY; iy++) {
                double rad = r * sqrt(urand());
                double ang = 2.0 * PI * urand();
                Pt y = { wrap1(z.x + rad * cos(ang)), wrap1(z.y + rad * sin(ang)) };
                Pt uy = apply_iso(&m, y, 0);
                /* y in B_r(z), check if u(y) not in B_r(u(z)) -> contributes 2 to |u(B_r(z)) \Delta B_r(u(z))| / |B_r| */
                if (d2(uy, uz) >= r) diff_cnt += 2;
            }
            sym_avg += (double)diff_cnt / NY;
        }
        sym_avg /= NZ;
        total += sym_avg * dlog;
    }
    double bound = 26.0 * m.D * m.D;
    printf("  %-28s D=%.3f | int=%.4f <= 26*D^2=%.4f (ratio=%.4f) %s\n",
           label, m.D, total, bound, total / bound, total <= bound ? "OK" : "FAIL!");
}

int main(void) {
    printf("=== Testing Theorem 5.7 Step 2 (Convex Isometries in Bianchini Semi-Norm) ===\n");
    test_iso("rot_rect_half_37deg", (Iso){ 0, 0.5, 0.5, 0.08, 0.03, 0.65, 0.0, 2.0*sqrt(0.08*0.08+0.03*0.03) });
    test_iso("rot_rect_half_skinny", (Iso){ 0, 0.5, 0.5, 0.12, 0.015, 1.1, 0.0, 2.0*sqrt(0.12*0.12+0.015*0.015) });
    test_iso("rot_sq_quarter_25deg", (Iso){ 1, 0.5, 0.5, 0.06, 0.06, 0.44, 0.0, 2.0*sqrt(2.0)*0.06 });
    test_iso("disk_rot_60deg_r0.10", (Iso){ 2, 0.5, 0.5, 0.10, 0.10, 0.0, PI/3.0, 0.20 });
    test_iso("disk_rot_180deg_r0.05", (Iso){ 2, 0.5, 0.5, 0.05, 0.05, 0.0, PI, 0.10 });
    return 0;
}
