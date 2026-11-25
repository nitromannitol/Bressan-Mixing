import numpy as np

def torus_dist(dx, dy):
    dx = (dx + 0.5) % 1.0 - 0.5
    dy = (dy + 0.5) % 1.0 - 0.5
    return np.sqrt(dx*dx + dy*dy)

def apply_flow(x, y, c1s, c2s, amp):
    px = x.copy()
    py = y.copy()
    for c1, c2 in zip(c1s, c2s):
        px = (px + np.where(((py - c1) % 1.0) < 0.5, amp, -amp)) % 1.0
        py = (py + np.where(((px - c2) % 1.0) < 0.5, amp, -amp)) % 1.0
    return px, py

def test_continuum():
    rng = np.random.default_rng(42)
    n_pts = 8000
    x0 = rng.random(n_pts)
    y0 = rng.random(n_pts)

    # Shifts at 40 dyadic scales from 2^-1 down to 2^-40 in 8 directions
    angles = np.linspace(0, 2*np.pi, 8, endpoint=False)
    scales = 2.0 ** (-np.arange(3, 42))

    for M in [1, 4, 16, 64, 256, 1024]:
        # Each step has 2 jumps of size 2*amp, so TV of one shear = 4*amp.
        # Total TV over M horiz + M vert = 2*M * 4*amp = 1.0 => amp = 1 / (8*M)
        amp = 1.0 / (8.0 * M)
        c1s = rng.random(M)
        c2s = rng.random(M)

        fx0, fy0 = apply_flow(x0, y0, c1s, c2s, amp)
        max_dq_zero = np.zeros(n_pts)
        max_dq_1e6 = np.zeros(n_pts)
        max_dq_1e9 = np.zeros(n_pts)

        for r in scales:
            for th in angles:
                hx = r * np.cos(th)
                hy = r * np.sin(th)
                fx1, fy1 = apply_flow((x0 + hx) % 1.0, (y0 + hy) % 1.0, c1s, c2s, amp)
                d = torus_dist(fx1 - fx0, fy1 - fy0)
                np.maximum(max_dq_zero, d / r, out=max_dq_zero)
                np.maximum(max_dq_1e6, d / (r + 1e-6), out=max_dq_1e6)
                np.maximum(max_dq_1e9, d / (r + 1e-9), out=max_dq_1e9)

        # Also check paired separation for fixed h = (1e-6, 1e-6) (actual Conjecture * with eps = 1e-6!)
        fx_p, fy_p = apply_flow((x0 + 1e-6) % 1.0, (y0 + 1e-6) % 1.0, c1s, c2s, amp)
        d_pair = torus_dist(fx_p - fx0, fy_p - fy0)
        conj_star_1e6 = np.mean(np.log((d_pair + 1e-6) / ((np.sqrt(2) + 1)*1e-6)))

        print(f"M={M:4d}: E[log(1+D*_0)]={np.mean(np.log(1+max_dq_zero)):.4f}, "
              f"E[log(1+D*_1e-6)]={np.mean(np.log(1+max_dq_1e6)):.4f}, "
              f"E[log(1+D*_1e-9)]={np.mean(np.log(1+max_dq_1e9)):.4f}, "
              f"ConjStar(1e-6)={conj_star_1e6:.4f}")

if __name__ == '__main__':
    test_continuum()
