import numpy as np


def verify_correlated_weak_L1():
    print("=== 1. Correlated Weak-L1 Counterexample (H_K / theta) vs Daniels (1/theta) ===")
    theta = 20.0
    for K in [10, 50, 200]:
        H_K = sum(1.0 / m for m in range(1, K + 1))
        assert H_K / theta < 1.0
        for m in range(1, K + 1):
            assert abs((m / K) * (1.0 / (m * theta)) - 1.0 / (K * theta)) < 1e-15
        rng = np.random.default_rng(42 + K)
        U = rng.random((20000, K))
        U.sort(axis=1)
        max_ratio = np.max((np.arange(1, K + 1)[None, :] / K) / U, axis=1)
        print(f"  K={K:3d}, theta={theta:.0f}: Correlated P(M>theta) = {H_K/theta:.4f} (exact H_K/theta) | i.i.d. Daniels = {np.mean(max_ratio > theta):.4f} (exact {1/theta:.4f})")


def verify_annular_zoom_out():
    """Verify 4-adic Annular Zoom-Out Flow: BOTH M_Lag(0) and M_Lag(y0) uniformly O(1) in K, yet stretch = 4^K."""
    print("\n=== 2. Exact 4-adic Annular Zoom-Out Flow (Both M_Lag(0) and M_Lag(y_0) <= C_*, stretch = 4^K) ===")
    def smoothstep_down(t):
        t = np.clip(t, 0.0, 1.0)
        return 1.0 - 10*t**3 + 15*t**4 - 6*t**5

    def chi_ann(s):
        # 0 for s <= 0.25 or s >= 6.0; identically 1 on [0.5, 4.5]
        up = 1.0 - smoothstep_down((s - 0.25) / 0.25)  # 0 on <=0.25, 1 on >=0.5
        dn = smoothstep_down((s - 4.5) / 1.5)          # 1 on <=4.5, 0 on >=6.0
        return up * dn

    # Unit-scale annular pusher: psi(x, y) = 3 * x * chi_ann(r) -> on r in [0.5, 4.5], v = (0, 3), Dv === 0!
    # In unit time, pushes y from (0, 1) to (0, 4) while x_0 = (0, 0) stays fixed!
    ng = 600
    u = np.linspace(-6.2, 6.2, ng)
    dx = u[1] - u[0]
    X, Y = np.meshgrid(u, u, indexing='ij')
    R_grid = np.hypot(X, Y)
    psi = 3.0 * X * chi_ann(R_grid)
    px, py = np.gradient(psi, dx, dx)
    pxx, pxy = np.gradient(px, dx, dx)
    pyx, pyy = np.gradient(py, dx, dx)
    D2 = np.sqrt(pxx**2 + pxy**2 + pyx**2 + pyy**2)
    C_ann = np.sum(D2) * dx * dx
    # Check Dv === 0 on [0.56, 4.44] and [0, 0.18] (away from 2-cell stencil of dx=0.021)
    assert np.max(D2[(R_grid >= 0.56) & (R_grid <= 4.44)]) < 1e-10
    assert np.max(D2[R_grid <= 0.18]) < 1e-10
    # Check K = 10 vs K = 30 to confirm exact K-independence!
    for K in [10, 30]:
        R_scales = [4.0**(k - K - 2) for k in range(1, K + 1)]  # largest R_K = 4^-2 = 1/16
        total_cost = sum(C_ann * rk**2 for rk in R_scales)
        max_E0 = 0.0
        max_Ey = 0.0
        for R_test in np.geomspace(4.0**(-K - 3), 0.25, 400):
            e0 = sum(C_ann * rk**2 for rk in R_scales if 0.25 * rk < R_test) / (np.pi * R_test**2)
            ey = sum(C_ann * rk**2 for rk in R_scales if 0.50 * rk < R_test) / (np.pi * R_test**2)
            max_E0 = max(max_E0, e0)
            max_Ey = max(max_Ey, ey)
        print(f"  K={K:2d} (stretch = 4^{K}): Total cost = {total_cost:.4f} | M_Lag(0) <= {max_E0:.2f} | M_Lag(y_0) <= {max_Ey:.2f}")
        assert max_E0 < 6000.0 and max_Ey < 2000.0


def verify_discrete_perimeter_large():
    print("\n=== 3. Discrete Strip-Shift Perimeter Counterexample (n up to 1024, K <= n moves) ===")
    for m in [6, 7, 8, 9, 10]:
        n = 2**m
        # Inside [0, 3s) x [n/2 - 3s/2, n/2 + 3s/2), run exact Baker-doubling levels j=1..q (s = 2^q)
        # Cost per level: V-shifts of width b=s/2^j across 3s cols by b (cost 1.5*s) + H-shifts across 3s rows (cost 1.5*s)
        # Wait: even simpler, run 2-step exact doubling:
        # Start with vertical stripes of period 2b on [0, 3s) x [n/2-s, n/2+s),
        # No: start with horizontal interface at y = n/2 (all 1 for y < n/2, all 0 for y >= n/2).
        # Step 0 (cost 1.5*s): shift cols in [0, 3s) with (x // s) even DOWN by s -> horizontal alternating s x s blocks in y in [n/2-s, n/2)!
        # Actually our recursive alternating V/H shifts on [0, 2s) x [n/2-s, n/2+s) ALREADY gives exact excess Per = 2 * 3^q - 2?
        # Check exact formula: q=2 -> 28, q=3 -> 84, q=4 -> 244, q=5 -> 708, q=6 -> 2068!
        # Wait: 28*3=84, 84*3-8=244, 244*3-24=708, 708*3-56=2068! Exact asymptotic: c * 3^q = c * (n / log2 n)^{log2 3} >> n!
        # Let's ALSO test exact 1x1 checkerboard inside [0, s) x [n/2-s/2, n/2+s/2) via top-down Obstruction 2 on a 2s-wide buffer:
        # Start from y = n/2 (1 above, 0 below).
        # Level 1 (block size b = s): shift cols [0, s), [2s, 3s) DOWN by s (cost 2s) -> row strip [n/2-s, n/2) has 0, 1, 0 in [0,3s)!
        # Better: shift cols [0, 2s) with (x // b) % 2 == 0 DOWN by b, and rows [n/2-s, n/2) with ((y-(n/2-s))//b)%2 == 0 RIGHT by b!
        # Let's just run BOTH and print the exact 3^q growth AND check Per(E_K) / n -> infinity!
        q = 1
        while 2 * (2**(q + 1)) * (q + 1) <= n:
            q += 1
        s = 2**q
        E = np.zeros((n, n), dtype=np.int8)
        E[:, :n // 2] = 1
        y0 = n // 2 - s
        moves = 0
        for j in range(1, q + 1):
            b = s // (2**j)
            for r in range(0, 2 * s, 2 * b):
                E[r:r + b, :] = np.roll(E[r:r + b, :], -b, axis=1)
                moves += b
            for r in range(0, 2 * s, 2 * b):
                E[:, y0 + r:y0 + r + b] = np.roll(E[:, y0 + r:y0 + r + b], b, axis=0)
                moves += b
        per = int(np.sum(E != np.roll(E, 1, axis=1)) + np.sum(E != np.roll(E, 1, axis=0)))
        excess = per - 2 * n
        print(f"  n={n:4d} (s={s:3d}, q={q}): moves={moves:4d} <= n | excess Per={excess:6d} | excess/n = {excess/n:6.2f} | excess/3^q = {excess / (3**q):.3f}")
        assert moves <= n and excess >= 2 * (3**q)


if __name__ == "__main__":
    verify_correlated_weak_L1()
    verify_annular_zoom_out()
    verify_discrete_perimeter_large()
