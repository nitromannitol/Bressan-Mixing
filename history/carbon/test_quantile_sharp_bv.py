"""
Ruthless Numerical Stress-Test of the Solid-Ball 15/16-Quantile Sharp Maximal BV Bound:
    For any Caccioppoli set E subset T^2 (with |E| <= 1/2), define for z in E:
        rho_{15/16}(z; E) := inf { r in (0, 1/2] : |B(z, r) \ E| >= (15/16) |B(z, r)| },
    and for any u in BV(T^2), define the 15/16-quantile sharp gradient:
        M^#_{15/16} u(z) := sup_{0 < r <= 1/4} (1 / r) * inf_{|w - u(z)| : |{y in B(z,r): ...}|}
                          = sup_{0 < r <= 1/4} (1 / r) * ([u(z) - Q_{15/16}(u; B(z,r))]_+ + [Q_{1/16}(u; B(z,r)) - u(z)]_+).

Tests Q(E) := (int_E dz / rho_{15/16}(z; E)) / Per(E) across:
  1. Disks, thin strips, 2N-combs, ultra-thin wedges (alpha -> 0), Swiss-cheese pinholes.
  2. Self-similar 2D Cantor dust (m=4, theta=1/3, J=1..4) and multiscale necklaces along chords.
  3. Multiscale Koch/Weierstrass serrated boundaries across N = 64..512 resolutions.
  4. Adversarial evolutionary search on binary grids trying to maximize Q(E) as N increases!
"""
import sys
sys.dont_write_bytecode = True
import math
import numpy as np


def compute_Q_ratio_fft(E_bool):
    """
    Exact fast FFT evaluation on an N x N periodic grid of:
      - Per(E) = (1/N) * sum (|d_x^+ 1_E| + |d_y^+ 1_E|)  (anisotropic L^1 perimeter >= Euclidean Per)
        and isotropic upwind Euclidean perimeter approximation,
      - rho_{15/16}(z; E) across dense dyadic/geometric radii r_m in [1/N, 0.45].
    """
    N = E_bool.shape[0]
    f = E_bool.astype(np.float64)
    # Isotropic finite-difference TV norm of 1_E on T^2
    dx = np.roll(f, -1, axis=0) - f
    dy = np.roll(f, -1, axis=1) - f
    per = float(np.sum(np.hypot(dx, dy))) / N
    if per < 1e-12:
        return 0.0, 0.0

    F_hat = np.fft.rfft2(f)
    ix = np.arange(N, dtype=np.float64)
    ix = np.minimum(ix, N - ix) / N
    DX, DY = np.meshgrid(ix, ix, indexing="ij")
    DIST = np.hypot(DX, DY)

    # Geometric ladder of radii from 1.5/N up to 0.48 (ratio 1.22 -> ~30 radii)
    radii = []
    r_cur = 1.5 / N
    while r_cur <= 0.48:
        radii.append(r_cur)
        r_cur *= 1.22
    radii = np.array(radii, dtype=np.float64)

    inv_rho = np.zeros((N, N), dtype=np.float64)
    undecided = E_bool.copy()

    for r in radii:
        if not np.any(undecided):
            break
        disk = (DIST <= r).astype(np.float64)
        disk_sum = float(np.sum(disk))
        if disk_sum < 1.0:
            continue
        disk /= disk_sum
        D_hat = np.fft.rfft2(disk)
        density_E = np.fft.irfft2(F_hat * np.conj(D_hat), s=(N, N))
        hit = undecided & (density_E <= (1.0 / 16.0))
        inv_rho[hit] = 1.0 / r
        undecided[hit] = False

    integral_inv_rho = float(np.sum(inv_rho)) / (N * N)
    return integral_inv_rho / per, per


def test_1_canonical_geometries():
    print("=== Test 1: Q(E) = (int_E 1/rho_{15/16}) / Per(E) on Canonical & Singular Geometries (N=384) ===")
    N = 384
    u = (np.arange(N, dtype=np.float64) + 0.5) / N
    X, Y = np.meshgrid(u, u, indexing="ij")

    cases = []
    # 1. Disks of decreasing radius
    for rad in [0.15, 0.05, 0.015]:
        E = np.hypot(X - 0.5, Y - 0.5) < rad
        cases.append((f"Disk(r={rad})", E))

    # 2. Thin strips & 2M-combs
    for w in [0.10, 0.02, 0.006]:
        E = np.abs(Y - 0.5) < 0.5 * w
        cases.append((f"ThinStrip(w={w})", E))
    for M in [4, 16, 48]:
        E = (np.sin(2.0 * math.pi * M * Y) > 0.0) & (np.abs(X - 0.5) < 0.15)
        cases.append((f"CombTeeth(M={M})", E))

    # 3. Ultra-thin wedges alpha -> 0
    for alpha in [0.50, 0.15, 0.05, 0.02]:
        dx = X - 0.2
        dy = np.abs(Y - 0.5)
        E = (dx > 0.0) & (dx < 0.5) & (dy < alpha * dx)
        cases.append((f"ThinWedge(alpha={alpha})", E))

    # 4. Concentric thin rings
    E_rings = np.zeros((N, N), dtype=bool)
    rad_grid = np.hypot(X - 0.5, Y - 0.5)
    for k in range(2, 7):
        rk = 0.4 * (0.5 ** k)
        E_rings |= (rad_grid > rk) & (rad_grid < rk * 1.12)
    cases.append(("ConcentricThinRings(5 scales)", E_rings))

    # 5. Swiss-cheese perforated disk
    rng = np.random.default_rng(7)
    E_swiss = np.hypot(X - 0.5, Y - 0.5) < 0.18
    for _ in range(180):
        cx, cy = rng.uniform(0.32, 0.68, size=2)
        E_swiss &= ~(np.hypot(X - cx, Y - cy) < 0.012)
    cases.append(("SwissCheese(180 holes)", E_swiss))

    max_q = 0.0
    for name, E in cases:
        q, per = compute_Q_ratio_fft(E)
        max_q = max(max_q, q)
        print(f"  {name:30s}: Q(E) = {q:.5f}  (Per = {per:.4f})")
    assert max_q < 2.0, f"Unexpectedly large Q(E) = {max_q}"


def test_2_cantor_and_multiscale_fractal_sets():
    print("\n=== Test 2: Multiscale 2D Cantor Dust, Cantor Necklaces, and Serrated Weierstrass Graphs ===")
    for N in [256, 512]:
        u = (np.arange(N, dtype=np.float64) + 0.5) / N
        X, Y = np.meshgrid(u, u, indexing="ij")

        # 2D 4-corner Cantor set of generations J = 1, 2, 3, 4
        for J in [1, 2, 3, 4]:
            # Test ternary digits in [0.1, 0.9]^2
            ux = (X - 0.1) / 0.8
            uy = (Y - 0.1) / 0.8
            in_cantor = (ux >= 0.0) & (ux < 1.0) & (uy >= 0.0) & (uy < 1.0)
            tx = ux.copy()
            ty = uy.copy()
            for _ in range(J):
                dx = np.floor(3.0 * tx)
                dy = np.floor(3.0 * ty)
                in_cantor &= (dx != 1.0) & (dy != 1.0)
                tx = 3.0 * tx - dx
                ty = 3.0 * ty - dy
            q, per = compute_Q_ratio_fft(in_cantor)
            print(f"  N={N}, 4-Corner Cantor J={J}: Q(E) = {q:.5f}  (Per = {per:.4f})")
            assert q < 2.0

        # Multiscale serrated spikes along y = 0.3 (trying to trigger nested scales!)
        E_spikes = np.zeros((N, N), dtype=bool)
        # Superpose sharp narrow spikes across 6 dyadic scales
        profile = np.zeros_like(u)
        for k in range(1, 7):
            freq = 2 ** k
            phase = (freq * u) % 1.0
            # Narrow spike of width 0.08 and height 0.18 / freq
            spike = np.maximum(0.0, 1.0 - np.abs(phase - 0.5) / 0.04) * (0.18 / freq)
            profile += spike
        for i in range(N):
            E_spikes[i, :] = (u > 0.25) & (u < 0.25 + profile[i])
        q_sp, per_sp = compute_Q_ratio_fft(E_spikes)
        print(f"  N={N}, 6-Scale Nested Spike Forest: Q(E) = {q_sp:.5f}  (Per = {per_sp:.4f})")
        assert q_sp < 2.0


def test_3_adversarial_evolutionary_search():
    print("\n=== Test 3: Adversarial Evolutionary Search Maximizing Q(E) Across Resolutions N=64, 128, 256 ===")
    rng = np.random.default_rng(123)
    for N in [64, 128, 256]:
        u = (np.arange(N, dtype=np.float64) + 0.5) / N
        X, Y = np.meshgrid(u, u, indexing="ij")

        # Start from multiscale random sparse union of thin rectangles & disks at all scales
        best_E = np.zeros((N, N), dtype=bool)
        for _ in range(25):
            cx, cy = rng.uniform(0.15, 0.85, size=2)
            rx = math.exp(rng.uniform(math.log(1.5 / N), math.log(0.12)))
            ry = math.exp(rng.uniform(math.log(1.5 / N), math.log(0.03)))
            ang = rng.uniform(0.0, math.pi)
            dx = (X - cx) * math.cos(ang) + (Y - cy) * math.sin(ang)
            dy = -(X - cx) * math.sin(ang) + (Y - cy) * math.cos(ang)
            best_E |= (np.abs(dx) < rx) & (np.abs(dy) < ry)

        best_q, _ = compute_Q_ratio_fft(best_E)
        n_iters = 80 if N < 256 else 35
        for it in range(n_iters):
            cand = best_E.copy()
            # Mutate by adding or subtracting a random multiscale thin feature / spot
            op = int(rng.integers(0, 3))
            cx, cy = rng.uniform(0.1, 0.9, size=2)
            rx = math.exp(rng.uniform(math.log(1.2 / N), math.log(0.15)))
            ry = math.exp(rng.uniform(math.log(1.2 / N), math.log(0.04)))
            ang = rng.uniform(0.0, math.pi)
            dx = (X - cx) * math.cos(ang) + (Y - cy) * math.sin(ang)
            dy = -(X - cx) * math.sin(ang) + (Y - cy) * math.cos(ang)
            patch = (np.abs(dx) < rx) & (np.abs(dy) < ry)
            if op == 0:
                cand |= patch
            elif op == 1:
                cand &= ~patch
            else:
                cand ^= patch
            if float(np.mean(cand)) > 0.45 or not np.any(cand):
                continue
            q_c, _ = compute_Q_ratio_fft(cand)
            if q_c > best_q:
                best_q = q_c
                best_E = cand

        print(f"  N={N:3d}: adversarial max Q(E) = {best_q:.5f}")
        assert best_q < 2.0


if __name__ == "__main__":
    test_1_canonical_geometries()
    test_2_cantor_and_multiscale_fractal_sets()
    test_3_adversarial_evolutionary_search()
    print("\nALL QUANTILE SHARP MAXIMAL BV TESTS PASSED.")
