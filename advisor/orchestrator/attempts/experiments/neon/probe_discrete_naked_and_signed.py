import numpy as np
import math
from scipy.optimize import linear_sum_assignment

def torus_d1(a, b, n):
    dx = np.abs(a[..., 0] - b[..., 0])
    dx = np.minimum(dx, n - dx)
    dy = np.abs(a[..., 1] - b[..., 1])
    dy = np.minimum(dy, n - dy)
    return dx + dy

def torus_d2(a, b, n):
    dx = np.abs(a[..., 0] - b[..., 0])
    dx = np.minimum(dx, n - dx)
    dy = np.abs(a[..., 1] - b[..., 1])
    dy = np.minimum(dy, n - dy)
    return np.sqrt(dx * dx + dy * dy)

def edge_cost_d1(tau, n):
    """Exact discrete edge-stretching cost (1/n^2) sum_{x~y} (d_1(tau(x), tau(y)) - 1)."""
    # tau: shape (n, n, 2)
    # horizontal edges (x, y) ~ (x+1, y)
    tau_rx = np.roll(tau, -1, axis=0)
    tau_ry = np.roll(tau, -1, axis=1)
    c_x = np.sum(torus_d1(tau, tau_rx, n) - 1.0)
    c_y = np.sum(torus_d1(tau, tau_ry, n) - 1.0)
    return float((c_x + c_y) / (n * n))

def w11_cost(tau, n):
    """Exact discrete W^{1,1} cost (1/n^2) sum_{x~y} |v(x) - v(y)| with minimal periodic displacement v."""
    X, Y = np.meshgrid(np.arange(n), np.arange(n), indexing='ij')
    dx = (tau[:, :, 0] - X + n // 2) % n - n // 2
    dy = (tau[:, :, 1] - Y + n // 2) % n - n // 2
    v = np.stack([dx, dy], axis=-1).astype(float)
    vrx = np.roll(v, -1, axis=0)
    vry = np.roll(v, -1, axis=1)
    c_x = np.sum(np.linalg.norm(v - vrx, axis=-1))
    c_y = np.sum(np.linalg.norm(v - vry, axis=-1))
    return float((c_x + c_y) / (n * n))

def compute_K_eps(sigma, n):
    """Exact Kantorovich K_{1/n}(sigma) via linear_sum_assignment."""
    N = n * n
    pts = np.array([(i, j) for i in range(n) for j in range(n)], dtype=float)
    img = sigma.reshape(N, 2).astype(float)
    duw = torus_d2(pts[:, None, :], pts[None, :, :], n) / n
    dsuw = torus_d2(img[:, None, :], img[None, :, :], n) / n
    eps = 1.0 / n
    cost = np.maximum(0.0, np.log((dsuw + eps) / (duw + eps)))
    r, c = linear_sum_assignment(-cost)
    return float(cost[r, c].mean())

def compose(tau, sigma):
    """Return tau o sigma where both have shape (n, n, 2)."""
    return tau[sigma[:, :, 0], sigma[:, :, 1]]

def make_id(n):
    X, Y = np.meshgrid(np.arange(n), np.arange(n), indexing='ij')
    return np.stack([X, Y], axis=-1)

def make_step_shear(n, shift, axis=0):
    tau = make_id(n)
    if axis == 0:
        tau[:, :n // 2, 0] = (tau[:, :n // 2, 0] + shift) % n
    else:
        tau[:n // 2, :, 1] = (tau[:n // 2, :, 1] + shift) % n
    return tau

def make_arnold_cat(n):
    X, Y = np.meshgrid(np.arange(n), np.arange(n), indexing='ij')
    return np.stack([(2 * X + Y) % n, (X + Y) % n], axis=-1)

def make_box_swap(n, b):
    """Obs 58 stage: swap adjacent b x b boxes along x."""
    tau = make_id(n)
    for i in range(0, n, 2 * b):
        for j in range(0, n, b):
            if i + 2 * b <= n and j + b <= n:
                tau[i:i + b, j:j + b, 0] = (tau[i:i + b, j:j + b, 0] + b) % n
                tau[i + b:i + 2 * b, j:j + b, 0] = (tau[i + b:i + 2 * b, j:j + b, 0] - b) % n
    return tau

def make_peano_micro_vortex_sequence(n):
    """Each step swaps a single 2x2 plaquette (4-cycle) visiting all (n/2)^2 plaquettes."""
    steps = []
    for i in range(0, n, 2):
        for j in range(0, n, 2):
            tau = make_id(n)
            # 4-cycle on {(i,j), (i+1,j), (i+1,j+1), (i,j+1)}
            tau[i, j] = [i + 1, j]
            tau[i + 1, j] = [i + 1, j + 1]
            tau[i + 1, j + 1] = [i, j + 1]
            tau[i, j + 1] = [i, j]
            steps.append(tau)
    return steps

def test_lemma_ba1():
    print("=== Part 1: Verify Lemma BA.1 (Scale-Invariant Moving-Frame Stream-Function & Trace Constants) ===")
    rng = np.random.default_rng(42)
    max_sf = 0.0
    max_tr = 0.0
    for M in [32, 64]:
        h = 1.0 / M
        xs = np.linspace(0.5 * h, 1.0 - 0.5 * h, M)
        X, Y = np.meshgrid(xs, xs, indexing='ij')
        for trial in range(20):
            # Random smooth stream function psi on [0, 1]^2 (mix of low/high frequencies & sharp bumps)
            psi = np.zeros((M, M))
            for kx in range(1, 5):
                for ky in range(1, 5):
                    amp = rng.normal() / (kx * kx + ky * ky)
                    psi += amp * np.cos(math.pi * kx * X + rng.uniform(0, 2 * math.pi)) * np.cos(math.pi * ky * Y + rng.uniform(0, 2 * math.pi))
            if trial % 4 == 0:
                # Sharp localized bump of radius 0.08
                cx, cy = rng.uniform(0.2, 0.8), rng.uniform(0.2, 0.8)
                psi += 5.0 * np.exp(-((X - cx) ** 2 + (Y - cy) ** 2) / (2.0 * 0.06 ** 2))
            # Numerical derivatives on [0, 1]^2
            px = np.gradient(psi, h, axis=0)
            py = np.gradient(psi, h, axis=1)
            pxx = np.gradient(px, h, axis=0)
            pyy = np.gradient(py, h, axis=1)
            pxy = np.gradient(px, h, axis=1)
            # v = (-py, px), |Dv| = sqrt(pxx^2 + pyy^2 + 2 pxy^2)
            dv_l1 = float(np.sum(np.sqrt(pxx ** 2 + pyy ** 2 + 2.0 * (pxy ** 2))) * (h * h))
            # Subtract best linear part using mean of grad psi
            c1, c2 = float(np.mean(px)), float(np.mean(py))
            phi = psi - c1 * X - c2 * Y
            phi -= float(np.mean(phi))
            sf_ratio = float(np.max(np.abs(phi))) / (dv_l1 + 1e-12)
            # Trace ratio: int_{dQ} |v - v_bar| ds / ||Dv||_L1
            vx = -py + c2
            vy = px - c1
            vmag = np.sqrt(vx ** 2 + vy ** 2)
            tr_int = float((np.sum(vmag[0, :]) + np.sum(vmag[-1, :]) + np.sum(vmag[:, 0]) + np.sum(vmag[:, -1])) * h)
            tr_ratio = tr_int / (dv_l1 + 1e-12)
            max_sf = max(max_sf, sf_ratio)
            max_tr = max(max_tr, tr_ratio)
    print(f"Max ||phi||_inf / ||Dv||_L1 = {max_sf:.4f} (proved bound sqrt(3) = {math.sqrt(3):.4f})")
    print(f"Max int_dQ |v - vbar| ds / ||Dv||_L1 = {max_tr:.4f} (proved bound 4*sqrt(2) = {4*math.sqrt(2):.4f})")

def test_obstruction_66():
    print("\n=== Part 2: Verify Obstruction 66 (0.99*delta Dot-Array Pair-Shift Refutation of Purity-Radius) ===")
    # On T_n^2 (n=64), tile with 8x8 blocks (64 cells each).
    # Put 6 white pixels in every 8x8 block (density = 6/64 = 0.09375). Set delta = 0.10 (> 6/64).
    # Then shift 1 white pixel from every odd 8x8 block into its adjacent even 8x8 block!
    # Now even blocks have 7/64 = 0.109375 > delta, while odd blocks have 5/64.
    for n in [32, 64]:
        b = 8
        E = np.zeros((n, n), dtype=float)
        # Put 6 white pixels inside each b x b block
        for i in range(0, n, b):
            for j in range(0, n, b):
                E[i + 1:i + 4, j + 1:j + 3] = 1.0  # 3x2 = 6 pixels
        delta = 6.5 / 64.0
        # Compute bottom-up purity radius r_bot(x; E) over box radii r = 4, 8, 16, ..., n//2
        def compute_P_bot(Set):
            radii = []
            r = 4
            while r <= n // 2:
                radii.append(r)
                r *= 2
            r_bot = np.full((n, n), float(n // 2))
            for r in reversed(radii):
                # Box average of side 2r using 2D FFT / cumsum (exact periodic)
                # Simple exact roll sum over [-r//2, r//2)
                s = np.zeros((n, n))
                # Use 1D rolling in x then y
                sx = np.zeros((n, n))
                for dx in range(r):
                    sx += np.roll(Set, -dx, axis=0)
                for dy in range(r):
                    s += np.roll(sx, -dy, axis=1)
                p = s / (r * r)
                mixed = (p > delta) & (p < 1.0 - delta)
                r_bot = np.where(mixed, float(r), r_bot)
            return float(np.mean(np.log((n / 2.0) / r_bot)))

        P_before = compute_P_bot(E)
        # Now build exact discrete permutation moving 1 pixel from odd (i//b even/odd) to even block
        E_after = E.copy()
        # Action to move 1 pixel by distance b = 8 across each pair of blocks:
        # In continuum: dot radius eps = 1/n, moved distance b/n -> cost per pair ~ 2 pi (1/n) (b/n) = 2 pi b / n^2
        # Number of pairs = (n/b)^2 / 2 = n^2 / (2 b^2)
        # Total continuum W^{1,1} action = (2 pi b / n^2) * (n^2 / (2 b^2)) = pi / b = pi / 8 = 0.3927 (INDEPENDENT OF n!)
        for i in range(0, n, 2 * b):
            for j in range(0, n, b):
                # Remove 1 white pixel from odd block (i+b, j), add 1 white pixel to even block (i, j)
                E_after[i + b + 1, j + 1] = 0.0
                E_after[i + 4, j + 1] = 1.0
        P_after = compute_P_bot(E_after)
        cont_action = math.pi / b
        print(f"n={n:2d} (log(n/16)={math.log(n/16):.3f}): P_bot_before={P_before:.4f}, P_bot_after={P_after:.4f}, gain={P_after - P_before:.4f}, continuum_action={cont_action:.4f}")

def test_naked_combinatorial_edge_stretching():
    print("\n=== Part 3: Naked Combinatorial Edge-Stretching Benchmark & Unrestricted Random-Loop Search ===")
    for n in [8, 12]:
        print(f"\n--- Grid T_{n}^2 ---")
        # 1. Single step shear (half-torus shift n//2)
        t_step = make_step_shear(n, n // 2, axis=0)
        c_step = edge_cost_d1(t_step, n)
        k_step = compute_K_eps(t_step, n)
        print(f"StepShear(n/2):   EdgeCost={c_step:.4f}, W11={w11_cost(t_step, n):.4f}, K={k_step:.4f}, K/Edge={k_step/c_step:.4f}")

        # 2. Small step shear (1 pixel)
        t_sh1 = make_step_shear(n, 1, axis=0)
        c_sh1 = edge_cost_d1(t_sh1, n)
        k_sh1 = compute_K_eps(t_sh1, n)
        print(f"StepShear(1px):   EdgeCost={c_sh1:.4f}, W11={w11_cost(t_sh1, n):.4f}, K={k_sh1:.4f}, K/Edge={k_sh1/c_sh1:.4f}")

        # 3. Arnold Cat (1 round)
        t_cat = make_arnold_cat(n)
        c_cat = edge_cost_d1(t_cat, n)
        k_cat = compute_K_eps(t_cat, n)
        print(f"ArnoldCat(1rd):   EdgeCost={c_cat:.4f}, W11={w11_cost(t_cat, n):.4f}, K={k_cat:.4f}, K/Edge={k_cat/c_cat:.4f}")

        # 4. Obs 58 stage (box swap b=n//4)
        b = max(2, n // 4)
        t_box = make_box_swap(n, b)
        c_box = edge_cost_d1(t_box, n)
        k_box = compute_K_eps(t_box, n)
        print(f"Obs58_BoxSwap({b}): EdgeCost={c_box:.4f}, W11={w11_cost(t_box, n):.4f}, K={k_box:.4f}, K/Edge={k_box/c_box:.4f}")

        # 5. Peano-curve micro-vortex (all 2x2 plaquettes sequentially)
        peano_steps = make_peano_micro_vortex_sequence(n)
        sig_p = make_id(n)
        c_p = 0.0
        for st in peano_steps:
            c_p += edge_cost_d1(st, n)
            sig_p = compose(st, sig_p)
        k_p = compute_K_eps(sig_p, n)
        print(f"PeanoMicroVort:   EdgeCost={c_p:.4f}, K={k_p:.4f}, K/Edge={k_p/c_p:.4f}")

        # 6. Unrestricted multi-step random search (mixing 1D shears, box swaps, Arnold Cat, random local cycles)
        rng = np.random.default_rng(123 + n)
        # Build a rich library of elementary moves (budget <= 1.0 total EdgeCost)
        moves = []
        for s in [1, 2, n // 4, n // 2]:
            for ax in [0, 1]:
                m = make_step_shear(n, s, ax)
                moves.append((f"sh({s},{ax})", m, edge_cost_d1(m, n)))
        # Add rectangular strip shifts of variable widths
        for w in [1, 2, n // 4]:
            for sh in [1, 2, n // 2]:
                tau = make_id(n)
                tau[:, :w, 0] = (tau[:, :w, 0] + sh) % n
                moves.append((f"strip({w},{sh})", tau, edge_cost_d1(tau, n)))
        # Add random local 4-cycles and 2-swaps
        for idx in range(10):
            tau = make_id(n)
            i, j = int(rng.integers(0, n)), int(rng.integers(0, n))
            i2, j2 = (i + 1) % n, (j + 1) % n
            tau[i, j], tau[i2, j], tau[i2, j2], tau[i, j2] = [i2, j], [i2, j2], [i, j2], [i, j]
            moves.append((f"cyc4_{idx}", tau, edge_cost_d1(tau, n)))

        best_ratio = 0.0
        best_info = ""
        for trial in range(80):
            sig = make_id(n)
            tot_c = 0.0
            seq = []
            # Compose 2 to 6 moves keeping tot_c in [0.5, 1.5]
            for step_i in range(int(rng.integers(2, 7))):
                name, m, c = moves[int(rng.integers(0, len(moves)))]
                if tot_c + c <= 1.5:
                    # Optionally shift the move randomly on the torus
                    sx, sy = int(rng.integers(0, n)), int(rng.integers(0, n))
                    m_sh = np.roll(np.roll(m, sx, axis=0), sy, axis=1)
                    m_sh[:, :, 0] = (m_sh[:, :, 0] + sx) % n
                    m_sh[:, :, 1] = (m_sh[:, :, 1] + sy) % n
                    sig = compose(m_sh, sig)
                    tot_c += c
                    seq.append(name)
            if tot_c >= 0.4:
                k_val = compute_K_eps(sig, n)
                rat = k_val / tot_c
                if rat > best_ratio:
                    best_ratio = rat
                    best_info = f"K={k_val:.4f}, EdgeCost={tot_c:.4f}, K/Edge={rat:.4f}, seq={seq}"
        print(f"Best RandomSeq:   {best_info}")

if __name__ == "__main__":
    test_lemma_ba1()
    test_obstruction_66()
    test_naked_combinatorial_edge_stretching()
