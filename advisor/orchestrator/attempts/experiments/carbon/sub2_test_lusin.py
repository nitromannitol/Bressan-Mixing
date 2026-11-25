import numpy as np

def test_multistep_lusin():
    # Test on N x N torus grid whether composing M alternating shears of total W^{1,1} cost = 1
    # can make mean(log(1 + sup_h |Phi(x+h) - Phi(x)| / |h|)) grow with N or M.
    for N in [64, 128, 256]:
        eps = 1.0 / N
        # Grid coordinates in [0, 1)
        # Use integer grid shifts to keep exact area-preserving permutations on Z_N x Z_N!
        # Wait: on continuum, smooth shear (x, y + psi(x)) on grid:
        x = np.arange(N) / N
        y = np.arange(N) / N
        X, Y = np.meshgrid(x, y, indexing='ij')

        # Test several adversarial multi-step flows of total W^{1,1} cost = 1:
        # 1. Single sawtooth of cost 1
        # 2. M alternating multiscale sawtooths / steps of cost 1/(2M) each
        # 3. Localized Baker cascade of width delta ~ 1 / log2(N)
        results = {}

        # Case 1: Single step shear of jump 0.5 (TV = 1)
        psi = np.where(x < 0.5, 0.25, -0.25) # TV on T^1 is 2 * 0.5 = 1.0
        PhiX = X.copy()
        PhiY = (Y + psi[:, None]) % 1.0
        results['single_step'] = est_lusin(PhiX, PhiY, N, eps)

        # Case 2: M alternating shears (horizontal & vertical) with multiscale frequencies
        for M in [2, 4, 8, 16, 32]:
            pX, pY = X.copy(), Y.copy()
            # Give each of 2M shears TV = 1 / (2M)
            budget = 1.0 / (2 * M)
            for m in range(M):
                freq = 2 ** (m % int(np.log2(N/2)))
                # Square wave of frequency freq has 2*freq jumps.
                # For TV = budget, jump height = budget / (2 * freq)
                amp = budget / (4.0 * freq)
                # Horizontal shear: pX += phi(pY)
                phase_y = ((pY * freq + 0.13 * m) % 1.0)
                phi = np.where(phase_y < 0.5, amp, -amp)
                pX = (pX + phi) % 1.0
                # Vertical shear: pY += psi(pX)
                phase_x = ((pX * freq + 0.27 * m) % 1.0)
                psi_m = np.where(phase_x < 0.5, amp, -amp)
                pY = (pY + psi_m) % 1.0
            results[f'alt_multiscale_M{M}'] = est_lusin(pX, pY, N, eps)

        # Case 3: Alternating single-jump sawtooths shifted randomly, TV = 1/(2M) each
        rng = np.random.default_rng(42)
        for M in [4, 16, 64]:
            pX, pY = X.copy(), Y.copy()
            budget = 1.0 / (2 * M)
            amp = budget / 4.0
            for m in range(M):
                c1 = rng.random()
                phi = np.where(((pY - c1) % 1.0) < 0.5, amp, -amp)
                pX = (pX + phi) % 1.0
                c2 = rng.random()
                psi_m = np.where(((pX - c2) % 1.0) < 0.5, amp, -amp)
                pY = (pY + psi_m) % 1.0
            results[f'alt_random_jumps_M{M}'] = est_lusin(pX, pY, N, eps)

        # Case 4: Baker strip of width delta = 1 / K, K = log2(N/4) folds, + final jump
        K = max(1, int(np.log2(N / 4)))
        delta = min(0.25, 1.0 / (2.0 * K))
        pX, pY = X.copy(), Y.copy()
        # Inside y in [0, delta), do K folds
        for k in range(K):
            # Vertical fold on strips of width delta / 2^k?
            # Actually standard Baker inside [0,1) x [0, delta):
            # Stretch x by 2, compress y by 2, cut & stack (cost O(delta) per step!)
            in_strip = pY < delta
            x_s = pX[in_strip]
            y_s = pY[in_strip]
            x2 = 2.0 * x_s
            top = x2 >= 1.0
            pX[in_strip] = x2 % 1.0
            pY[in_strip] = np.where(top, 0.5 * y_s + 0.5 * delta, 0.5 * y_s)
        # Follow by horizontal step jump at y = delta/2 (representing pre-image)
        results['baker_strip'] = est_lusin(pX, pY, N, eps)

        print(f"=== N = {N} (eps = {eps:.5f}) ===")
        for k, v in results.items():
            print(f"  {k:24s}: mean_log_Dstar = {v:.4f}")

def torus_dist(dx, dy):
    dx = (dx + 0.5) % 1.0 - 0.5
    dy = (dy + 0.5) % 1.0 - 0.5
    return np.sqrt(dx*dx + dy*dy)

def est_lusin(PhiX, PhiY, N, eps):
    # Sample shifts h = (di/N, dj/N) across dyadic scales and directions
    max_dq = np.zeros((N, N), dtype=np.float64)
    shifts = []
    for r_pow in range(int(np.log2(N // 4)) + 1):
        s = 2 ** r_pow
        for dx, dy in [(s,0), (-s,0), (0,s), (0,-s), (s,s), (s,-s), (-s,s), (-s,-s)]:
            shifts.append((dx, dy))
    # Also all small shifts |dx|, |dy| <= 3
    for dx in range(-3, 4):
        for dy in range(-3, 4):
            if dx != 0 or dy != 0:
                shifts.append((dx, dy))
    shifts = list(set(shifts))
    for di, dj in shifts:
        h_len = np.sqrt((di/N)**2 + (dj/N)**2)
        if h_len >= 0.25:
            continue
        SX = np.roll(np.roll(PhiX, -di, axis=0), -dj, axis=1)
        SY = np.roll(np.roll(PhiY, -di, axis=0), -dj, axis=1)
        dPhi = torus_dist(SX - PhiX, SY - PhiY)
        dq = dPhi / (h_len + eps)
        np.maximum(max_dq, dq, out=max_dq)
    return float(np.mean(np.log(1.0 + max_dq)))

if __name__ == '__main__':
    test_multistep_lusin()
