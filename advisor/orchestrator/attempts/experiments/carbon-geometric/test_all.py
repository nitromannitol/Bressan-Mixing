import numpy as np

def torus_dist(dx, dy):
    dx = (dx + 0.5) % 1.0 - 0.5
    dy = (dy + 0.5) % 1.0 - 0.5
    return np.sqrt(dx*dx + dy*dy)

def est_lusin(PhiX, PhiY, N, eps):
    max_dq = np.zeros((N, N), dtype=np.float64)
    shifts = []
    for r_pow in range(int(np.log2(N // 4)) + 1):
        s = 2 ** r_pow
        for dx, dy in [(s,0), (-s,0), (0,s), (0,-s), (s,s), (s,-s), (-s,s), (-s,-s)]:
            shifts.append((dx, dy))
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

def run_all():
    for N in [64, 128, 256, 512]:
        eps = 1.0 / N
        x = np.arange(N) / N
        y = np.arange(N) / N
        X, Y = np.meshgrid(x, y, indexing='ij')
        results = {}

        # 1. Single step shear of jump 0.5 (TV = 1)
        psi = np.where(x < 0.5, 0.25, -0.25)
        results['single_step'] = est_lusin(X, (Y + psi[:, None]) % 1.0, N, eps)

        # 2. M alternating multiscale shears of total TV = 1
        for M in [4, 16, 64]:
            pX, pY = X.copy(), Y.copy()
            budget = 1.0 / (2 * M)
            for m in range(M):
                freq = 2 ** (m % int(np.log2(N/2)))
                amp = budget / (4.0 * freq)
                phase_y = ((pY * freq + 0.13 * m) % 1.0)
                pX = (pX + np.where(phase_y < 0.5, amp, -amp)) % 1.0
                phase_x = ((pX * freq + 0.27 * m) % 1.0)
                pY = (pY + np.where(phase_x < 0.5, amp, -amp)) % 1.0
            results[f'alt_multiscale_M{M}'] = est_lusin(pX, pY, N, eps)

        # 3. Alternating single-jump sawtooths shifted randomly, TV = 1/(2M) each
        rng = np.random.default_rng(42)
        for M in [4, 16, 64]:
            pX, pY = X.copy(), Y.copy()
            amp = 1.0 / (8.0 * M)
            for m in range(M):
                c1 = rng.random()
                pX = (pX + np.where(((pY - c1) % 1.0) < 0.5, amp, -amp)) % 1.0
                c2 = rng.random()
                pY = (pY + np.where(((pX - c2) % 1.0) < 0.5, amp, -amp)) % 1.0
            results[f'alt_random_jumps_M{M}'] = est_lusin(pX, pY, N, eps)

        # 4. Local-square Baker cascade (cost O(1)) + step jump (cost 0.5)
        K = max(2, int(np.log2(N / 8)))
        M_sq = 2 * K
        delta = 1.0 / M_sq
        pX, pY = X.copy(), Y.copy()
        in_strip = pY < delta
        j_idx = np.floor(pX[in_strip] / delta)
        u = (pX[in_strip] - j_idx * delta) / delta
        v = pY[in_strip] / delta
        for _ in range(K):
            u2 = 2.0 * u
            top = u2 >= 1.0
            u = u2 % 1.0
            v = np.where(top, 0.5 * v + 0.5, 0.5 * v)
        pX[in_strip] = (j_idx + u) * delta
        pY[in_strip] = v * delta
        PhiX = (pX + np.where((pY >= 0.5 * delta) & (pY < 0.5 + 0.5 * delta), 0.25, 0.0)) % 1.0
        results['local_baker+step'] = est_lusin(PhiX, pY, N, eps)

        print(f"=== N = {N} (eps = {eps:.5f}) ===")
        for k, val in results.items():
            print(f"  {k:24s}: mean_log(1+D*) = {val:.4f}")

if __name__ == '__main__':
    run_all()
