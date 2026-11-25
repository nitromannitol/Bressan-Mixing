import numpy as np

def make_m_eps(N, eps, r0=0.25):
    freq = np.fft.fftfreq(N) * N
    kx, ky = np.meshgrid(freq, freq, indexing='ij')
    xi2 = kx**2 + ky**2
    s_grid = np.linspace(np.log(4 * eps), np.log(r0), 48)
    ds = s_grid[1] - s_grid[0]
    r_grid = np.exp(s_grid)
    w = np.ones_like(s_grid)
    w[0] = 0.5
    w[-1] = 0.5
    return np.sum(w[:, None, None] * (1.0 - np.exp(-(np.pi**2) * (r_grid[:, None, None]**2) * xi2[None, :, :])), axis=0) * ds

def eval_Q(f, m_eps):
    N = f.shape[0]
    return float(np.sum(m_eps * (np.abs(np.fft.fft2(f))**2)) / (N**4))

def max_circular_subarray(arr):
    """Return (best_sum, start, length) on circular array of length N with 1 <= length <= N-1."""
    N = len(arr)
    # Standard Kadane for max subarray and min subarray
    max_so_far = -1e30
    cur_max = 0.0
    s_max = 0
    best_s, best_e = 0, 0
    for i in range(N):
        if cur_max <= 0:
            cur_max = arr[i]
            s_max = i
        else:
            cur_max += arr[i]
        if cur_max > max_so_far:
            max_so_far = cur_max
            best_s, best_e = s_max, i

    min_so_far = 1e30
    cur_min = 0.0
    s_min = 0
    worst_s, worst_e = 0, 0
    for i in range(N):
        if cur_min >= 0:
            cur_min = arr[i]
            s_min = i
        else:
            cur_min += arr[i]
        if cur_min < min_so_far:
            min_so_far = cur_min
            worst_s, worst_e = s_min, i

    total = np.sum(arr)
    # Circular wrap candidate: complement of min subarray (unless min subarray is whole array)
    len_max = best_e - best_s + 1
    len_min = worst_e - worst_s + 1
    if len_min < N and (total - min_so_far) > max_so_far:
        # Complement starts at (worst_e + 1) % N of length N - len_min
        return total - min_so_far, (worst_e + 1) % N, N - len_min
    if len_max == N:
        # Drop smallest element
        idx = int(np.argmin(arr))
        return total - arr[idx], (idx + 1) % N, N - 1
    return max_so_far, best_s, len_max

def run_greedy_adversary(init_mode="E0"):
    print(f"=== Greedy Kadane N-Step Non-Commuting Adversary (Budget B = 2.0, {init_mode}) ===")
    for N in [32, 64, 128, 256]:
        eps = 1.0 / (N // 2)
        m_eps = make_m_eps(N, eps)
        x = np.arange(N) / N
        x1_signed = np.where(x < 0.5, x, x - 1.0)
        X1, X2 = np.meshgrid(x1_signed, x, indexing='ij')

        if init_mode == "E0":
            f = np.where((X2 > 0) & (X2 < 0.5), 1.0, -1.0)
        elif init_mode == "Whitney":
            f = np.zeros((N, N))
            n_pow = int(np.log2(N))
            for k in range(2, n_pow - 1):
                nk = max(1, 2**(k - 2))
                mask_pos = (X1 >= 2.0**(-k - 1)) & (X1 < 2.0**(-k))
                mask_neg = (X1 <= -2.0**(-k - 1)) & (X1 > -2.0**(-k))
                f[mask_pos] = np.sin(2 * np.pi * nk * X2[mask_pos])
                f[mask_neg] = np.cos(2 * np.pi * nk * X2[mask_neg])
        elif init_mode == "Checker_strip":
            # Tilted strip + multi-frequency
            f = np.sign(np.sin(2 * np.pi * (X2 + 0.3 * np.sin(2 * np.pi * X1))))

        q0 = eval_Q(f, m_eps)
        q_curr = q0
        # Budget B = 2.0 -> each 1-pixel interval shift has TV = 2/N, so N steps = TV 2.0!
        n_steps = N
        first_step_gain = 0.0
        for step in range(n_steps):
            Phi = np.fft.ifft2(m_eps * np.fft.fft2(f)).real / (N**2)
            # 4 directions: V+1, V-1, H+1, H-1
            g_vp = 2.0 * np.sum(Phi * (np.roll(f, -1, axis=1) - f), axis=1)
            g_vm = 2.0 * np.sum(Phi * (np.roll(f, 1, axis=1) - f), axis=1)
            g_hp = 2.0 * np.sum(Phi * (np.roll(f, -1, axis=0) - f), axis=0)
            g_hm = 2.0 * np.sum(Phi * (np.roll(f, 1, axis=0) - f), axis=0)

            cands = [
                ("vp", max_circular_subarray(g_vp)),
                ("vm", max_circular_subarray(g_vm)),
                ("hp", max_circular_subarray(g_hp)),
                ("hm", max_circular_subarray(g_hm)),
            ]
            # Evaluate exact Q on top candidate(s)
            best_q = q_curr
            best_f = f
            for kind, (_, start, length) in sorted(cands, key=lambda z: -z[1][0])[:2]:
                f_try = f.copy()
                idx = (np.arange(length) + start) % N
                if kind == "vp":
                    f_try[idx, :] = np.roll(f_try[idx, :], -1, axis=1)
                elif kind == "vm":
                    f_try[idx, :] = np.roll(f_try[idx, :], 1, axis=1)
                elif kind == "hp":
                    f_try[:, idx] = np.roll(f_try[:, idx], -1, axis=0)
                elif kind == "hm":
                    f_try[:, idx] = np.roll(f_try[:, idx], 1, axis=0)
                q_try = eval_Q(f_try, m_eps)
                if q_try > best_q:
                    best_q = q_try
                    best_f = f_try
            if step == 0:
                first_step_gain = (best_q - q_curr) * (N / 2.0)  # dQ / dTV on step 1
            f = best_f
            q_curr = best_q

        print(f"N={N:3d}, log(1/eps)={np.log(1/eps):.2f}: q0={q0:.4f} -> q_final={q_curr:.4f}, total dQ={q_curr-q0:.4f}, step1_rate={first_step_gain:.4f}")

if __name__ == "__main__":
    # Fix indentation typo if any before running
    run_greedy_adversary("E0")
    run_greedy_adversary("Whitney")
    run_greedy_adversary("Checker_strip")
