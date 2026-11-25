import numpy as np

def local_baker_and_pair_test():
    for N in [64, 128, 256, 512]:
        eps = 1.0 / N
        x = np.arange(N) / N
        y = np.arange(N) / N
        X, Y = np.meshgrid(x, y, indexing='ij')

        # True O(1)-cost local-square Baker cascade along y in [0, delta):
        # Partition [0, 1) x [0, delta) into M_sq = int(1/delta) squares of side delta!
        K = max(2, int(np.log2(N / 8)))
        M_sq = 2 * K
        delta = 1.0 / M_sq
        pX, pY = X.copy(), Y.copy()
        in_strip = pY < delta
        # Local coordinates (u, v) in [0, 1)^2 inside each square [j*delta, (j+1)*delta) x [0, delta)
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

        # Compose with a single horizontal step shear of jump 0.25 at y = delta/2 (cost 0.5)
        # Wait: Psi = S_{0.25} o (Baker)^{-1}: let's apply S_{0.25} at y = 0 (say E_0 = {0 < y < 0.5}):
        # If initial strip was y in [-delta/2, delta/2), E_0 occupies half of each square!
        # Let's apply S_{0.25} to (pX, pY) across y = delta/2:
        PhiX = (pX + np.where((pY >= 0.5 * delta) & (pY < 0.5 + 0.5 * delta), 0.25, 0.0)) % 1.0
        PhiY = pY

        # Compute worst-case neighbor difference quotient
        max_dq = np.zeros((N, N))
        for r_pow in range(int(np.log2(N // 4)) + 1):
            s = 2 ** r_pow
            for di, dj in [(s,0), (-s,0), (0,s), (0,-s), (s,s), (s,-s)]:
                h = np.sqrt((di/N)**2 + (dj/N)**2)
                if h >= 0.25: continue
                dx = (np.roll(np.roll(PhiX, -di, 0), -dj, 1) - PhiX + 0.5) % 1.0 - 0.5
                dy = (np.roll(np.roll(PhiY, -di, 0), -dj, 1) - PhiY + 0.5) % 1.0 - 0.5
                dq = np.sqrt(dx*dx + dy*dy) / (h + eps)
                np.maximum(max_dq, dq, out=max_dq)
        # Also test area of eps-mixed neighborhood of E_1 = Baker({0.5*delta <= y < 0.5 + 0.5*delta})
        # Check V_{4*eps}(1_{E_1})
        E0_mask = ((pY >= 0.5 * delta) & (pY < 0.5 + 0.5 * delta)).astype(float)
        # Wait: pX, pY is forward or inverse? Since X,Y -> pX,pY is bijection on continuum, E0_mask(pX,pY) is 1_{Baker^{-1}(E_0)}
        r4 = max(1, 4)
        v_4eps = 0.5 * (np.mean((np.roll(E0_mask, r4, 0) - E0_mask)**2) + np.mean((np.roll(E0_mask, r4, 1) - E0_mask)**2))
        print(f"N={N:3d}: local_baker+step mean_log(1+D*) = {np.mean(np.log(1+max_dq)):.4f}, V_4eps ~ {v_4eps:.4f} (1/log2(N) = {1/np.log2(N):.4f})")

if __name__ == '__main__':
    local_baker_and_pair_test()
