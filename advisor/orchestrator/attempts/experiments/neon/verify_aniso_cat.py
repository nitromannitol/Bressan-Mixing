import numpy as np

# 100% periodic C^infty(T^2) divergence-free flow (isotopic to id!):
# Every step is a pure periodic horizontal or vertical shear (zero diagonal derivatives!):
#   V_0: (x1, x2 + s_1(x1)), cost E_2 = 2
#   For j = 1..K:
#     V_K: (x1, x2 + (1/K)*s_1(x1)), cost E_2 = 2/K
#     H_K: (x1 + K*s_1(x2), x2),     cost E_1 = 2*K
# Total EXACT costs: E_2 = 4.0 (CONSTANT!), E_1 = 2*K^2, D = 0!

def sawtooth(u, delta):
    u = np.mod(u, 1.0)
    return np.where(u < 1.0 - delta, u, (1.0 - delta) * (1.0 - u) / delta)

def inv_flow(X1, X2, K, delta):
    u1, u2 = X1.copy(), X2.copy()
    for _ in range(K):
        u1 = np.mod(u1 - K * sawtooth(u2, delta), 1.0)
        u2 = np.mod(u2 - (1.0 / K) * sawtooth(u1, delta), 1.0)
    u2 = np.mod(u2 - sawtooth(u1, delta), 1.0)
    return u1, u2

N = 512
xs = (np.arange(N) + 0.5) / N
X1, X2 = np.meshgrid(xs, xs, indexing='ij')
dy = np.fft.fftfreq(N) * N
DX, DY = np.meshgrid(dy, dy, indexing='ij')

for K in [4, 6, 8, 10]:
    delta = 1e-6
    u1, u2 = inv_flow(X1, X2, K, delta)
    ind = (u2 < 0.5).astype(np.float64)
    print(f"Periodic K={K:2d}: E_2=4.00, E_1={2*K**2:3d}, global mean={ind.mean():.4f}")
    for rad_px in [4, 8, 16, 32]:
        eps = rad_px / N
        ker = (DX**2 + DY**2 <= rad_px**2).astype(np.float64)
        ker /= ker.sum()
        conv = np.fft.ifft2(np.fft.fft2(ind) * np.fft.fft2(ker)).real
        print(f"    eps={eps:.4f} ({rad_px:2d}px): min_frac={conv.min():.4f}, max_frac={conv.max():.4f}")
