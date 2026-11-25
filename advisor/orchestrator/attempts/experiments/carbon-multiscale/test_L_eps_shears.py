import torch
import math
import time

device = torch.device('cuda' if torch.cuda.is_available() else 'cpu')

# Exact piecewise-linear 1D periodic zero-mean shear composition on continuous points xi in [0, 1)^2!
def eval_psi_1d(x, psi_grid):
    # x: (...,), psi_grid: (N,) periodic zero-mean
    N = psi_grid.shape[0]
    u = torch.remainder(x * N, float(N))
    i0 = torch.floor(u).long() % N
    i1 = (i0 + 1) % N
    w = u - torch.floor(u)
    return (1.0 - w) * psi_grid[i0] + w * psi_grid[i1]

def apply_flow(pts, psi_all):
    # pts: (..., 2), psi_all: (K, N)
    x = pts[..., 0]
    y = pts[..., 1]
    K = psi_all.shape[0]
    for j in range(K):
        if j % 2 == 0:
            y = torch.remainder(y + eval_psi_1d(x, psi_all[j]), 1.0)
        else:
            x = torch.remainder(x + eval_psi_1d(y, psi_all[j]), 1.0)
    return torch.stack([x, y], dim=-1)

def torus_dist(p, q):
    d = torch.abs(p - q)
    d = torch.minimum(d, 1.0 - d)
    return torch.sqrt(d[..., 0]**2 + d[..., 1]**2 + 1e-16)

for N in [128, 256]:
    eps = 1.0 / N
    # Sample M_pts = 4096 base points xi on T^2, and 32 multi-scale offsets h per xi!
    M_pts = 4096
    torch.manual_seed(123)
    xi = torch.rand((M_pts, 2), device=device)
    # Offsets h at radii eps * 2^m and 8 angles
    radii = torch.tensor([0.5*eps, eps, 2*eps, 4*eps, 8*eps, 16*eps, 0.1, 0.25], device=device)
    angles = torch.arange(8, device=device, dtype=torch.float32) * (2 * math.pi / 8)
    rg, ag = torch.meshgrid(radii, angles, indexing='ij')
    h_off = torch.stack([rg.reshape(-1) * torch.cos(ag.reshape(-1)), rg.reshape(-1) * torch.sin(ag.reshape(-1))], dim=-1) # (64, 2)
    eta = torch.remainder(xi.unsqueeze(1) + h_off.unsqueeze(0), 1.0) # (M_pts, 64, 2)
    h_norm = rg.reshape(-1).unsqueeze(0) # (1, 64)

    print(f"=== Testing L_eps(Phi_tilde) for K alternating zero-mean 1D shears (sum TV = 1), N={N}, eps=1/{N}, log(1/eps)={math.log(N):.2f} ===")
    for K in [1, 2, 4, 8, 16, 32]:
        t0 = time.time()
        raw_dpsi = (torch.randn((K, N), device=device) * 0.1)
        # Seed spike jumps
        raw_dpsi[:, 0] = 2.0
        raw_dpsi[:, N//2] = -2.0
        raw_dpsi = raw_dpsi.detach().requires_grad_(True)
        opt = torch.optim.Adam([raw_dpsi], lr=0.08)
        for st in range(200):
            opt.zero_grad()
            dpsi = raw_dpsi - raw_dpsi.mean(dim=-1, keepdim=True)
            psi = torch.cumsum(dpsi, dim=-1)
            psi = psi - psi.mean(dim=-1, keepdim=True)
            tv_sum = torch.sum(torch.abs(torch.roll(psi, -1, dims=-1) - psi)) + 1e-12
            psi = psi / tv_sum # sum_j TV(psi_j) = 1, and each psi_j has zero mean!

            phi_xi = apply_flow(xi, psi) # (M_pts, 2)
            phi_eta = apply_flow(eta, psi) # (M_pts, 64, 2)
            dist_out = torus_dist(phi_eta, phi_xi.unsqueeze(1)) # (M_pts, 64)
            quot = dist_out / (h_norm + eps)
            # Softmax over 64 offsets for differentiable sup_h
            sup_q = torch.logsumexp(quot * 10.0, dim=-1) / 10.0
            L_val = torch.log(1.0 + torch.clamp(sup_q, min=0.0)).mean()
            (-L_val).backward()
            opt.step()

        with torch.no_grad():
            dpsi = raw_dpsi - raw_dpsi.mean(dim=-1, keepdim=True)
            psi = torch.cumsum(dpsi, dim=-1)
            psi = psi - psi.mean(dim=-1, keepdim=True)
            psi = psi / (torch.sum(torch.abs(torch.roll(psi, -1, dims=-1) - psi)) + 1e-12)
            phi_xi = apply_flow(xi, psi)
            phi_eta = apply_flow(eta, psi)
            dist_out = torus_dist(phi_eta, phi_xi.unsqueeze(1))
            hard_sup = (dist_out / (h_norm + eps)).max(dim=-1).values
            hard_L = torch.log(1.0 + hard_sup).mean().item()
            print(f"K={K:2d}: max int log(1 + D*_eps Phi_tilde) = {hard_L:.4f} [{time.time()-t0:.1f}s]")
