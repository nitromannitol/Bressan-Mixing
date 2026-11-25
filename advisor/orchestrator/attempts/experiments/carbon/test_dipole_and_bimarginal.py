import math
import torch
import numpy as np

device = torch.device('cuda' if torch.cuda.is_available() else 'cpu')
print(f"Using device: {device}")

def test_dipole_swarm():
    """
    Test our 2D Lamb-Chaplygin moving vortex-dipole swarm construction:
    N droplets of radius delta arranged on a grid, moving horizontally by L = 1/16.
    Compare:
      (1) Asymmetric Lusin integral E_xi [ log(1 + D*_0 Phi_1(xi)) ]  --> diverges like 1/3 log(1/delta)!
      (2) Bi-marginal Kantorovich dual (optimal matching on random sample of M points) --> stays O(1)!
    """
    print("\n=== TEST 1: 2D Moving Vortex-Dipole Swarm (Refutation of Asymmetric L_0) ===")
    L = 1.0 / 16.0
    for k in [3, 4, 5, 6, 7]:
        # Choose grid m x m droplets so N = m^2, and delta = 1 / (16 * N) so N * L * delta = 1/256 = O(1)
        m = 2 ** k
        N = m * m
        delta = 1.0 / (16.0 * N)
        # Grid centers p_j(0) in [0, 1)^2, tilted slightly so horizontal tubes don't overlap excessively
        gx = torch.arange(m, dtype=torch.float64, device=device) / m
        gy = torch.arange(m, dtype=torch.float64, device=device) / m
        GX, GY = torch.meshgrid(gx, gy, indexing='ij')
        # Shift x by gy / m to stagger rows
        centers_x = (GX + GY / m) % 1.0
        centers_y = GY
        centers = torch.stack([centers_x.reshape(-1), centers_y.reshape(-1)], dim=-1)  # (N, 2)

        # Exact co-moving autonomous integration in y = x - (L*t, 0):
        # Streamfunction psi_tilde(y) = -L*y_2 + sum_j L*(y_2 - c_{j,2})_per * chi(|y - c_j|_per / delta)
        # Integrate 2000 sample points xi on T^2 with RK4 in co-moving frame!
        M_pts = 1024
        torch.manual_seed(42)
        pts0 = torch.rand((M_pts, 2), dtype=torch.float64, device=device)
        # Also include exact droplet centers to test lower bound on D*_0!
        y = pts0.clone() - torch.tensor([0.0, 0.0], dtype=torch.float64, device=device)

        def vel_comoving(pos):
            # pos: (P, 2)
            # Base velocity (-L, 0), plus inside |pos - c_j| < 2*delta:
            # psi_j(u) = L * u_2 * chi(r / delta), chi(s) = (1 - (s/2)^2)^3 for s < 2, Wait:
            # Need chi(s) = 1 for s <= 1, smooth on [1, 2], 0 for s >= 2:
            # chi(s) = 1 - 10*(s-1)^3 + 15*(s-1)^4 - 6*(s-1)^5 on [1, 2]
            diff = pos.unsqueeze(1) - centers.unsqueeze(0)  # (P, N, 2)
            diff = diff - torch.round(diff)
            r2 = (diff ** 2).sum(dim=-1)  # (P, N)
            mask = r2 < (2.0 * delta) ** 2
            v = torch.zeros_like(pos)
            v[:, 0] = -L
            if mask.any():
                idx_p, idx_n = torch.where(mask)
                u = diff[idx_p, idx_n]  # (K, 2)
                r = torch.sqrt((u ** 2).sum(dim=-1) + 1e-30)
                s = r / delta
                chi = torch.ones_like(s)
                trans = (s > 1.0) & (s < 2.0)
                st = s[trans] - 1.0
                chi[trans] = 1.0 - 10.0 * st**3 + 15.0 * st**4 - 6.0 * st**5
                chi[s >= 2.0] = 0.0

                dchi_ds = torch.zeros_like(s)
                dchi_ds[trans] = -30.0 * st**2 + 60.0 * st**3 - 30.0 * st**4
                # psi_j = L * u_2 * chi(s)
                # v_j = (d_2 psi_j, -d_1 psi_j)
                # d_2 psi_j = L * chi(s) + L * u_2 * dchi_ds * (u_2 / (r * delta))
                # -d_1 psi_j = -L * u_2 * dchi_ds * (u_1 / (r * delta))
                vx = L * chi + L * u[:, 1] * dchi_ds * (u[:, 1] / (r * delta))
                vy = -L * u[:, 1] * dchi_ds * (u[:, 0] / (r * delta))
                v.index_add_(0, idx_p, torch.stack([vx, vy], dim=-1))
            return v

        # Note: in co-moving frame, speed <= 2*L = 1/8, spatial scale inside balls is delta,
        # Wait: outside tubes v = (-L, 0) exactly; only points entering tubes of width 4*delta need fine dt ~ delta / L!
        # Since balls are STATIONARY in co-moving frame, each point only crosses a ball of width 4*delta ONCE per wrap (L=1/16 < 1)!
        # Let's check analytically + RK4 for moderate k (k <= 5 for exact RK4, and exact streamline map for k=6,7)
        if k <= 5:
            n_steps = max(200, int(4.0 * L / delta))
            dt = 1.0 / n_steps
            pos = pts0.clone()
            for _ in range(n_steps):
                k1 = vel_comoving(pos)
                k2 = vel_comoving((pos + 0.5 * dt * k1) % 1.0)
                k3 = vel_comoving((pos + 0.5 * dt * k2) % 1.0)
                k4 = vel_comoving((pos + dt * k3) % 1.0)
                pos = (pos + (dt / 6.0) * (k1 + 2*k2 + 2*k3 + k4)) % 1.0
            phi1_pts = (pos + torch.tensor([L, 0.0], dtype=torch.float64, device=device)) % 1.0
            # Centers map exactly to centers + (L, 0)
            phi1_centers = (centers + torch.tensor([L, 0.0], dtype=torch.float64, device=device)) % 1.0

            # Lower bound D*_0(xi) on pts0 by testing all pair partners in (pts0 union centers)
            all_0 = torch.cat([pts0, centers], dim=0)
            all_1 = torch.cat([phi1_pts, phi1_centers], dim=0)

            d0 = pts0.unsqueeze(1) - all_0.unsqueeze(0)
            d0 = torch.sqrt(((d0 - torch.round(d0)) ** 2).sum(dim=-1))
            d1 = phi1_pts.unsqueeze(1) - all_1.unsqueeze(0)
            d1 = torch.sqrt(((d1 - torch.round(d1)) ** 2).sum(dim=-1))

            valid = d0 > 1e-14
            quot = torch.where(valid, d1 / (d0 + 1e-30), torch.zeros_like(d0))
            Dstar = quot.max(dim=1).values
            asym_lusin = torch.log(1.0 + Dstar).mean().item()

            # Bi-marginal Kantorovich dual on uniform sample pts0 x pts0 (M_pts x M_pts):
            # Maximize (1/M_pts) sum_i log_+( d1(i, pi(i)) / d0(i, pi(i)) ) over permutations pi!
            # Use linear_sum_assignment from scipy!
            from scipy.optimize import linear_sum_assignment
            d0_sq = d0[:M_pts, :M_pts]
            d1_sq = d1[:M_pts, :M_pts]
            cost_mat = torch.where(d0_sq > 1e-14, torch.clamp(torch.log((d1_sq + delta) / (d0_sq + delta)), min=0.0), torch.zeros_like(d0_sq))
            c_np = cost_mat.cpu().numpy()
            row_ind, col_ind = linear_sum_assignment(-c_np)
            bimarg_dual = c_np[row_ind, col_ind].mean()

            print(f"k={k} (m={m:3d}, N={N:5d}, delta={delta:.2e}): Asym E[log(1+D*_0)] = {asym_lusin:.4f} (pred slope ~ 0.693/step), Bi-marginal Dual = {bimarg_dual:.4f}")

def test_2d_general_bimarginal():
    """
    Adversarially test the Bi-Marginal Kantorovich Dual on multi-step 2D area-preserving compositions:
    Oblique shears (4 directions) + localized azimuthal vortices + moving dipoles, normalized to unit W^{1,1} budget!
    """
    from scipy.optimize import linear_sum_assignment
    print("\n=== TEST 2: Multi-Step 2D Area-Preserving Flows on Bi-Marginal Kantorovich Dual ===")
    M_pts = 512
    eps_list = [2**-6, 2**-9, 2**-12, 2**-15]
    for eps in eps_list:
        max_dual = 0.0
        max_asym = 0.0
        for trial in range(12):
            torch.manual_seed(100 + trial)
            pts0 = torch.rand((M_pts, 2), dtype=torch.float64, device=device)
            pts = pts0.clone()
            K = 24
            # Budget weights summing to 1
            budgets = torch.rand(K, dtype=torch.float64, device=device)
            budgets = budgets / budgets.sum()
            for step in range(K):
                V = budgets[step].item()
                mode = step % 3
                if mode == 0:
                    # Oblique sawtooth/step shear in one of 4 directions (1,0), (0,1), (1,1), (1,-1)
                    dirs = [(1, 0), (0, 1), (1, 1), (1, -1)]
                    a, b = dirs[(step // 3) % 4]
                    # perp vector (-b, a); norm_factor = a^2 + b^2
                    u = (a * pts[:, 0] + b * pts[:, 1]) % 1.0
                    # Step shear with M_j jumps of total TV = V / (a^2 + b^2)
                    n_jumps = 2 ** torch.randint(0, 6, (1,)).item()
                    amp = V / (2.0 * n_jumps * (a*a + b*b))
                    shift = amp * torch.sign(torch.sin(2 * math.pi * n_jumps * (u + torch.rand(1, device=device).item())))
                    pts[:, 0] = (pts[:, 0] - b * shift) % 1.0
                    pts[:, 1] = (pts[:, 1] + a * shift) % 1.0
                elif mode == 1:
                    # Localized azimuthal vortex of random radius R in [2*eps, 0.25] and W^{1,1} cost V
                    # Cost ~ R^2 * omega_max * R? Wait: v = omega(r)*(-y_2, y_1), |v| ~ omega*R, |Dv| ~ omega, int |Dv| ~ pi * R^2 * omega = V
                    # => omega_max = V / (pi * R^2)
                    R = math.exp(math.log(2*eps) + torch.rand(1).item() * (math.log(0.25) - math.log(2*eps)))
                    omega_max = V / (math.pi * R * R)
                    center = torch.rand((1, 2), dtype=torch.float64, device=device)
                    diff = pts - center
                    diff = diff - torch.round(diff)
                    r = torch.sqrt((diff ** 2).sum(dim=-1))
                    inside = r < R
                    if inside.any():
                        ri = r[inside]
                        ang = omega_max * (1.0 - ri / R)
                        ca, sa = torch.cos(ang), torch.sin(ang)
                        ux, uy = diff[inside, 0], diff[inside, 1]
                        nx = ux * ca - uy * sa
                        ny = ux * sa + uy * ca
                        pts[inside, 0] = (center[0, 0] + nx) % 1.0
                        pts[inside, 1] = (center[0, 1] + ny) % 1.0
                else:
                    # High-frequency sinusoidal shear
                    freq = int(max(1, round(1.0 / (4 * eps * (2 ** torch.randint(0, 4, (1,)).item())))))
                    amp = V / (4.0 * freq)
                    if step % 2 == 0:
                        pts[:, 1] = (pts[:, 1] + amp * torch.sin(2 * math.pi * freq * pts[:, 0])) % 1.0
                    else:
                        pts[:, 0] = (pts[:, 0] + amp * torch.sin(2 * math.pi * freq * pts[:, 1])) % 1.0

            d0 = pts0.unsqueeze(1) - pts0.unsqueeze(0)
            d0 = torch.sqrt(((d0 - torch.round(d0)) ** 2).sum(dim=-1))
            d1 = pts.unsqueeze(1) - pts.unsqueeze(0)
            d1 = torch.sqrt(((d1 - torch.round(d1)) ** 2).sum(dim=-1))

            valid = d0 > 1e-14
            quot = torch.where(valid, (d1 + eps) / (d0 + eps), torch.ones_like(d0))
            asym = torch.log(quot.max(dim=1).values).mean().item()
            cost_mat = torch.clamp(torch.log(quot), min=0.0)
            c_np = cost_mat.cpu().numpy()
            r_ind, c_ind = linear_sum_assignment(-c_np)
            dual = c_np[r_ind, c_ind].mean()
            max_dual = max(max_dual, dual)
            max_asym = max(max_asym, asym)
        print(f"eps={eps:.2e}: max Bi-marginal Dual = {max_dual:.4f}, sample Asym = {max_asym:.4f}")

if __name__ == '__main__':
    test_dipole_swarm()
    test_2d_general_bimarginal()
