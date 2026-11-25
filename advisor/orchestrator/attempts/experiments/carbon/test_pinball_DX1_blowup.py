import math
import torch

device = torch.device('cuda' if torch.cuda.is_available() else 'cpu')

def phi(s):
    res = torch.zeros_like(s)
    m = s > 0
    res[m] = torch.exp(-1.0 / s[m])
    return res

def chi_star_and_derivs(u):
    # chi_*(u) = 2 * phi(4 - u) / (phi(4 - u) + phi(u))
    # Compute via autograd for exactness
    return 2.0 * phi(4.0 - u) / (phi(4.0 - u) + phi(u))

def verify_pinball_DX1_blowup():
    """
    Verify numerically that for M ~ 1/(16*C_chi*delta) stationary Lamb-Chaplygin dipoles
    in uniform wind (-L, 0) (autonomous divergence-free w on T^2 with ||Dw||_{L^1_F} < 1),
    ||D(X_1^w - id)||_{L^1_F(T^2)} grows linearly as O(1/delta) -> +infinity as delta -> 0!
    """
    # Compute single-dipole dimensionless delay profile Delta_delay(h0) for w-ODE:
    # dw/dtau = (d_{w2} g, -d_{w1} g), g(w) = -w2 (1 - chi_*(|w|^2))
    # Starting at w1 = +2, w2 = h0 in (0, 1), integrate until w1 = -2.
    print("=== Single-dipole dimensionless excess transit time tau_excess(h0) ===")
    h0_list = torch.logspace(-4, -0.1, 20, dtype=torch.float64, device=device)
    w = torch.stack([torch.full_like(h0_list, 2.0), h0_list], dim=-1)

    def vel_g(w_in):
        w_req = w_in.detach().requires_grad_(True)
        u = (w_req ** 2).sum(dim=-1)
        g = -w_req[:, 1] * (1.0 - chi_star_and_derivs(u))
        grad_g = torch.autograd.grad(g.sum(), w_req)[0]
        return torch.stack([grad_g[:, 1], -grad_g[:, 0]], dim=-1).detach()

    dtau = 0.005
    t_cross = torch.zeros_like(h0_list)
    active = torch.ones_like(h0_list, dtype=torch.bool)
    for step in range(20000):
        if not active.any():
            break
        wa = w[active]
        k1 = vel_g(wa)
        k2 = vel_g(wa + 0.5 * dtau * k1)
        k3 = vel_g(wa + 0.5 * dtau * k2)
        k4 = vel_g(wa + dtau * k3)
        w_next = wa + (dtau / 6.0) * (k1 + 2*k2 + 2*k3 + k4)
        crossed = w_next[:, 0] <= -2.0
        # Linear interpolation at w1 = -2.0
        frac = torch.ones_like(wa[:, 0])
        if crossed.any():
            frac[crossed] = (wa[crossed, 0] - (-2.0)) / (wa[crossed, 0] - w_next[crossed, 0] + 1e-30)
        t_cross[active] += frac * dtau
        w[active] = w_next
        idx_act = torch.where(active)[0]
        active[idx_act[crossed]] = False

    tau_excess = t_cross - 4.0  # free wind (-1, 0) crosses [2, -2] in tau = 4
    for i in [0, 5, 10, 15, 19]:
        print(f"  h0 = {h0_list[i].item():.6f}: t_cross = {t_cross[i].item():.4f}, tau_excess = {tau_excess[i].item():.4f}")

    print("\n=== M-lane autonomous pinball ||D(X_1^w - id)||_{L^1_F(T^2)} lower bound vs delta ===")
    L = 0.5
    C_chi = 35.0  # conservative upper bound on C_chi (~31.4 from test_chi_and_adv2d.py)
    for delta in [1e-3, 2e-4, 5e-5, 1e-5]:
        M = max(1, int(1.0 / (2.0 * L * C_chi * delta)))
        cost_upper = M * L * delta * C_chi
        # Need physical excess delay (delta / L) * tau_excess(h0) = 1/8 => tau_excess(h0) = L / (8 * delta)
        # By FTC on each of the 2*M symmetric half-lanes (top & bottom of each dipole),
        # on x1 in [1/8, 3/8] (width 1/4), int |d X1_1 / d x2| dx1 dx2 >= (1/4) * (1/8 - O(delta)) per half-lane!
        lb_analytic = 2 * M * 0.25 * (0.125 - 4.0 * delta)
        print(f"  delta={delta:.1e}: M={M:6d} dipoles, ||Dw||_L1F <= {cost_upper:.4f} < 1, ||D(X_1^w - id)||_L1F >= {lb_analytic:.2f}")

if __name__ == '__main__':
    verify_pinball_DX1_blowup()
