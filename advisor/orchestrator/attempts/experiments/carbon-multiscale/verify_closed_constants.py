import torch
import math

device = torch.device('cuda')

# 1. Verify exact analytical constants in J_*(w) proof!
# Core box: s in [0.46, 0.54], rho_tilde in [1.9, 2.1], theta_h in [-pi/8, pi/8]
s_min, s_max = 0.46, 0.54
rho_min, rho_max = 1.9, 2.1
# Check (1-s)*rho_tilde and s*rho_tilde lie inside [2^-1/4, 2^1/4]:
lo_prod = s_min * rho_min
hi_prod = s_max * rho_max
print(f"Core radial arg range: [{lo_prod:.4f}, {hi_prod:.4f}] vs [2^-0.25={2**-0.25:.4f}, 2^0.25={2**0.25:.4f}]")
assert lo_prod >= 2**(-0.25) and hi_prod <= 2**(0.25)

# Check w in B_2 = [-1/16, 1/16] x [3/8, 5/8]:
w1_max = 1.0 / 16.0
w2_min, w2_max = 3.0 / 8.0, 5.0 / 8.0
num_min = w2_min * math.cos(math.pi / 8.0) - w1_max * math.sin(math.pi / 8.0)
num_max = w2_max * 1.0 + w1_max * math.sin(math.pi / 8.0)
den_min = (s_min * (1.0 - s_min)) * rho_min
den_max = 0.25 * rho_max
alpha_min = 2.0 * num_min / den_max
alpha_max = 2.0 * num_max / den_min
sin2_min = min(math.sin(alpha_min)**2, math.sin(alpha_max)**2)
print(f"Phase alpha = 2(w2 cos th - w1 sin th)/(s(1-s)rho) in [{alpha_min:.4f}, {alpha_max:.4f}] subset (0, pi), min sin^2(alpha) = {sin2_min:.4f}")
assert 0.3 < alpha_min < alpha_max < math.pi - 0.2

# Compute exact J_*(0), J_*(0, 0.5), and 2D BMO oscillation of J_*(w) on B(0, 1)!
M_s, M_r, M_th = 128, 256, 1024
s = (torch.arange(M_s, device=device, dtype=torch.float64) + 0.5) / M_s
ds = 1.0 / M_s
log2_r = torch.linspace(-0.5, 2.0, M_r, device=device, dtype=torch.float64)
d_ln_r = (2.5 * math.log(2.0)) / (M_r - 1)
rt = torch.pow(2.0, log2_r)
# theta_h on [-pi/6, pi/6] with factor 2 for pi-periodicity!
th = torch.linspace(-math.pi/6.0, math.pi/6.0, M_th, device=device, dtype=torch.float64)
dth = (math.pi / 3.0) / (M_th - 1)

def chi_rad_fn(u):
    t = torch.clamp((0.375 - torch.abs(u)) / 0.125, 0.0, 1.0)
    return t * t * (3.0 - 2.0 * t)

def chi_ang_fn(th_v):
    t = torch.clamp((math.pi/6.0 - torch.abs(th_v)) / (math.pi/6.0 - math.pi/8.0), 0.0, 1.0)
    return t * t * (3.0 - 2.0 * t)

sg, rg, tg = torch.meshgrid(s, rt, th, indexing='ij') # (128, 256, 1024)
weight = (2.0 / (2.0 * math.pi)) * torch.cos(2.0 * tg) * chi_rad_fn(torch.log2((1.0 - sg) * rg)) * chi_rad_fn(torch.log2(sg * rg)) * (chi_ang_fn(tg) ** 2) * ds * d_ln_r * dth

def eval_J_star(w1, w2):
    phase = 4.0 * (w2 * torch.cos(tg) - w1 * torch.sin(tg)) / (sg * (1.0 - sg) * rg)
    return -torch.sum(weight * torch.cos(phase)).item()

j0 = eval_J_star(0.0, 0.0)
j05 = eval_J_star(0.0, 0.5)
# Polar grid on B(0, 1): 16 radii x 32 angles = 512 points
rd = torch.sqrt((torch.arange(16, dtype=torch.float64) + 0.5) / 16.0)
ad = (torch.arange(32, dtype=torch.float64) + 0.5) * (2.0 * math.pi / 32.0)
vals = []
for rv in rd.tolist():
    for av in ad.tolist():
        vals.append(eval_J_star(rv * math.cos(av), rv * math.sin(av)))
vals_t = torch.tensor(vals, dtype=torch.float64)
c_osc = (vals_t - vals_t.mean()).abs().mean().item()
print(f"Exact Asymptotic Per-Octave Profile J_*(w): J_*(0)={j0:+.6f}, J_*(0, 0.5)={j05:+.6f}, J_*(0,0.5)-J_*(0)={j05-j0:+.6f}, BMO_osc(J_* on B(0,1))={c_osc:.6f}")

# Compare with empirical per-octave slopes from test_binary_spoke.py (p=12 -> p=14, delta K_eps = 2):
print(f"Predicted 2-octave jump: 2*(J_*(0,0.5)-J_*(0)) = {2*(j05-j0):+.6f} (empirical p=12->14 was +0.019029!), 2*c_osc = {2*c_osc:.6f} (empirical p=12->14 was +0.004430!)")
