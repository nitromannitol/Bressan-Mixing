"""Second referee, Section 8, Proposition 8.3 Step 3 (research.md lines 2645-2676).
Tests the decoupled moving-disk differential inequality along trajectories: points move by the true
field b, the disk D_t = Xtilde_t(B_rho(c)) moves by a different, piecewise-frozen-in-time field v*.
For every sample u in B_rho(c), with z_t = X_t(u), r_t = dist(z_t, D_t^c) (0 if z_t not in D_t) and p_t a
closest point of the boundary, the claim integrated in t is
  phi(r_1) - phi(r_0) <= int_0^1 1{r_t > delta} [ |b(t,z_t) - v*(t,z_t)|/delta
                                                 + |(v*(t,z_t) - v*(t,p_t))·(p_t - z_t)| / r_t^2 ] dt,
phi(r) = log(rho / max(delta, r)).  Plane computation (rho << 1 so no torus effects)."""
import numpy as np
from scipy.spatial import cKDTree
from matplotlib.path import Path
rho, delta = 0.1, 0.004
c0 = np.array([0.0, 0.0])
def b(t, P):
    x, y = P[:,0], P[:,1]
    a1 = 3*np.sin(2*np.pi*t); a2 = 2*np.cos(3*np.pi*t); a3 = 1.5
    k = 4.0
    # stream function: a1 cos(2 pi k y)/(2 pi k)^2*... ; velocity = grad^perp Psi = (-Psi_y, Psi_x)
    u = a1*np.sin(2*np.pi*k*y)/(2*np.pi*k)*2*np.pi*k/ (2*np.pi*k)  # = a1 sin(2 pi k y)/(2 pi k)
    v = a2*np.sin(2*np.pi*k*x)/(2*np.pi*k)
    g = np.exp(-((x-0.03)**2+(y+0.02)**2)/0.05**2)
    u += -a3*(-2*(y+0.02)/0.05**2)*g*0.05**2 ; v += a3*(-2*(x-0.03)/0.05**2)*g*0.05**2
    return np.stack([u, v], 1)
def pert(P):
    x, y = P[:,0], P[:,1]
    g = np.exp(-((x+0.04)**2+(y-0.01)**2)/0.04**2)
    return PERT*np.stack([2*(y-0.01)*g, -2*(x+0.04)*g], 1)
import sys
PERT = float(sys.argv[1]) if len(sys.argv) > 1 else 0.15
M = int(sys.argv[2]) if len(sys.argv) > 2 else 3000
print('perturbation amplitude', PERT)
Nt = 400; dt = 1.0/Nt; Nfreeze = 40   # v* frozen on Nfreeze subintervals
def vstar(t, P):
    sk = (np.floor(t*Nfreeze)+0.5)/Nfreeze
    return b(sk, P) + pert(P)
def rk4(F, t, P):
    k1 = F(t, P); k2 = F(t+dt/2, P+dt/2*k1); k3 = F(t+dt/2, P+dt/2*k2); k4 = F(t+dt, P+dt*k3)
    return P + dt/6*(k1+2*k2+2*k3+k4)
K = 30000
th = np.linspace(0, 2*np.pi, K, endpoint=False)
bd = c0 + rho*np.stack([np.cos(th), np.sin(th)], 1)
rng = np.random.RandomState(0)
rr = rho*np.sqrt(rng.uniform(0, 1, M)); aa = rng.uniform(0, 2*np.pi, M)
pts = c0 + np.stack([rr*np.cos(aa), rr*np.sin(aa)], 1)
phi = lambda r: np.log(rho/np.maximum(delta, r))
def dist_info(bd, pts):
    tree = cKDTree(bd); d, j = tree.query(pts)
    inside = Path(bd).contains_points(pts)
    return np.where(inside, d, 0.0), bd[j]
r0, _ = dist_info(bd, pts)
phi0 = phi(r0); rhs = np.zeros(M)
def integrand(t, bd, pts):
    r, p = dist_info(bd, pts)
    z = pts; act = r > delta
    t1 = np.linalg.norm(b(t, z)-vstar(t, z), axis=1)/delta
    t2 = np.abs(((vstar(t, z)-vstar(t, p))*(p-z)).sum(1))/np.maximum(r, delta/2)**2   # value irrelevant where r <= delta (masked)
    return np.where(act, t1+t2, 0.0)
f_prev = integrand(0.0, bd, pts)
for n in range(Nt):
    t = n*dt
    bd = rk4(vstar, t, bd)       # note: v* constant on each freeze interval; dt divides 1/Nfreeze
    pts = rk4(b, t, pts)
    f_new = integrand(t+dt, bd, pts)
    rhs += 0.5*dt*(f_prev+f_new); f_prev = f_new
seg = np.linalg.norm(np.diff(np.vstack([bd, bd[:1]]), axis=0), axis=1)
r1, _ = dist_info(bd, pts)
lhs = phi(r1)-phi0
viol = lhs - rhs
print("boundary max segment after flow = %.2e (delta = %.1e)" % (seg.max(), delta))
print("samples: %d; fraction ending with r_1 <= delta: %.3f" % (M, np.mean(r1 <= delta)))
print("mean LHS = %.4f, mean RHS = %.4f" % (lhs.mean(), rhs.mean()))
print("max (LHS - RHS) over samples = %.3e  (should be <= ~discretisation error)" % viol.max())
print("samples with LHS > RHS + 1e-2: %d" % np.sum(viol > 1e-2))
