import numpy as np
import math

def torus_dist_vec(x1, y1, x2, y2):
    dx = np.abs(x1 - x2)
    dx = np.minimum(dx, 1.0 - dx)
    dy = np.abs(y1 - y2)
    dy = np.minimum(dy, 1.0 - dy)
    return np.sqrt(dx * dx + dy * dy)

def exact_all_shell_L85_and_I2(X0, Y0, X1, Y1, eps, q=0.85):
    d0 = torus_dist_vec(X0[:, None], Y0[:, None], X0[None, :], Y0[None, :])
    d1 = torus_dist_vec(X1[:, None], Y1[:, None], X1[None, :], Y1[None, :])
    N = d0.shape[0]
    u0 = d0[0]
    shells = np.unique(np.round(u0[(u0 > 0) & (u0 <= 0.25 + 1e-12)], 12))
    L85 = np.ones(N)
    for r in shells:
        mask = (d0 <= r + 1e-12)
        m = int(np.sum(mask[0]))
        k_exceed = int(math.floor((1.0 - q) * m + 1e-12))
        idx_ord = m - 1 - k_exceed
        vals = ((d1[mask].reshape(N, m)) + eps) / (r + eps)
        kth = np.partition(vals, idx_ord, axis=1)[:, idx_ord]
        L85 = np.maximum(L85, kth)
    logL = np.log(L85)
    I1 = float(np.mean(logL))
    I2 = float(np.mean(np.maximum(0.0, logL - math.log(2.0))))
    frac_B2 = float(np.mean(L85 > 2.0))
    return I1, I2, frac_B2

def integrate_rk4(X0, Y0, vel_fn, steps=40):
    x, y = X0.copy(), Y0.copy()
    dt = 1.0 / steps
    for k in range(steps):
        t0, tm, t1 = k * dt, (k + 0.5) * dt, (k + 1.0) * dt
        vx1, vy1 = vel_fn(t0, x, y)
        vx2, vy2 = vel_fn(tm, (x + 0.5 * dt * vx1) % 1.0, (y + 0.5 * dt * vy1) % 1.0)
        vx3, vy3 = vel_fn(tm, (x + 0.5 * dt * vx2) % 1.0, (y + 0.5 * dt * vy2) % 1.0)
        vx4, vy4 = vel_fn(t1, (x + dt * vx3) % 1.0, (y + dt * vy3) % 1.0)
        x = (x + (dt / 6.0) * (vx1 + 2 * vx2 + 2 * vx3 + vx4)) % 1.0
        y = (y + (dt / 6.0) * (vy1 + 2 * vy2 + 2 * vy3 + vy4)) % 1.0
    return x, y

def main():
    n = 32
    eps = 1.0 / n
    delta = 0.25 / n  # sharp transition
    xs = (np.arange(n) + 0.5) / n
    X0, Y0 = np.meshgrid(xs, xs, indexing='ij')
    X0, Y0 = X0.ravel(), Y0.ravel()

    print(f"=== Scaling of I_1 = int log L^0.85 vs I_2 = int (log L^0.85 - log 2)_+ as Action Delta -> 0 (n={n}, exact all-shell) ===")
    print(f"{'Flow':16s} | {'Delta':7s} | {'I_1':7s} | {'I_1/D':7s} | {'I_2':7s} | {'I_2/D':7s} | {'|B(2)|/D':8s}")
    for flow_name in ["1D_StepShear", "2D_SimHV_Step", "2D_WindSaddle", "Comp_Accord+Sh"]:
        for U in [0.5, 0.25, 0.125, 0.0625]:
            if flow_name == "1D_StepShear":
                act = 2.0 * U * math.tanh(1.0 / delta)
                vfn = lambda t, x, y, U=U: (0.5 * U * np.tanh(np.sin(2*np.pi*y)/delta), np.zeros_like(y))
            elif flow_name == "2D_SimHV_Step":
                act = 4.0 * U * math.tanh(1.0 / delta) * 0.99  # ~ 4 U
                vfn = lambda t, x, y, U=U: (0.5 * U * np.tanh(np.sin(2*np.pi*y)/delta),
                                            0.5 * U * np.tanh(np.sin(2*np.pi*x)/delta))
            elif flow_name == "2D_WindSaddle":
                act = 4.0 * U * math.tanh(1.0 / delta) * 0.99
                vfn = lambda t, x, y, U=U: (0.5 * U * np.tanh(np.sin(2*np.pi*y)/delta) + 0.3 * U,
                                           -0.5 * U * np.tanh(np.sin(2*np.pi*x)/delta))
            elif flow_name == "Comp_Accord+Sh":
                # Scale both compression and shear with U
                a_c = 0.6 * U
                act = 0.958 * a_c + 2.0 * U * math.tanh(1.0 / delta)
                M = n // 2
                def vfn(t, x, y, U=U, a_c=a_c, M=M):
                    if t < 0.5:
                        return ((2.0 * a_c / (2*np.pi*M)) * np.sin(2*np.pi*M*x),
                                (2.0 * a_c / (2*np.pi*M)) * np.sin(2*np.pi*M*y))
                    return (U * np.tanh(np.sin(2*np.pi*y)/delta), np.zeros_like(y))
            X1, Y1 = integrate_rk4(X0, Y0, vfn, steps=40)
            I1, I2, fB2 = exact_all_shell_L85_and_I2(X0, Y0, X1, Y1, eps, q=0.85)
            print(f"{flow_name:16s} | {act:7.4f} | {I1:7.4f} | {I1/act:7.3f} | {I2:7.4f} | {I2/act:7.3f} | {fB2/act:8.3f}", flush=True)
        print("-" * 74, flush=True)

if __name__ == "__main__":
    main()
