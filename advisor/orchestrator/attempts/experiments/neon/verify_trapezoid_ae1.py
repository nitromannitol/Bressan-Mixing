import numpy as np

rng = np.random.default_rng(42)

def b_field(p):
    # Arbitrary smooth non-divergence-free vector field with huge rotation + strain
    x, y = p[..., 0], p[..., 1]
    b1 = -5.3 * y + np.sin(2.1 * x + 1.3 * y) + 0.7 * np.cos(3.7 * y) + 0.4 * x * y
    b2 =  5.3 * x + np.cos(1.7 * x - 2.9 * y) - 0.5 * np.sin(4.1 * x) + 0.3 * y * y
    return np.stack([b1, b2], axis=-1)

def sym_strain_norm(p):
    x, y = p[..., 0], p[..., 1]
    db1dx = 2.1 * np.cos(2.1 * x + 1.3 * y) + 0.4 * y
    db1dy = -5.3 + 1.3 * np.cos(2.1 * x + 1.3 * y) - 0.7 * 3.7 * np.sin(3.7 * y) + 0.4 * x
    db2dx =  5.3 - 1.7 * np.sin(1.7 * x - 2.9 * y) - 0.5 * 4.1 * np.cos(4.1 * x)
    db2dy = 2.9 * np.sin(1.7 * x - 2.9 * y) + 0.6 * y
    s11 = db1dx
    s22 = db2dy
    s12 = 0.5 * (db1dy + db2dx)
    return np.sqrt(s11**2 + s22**2 + 2 * s12**2)

# 1. Verify exact 5-term trapezoid identity across 10,000 random (u, v, h)
u = rng.uniform(-2, 2, size=(10000, 2))
v = rng.uniform(-2, 2, size=(10000, 2))
h = rng.uniform(-2, 2, size=(10000, 2))
w1 = u + h
w2 = v + 2.0 * h

lhs = np.sum((u - v) * (b_field(u) - b_field(v)), axis=-1)
t1 = -2.0 * np.sum((u - w1) * (b_field(u) - b_field(w1)), axis=-1)
t2 =  1.0 * np.sum((u - w2) * (b_field(u) - b_field(w2)), axis=-1)
t3 =  1.0 * np.sum((w1 - v) * (b_field(w1) - b_field(v)), axis=-1)
t4 = -0.5 * np.sum((v - w2) * (b_field(v) - b_field(w2)), axis=-1)
t5 = -1.0 * np.sum((w1 - w2) * (b_field(w1) - b_field(w2)), axis=-1)
rhs = t1 + t2 + t3 + t4 + t5
print(f"5-term trapezoid max abs error (10000 random triples): {np.max(np.abs(lhs - rhs)):.3e}")

# 2. Verify rigid rotation vanishes identically in both LHS and S_x b
def b_rot(p):
    return np.stack([-100.0 * p[..., 1], 100.0 * p[..., 0]], axis=-1)
lhs_rot = np.sum((u - v) * (b_rot(u) - b_rot(v)), axis=-1)
print(f"Rigid rotation max |LHS|: {np.max(np.abs(lhs_rot)):.3e}")

# 3. Verify Lemma AE.1(2) pointwise Riesz-potential bound with exact constant 9/pi
# Test on several (u, v) pairs with radial polar quadrature
for r in [0.05, 0.1, 0.2]:
    u0 = np.array([0.3, -0.2])
    v0 = u0 + np.array([r * np.cos(0.7), r * np.sin(0.7)])
    val_lhs = abs(np.dot(u0 - v0, b_field(u0) - b_field(v0))) / (r**2)
    # Polar quadrature for Riesz potentials on B_{3r}(u0) and B_{3r}(v0)
    nr, nt = 200, 200
    rr = np.linspace(0, 3 * r, nr, endpoint=False) + 1.5 * r / nr
    tt = np.linspace(0, 2 * np.pi, nt, endpoint=False)
    RR, TT = np.meshgrid(rr, tt, indexing='ij')
    dr = 3 * r / nr
    dt = 2 * np.pi / nt
    # Note: dz / |z - u0| = dr * dtheta!
    pts_u = u0 + np.stack([RR * np.cos(TT), RR * np.sin(TT)], axis=-1)
    pts_v = v0 + np.stack([RR * np.cos(TT), RR * np.sin(TT)], axis=-1)
    Iu = np.sum(sym_strain_norm(pts_u)) * dr * dt
    Iv = np.sum(sym_strain_norm(pts_v)) * dr * dt
    val_rhs = (9.0 / (np.pi * r)) * (Iu + Iv)
    print(f"r={r:.2f}: LHS={val_lhs:.4f} <= RHS={val_rhs:.4f} (ratio={val_lhs/val_rhs:.4f})")
