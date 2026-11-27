"""Second referee, Section 8, Lemma 8.2 (research.md lines 2465-2570), with r = 1, y0 = 0.
Implements the decomposition step by step on a grid and checks
  (i)   the SO(2) normal form and the Cauchy-Riemann identities d_zbar psi = s2 f + E1~, d_z psi = E2~;
  (ii)  the identity (8.7)  s2 f - phi2 = Re T(chi E2~) - Re E1~  on B_{1/2}, and the bounds (8.6), (8.7);
  (iii) the reconstruction V2 = V2bar + Re W1 + Re W2 + Re u on Q (Step 3);
  (iv)  the formula (8.9) for V1err, div v_bd = 0, and the bounds (8.3), Claim 1, (8.4), (8.4b).
Cauchy transforms are direct sums (self-cell omitted: the integral of 1/z over a centred square is 0);
T is computed by FFT on a zero-padded grid."""
import numpy as np, sympy as sp
h = 1/80.; N = 320
g1d = (np.arange(N+1) - N//2)*h            # includes 0, range [-2, 2]
X1, X2 = np.meshgrid(g1d, g1d, indexing='ij')
RR = np.sqrt(X1**2+X2**2)
z1, z2 = sp.symbols('z1 z2', real=True)

def run(name, Psi, U):
    U = np.array(U, float); U = U/np.linalg.norm(U)
    assert abs(np.trace(U)) < 1e-12
    # field and derivatives in original coordinates (lambdified)
    v = [-sp.diff(Psi, z2), sp.diff(Psi, z1)]
    Dv = [[sp.diff(v[i], [z1, z2][j]) for j in range(2)] for i in range(2)]
    D2v = [[[sp.diff(Dv[i][j], [z1, z2][k]) for k in range(2)] for j in range(2)] for i in range(2)]
    fv = sp.lambdify((z1, z2), v, 'numpy'); fDv = sp.lambdify((z1, z2), Dv, 'numpy'); fD2 = sp.lambdify((z1, z2), D2v, 'numpy')
    # Step 1: normal form
    a, b, c = U[0,0], U[0,1], U[1,0]
    th0 = 0.5*np.arctan2(-a, (b+c)/2) % (np.pi/2)
    O = np.array([[np.cos(th0), -np.sin(th0)], [np.sin(th0), np.cos(th0)]])
    M = O.T@U@O
    if abs(M[1,0]) > abs(M[0,1]): O = O@np.array([[0., -1.], [1., 0.]]); M = O.T@U@O
    assert abs(M[0,0]) < 1e-12 and abs(M[1,1]) < 1e-12
    B_, C_ = M[0,1], M[1,0]; s1, s2 = abs(B_), abs(C_)
    sg1 = 1.0 if B_ >= 0 else -1.0; sg2 = 1.0 if C_ >= 0 else -1.0
    e, n = O[:,0], O[:,1]
    Z1 = X1*e[0] + X2*n[0]; Z2 = X1*e[1] + X2*n[1]
    vv = fv(Z1, Z2); vv = [np.broadcast_to(np.asarray(q, float), Z1.shape) for q in vv]
    V1 = vv[0]*e[0]+vv[1]*e[1]; V2 = vv[0]*n[0]+vv[1]*n[1]
    D = np.array([[np.broadcast_to(np.asarray(fDv(Z1, Z2)[i][j], float), Z1.shape) for j in range(2)] for i in range(2)])
    DV = np.einsum('ki,klxy,lj->ijxy', O, D, O)          # O^T Dv O
    D2 = np.array([[[np.broadcast_to(np.asarray(fD2(Z1, Z2)[i][j][k], float), Z1.shape) for k in range(2)] for j in range(2)] for i in range(2)])
    Ur = O.T@U@O
    f = np.maximum(np.einsum('ijxy,ij->xy', DV, Ur), 0)
    E = DV - f*Ur[:,:,None,None]
    B2 = RR < 2; Bh = RR < 0.5
    absDV = np.sqrt((DV**2).sum((0,1))); absE = np.sqrt((E**2).sum((0,1)))
    m = absDV[B2].sum()*h*h; nu = absE[B2].sum()*h*h
    A0 = absDV[B2].max(); L0 = np.sqrt((D2**2).sum((0,1,2)))[B2].max()
    kap = sg1*s2/s1
    E11, E12, E21, E22 = E[0,0], E[0,1], E[1,0], E[1,1]
    Et1 = 0.5*(sg2*E21 + kap*E12) + 0.5j*(sg2*E22 - kap*E11)
    Et2 = 0.5*(sg2*E21 - kap*E12) - 0.5j*(sg2*E22 + kap*E11)
    # (i) CR identities via exact derivative arrays: d1 psi = sg2 d1V2 - i kap d1V1, etc.
    psi1 = sg2*DV[1,0] - 1j*kap*DV[0,0]; psi2 = sg2*DV[1,1] - 1j*kap*DV[0,1]
    cr1 = np.abs(0.5*(psi1+1j*psi2) - (s2*f+Et1))[B2].max(); cr2 = np.abs(0.5*(psi1-1j*psi2) - Et2)[B2].max()
    # Step 2: phi2 on B_{1/2}
    t = np.clip((2-RR)/0.5, 0, 1); S = 3*t**2-2*t**3; Sp = 6*t-6*t**2
    chi = S
    with np.errstate(invalid='ignore', divide='ignore'):
        gr = np.where(RR > 0, -Sp/0.5/RR, 0.0)
    chi1, chi2 = gr*X1, gr*X2
    dzchi = 0.5*(chi1-1j*chi2); dzbchi = 0.5*(chi1+1j*chi2)
    dens = dzchi*(s2*f+Et1) - dzbchi*Et2
    src = np.abs(dens) > 0
    ys = (X1[src]+1j*X2[src]); ds = dens[src]*h*h
    tg = Bh; xt = X1[tg]+1j*X2[tg]
    Phi = np.zeros(xt.shape, complex)
    for i0 in range(0, len(xt), 200):
        dz = xt[i0:i0+200, None] - ys[None, :]
        Phi[i0:i0+200] = (ds[None, :]/(np.pi*np.conj(dz))).sum(1)
    phi2 = np.zeros(X1.shape); phi2[tg] = Phi.real
    # T(chi Et2) by FFT on padded grid
    P = 4*N
    G = np.zeros((P, P), complex); G[:N+1, :N+1] = chi*Et2
    k = np.fft.fftfreq(P, d=h); K1, K2 = np.meshgrid(k, k, indexing='ij')
    den = K1-1j*K2; den[0,0] = 1; SYM = (K1+1j*K2)/den; SYM[0,0] = 0
    TG = np.fft.ifft2(np.fft.fft2(G)*SYM)[:N+1, :N+1]
    idres = np.abs((s2*f - phi2) - (TG.real - Et1.real))[Bh].max()
    idscale = np.abs(s2*f - phi2)[Bh].max()
    L187 = np.abs(s2*f - phi2)[Bh].sum()*h*h
    lg = 1 + max(np.log(m/nu), 0) if nu > 0 else 1
    # Step 3
    tz = np.clip((RR-0.4)/0.075, 0, 1); zeta = 1-(3*tz**2-2*tz**3); dzeta = -(6*tz-6*tz**2)/0.075
    with np.errstate(invalid='ignore', divide='ignore'):
        gz = np.where(RR > 0, dzeta/RR, 0.0)
    dzbzeta = 0.5*(gz*X1 + 1j*gz*X2)
    V2bar = V2[Bh].mean()
    hh = zeta*(0.5*(DV[1,0]+1j*DV[1,1]) - 0.5*sg2*phi2); hh[~Bh] = 0
    gW1 = dzbzeta*(V2-V2bar); gW1[~Bh] = 0
    g0 = 0.5*sg2*zeta*phi2; g0[~Bh] = 0
    aQ = 1/8.; QQ = (np.abs(X1) <= aQ+2.5*h) & (np.abs(X2) <= aQ+2.5*h)
    xq = X1[QQ]+1j*X2[QQ]
    def cauchy(g):
        msk = np.abs(g) > 0; yy = X1[msk]+1j*X2[msk]; gg = g[msk]*h*h
        out = np.zeros(xq.shape, complex)
        for i0 in range(0, len(xq), 200):
            dz = xq[i0:i0+200, None] - yy[None, :]
            with np.errstate(divide='ignore', invalid='ignore'):
                kern = np.where(np.abs(dz) > 1e-12, 1/(np.pi*dz), 0)
            out[i0:i0+200] = (kern*gg[None, :]).sum(1)
        return out
    W1 = cauchy(gW1); W2 = cauchy(g0); uu = cauchy(hh)
    nq = int(round(np.sqrt(QQ.sum()))); assert nq*nq == QQ.sum()
    sh = lambda q: q.reshape(nq, nq)
    V2q = sh(V2[QQ]); V1q = sh(V1[QQ]); hq = sh(hh[QQ])
    W1q, W2q, uq = sh(W1), sh(W2), sh(uu)
    rec = np.abs(V2q - (V2bar + W1q.real + W2q.real + uq.real))[2:-2, 2:-2].max()
    recscale = np.abs(V2q - V2bar)[2:-2, 2:-2].max()
    V2bd = V2bar + W1q.real + W2q.real
    d1 = np.gradient(V2bd, h, axis=0); d2 = np.gradient(V2bd, h, axis=1); d22 = np.gradient(d2, h, axis=1)
    # Step 4 on Q (interior indices 2:-2 correspond to |x_j| <= a)
    I = slice(2, nq-2)
    x1q = g1d[(g1d >= -aQ-1e-12) & (g1d <= aQ+1e-12)]
    j0 = np.argmin(np.abs(x1q))
    def cumint(F):   # int_0^{x1} F(t, x2) dt along axis 0, trapezoid
        out = np.zeros_like(F)
        for i in range(j0+1, F.shape[0]): out[i] = out[i-1] + 0.5*h*(F[i]+F[i-1])
        for i in range(j0-1, -1, -1): out[i] = out[i+1] - 0.5*h*(F[i]+F[i+1])
        return out
    V1bd = -cumint(d2[I, I])
    trap = lambda F: (F.sum(0) - 0.5*(F[0]+F[-1]))*h       # int over x1 in [-a, a]
    V1sh = trap(V1q[I, I] - V1bd)/(2*aQ)
    V1err = V1q[I, I] - V1sh[None, :] - V1bd
    Imu = uq[I, I].imag; Imh = hq[I, I].imag
    Ih = cumint(Imh)                                        # int_0^{x1} Im h
    # (1/a) int_{-a}^{a} int_s^{x1} Im h dt ds = (1/a) [2a Ih(x1) - int_{-a}^{a} Ih(s) ds]
    form = Imu - trap(Imu)[None, :]/(2*aQ) - (2*aQ*Ih - trap(Ih)[None, :])/aQ
    f89 = np.abs(V1err - form).max(); f89scale = np.abs(V1err).max()
    # bounds
    dV1bd2 = np.gradient(V1bd, h, axis=1)
    divbd = np.abs(-d2[I, I] + d2[I, I]).max()   # identically 0 by construction (d1 V1bd = -d2 V2bd)
    DVbd = np.sqrt(d2[I, I]**2 + dV1bd2**2 + d1[I, I]**2 + d2[I, I]**2).max()
    sh126 = np.abs(np.gradient(V1sh, h)).sum()*h*2*aQ
    verrL1 = (np.abs(V1err) + np.abs(uq[I, I].real)).sum()*h*h
    verrLinf = (np.abs(V1err) + np.abs(uq[I, I].real)).max()
    b84b = 5*(2.5*(3*A0+L0)**(2/3) + 1.5*(3*A0+2*L0)**(2/3))*nu**(1/3)
    print("=== %s: s1=%.4f s2=%.4f sigma=(%+d,%+d)  m=%.4g nu=%.4g A0=%.3g L0=%.3g" % (name, s1, s2, sg1, sg2, m, nu, A0, L0))
    print("  (i)  CR identity residuals: %.1e %.1e" % (cr1, cr2))
    print("  (ii) (8.7) identity residual %.2e (scale %.2e);  ||phi2||_inf/(2m) = %.2e;  int_{B1/2}|s2f-phi2| = %.3e vs 145 nu(1+log+) = %.3e" %
          (idres, idscale, np.abs(phi2[Bh]).max()/(2*m), L187, 145*nu*lg))
    print("  (iii) V2 = V2bar+ReW1+ReW2+Reu on Q: residual %.2e (scale %.2e)" % (rec, recscale))
    print("  (iv) (8.9) residual %.2e (scale %.2e); |Dv_bd|max = %.3e vs 2600m = %.3e; int_Q|Dv_sh| = %.3e vs 126m = %.3e" %
          (f89, f89scale, DVbd, 2600*m, sh126, 126*m))
    print("       ||v_err||_L1(Q) = %.3e vs 365 nu(1+log+) = %.3e ;  ||v_err||_Linf(Q) = %.3e vs (8.4b) %.3e" % (verrL1, 365*nu*lg, verrLinf, b84b))

w = 0.05
layer = sp.log(sp.cosh((z1*sp.cos(0.7)+z2*sp.sin(0.7)-0.03)/w))*w*w      # Psi with d_n^2 Psi = tanh'-type layer
run("near-rank-1: steep shear layer + 0.05 saddle, U = shear dir",
    0.5*layer*0+sp.log(sp.cosh((z2-0.03)/w))*w + 0.05*z1*z2*sp.exp(-(z1**2+z2**2)/2), [[0, -1], [0, 0]])
run("rotation + steep shear layer, U = rotation",
    0.5*(z1**2+z2**2)*sp.exp(-(z1**2+z2**2)/8) + 0.3*sp.log(sp.cosh((z2-0.05)/w))*w, [[0, -1], [1, 0]])
run("strain + oblique steep layer, U = strain",
    z1*z2 + 0.2*sp.log(sp.cosh((z1*sp.cos(0.7)+z2*sp.sin(0.7))/w))*w, [[-1, 0], [0, 1]])
rng = np.random.RandomState(3)
Ps = 0
for j in range(12):
    cx, cy = rng.uniform(-1.5, 1.5, 2); s = rng.uniform(0.15, 0.6)
    Ps += rng.randn()*s*s*sp.exp(-((z1-cx)**2+(z2-cy)**2)/s**2)
Ur = rng.randn(2, 2); Ur[1,1] = -Ur[0,0]
run("random Gaussians, random U", Ps, Ur)
run("near-degenerate U (|det U| ~ 1e-6) + shear", sp.log(sp.cosh((z1+z2)/(w*sp.sqrt(2))))*w + 0.1*z1**2*sp.exp(-z2**2), [[-1, -1-1e-6], [1, 1]])
