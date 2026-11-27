"""Second referee, Section 8, Proposition 8.3 Step 2 (lines 2600-2611).
For a random traceless (divergence-free gradient) matrix field F on a periodic grid and Fbar = F*phi_sigma,
U = Fbar/|Fbar|, E_y(z) = F(z) - <F(z),U(y)>_+ U(y), checks
  (a) sum_y sum_z |E_y(z)| phi_sigma(y-z) <= sqrt(2 ||F||_1 (||F||_1 - ||Fbar||_1))     (one time slice)
  (b) nu(y) := int_{B_{sigma/2}(y)} |E_y| <= 2 sigma^2 int |E_y(z)| phi_sigma(y-z) dz   (phi >= 1/2 on B_{1/2})
  (c) the grid-offset identity: average over offsets of sum_i nu(y_i) = (1/(4 rho^2)) int nu."""
import numpy as np
n = 96; h = 1.0/n
x = np.arange(n)*h
X, Y = np.meshgrid(x, x, indexing='ij')
rng = np.random.RandomState(5)
k = np.fft.fftfreq(n, d=h); K1, K2 = np.meshgrid(k, k, indexing='ij')
# random stream function with a few sharp shear layers + smooth part
Psi = np.real(np.fft.ifft2(np.fft.fft2(rng.randn(n, n))*np.exp(-(K1**2+K2**2)/40.0)))
Psi += 0.02*np.log(np.cosh((np.sin(2*np.pi*Y)-0.2)/0.03))
P = np.fft.fft2(Psi)
d = lambda A, K: np.real(np.fft.ifft2(2j*np.pi*K*A))
v1 = -d(P, K2); v2 = d(P, K1)
F = np.array([[d(np.fft.fft2(v1), K1), d(np.fft.fft2(v1), K2)], [d(np.fft.fft2(v2), K1), d(np.fft.fft2(v2), K2)]])
assert np.abs(F[0,0]+F[1,1]).max() < 1e-8
# the text's kernel phi: 16/(9 pi) 1_{B_{3/4}} * beta0, approximated on the grid and normalised
sig = 10*h
off = np.arange(-12, 13)*h
OX, OY = np.meshgrid(off, off, indexing='ij'); R = np.sqrt(OX**2+OY**2)/sig
t = np.clip((R-0.5)/0.5, 0, 1); prof = np.where(R < 1, 1-(3*t**2-2*t**3), 0.0)   # =1 on B_{1/2}, 0 outside B_1
phi = prof/(prof.sum()*h*h)
print("min of phi_sigma*sigma^2 on B_{sigma/2}:", (phi*sig**2)[R < 0.5].min(), "(text: 16/(9pi) = %.4f > 1/2)" % (16/(9*np.pi)))
def conv(A):   # periodic convolution with phi
    out = np.zeros_like(A)
    for a in range(len(off)):
        for b in range(len(off)):
            if phi[a, b] > 0: out += phi[a, b]*np.roll(np.roll(A, a-12, 0), b-12, 1)*h*h
    return out
Fb = np.array([[conv(F[i, j]) for j in range(2)] for i in range(2)])
nFb = np.sqrt((Fb**2).sum((0, 1))); U = Fb/np.where(nFb > 0, nFb, 1)
nF = np.sqrt((F**2).sum((0, 1)))
lhs = 0.0; nu = np.zeros((n, n)); wE = np.zeros((n, n))
for a in range(len(off)):
    for b in range(len(off)):
        if phi[a, b] == 0: continue
        Fz = np.roll(np.roll(F, -(a-12), 2), -(b-12), 3)      # F(y + offset)
        ip = np.maximum((Fz*U).sum((0, 1)), 0)
        Ey = np.sqrt(((Fz - ip*U)**2).sum((0, 1)))
        wE += Ey*phi[a, b]*h*h
        if R[a, b] < 0.5: nu += Ey*h*h
lhs = wE.sum()*h*h
M1 = nF.sum()*h*h; M0 = nFb.sum()*h*h
print("(a) LHS = %.5e  <=  sqrt(2 M1 (M1-M0)) = %.5e   [M1=%.4f, M0=%.4f]" % (lhs, np.sqrt(2*M1*(M1-M0)), M1, M0))
print("(b) max_y nu(y) / (2 sigma^2 int|E_y| phi) = %.4f (<= 1)" % (nu/(2*sig**2*np.maximum(wE, 1e-300))).max())
rho_pix = 3                                               # grid spacing 2 rho = 6 pixels (n divisible by 6)
avg = np.mean([nu[a::2*rho_pix, b::2*rho_pix].sum() for a in range(2*rho_pix) for b in range(2*rho_pix)])
print("(c) offset-average of sum_i nu(y_i) = %.6e ; (1/(4rho^2)) int nu = %.6e" % (avg, nu.sum()*h*h/(2*rho_pix*h)**2))
