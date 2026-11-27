"""Second referee, Section 8, Lemma 8.1.
Checks (8.1) ||g||_inf <= 1.5 L^{2/3} I^{1/3} and (8.2) ||Tg||_inf <= 5 ||grad g||^{2/3} ||g||_1^{1/3},
and the intermediate pointwise bound |Tg| <= (2+1/pi)A + 3A log^+(B/A), for adversarial g:
smoothed needles, sectors (log singularity of T at the vertex), squares, combs, random bumps.
T is the Fourier multiplier (xi1+i xi2)/(xi1-i xi2) (conjugate Beurling-Ahlfors), computed by FFT on a
zero-padded grid (support occupies the central quarter, so periodisation error is O(I/box^2))."""
import numpy as np
N = 1024; box = 8.0; h = box/N
x = (np.arange(N)-N//2)*h
X, Y = np.meshgrid(x, x, indexing='ij')
k = np.fft.fftfreq(N, d=h)
K1, K2 = np.meshgrid(k, k, indexing='ij')
den = K1 - 1j*K2; den[0,0] = 1.0
SYM = (K1 + 1j*K2)/den; SYM[0,0] = 0.0
def T(g): return np.fft.ifft2(np.fft.fft2(g)*SYM)
def grad(g):
    G = np.fft.fft2(g)
    return np.real(np.fft.ifft2(2j*np.pi*K1*G)), np.real(np.fft.ifft2(2j*np.pi*K2*G))
def smooth(f, w):
    return np.real(np.fft.ifft2(np.fft.fft2(f)*np.exp(-2*(np.pi*w)**2*(K1**2+K2**2))))
def stats(g, name):
    A = np.abs(g).max(); I = np.abs(g).sum()*h*h
    gx, gy = grad(g); L = np.sqrt(gx**2+gy**2).max()
    B = L**(2/3)*I**(1/3); Tg = np.abs(T(g)).max()
    mid = (2+1/np.pi)*A + 3*A*max(np.log(B/A), 0)
    return dict(name=name, A_B=A/B, T_B=Tg/B, T_mid=Tg/mid)
res = []
R = np.sqrt(X**2+Y**2); TH = np.arctan2(Y, X)
res.append(stats(np.exp(-R**2/0.1), "gaussian"))
for ar in [4, 16, 64, 128]:
    w = 0.01; l = w*ar
    f = ((np.abs(X) < l) & (np.abs(Y) < w)).astype(float)
    res.append(stats(smooth(f, 2*h), "needle 1:%d" % ar))
for ang in [np.pi/8, np.pi/4, np.pi/2, np.pi]:
    for R0 in [0.3, 1.0, 1.9]:
        f = ((R < R0) & (TH > 0) & (TH < ang)).astype(float)
        res.append(stats(smooth(f, 1.5*h), "sector %.2f R0=%.1f" % (ang, R0)))
f = ((np.abs(X) < 1) & (np.abs(Y) < 1)).astype(float)
res.append(stats(smooth(f, 1.5*h), "square"))
f = ((np.abs(X) < 1.5) & (np.abs(Y) < 1.5) & (np.mod(Y/0.04, 2) < 1)).astype(float)
res.append(stats(smooth(f, 1.5*h), "comb"))
rng = np.random.RandomState(0)
for t in range(5):
    g = np.zeros_like(X)
    for j in range(30):
        c = rng.uniform(-1.5, 1.5, 2); s = 10**rng.uniform(-2, -0.5); a = rng.randn()
        g += a*np.exp(-((X-c[0])**2+(Y-c[1])**2)/s**2)
    res.append(stats(g, "random bumps %d" % t))
# complex-valued: sector times phase
f = ((R < 1.5) & (TH > 0) & (TH < np.pi/2)).astype(float)*np.exp(-2j*TH)
res.append(stats(smooth(f.real, 1.5*h)+1j*smooth(f.imag, 1.5*h), "complex sector e^{-2i th}"))
for r in res:
    print("%-28s ||g||/B=%.4f (<=1.5)  ||Tg||/B=%.4f (<=5)  ||Tg||/[(2+1/pi)A+3A log+(B/A)]=%.4f (<=1)" % (r['name'], r['A_B'], r['T_B'], r['T_mid']))
print("max ||g||/B =", max(r['A_B'] for r in res), " max ||Tg||/B =", max(r['T_B'] for r in res),
      " max ratio to intermediate bound =", max(r['T_mid'] for r in res))
