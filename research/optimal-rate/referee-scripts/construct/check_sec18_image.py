# Counterexample to construct Thm 18.2(1b) "|Psi(E)| <= |E| + eps" for continuous Psi with
# ||Psi_# Leb - Leb||_TV <= eps.  Psi(x,y) = (phi(x), y), phi a degree-1 piecewise-linear
# Z-fold of T that preserves Lebesgue measure exactly (eps = 0).
q, p = 0.4, 0.7; w = (p - q) / 3          # fold region [q,p] covered by three branches of slope +-3
def phi(x):
    if x <= q: return x
    if x <= q + w: return q + 3 * (x - q)            # up   q -> p
    if x <= q + 2 * w: return p - 3 * (x - q - w)    # down p -> q
    if x <= p: return q + 3 * (x - q - 2 * w)        # up   q -> p
    return x
n = 300000
# pushforward density on a fine grid: histogram of phi(x) for x uniform
bins = [0] * 300
for i in range(n):
    bins[min(299, int(phi((i + 0.5) / n) * 300))] += 1
dens = [b * 300 / n for b in bins]
print('pushforward density min/max = %.4f / %.4f (Lebesgue = 1)' % (min(dens), max(dens)))
E = (q, q + w)                                    # first up-branch
print('|E| = %.4f, |phi(E)| = %.4f (claimed bound |E| + 0 = %.4f)' % (w, p - q, w))
