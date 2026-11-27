# Checks for Carbon research.md Section 15 (20:53 version).
from math import log, pi, sqrt, e
g = lambda x: 12*x*(2 + max(0.0, log(1/(12*x))))          # single-shear bound of Prop 15.3
h = lambda x: 12*x*(2 + log(1 + 1/(12*x)))                 # concave majorant
c1, c2 = 1/24, 1/8
print("Prop 15.3 Jensen step: g(c1)+g(c2) = %.4f  vs  2 g((c1+c2)/2) = %.4f" % (g(c1)+g(c2), 2*g((c1+c2)/2)))
print("  fixed bound 2 h((c1+c2)/2) = %.4f >= g(c1)+g(c2): %s" % (2*h((c1+c2)/2), 2*h((c1+c2)/2) >= g(c1)+g(c2)))
import random; random.seed(2); ok = True
for _ in range(20000):
    m = random.randint(1, 8); cs = [10**random.uniform(-4, 1) for _ in range(m)]; c = sum(cs)
    ok &= sum(g(x) for x in cs) <= 12*c*(2 + log(1 + m/(12*c))) + 1e-12
print("  random check of the fixed bound 12c(2+log(1+m/(12c))):", ok)
# Theorem 15.2 constants (K_* = 125000, gamma = 1/16, M0 = 6), logs of the J-terms
K = 125000; L0 = log(1000) + K*log(4); beta = 2*sqrt(L0); c0 = min(1/16/96, 1/(30*beta)); M0 = 6; lJ = 30*K*log(2)
terms = {"Piece2": log(16*pi) + 2*L0 + 2*log(M0) + K*log(4) - 2*log(c0) - lJ,
         "Piece3a": log(8e8) + 2*L0 - lJ/2,
         "Piece3b": log(3e9) + 2*L0 + 2*log(M0) + K*log(4) - 2*log(c0) - lJ/4,
         "Piece4osc": log(2000*(beta+1)) + 2*L0 + 3*log(M0) + K*log(8) - 3*log(c0) - lJ/2}
for k, v in terms.items(): print("  log(%s) = %.1f" % (k, v))
print("Piece 1 bound: %.3f" % (2*(4 + 8*M0**2*4**0)/1000 ))  # ratio after cancelling 4^K
print("Piece 3 m-part 2*800*pi*16 = %.1f ; det mean 2*2*sqrt2*100/16 = %.2f ; Cooperman 2*4*2*11 = %d" % (2*800*pi*16, 4*sqrt(2)*100/16, 2*4*2*11))
print("LHS 125000 ln2 = %.1f > RHS %.1f" % (K*log(2), 3+1+1+80425+176+38+1))
