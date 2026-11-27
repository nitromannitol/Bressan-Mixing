# Checks for research.md Section 9 (21:02 version).
from math import pi, sin, exp, log, floor, log2
# Prop 9.1(2): the displayed inequality rho/(16 pi^2 J) < (1/2) rho/(32 pi J) uses int|phi_w| <= 1
print("1/(16 pi^2) = %.5f  vs  1/(64 pi) = %.5f  -> displayed inequality holds: %s" % (1/(16*pi**2), 1/(64*pi), 1/(16*pi**2) < 1/(64*pi)))
print("with int|phi_w| = 4/pi^2: 1/(4 pi^4) = %.5f < 1/(64 pi): %s" % (1/(4*pi**4), 1/(4*pi**4) < 1/(64*pi)))
print("constant actually proved with int|phi_w|<=1: 1/(32 pi) - 1/(16 pi^2) = 1/%.1f" % (1/(1/(32*pi) - 1/(16*pi**2))))
# E_cell fraction of [0,pi]^2 where 1/4 <= sin x sin y <= 3/4
n = 1500; cnt = 0
for i in range(n):
    sx = sin((i+0.5)*pi/n)
    for j in range(n):
        p = sx*sin((j+0.5)*pi/n); cnt += (0.25 <= p <= 0.75)
print("E_cell fraction = %.4f (needs > 1/4)" % (cnt/n**2))
# Prop 9.3(2): per-strip lower bound 0.0072 vs claimed 0.005*log2(1/delta)
for L2 in [15, 16, 20, 26, 27, 30, 40]:
    M = L2 - 3; strips = M - 5
    print("log2(1/delta)=%d: 0.0072*(M-5)=%.4f  0.005*L2=%.4f  0.003*L2=%.4f" % (L2, 0.0072*strips, 0.005*L2, 0.003*L2))
# per-strip main term (8/pi) int int S/(X+Y), S = sum (-1)^j e^{-2 pi (2j+1) s}/(2j+1)
n = 200; tot = 0.0
for i in range(n):
    X = 1/16 + (i+0.5)/(16*n)
    for j in range(n):
        Y = 1/16 + (j+0.5)/(16*n); s = X+Y
        S = sum((-1)**q*exp(-2*pi*(2*q+1)*s)/(2*q+1) for q in range(8))
        tot += S/s
tot *= (1/(16*n))**2
print("per-strip full-line value (8/pi)*int = %.5f (text: 0.01666 numerically)" % (8/pi*tot))
