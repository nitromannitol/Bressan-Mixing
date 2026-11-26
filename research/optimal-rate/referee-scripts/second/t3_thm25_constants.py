"""Second referee, script 3: every numerical constant in the proof of Theorem 2.5
(research.md l.259-478), evaluated in log scale for several M_1 >= 2.
Run: python3 t3_thm25_constants.py
"""
import math
from math import log, log10, log2, sqrt, exp, pi, ceil
from scipy.special import erfc
from scipy import integrate
import numpy as np

def lse2(*l2):  # log2(sum 2^a_i)
    m = max(l2); return m + log2(sum(2 ** (a - m) for a in l2))

ok_all = True
def check(name, cond, info=""):
    global ok_all
    ok_all &= bool(cond)
    print(f"  [{'ok' if cond else 'FAIL'}] {name} {info}")

for M1 in [2.0, 10.0, 1e3, 1e8]:
    print(f"=== M_1 = {M1:g} ===")
    K = ceil(1e4 * M1); Q = ceil(1e6 * K * M1); gam = 1 / (1e6 * K * M1)
    Cstep = 1e6 * (Q + 1) * K * M1
    R0 = 2 * sqrt(log(Cstep))
    log10J = 280 + 48 * log10(M1)          # J = ceil(10^280 M1^48)
    check("R0>=10", R0 >= 10, f"R0={R0:.2f}")
    check("gamma<=1e-10", gam <= 1e-10)
    check("K<=2e4 M1", K <= 2e4 * M1)
    check("Q+1<=3e10 M1^2", Q + 1 <= 3e10 * M1**2)
    check("(R0+2)^2/3<=0.48R0^2", (R0 + 2)**2 / 3 <= 0.48 * R0**2)
    check("e^{R0^2/2}=Cstep^2<=1e42 M1^8", 2 * log10(Cstep) <= 42 + 8 * log10(M1),
          f"log10 Cstep^2={2*log10(Cstep):.2f} vs {42+8*log10(M1):.2f}")
    sig0 = 1 / (1000 * (R0 + 2))
    check("(R0+2)sigma0<=1e-3", (R0 + 2) * sig0 <= 1e-3 + 1e-15)
    # ---- Step 6, t'=3/2 term (l.395) ----
    bad = (Q + 1) * 2e-6
    print(f"  Step 6 l.395: (Q+1)*2e-6 = {bad:.3e}  (proof needs this <= ~0.01)  -> {'FAIL as written' if bad > 0.01 else 'ok'}")
    # corrected: (Q+1)*2*exp(-1/(16 tau_in^2)) <= (Q+1)*32 tau_in^2, tau_in <= delta/1e6 <= 1/(1e6 B), B >= 1e6 (Q+1)
    corr = (Q + 1) * 32 * (1 / (1e12 * (Q + 1)))**2
    check("corrected (Q+1)*32 tau_in^2 <= 1e-20", corr <= 1e-20, f"= {corr:.1e}")
    a = 7 / 32 - 1e-6
    check("t'=-1/2 term >0.45", 0.48 * (1 - 2e-6)**2 > 0.45)
    check("t'=3/2 term <0.34 (with 0.01 slack)", 0.5 + 0.01 - a * (1 - a) < 0.34, f"= {0.51 - a*(1-a):.4f}")
    # ---- Step 7 ----
    check("I_G = 168e-6", abs(24 * (Q + 1) * K * (2 * M1 / Cstep + 5 / (1e6 * (Q + 1) * K))) - 168e-6 < 1e-12)
    check("I_reg <= 96e-6", 96 * (Q + 1) * K * M1 / Cstep <= 96e-6 + 1e-15)
    check("I_tail = 24e-6", abs(24 * (Q + 1) * K * M1 / Cstep - 24e-6) < 1e-12)
    log10_r1_E = log10(8 * 12 * K * sqrt(2) * M1) - log10J / 2
    r1 = 8 * (3 / K * M1 + 12 * K * (6 * gam + 2 * pi / Q) * M1) + 10**log10_r1_E
    check("I_r1 < 0.006", r1 < 0.006, f"= {r1:.5f}")
    cst = 2 * (2 / (3 * pi)) * 315 * 12 * 80 * pi * sqrt(2)
    check("r2,bdd constant <= 1e6", cst <= 1e6, f"= {cst:.3e}")
    cst2 = 2 * (2 / (3 * pi)) * 12 * 315 * 581 * 4 * pi * sqrt(2)
    check("r2,err constant <= 1e8", cst2 <= 1e8, f"= {cst2:.3e}")
    check("gamma^{-3/2} <= 3e15 M1^3", -1.5 * log10(gam) <= log10(3e15) + 3 * log10(M1))
    l10 = 8 + (-1.5 * log10(gam)) + ((R0 + 2)**2 / 3) / log(10) + log10(M1) + 1 - log10J / 4
    check("I_r2,err < 0.001", l10 < -3, f"log10 = {l10:.2f}")
    check("I_zero < 0.001", log10(96 * M1) - log10J < -3)
    # ---- Step 3 bullet claims (l.313-316) at the worst k (k=0, sigma=tau=sigma0) ----
    tau = sig = sig0
    D = (Q + 1) * (3 / tau + 8 * M1 / sig + 100) + 1e6 * M1 * (R0 + 2)**2 / (gam**2.5 * sig**2)
    B = ceil(1e4 * D)
    check("B >= 3e4/tau", B >= 3e4 / tau); check("B >= 1e10 gamma^{-5/2}", B >= 1e10 * gam**-2.5)
    check("B >= 1e10 (R0+2)^2", B >= 1e10 * (R0 + 2)**2); check("B >= 1e6 (Q+1)", B >= 1e6 * (Q + 1))
    check("sigma/B <= gamma sigma/32", 1 / B <= gam / 32)
    # ---- Step 8 (l.466-478) ----
    for y in [sig0, 1e-30, 1e-100]:   # compare D_k*y^2 with 1e36 M1^7 (no underflow)
        Dy2 = (Q + 1) * (3 * y + 8 * M1 * y + 100 * y * y) + 1e6 * M1 * (R0 + 2)**2 / gam**2.5
        check(f"D_k <= 1e36 M1^7/y^2 (y={y:.0e})", log10(Dy2) <= 36 + 7 * log10(M1), f"log10 D y^2={log10(Dy2):.2f}")
    check("B_k C_step <= 1e62 M1^11/y^2 coefficient", log10(1e41 * M1**7 * Cstep) <= 62 + 11 * log10(M1))
    check("1/y_{k+1} coefficient 1e6(Q+1)K M1^2 <= 1e21 M1^5", log10(1e6 * (Q + 1) * K * M1**2) <= 21 + 5 * log10(M1))
    log2A0 = log2(1e100) + 15 * log2(M1)
    worst = -1e9
    for W in list(np.linspace(10, 60, 26)) + [100, 1e3, 1e5, 1e8]:
        # exact upper bound: W' <= log2(1e21 M1^5) + 2 log2(1/s_N),
        # log2(1/s_N) <= W + N log2(B C_step), N <= 1e82 M1^14 2^{4W}, B C_step <= 1e62 M1^11 2^{2W}
        log2N = log2(1e82) + 14 * log2(M1) + 4 * W
        L = log2(1e62) + 11 * log2(M1) + 2 * W
        rhs_log2 = lse2(log2(log2(1e21 * M1**5)), 1 + log2(W), 1 + log2N + log2(L))
        worst = max(worst, rhs_log2 - (log2A0 + 5 * W))
    check("W_{k+1} <= A0 2^{5 W_k} (log2 margin)", worst <= 0, f"max log2(lhs/rhs) = {worst:.1f}")
    check("6 U_0 <= 1e4 M1", 6 * (log2A0 + 2) <= 1e4 * M1, f"6U0={6*(log2A0+2):.0f}")
final = 2 * (4e280)**(1 / 48)
check("2 (4e280)^{1/48} < 2e6 < 1e7", final < 2e6, f"= {final:.3e}")
# tower induction: 6(2^T + T) <= 2^{2^T} for T >= 16 (log2 form)
check("6(2^T+T) <= 12*2^T <= 2^(T+4) <= 2^(2^T), T>=16", all(log2(6) + T + log2(1 + T / 2**T) <= T + 4 <= 2**T for T in range(16, 200)))

print("=== heat-kernel facts of Step 2 (l.240-241) and Steps 4,6 ===")
s = 0.37
m1 = integrate.quad(lambda t: abs(t) * exp(-t * t / (4 * s)) / sqrt(4 * pi * s), -50, 50)[0]
check("int|t|p_s = 2 sqrt(s/pi)", abs(m1 - 2 * sqrt(s / pi)) < 1e-8)
check("int|p_s'| = 1/sqrt(pi s)", abs(2 / sqrt(4 * pi * s) - 1 / sqrt(pi * s)) < 1e-12)
xs = np.linspace(0, 30, 3001)
check("tail: erfc(a/(2 sqrt s)) <= e^{-a^2/(4s)}", np.all(erfc(xs) <= np.exp(-xs**2) + 1e-300))
m2 = integrate.quad(lambda r: r * r * exp(-r * r / (4 * s)) / (4 * pi * s) * 2 * pi, 0, 60)[0]
check("int|y|G_s = sqrt(pi s)", abs(m2 - sqrt(pi * s)) < 1e-8)
g1 = integrate.quad(lambda r: r / (2 * s) * r * exp(-r * r / (4 * s)) / (4 * pi * s) * 2 * pi, 0, 60)[0]
check("||grad G_s||_1 = sqrt(pi)/(2 sqrt s) < 1/sqrt s", abs(g1 - sqrt(pi) / (2 * sqrt(s))) < 1e-8 and g1 < 1 / sqrt(s))
check("||d_t p|| at var 3tau^2/4: 1/sqrt(3pi/4) <= 1", 1 / sqrt(3 * pi / 4) <= 1)
check("||grad p|| at 3sigma^2/4: sqrt(pi)/(2 sqrt(3/4)) <= 2", sqrt(pi) / (2 * sqrt(3 / 4)) <= 2)
check("||grad u_s||_2 <= sup_x x e^{-x^2 s^2} * (1/2) <= 1/(sqrt2 s)", exp(-0.5) / sqrt(2) * 0.5 <= 1 / sqrt(2))
check("shift ratio exp((2R0 s*s/(10R0) + (s/(10R0))^2)/(3 s^2)) <= 2", exp((0.2 + 0.01 / 100) / 3) <= 2)
check("315 >= 100 pi (overlap count)", 315 >= 100 * pi)
check("x^2 <= x - a(1-a) on [a,1-a]", np.all((lambda x: x * x <= x - (7/32 - 1e-6) * (1 - 7/32 + 1e-6) + 1e-15)(np.linspace(7/32 - 1e-6, 25/32 + 1e-6, 10001))))
check("2.9: sqrt3/B + 2sqrt(3/2)/B + 1/B <= 6/B", sqrt(3) + 2 * sqrt(1.5) + 1 <= 6, f"{sqrt(3)+2*sqrt(1.5)+1:.3f}")
check("16+2pi+40 < 63", 16 + 2 * pi + 40 < 63)
print("ALL CHECKS PASSED" if ok_all else "SOME CHECKS FAILED (see FAIL lines)")

print("=== checks of the revised text (research.md 14:02 version) ===")
aa = np.linspace(0, 1e3, 200001)
check("Step1 l.228: max(a,1/2) <= sqrt(a^2+1/4) <= a+1/2",
      np.all(np.maximum(aa, .5) <= np.sqrt(aa**2 + .25) + 1e-15) and np.all(np.sqrt(aa**2 + .25) <= aa + .5 + 1e-15))
check("Step1 l.228: alpha rising 0->1 on [1/8,7/8] with alpha'<=2 possible (needs 1/(3/4) <= 2)", 1 / 0.75 <= 2)
check("Step6 l.390: 16 tau^2 <= 1/(2B) when tau < 1/(1000B), B>=1", 16 / 1e6 <= 0.5)
check("Step6 l.397: 1/sqrt2 + 2 sqrt(3/2) + 1 <= 5", 1 / sqrt(2) + 2 * sqrt(1.5) + 1 <= 5, f"= {1/sqrt(2)+2*sqrt(1.5)+1:.3f}")
a = 7 / 32 - 1e-6
check("Step6 l.399: 0.5 + 5e-6 - a(1-a) < 0.34", 0.5 + 5e-6 - a * (1 - a) < 0.34, f"= {0.5+5e-6-a*(1-a):.4f}")
check("Step7 l.458: sqrt2(1+log(1+sqrt(J/2)))/sqrt(J) <= 10 J^{-1/4} on J in [1,1e300]",
      all(sqrt(2) * (1 + log(1 + sqrt(J / 2))) / sqrt(J) <= 10 * J**-0.25 for J in np.logspace(0, 300, 3001)))
check("Step7 l.460 constant 2*(2/3)*12*315*581*4 <= 1e8", 2 * (2 / 3) * 12 * 315 * 581 * 4 <= 1e8,
      f"= {2*(2/3)*12*315*581*4:.3e}")
print("ALL CHECKS PASSED" if ok_all else "SOME CHECKS FAILED (see FAIL lines)")
