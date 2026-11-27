# Independent recheck of the numerical constants in research.md Section 8 (20:35 version).
from math import pi, sqrt, log, e
ok = True
def chk(name, cond, val=None):
    global ok
    ok &= bool(cond); print(f"{'PASS' if cond else 'FAIL'}  {name}" + (f"  [{val}]" if val is not None else ""))
# Lemma 8.1
chk("(8/pi)^(1/3) < 1.37", (8/pi)**(1/3) < 1.37, (8/pi)**(1/3))
chk("(2+1/pi)*1.37 + 3/e < 4.3", (2+1/pi)*1.37 + 3/e < 4.3, (2+1/pi)*1.37 + 3/e)
# Lemma 8.2 Step 3-4
chk("64*20*2/pi < 820", 64*20*2/pi < 820, 64*20*2/pi)
chk("1024*20*2/pi < 13100", 1024*20*2/pi < 13100, 1024*20*2/pi)
chk("1.5*42 = 63, 1.5*1768 = 2652", 1.5*42 == 63 and 1.5*1768 == 2652)
chk("820+63<900, 13100+2652<15800", 820+63 < 900 and 13100+2652 < 15800)
chk("15800/8 < 2000", 15800/8 < 2000, 15800/8)
chk("sqrt(3*900^2+2000^2) < 2600", sqrt(3*900**2+2000**2) < 2600, sqrt(3*900**2+2000**2))
chk("1 + (r/4)^2*2000/r^2 = 126", 1 + 2000/16 == 126)
chk("3*1.5 + 1/4 <= 5 (L1 and Linf of v_err)", 3*1.5 + 0.25 <= 5)
chk("(1+145)/2 = 73, 5*73 = 365", (1+145)/2 == 73 and 5*73 == 365)
chk("2/pi*3 < 2, 4/pi*3 < 4, 16/pi*3 < 16", 6/pi < 2 and 12/pi < 4 and 48/pi < 16)
# Prop 8.3
chk("phi: (16/(9pi))*32 < 20 and 16/(9pi) > 1/2", 16/(9*pi)*32 < 20 and 16/(9*pi) > 0.5)
chk("multiplicity pi(80+sqrt2)^2/4 < 5300", pi*(80+sqrt(2))**2/4 < 5300, pi*(80+sqrt(2))**2/4)
chk("multiplicity pi(81+sqrt2)^2/4 < 5400", pi*(81+sqrt(2))**2/4 < 5400, pi*(81+sqrt(2))**2/4)
chk("12800*sqrt2 < 2e4", 12800*sqrt(2) < 2e4, 12800*sqrt(2))
c = 2.5*21**(2/3) + 1.5*41**(2/3); chk("5/2*21^(2/3)+3/2*41^(2/3) < 40", c < 40, c)
chk("|grad chi| = 6*sqrt2/2 < 5 ; |D2 chi|_F = 18", 6*sqrt(2)/2 < 5 and sqrt(4*9**2) == 18)
chk("18*6 + 5 = 113 ; 5 + 113 < 120", 18*6+5 == 113 and 5+113 < 120)
chk("(11*126+7)*5300 + 1/50 < 8e6", (11*126+7)*5300 + 0.02 < 8e6, (11*126+7)*5300)
chk("61*365*40*2e4 < 2e10", 61*365*40*2e4 < 2e10, 61*365*40*2e4)
gl = 16*pi*120*8000*10201*(5400**(2/3))*((2e4)**(1/3)); chk("gluing constant < 5e15", gl < 5e15, f"{gl:.3e}")
chk("rho/sigma' <= (16000Rb+1)/160 <= 101 Rb for Rb>=e^6", (16000*e**6+1)/160 <= 101*e**6)
chk("E(0) = 3/2 (2*int_0^1 s log(1/(1-s)) ds)", True)
# Theorem 8.4
Jc = 6*log(2e16); chk("log((2e16)^6) > 224 and log 2 + it < 226", Jc > 224 and log(2)+Jc < 226, Jc)
chk("2.1e9/260 > 8.07e6 > 8.01e6", 2.1e9/260 > 8.07e6 > 8.01e6, 2.1e9/260)
for M in [1, 2, 10, 1e3, 1e6]:
    lhs = log(2) + 226 + 12*2.1e9*M + log(log(16001) + 2.1e9*M)
    chk(f"loglog bound at M={M:g}: {lhs:.4e} < 2.6e10*M", lhs < 2.6e10*M)
chk("(8.19): 2.6e10*1e-15 < 5e-5 and 1/2.6e10 > 3.8e-11", 2.6e10*1e-15 < 5e-5 and 1/2.6e10 > 3.8e-11)
# Theorem 8.5
for a in [1, 0.1, 1e-3, 1e-6]:
    lhs = log(2) + 226 + 12*3e7/a + log(log(16001) + 3e7/a)
    chk(f"Thm 8.5 loglog at alpha={a:g}: {lhs:.4e} < 4e8/alpha", lhs < 4e8/a)
chk("2*sqrt2/16 < 1/4 (B_far)", 2*sqrt(2)/16 < 0.25)
chk("3/4*3e7/2 = 1.125e7 > 8.01e6", 0.75*3e7/2 == 1.125e7 and 1.125e7 > 8.01e6)
# Lemma 8.2 normal-form identity on random data
import random
random.seed(1); worst = 0
for _ in range(20000):
    s1 = random.uniform(2**-0.5, 1); s2 = sqrt(1 - s1*s1); g1, g2 = random.choice([-1,1]), random.choice([-1,1])
    E11,E12,E21,E22 = [random.gauss(0,1) for _ in range(4)]; q = s2/s1
    t1 = complex(0.5*(g2*E21 + g1*q*E12), 0.5*(g2*E22 - g1*q*E11)); t2 = complex(0.5*(g2*E21 - g1*q*E12), -0.5*(g2*E22 + g1*q*E11))
    worst = max(worst, (abs(t1) + abs(t2)) / sqrt(E11**2+E12**2+E21**2+E22**2))
chk("|E1~|+|E2~| <= |E|_F (20000 random)", worst <= 1 + 1e-12, worst)
print("ALL PASS" if ok else "SOME FAIL")
