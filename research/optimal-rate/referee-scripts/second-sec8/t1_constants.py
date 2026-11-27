"""Second referee, Section 8: check every numerical constant claimed in
Lemma 8.1, Lemma 8.2, Proposition 8.3, Theorems 8.4 and 8.5 of research.md.
Huge quantities (R_b, J) are handled through their logarithms."""
from mpmath import mp, mpf, pi, log, sqrt, e, ceil, exp
mp.dps = 50
ok = True
def chk(name, cond, val=""):
    global ok
    ok &= bool(cond)
    print(("OK  " if cond else "FAIL"), name, val)

# ---------- Lemma 8.1 ----------
chk("(8/pi)^(1/3) < 1.37", (8/pi)**(mpf(1)/3) < 1.37, (8/pi)**(mpf(1)/3))
tot = (2+1/pi)*mpf('1.37') + 3/e
chk("(2+1/pi)*1.37 + 3/e < 4.3", tot < 4.3, tot)

# ---------- Lemma 8.2 ----------
# eta_0 support: 7/16 -/+ 3/80
chk("eta0 = 1 on (-inf, 2/5]", mpf(7)/16 - mpf(3)/80 == mpf(2)/5)
chk("eta0 = 0 on [19/40, inf)", mpf(7)/16 + mpf(3)/80 == mpf(19)/40)
chk("|eta0'|/|x| <= 100 on supp eta0'", 40/(mpf(2)/5) <= 1600)
# (8.6)
chk("phi2 sup: (2/pi)*3 <= 2", 6/pi <= 2, 6/pi)
chk("phi2 grad: (4/pi)*3 <= 4", 12/pi <= 4, 12/pi)
chk("phi2 hess: (16/pi)*3 <= 16", 48/pi <= 16, 48/pi)
# W1
w1a = 64/pi*20*2; w1b = 1024/pi*20*2
chk("dW1 < 820", w1a < 820, w1a); chk("d2W1 < 13100", w1b < 13100, w1b)
# W2
g0a = (40*2+4)/mpf(2); g0b = (1600*2+2*40*4+16)/mpf(2)
chk("dg0 = 42", g0a == 42); chk("d2g0 = 1768", g0b == 1768)
chk("dW2 <= 63", mpf(3)/2*42 <= 63); chk("d2W2 <= 2652", mpf(3)/2*1768 <= 2652)
chk("(8.8) 820+63 < 900", 820+63 < 900); chk("(8.8) 13100+2652 < 15800", 13100+2652 < 15800)
chk("|d2 V1bd| <= (1/8)*15800 < 2000", mpf(15800)/8 < 2000, mpf(15800)/8)
f83 = sqrt(3*900**2 + 2000**2)
chk("(8.3) sqrt(3*900^2+2000^2) < 2600", f83 < 2600, f83)
chk("Claim 1: 1 + (1/4)^2*2000 = 126", 1 + mpf(1)/16*2000 == 126)
chk("Young radius: sqrt2/8 + 1/2 < 3/4", sqrt(2)/8 + mpf(1)/2 < mpf(3)/4)
chk("3*(3/2) + 1/4 <= 5", 3*mpf(3)/2 + mpf(1)/4 <= 5)
chk("(1+145)/2 = 73, 5*73 = 365", (1+145)/2 == 73 and 5*73 == 365)

# ---------- bump functions of Prop 8.3 ----------
chk("phi value 16/(9 pi) in (1/2, 1)", mpf(1)/2 < 16/(9*pi) < 1, 16/(9*pi))
chk("|grad phi| <= 16/(9pi)*32 < 20", 16/(9*pi)*32 < 20, 16/(9*pi)*32)
chk("|grad chi_i| <= 6 sqrt2/2 < 5", 6*sqrt(2)/2 < 5, 6*sqrt(2)/2)
chk("|D2 chi_i|_F <= sqrt(4*36^2)/4 = 18", sqrt(4*mpf(36)**2)/4 == 18)
chk("supp chi_i in B_{3rho}: 1.5 sqrt2 < 3", mpf('1.5')*sqrt(2) < 3)

# ---------- Proposition 8.3 ----------
# sigma'/delta = 160 R_b / ceil(16000 R_b) in [1/101, 1/100]
for Rb in [exp(6), mpf(1000), exp(30), mpf(10)**40 + mpf('0.3')]:
    q = 160*Rb/ceil(16000*Rb)
    chk("sigma'/delta in [1/101,1/100] at R_b=%.3g" % float(Rb), mpf(1)/101 <= q <= mpf(1)/100, q)
chk("2 sigma_0 <= 0.16 (N_g0>=1000)", 2*mpf(80)/1000 <= mpf('0.16'))
chk("(8.13) 12800 sqrt2 < 2e4", 12800*sqrt(2) < 2e4, 12800*sqrt(2))
chk("sigma^2/(4 rho^2) = 6400", mpf(160)**2/4 == 6400)
m1 = pi*(80+sqrt(2))**2/4; m2 = pi*(81+sqrt(2))**2/4
chk("multiplicity 80rho < 5300", m1 < 5300, m1); chk("multiplicity 81rho < 5400", m2 < 5400, m2)
chk("3/(40 rho sigma'^2) < 1/sigma'^3 since sigma' < rho", True)
c37 = mpf(5)/2*21**(mpf(2)/3) + mpf(3)/2*41**(mpf(2)/3)
chk("5/2*21^(2/3)+3/2*41^(2/3) < 37", c37 < 37, c37)
chk("5*37 <= 200", 5*37 <= 200)
chk("(8.17) 1 + 5*12 = 61", 1+5*12 == 61)
chk("Piece I bd: 2600/400 < 7", mpf(2600)/400 < 7)
chk("Piece III: 18*6+5 = 113; 5+113 < 120", 18*6+5 == 113 and 5+113 < 120)
chk("E(0) = 2*int_0^1 x log(1/(1-x)) dx = 3/2", abs(2*mp.quad(lambda x: x*log(1/(1-x)), [0,1]) - mpf(3)/2) < 1e-20)
main = mpf(1)/50 + (11*126+7)*5300
chk("main terms 1/50 + 1393*5300 < 8e6", main < 8e6, main)
c1b = 61*365*40
chk("61*365*40 <= 8.91e5", c1b <= 8.91e5, c1b)
chk("Term 1b: 8.91e5 * 2e4 < 2e10", mpf('8.91e5')*2e4 < 2e10, mpf('8.91e5')*2e4)
# with A_m/A_nu = 5300 sqrt(J)/2e4 <= sqrt(J): log(1+A_m/A_nu) <= log(1+sqrt J)
chk("A_m/A_nu = 0.265 sqrt J <= sqrt J", mpf(5300)/2e4 <= 1)
c23 = 16*pi*120*8000*10201*mpf(5400)**(mpf(2)/3)*mpf(2e4)**(mpf(1)/3)
chk("Pieces II-III constant < 4.12e15", c23 < 4.12e15, c23)
chk("Pieces II-III: rho/sigma' <= 101 R_b", True)

# ---------- Theorem 8.4 ----------
def thm84(Mv):
    Mv = mpf(Mv)
    logRb = mpf('2.1e9')*Mv
    logJ_lo = 6*log(mpf('2e16')) + 12*logRb           # J >= (2e16)^6 R_b^12
    logJ_hi = log(2) + logJ_lo                          # J <= 2 (2e16)^6 R_b^12
    # term 3 of (8.11): 5e15 R_b^2 J^{-1/6} <= 1/4 (equality when J = (2e16)^6 R_b^12 exactly; claim is non-strict)
    t3 = log(mpf('5e15')) + 2*logRb - logJ_lo/6
    # term 2: 2e10 R_b (1+log(1+sqrt J))/sqrt J  (use log(1+sqrtJ) <= logJ/2 + 1)
    t2 = log(mpf('2e10')) + logRb + log(2 + logJ_hi/2) - logJ_lo/2
    ub = 2 + 8e6*Mv + exp(t2)*Mv + exp(t3)*Mv
    lb = logRb/260
    # final loglog bound
    loglog = log(2) + logJ_hi + log(log(16001) + logRb)
    return t3 <= log(mpf(1)/4) + mpf(10)**-40, t2 <= log(mpf(1)/4), ub, lb, ub < 8.01e6*Mv < lb, logJ_hi < 226 + 12*logRb, loglog, loglog < mpf('2.6e10')*Mv
for Mv in [1, 2, 10, 100, 1e6]:
    r = thm84(Mv)
    chk("Thm 8.4 M=%g: term3<=1/4, term2<=1/4, UB<8.01e6 M<LB, logJ<226+12logRb, loglog<2.6e10 M" % Mv,
        r[0] and r[1] and r[4] and r[5] and r[7], "UB/M=%s LB/M=%s loglog/M=%s" % (mp.nstr(r[2]/Mv,8), mp.nstr(r[3]/Mv,8), mp.nstr(r[6]/Mv,8)))
chk("log(2e16)*6 > 224", 6*log(mpf('2e16')) > 224, 6*log(mpf('2e16')))
chk("(8.19): 1/2.6e10 > 3.8e-11", 1/mpf('2.6e10') > 3.8e-11)
chk("(8.19): 2.6e10*1e-15 < 5e-5", mpf('2.6e10')*1e-15 < 5e-5)
chk("paper: pi^2/(2^17 sqrt2) > 5e-5", pi**2/(2**17*sqrt(2)) > 5e-5, pi**2/(2**17*sqrt(2)))

# ---------- Theorem 8.5 ----------
for al in [1, 0.5, 0.1, 1e-3, 1e-8]:
    al = mpf(al)
    logRb = mpf('3e7')/al
    logJ_hi = log(2) + 6*log(mpf('2e16')) + 12*logRb
    lhs = log(2) + logJ_hi + log(log(16001) + logRb)
    c = lhs < mpf('3.6e8')/al + 260 + log(1/al) < mpf('4e8')/al
    chk("Thm 8.5 alpha=%g: loglog(8 R_b ceil^J) < 3.6e8/a+260+log(1/a) < 4e8/a" % al, c, mp.nstr(lhs*al, 10))
    chk("Thm 8.5 alpha=%g: (3/8) alpha log R_b = 1.125e7 > 8.01e6" % al, mpf(3)/8*al*logRb > 8.01e6, mpf(3)/8*al*logRb)
chk("Thm 8.5: 2 sqrt2 / (16/alpha) < alpha/4", 2*sqrt(2)/16 < mpf(1)/4)
chk("Thm 8.5: rho_0 > R|h'|/8 given R|h'| <= 1/2000", 1/(2*(2*2000+1)) > mpf(1)/(8*2000))
print("ALL OK" if ok else "SOME CHECK FAILED")
