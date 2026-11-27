"""Referee check of Neon Theorems 30.1(1) and 30.2(2a) on Z^2 (half-plane shifts):
 30.1(1): 4-sign words with <= 3 alternating epochs satisfy #empty_row <= C_row.
 30.2(2a): <= 5 epochs satisfy nc_VH <= VH and nc_HV <= HV.
Also evaluates nc_VH on Construct's P_2, P_R and Carbon's P_*.
"""
import random, sys
sys.path.insert(0, 'construct')
exec(open('construct/check_sec20.py').read().split('P2 = [')[0])   # hp_apply, z2_counts

def nc(word):
    xs = [a for k, a, s in word if k == 'V']; ys = [a for k, a, s in word if k == 'H']
    LH = sum(1 for k, a, s in word if k == 'H'); LV = len(word) - LH
    if not xs or not ys: return 0, 0
    cntVH = cntHV = 0
    for x0 in range(min(xs) - LH - 2, max(xs) + LH + 3):
        for y0 in range(min(ys) - LV - 2, max(ys) + LV + 3):
            x, y = x0, y0; seenV = seenH = False; vh = hv = False
            for kind, a, s in word:
                if kind == 'V':
                    if x == a:
                        seenV = True
                        if seenH: hv = True
                    if x >= a: y += s
                else:
                    if y == a:
                        seenH = True
                        if seenV: vh = True
                    if y >= a: x += s
            cntVH += vh; cntHV += hv
    return cntVH, cntHV

def VHcounts(word):
    VH = HV = 0
    for i, (k1, a1, s1) in enumerate(word):
        for (k2, a2, s2) in word[i + 1:]:
            if k1 == 'V' and k2 == 'H': VH += 1
            if k1 == 'H' and k2 == 'V': HV += 1
    return VH, HV

def rand_word(rnd, n_ep, start):
    w = []; kind = start
    for e in range(n_ep):
        for _ in range(rnd.randint(1, 3)):
            w.append((kind, rnd.randint(-3, 3), rnd.choice([1, -1])))
        kind = 'H' if kind == 'V' else 'V'
    return w

rnd = random.Random(11)
v1 = v2 = 0
for t in range(400):
    w = rand_word(rnd, rnd.randint(1, 3), rnd.choice('VH'))
    er, exr, ec, exc, C, X = z2_counts(w, R0=14, pad=30)
    if er > C: v1 += 1
print(f"30.1(1): 400 random 4-sign words with <=3 epochs: violations of #empty_row <= C_row = {v1}")
mx = 0.0
for t in range(400):
    w = rand_word(rnd, rnd.randint(1, 5), rnd.choice('VH'))
    a, b = nc(w); VH, HV = VHcounts(w)
    if a > VH or b > HV: v2 += 1
    if VH: mx = max(mx, a / VH)
print(f"30.2(2a): 400 random words with <=5 epochs: violations of nc_VH<=VH or nc_HV<=HV = {v2}, max nc_VH/VH = {mx:.3f}")
P2 = [('V', 0, -1), ('H', 0, -1), ('H', 0, -1), ('V', -1, 1), ('V', -1, 1), ('H', 1, 1)]
print("P_2 (4 epochs):", "nc_VH,nc_HV =", nc(P2), " VH,HV =", VHcounts(P2))
for R in [2, 3, 4]:
    w = [('V', 0, -1)]
    for s in range(1, R): w += [('H', 2 * s, -1)] * 2
    for s in range(1, R): w += [('V', -2 * s + 1, 1)] * 2
    w += [('H', 2 * R - 1, 1)]
    print(f"P_R R={R} (4 epochs):", "nc =", nc(w), " VH,HV =", VHcounts(w))
Pst = [('V',-1,1),('V',-2,-1),('H',1,1),('H',2,1),('V',-3,-1),('H',-4,1),('V',1,-1),('V',1,-1),('V',1,-1),('V',3,-1),('H',-1,-1)]
print("Carbon P_* (6 epochs):", "nc =", nc(Pst), " VH,HV =", VHcounts(Pst))
