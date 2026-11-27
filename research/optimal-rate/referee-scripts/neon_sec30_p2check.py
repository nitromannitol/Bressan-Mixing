"""Construct 20.1's P_2 against Neon §30: nc_VH + E_fresh vs VH under blow-up, and P_2 padded to 6 epochs
(an initial H step and a trailing V step change neither M_row nor C_row)."""
exec(open('neon_sec30_more.py').read().split('rnd = random.Random(30)')[0])
P2 = [('V', 0, -1), ('H', 0, -1), ('H', 0, -1), ('V', -1, 1), ('V', -1, 1), ('H', 1, 1)]
for M in [1, 2, 3, 4]:
    w = [(k, M * a, s) for k, a, s in P2 for _ in range(M)]
    er, exr, ef = row_counts(w, fresh=True); C, X, VH = CX(w); o = nc_signed(w)
    print(f"P_2^({M}): nc_VH={o['VH']} E_fresh={ef} sum={o['VH'] + ef} VH={VH}; #empty_row-C_row={er - C}")
for pad in [('H', 5, 1), ('H', -7, -1)]:
    w6 = [pad] + P2 + [('V', 9, 1)]
    er, exr, ef = row_counts(w6); C, X, VH = CX(w6)
    print(f"P_2 padded to 6 epochs with {pad} first, ('V',9,1) last: #empty_row={er} C_row={C} (excess {er - C})")
