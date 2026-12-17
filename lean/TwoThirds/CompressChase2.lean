import TwoThirds.CompressChase

/-!
# Lemma 3.2: one packing round moves the slot strips into the next ones (`.tex` line 366)

A packing round (`Compress_packStep`, with `θ = H - d`) maps the slot strips after `r` rounds
into the slot strips after `r + 1` rounds: the strips of the lower rectangles stay, and those of
the upper rectangles move by `(-u, -d)` modulo `H`, next to the lower ones
(`Compress_slots_fwd`).
-/

noncomputable section

open Set MeasureTheory

namespace TwoThirds

open Superexponential (TwoTorus column)

/-- A slot strip of height `u` at row `m`, in a listed column, lies in the slot strips of height
`2u` of the next round when `m / 2` is a listed row. -/
theorem Compress_slots_of {α g B a u : ℝ} {N K P Q m : ℕ} (hu : 0 < u) (j : ℕ) (hj : j < 2 * N)
    (hm : m / 2 ∈ Compress_ksAll K P Q) {w : TwoTorus}
    (hw : w ∈ rect (α - g - 2 * u + j * B + (B - a)) (0 + m * u) a u) :
    w ∈ Compress_slots α g B a (2 * N) (2 * u) (Compress_ksAll K P Q) := by
  refine ⟨_, List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩, m / 2, hm,
    Compress_rect_mono le_rfl le_rfl ?_ ?_ hw⟩
  · have c : ((2 * (m / 2) : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.mul_div_le m 2
    push_cast at c
    nlinarith
  · have c : ((m + 1 : ℕ) : ℝ) ≤ ((2 * (m / 2) + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega)
    push_cast at c
    nlinarith

/-- One packing round maps the slot strips after `r` rounds into those after `r + 1` rounds. Here
`u` is the side of the pieces, `d = P u`, `1 = 2K u`, `H = 2 Hv u`, the rectangles have height
`2Q u ≤ P u`, and the packed rectangles have `N` columns of width `B`. -/
theorem Compress_slots_fwd {α g B a u d H : ℝ} {N K Hv P Q : ℕ} (hB : 0 < B) (haB : a ≤ B)
    (hg : 0 ≤ g) (hu : 0 < u) (hNB : (N : ℝ) * B = u) (hK : ((2 * K : ℕ) : ℝ) * u = 1)
    (hHv : (Hv : ℝ) * (2 * u) = H) (hP : (P : ℝ) * u = d) (hP0 : 0 < P) (hQP : 2 * Q ≤ P)
    (hPHv : P ∣ Hv) (hHvK : Hv ∣ K) (hα₀ : 0 ≤ α - g - 2 * u) (hα₁ : α + u ≤ 1)
    {z : TwoTorus} (hz : z ∈ Compress_slots α g B a N u (Compress_ksAll (2 * K) P (2 * Q))) :
    Compress_packStep α g u 0 d (H - d) (Compress_ks (2 * K) P (2 * Q)) z ∈
      Compress_slots α g B a (2 * N) (2 * u) (Compress_ksAll K P Q) := by
  set ks := Compress_ks (2 * K) P (2 * Q) with hks
  have hK2 : (K : ℝ) * (2 * u) = 1 := by push_cast at hK; linarith
  have hHu : ((2 * Hv : ℕ) : ℝ) * u = H := by push_cast; linarith
  have hR' : ∀ w, up (-H) w ∈ Compress_rows α u 0 u ks ↔ w ∈ Compress_rows α u 0 u ks :=
    fun w => by
      have := Compress_ks_per (Q := 2 * Q) hK hHu (Nat.mul_dvd_mul_left 2 hPHv)
        (Nat.mul_dvd_mul_left 2 hHvK) α 0 (-1) w
      simpa using this
  have hRset := Compress_rows_down (d := d) hR'
  rw [Compress_packStep_cycle hR']
  simp only [Function.comp_apply]
  obtain ⟨b, hb, k, hk, hzk⟩ := hz
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hb
  rw [List.mem_range] at hj
  obtain ⟨hk1, hk2⟩ := Compress_mem_ksAll.1 hk
  have hjN : (j : ℝ) * B + B ≤ u := by
    have : ((j + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hj
    push_cast at this
    nlinarith
  have hj0 : (0 : ℝ) ≤ j * B := mul_nonneg (Nat.cast_nonneg j) hB.le
  have hk1' : (0 : ℝ) + k * u + u ≤ 1 := by
    have : ((k + 1 : ℕ) : ℝ) ≤ ((2 * K : ℕ) : ℝ) := by exact_mod_cast hk1
    push_cast at this hK ⊢
    nlinarith
  have nR : z ∉ Compress_rows α u 0 u ks := fun ⟨m, _, h⟩ =>
    Compress_rect_disj (x := α - g - u + j * B + (B - a)) (w := a) (x' := α) (w' := u)
      (by linarith) (by linarith) hzk h
  have nL : z ∉ Compress_rows (α - g - 2 * u) u 0 u ks := fun ⟨m, _, h⟩ =>
    Compress_rect_disj (x := α - g - 2 * u) (w := u) (x' := α - g - u + j * B + (B - a)) (w' := a)
      (by linarith) (by linarith) h hzk
  have hPK : 2 * P ∣ 2 * K := Nat.mul_dvd_mul_left 2 (dvd_trans hPHv hHvK)
  rcases lt_or_ge (k % (2 * P)) P with hlow | hup
  · -- a strip of a lower rectangle stays
    have nA : z ∉ Compress_rows (α - g - u) u (0 + d) u ks := by
      rintro ⟨m, hm, h⟩
      obtain ⟨-, hm2⟩ := Compress_mem_ks.1 hm
      have htopm := Compress_ks_top hQP hPK hm
      have e : (0 : ℝ) + d + m * u = 0 + ((P + m : ℕ) : ℝ) * u := by
        push_cast
        rw [← hP]
        ring
      rw [e] at h
      have htop' : (0 : ℝ) + ((P + m : ℕ) : ℝ) * u + u ≤ 1 := by
        have : ((m + P + 1 : ℕ) : ℝ) ≤ ((2 * K : ℕ) : ℝ) := by exact_mod_cast htopm
        push_cast at this hK ⊢
        nlinarith
      have hkm := Compress_rect_idx hu le_rfl hk1' htop' hzk h
      have hmod : (P + m) % (2 * P) = P + m % (2 * P) := by
        have h0 := Nat.div_add_mod m (2 * P)
        rw [show P + m = 2 * P * (m / (2 * P)) + (P + m % (2 * P)) by omega, Nat.mul_add_mod,
          Nat.mod_eq_of_lt (by omega)]
      rw [hkm, hmod] at hlow
      omega
    rw [ex_none nA nR, ex_none nL nR]
    refine Compress_slots_of hu (j + N) (by omega) (Compress_idx_lower hk1 hlow hk2) ?_
    have e : α - g - 2 * u + ((j + N : ℕ) : ℝ) * B + (B - a) = α - g - u + j * B + (B - a) := by
      push_cast
      rw [add_mul, hNB]
      ring
    rw [e]
    exact hzk
  · -- a strip of an upper rectangle moves next to the lower one
    obtain ⟨hPk, hm, hm2⟩ := Compress_idx_upper hk1 hup hk2 hP0
    have hA : z ∈ Compress_rows (α - g - u) u (0 + d) u ks := by
      refine ⟨k - P, hm, Compress_rect_mono (by linarith) (by linarith) (le_of_eq ?_)
        (le_of_eq ?_) hzk⟩
      · rw [Nat.cast_sub hPk, ← hP]
        ring
      · rw [Nat.cast_sub hPk, ← hP]
        ring
    have hR1 : z + (pt (u + g) 0 + ((0 : UnitAddCircle), ((H - d : ℝ) : UnitAddCircle))) ∈
        Compress_rows α u 0 u ks := by
      rw [← hRset]
      show down (H - d) (z + (pt (u + g) 0 + ((0 : UnitAddCircle), ((H - d : ℝ) : UnitAddCircle))))
        ∈ Compress_rows α u (0 + d) u ks
      have e : down (H - d) (z + (pt (u + g) 0 +
          ((0 : UnitAddCircle), ((H - d : ℝ) : UnitAddCircle)))) = z + pt (u + g) 0 := by
        refine Prod.ext ?_ ?_ <;> simp [down, pt]
      rw [e]
      obtain ⟨m', hm', h'⟩ := hA
      refine ⟨m', hm', ?_⟩
      have := add_mem_rect (u + g) h'
      rwa [show α - g - u + (u + g) = α by ring] at this
    have nL1 : z + (pt (u + g) 0 + ((0 : UnitAddCircle), ((H - d : ℝ) : UnitAddCircle))) ∉
        Compress_rows (α - g - 2 * u) u 0 u ks := fun ⟨m, _, h⟩ => by
      obtain ⟨m', _, h'⟩ := hR1
      exact Compress_rect_disj (x := α - g - 2 * u) (w := u) (x' := α) (w' := u)
        (by linarith) (by linarith) h h'
    rw [ex_left hA, ex_right nL1 hR1]
    have ev : z + (pt (u + g) 0 + ((0 : UnitAddCircle), ((H - d : ℝ) : UnitAddCircle))) -
        pt (2 * u + g) 0 = up H (z + pt (-u) (-d)) := by
      refine Prod.ext ?_ ?_
      · simp only [up, pt, Prod.fst_add, Prod.fst_sub, AddCircle.coe_zero, add_zero]
        rw [add_sub_assoc, ← AddCircle.coe_sub, show u + g - (2 * u + g) = -u by ring]
      · simp only [up, pt, Prod.snd_add, Prod.snd_sub, AddCircle.coe_zero, zero_add, sub_zero]
        rw [add_assoc, ← AddCircle.coe_add, show -d + H = H - d by ring]
    rw [ev]
    have key := Compress_slots_per (α := α) (g := g) (B := B) (a := a) (N := 2 * N) (Q := Q)
      hK2 hHv hPHv hHvK 1 (z + pt (-u) (-d))
    rw [Int.cast_one, one_mul] at key
    rw [key]
    refine Compress_slots_of hu j (by omega) hm2 ?_
    have := Compress_add_rect (a := -u) (b := -d) hzk
    have e1 : α - g - 2 * u + (j : ℝ) * B + (B - a) = α - g - u + j * B + (B - a) + -u := by ring
    have e2 : (0 : ℝ) + ((k - P : ℕ) : ℝ) * u = 0 + k * u + -d := by
      rw [Nat.cast_sub hPk, ← hP]
      ring
    rw [e1, e2]
    exact this

end TwoThirds
