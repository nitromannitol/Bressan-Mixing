import TwoThirds.CompressChase2

/-!
# Lemma 3.2: the inverse packing round (`.tex` lines 366, 368)

* An exchange of `A` with `A + v` is an involution (`Compress_ex_invol`).
* A strip of height `2u` off its middle line is one of its two halves (`Compress_split`).
* The inverse of a packing round maps the slot strips after `r + 1` rounds, off the lines of the
  pieces, into those after `r` rounds (`Compress_slots_bwd`).
-/

noncomputable section

open Set MeasureTheory

namespace TwoThirds

open Superexponential (TwoTorus column)

/-- An exchange of `A` with `A' = A + v`, disjoint from `A`, is an involution. -/
theorem Compress_ex_invol {A A' : Set TwoTorus} {v : TwoTorus} (hv : ∀ z ∈ A, z + v ∈ A')
    (hv' : ∀ z ∈ A', z - v ∈ A) (hd : ∀ z ∈ A, z ∉ A') (z : TwoTorus) :
    exchange A A' v (exchange A A' v z) = z := by
  by_cases h1 : z ∈ A
  · rw [ex_left h1, ex_right (fun h => hd _ h (hv z h1)) (hv z h1), add_sub_cancel_right]
  by_cases h2 : z ∈ A'
  · rw [ex_right h1 h2, ex_left (hv' z h2), sub_add_cancel]
  · rw [ex_none h1 h2, ex_none h1 h2]

/-- A strip of height `2u` off its middle line lies in one of its two halves. -/
theorem Compress_split {b a u : ℝ} {k : ℕ} (hb : 0 ≤ b) (hba : b + a ≤ 1) (hu : 0 < u)
    (htop : 0 + k * (2 * u) + 2 * u ≤ 1) {w : TwoTorus}
    (hw : w ∈ rect b (0 + k * (2 * u)) a (2 * u)) (hl : rep w.2 ≠ (2 * k + 1) * u) :
    w ∈ rect b (0 + ((2 * k : ℕ) : ℝ) * u) a u ∨
      w ∈ rect b (0 + ((2 * k + 1 : ℕ) : ℝ) * u) a u := by
  have hk0 : (0 : ℝ) ≤ k * (2 * u) := mul_nonneg (Nat.cast_nonneg k) (by linarith)
  rw [Compress_mem_rect hb hba (by linarith) htop] at hw
  rcases lt_or_gt_of_ne hl with h | h
  · left
    rw [Compress_mem_rect hb hba (by push_cast; linarith) (by push_cast; linarith)]
    push_cast
    exact ⟨hw.1, by linarith [hw.2.1], by linarith⟩
  · right
    rw [Compress_mem_rect hb hba (by push_cast; linarith) (by push_cast; linarith)]
    push_cast
    exact ⟨hw.1, by linarith, by linarith [hw.2.2]⟩

/-- A strip of width `a` at the right of the column `j < N` of the packed rectangles, in a listed
row, is in the slot strips. -/
theorem Compress_slots_mem {α g B a u : ℝ} {N : ℕ} {ks : List ℕ} {j k : ℕ} (hj : j < N)
    (hk : k ∈ ks) {w : TwoTorus}
    (hw : w ∈ rect (α - g - u + j * B + (B - a)) (0 + k * u) a u) :
    w ∈ Compress_slots α g B a N u ks :=
  ⟨_, List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩, k, hk, hw⟩

/-- The inverse of a packing round with `θ = H - d` (the same offset, `.tex` line 368): the two
exchanges of `Compress_packStep_cycle` in the opposite order. -/
def Compress_packInv (α g u y₀ d H : ℝ) (ks : List ℕ) : TwoTorus → TwoTorus :=
  exchange (Compress_rows (α - g - u) u (y₀ + d) u ks) (Compress_rows α u y₀ u ks)
      (pt (u + g) 0 + ((0 : UnitAddCircle), ((H - d : ℝ) : UnitAddCircle))) ∘
    exchange (Compress_rows (α - g - 2 * u) u y₀ u ks) (Compress_rows α u y₀ u ks)
      (pt (2 * u + g) 0)

theorem Compress_packInv_spec {α g u y₀ d H : ℝ} {ks : List ℕ} (hu : 0 < u) (hg : 0 ≤ g)
    (hα₀ : 0 ≤ α - g - 2 * u) (hα₁ : α + u ≤ 1)
    (hper : ∀ w, up (-H) w ∈ Compress_rows α u y₀ u ks ↔ w ∈ Compress_rows α u y₀ u ks) :
    (∀ z, Compress_packInv α g u y₀ d H ks (Compress_packStep α g u y₀ d (H - d) ks z) = z) ∧
      ∀ z, Compress_packStep α g u y₀ d (H - d) ks (Compress_packInv α g u y₀ d H ks z) = z := by
  have hRset := Compress_rows_down (d := d) hper
  have hvL : ∀ z ∈ Compress_rows (α - g - 2 * u) u y₀ u ks,
      z + pt (2 * u + g) 0 ∈ Compress_rows α u y₀ u ks := by
    rintro z ⟨k, hk, h⟩
    refine ⟨k, hk, ?_⟩
    have := add_mem_rect (2 * u + g) h
    rwa [show α - g - 2 * u + (2 * u + g) = α by ring] at this
  have hvL' : ∀ z ∈ Compress_rows α u y₀ u ks,
      z - pt (2 * u + g) 0 ∈ Compress_rows (α - g - 2 * u) u y₀ u ks := by
    rintro z ⟨k, hk, h⟩
    refine ⟨k, hk, ?_⟩
    have := sub_mem_rect (2 * u + g) h
    rwa [show α - (2 * u + g) = α - g - 2 * u by ring] at this
  have hdL : ∀ z ∈ Compress_rows (α - g - 2 * u) u y₀ u ks, z ∉ Compress_rows α u y₀ u ks := by
    rintro z ⟨k, -, h⟩ ⟨m, -, h'⟩
    exact Compress_rect_disj (x := α - g - 2 * u) (w := u) (x' := α) (w' := u)
      (by linarith) (by linarith) h h'
  have hvA : ∀ z ∈ Compress_rows (α - g - u) u (y₀ + d) u ks,
      z + (pt (u + g) 0 + ((0 : UnitAddCircle), ((H - d : ℝ) : UnitAddCircle))) ∈
        Compress_rows α u y₀ u ks := by
    intro z hz
    rw [← hRset]
    show down (H - d) (z + (pt (u + g) 0 + ((0 : UnitAddCircle), ((H - d : ℝ) : UnitAddCircle))))
      ∈ Compress_rows α u (y₀ + d) u ks
    have e : down (H - d) (z + (pt (u + g) 0 +
        ((0 : UnitAddCircle), ((H - d : ℝ) : UnitAddCircle)))) = z + pt (u + g) 0 := by
      refine Prod.ext ?_ ?_ <;> simp [down, pt]
    rw [e]
    have := (Compress_rows_trans (b := α - g - u) (c := u + g) (z := z)).2 hz
    rwa [show α - g - u + (u + g) = α by ring] at this
  have hvA' : ∀ z ∈ Compress_rows α u y₀ u ks,
      z - (pt (u + g) 0 + ((0 : UnitAddCircle), ((H - d : ℝ) : UnitAddCircle))) ∈
        Compress_rows (α - g - u) u (y₀ + d) u ks := by
    intro z hz
    rw [← hRset] at hz
    have e : z - (pt (u + g) 0 + ((0 : UnitAddCircle), ((H - d : ℝ) : UnitAddCircle))) =
        down (H - d) z - pt (u + g) 0 := by
      refine Prod.ext ?_ ?_ <;> simp [down, pt]
    rw [e]
    refine (Compress_rows_trans (b := α - g - u) (c := u + g)).1 ?_
    rw [sub_add_cancel, show α - g - u + (u + g) = α by ring]
    exact hz
  have hdA : ∀ z ∈ Compress_rows (α - g - u) u (y₀ + d) u ks, z ∉ Compress_rows α u y₀ u ks := by
    rintro z ⟨k, -, h⟩ ⟨m, -, h'⟩
    exact Compress_rect_disj (x := α - g - u) (w := u) (x' := α) (w' := u)
      (by linarith) (by linarith) h h'
  have iL := Compress_ex_invol hvL hvL' hdL
  have iA := Compress_ex_invol hvA hvA' hdA
  refine ⟨fun z => ?_, fun z => ?_⟩ <;>
    simp only [Compress_packStep_cycle hper, Compress_packInv, Function.comp_apply]
  · rw [iL, iA]
  · rw [iA, iL]

/-- The inverse of a packing round maps the slot strips after `r + 1` rounds, off the middle lines
of their pieces, into the slot strips after `r` rounds (the hypotheses of `Compress_slots_fwd`). -/
theorem Compress_slots_bwd {α g B a u d H : ℝ} {N K Hv P Q : ℕ} (hB : 0 < B) (haB : a ≤ B)
    (hg : 0 ≤ g) (hu : 0 < u) (hNB : (N : ℝ) * B = u) (hK : ((2 * K : ℕ) : ℝ) * u = 1)
    (hHv : (Hv : ℝ) * (2 * u) = H) (hP : (P : ℝ) * u = d) (hQP : 2 * Q ≤ P)
    (hPHv : P ∣ Hv) (hHvK : Hv ∣ K) (hα₀ : 0 ≤ α - g - 2 * u) (hα₁ : α + u ≤ 1)
    {w : TwoTorus} (hw : w ∈ Compress_slots α g B a (2 * N) (2 * u) (Compress_ksAll K P Q))
    (hl : ∀ k : ℕ, rep w.2 ≠ (2 * k + 1) * u) :
    Compress_packInv α g u 0 d H (Compress_ks (2 * K) P (2 * Q)) w ∈
      Compress_slots α g B a N u (Compress_ksAll (2 * K) P (2 * Q)) := by
  have hHu : ((2 * Hv : ℕ) : ℝ) * u = H := by push_cast; linarith
  have hPK : 2 * P ∣ 2 * K := Nat.mul_dvd_mul_left 2 (dvd_trans hPHv hHvK)
  obtain ⟨b, hb, k, hk, hwk⟩ := hw
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hb
  rw [List.mem_range] at hj
  obtain ⟨hk1, hk2⟩ := Compress_mem_ksAll.1 hk
  have hj2 : (j : ℝ) * B + B ≤ 2 * u := by
    have : ((j + 1 : ℕ) : ℝ) ≤ ((2 * N : ℕ) : ℝ) := by exact_mod_cast hj
    push_cast at this
    nlinarith
  have hj0 : (0 : ℝ) ≤ j * B := mul_nonneg (Nat.cast_nonneg j) hB.le
  have htop : (0 : ℝ) + k * (2 * u) + 2 * u ≤ 1 := by
    have : ((k + 1 : ℕ) : ℝ) ≤ K := by exact_mod_cast hk1
    push_cast at this hK
    nlinarith
  obtain ⟨m, hmk, hwm⟩ : ∃ m : ℕ, m / 2 = k ∧
      w ∈ rect (α - g - 2 * u + j * B + (B - a)) (0 + m * u) a u := by
    rcases Compress_split (b := α - g - 2 * u + j * B + (B - a)) (by linarith) (by linarith) hu
      htop hwk (hl k) with h | h
    · exact ⟨2 * k, by omega, h⟩
    · exact ⟨2 * k + 1, by omega, h⟩
  have hm1 : m < 2 * K := by omega
  have hmd : m % (2 * P) / 2 = m / 2 % P := Nat.mod_mul_right_div_self m 2 P
  rw [hmk] at hmd
  have hm2 : m % (2 * P) < 2 * Q := by omega
  have hmP : m % P < 2 * Q := by
    have h1 : m % (2 * P) % P = m % P := Nat.mod_mod_of_dvd _ (Dvd.intro_left 2 rfl)
    have h2 : m % (2 * P) % P ≤ m % (2 * P) := Nat.mod_le _ _
    omega
  have hmks : m ∈ Compress_ks (2 * K) P (2 * Q) := Compress_mem_ks.2 ⟨hm1, hm2⟩
  have hmA : m ∈ Compress_ksAll (2 * K) P (2 * Q) := Compress_mem_ksAll.2 ⟨hm1, hmP⟩
  simp only [Compress_packInv, Function.comp_apply]
  rcases lt_or_ge j N with hjN | hjN
  · -- a strip of the left half goes back to the upper rectangle
    have hjN' : (j : ℝ) * B + B ≤ u := by
      have : ((j + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hjN
      push_cast at this
      nlinarith
    have hL : w ∈ Compress_rows (α - g - 2 * u) u 0 u (Compress_ks (2 * K) P (2 * Q)) :=
      ⟨m, hmks, Compress_rect_mono (by linarith) (by linarith) le_rfl le_rfl hwm⟩
    have h2 : w + pt (2 * u + g) 0 ∈
        rect (α - g - 2 * u + j * B + (B - a) + (2 * u + g)) (0 + m * u + 0) a u :=
      Compress_add_rect hwm
    have hR : w + pt (2 * u + g) 0 ∈ Compress_rows α u 0 u (Compress_ks (2 * K) P (2 * Q)) := by
      refine ⟨m, hmks, ?_⟩
      have := Compress_rect_mono (x := α) (y := 0 + m * u) (w := u) (t := u)
        (x' := α - g - 2 * u + j * B + (B - a) + (2 * u + g)) (y' := 0 + m * u + 0) (w' := a)
        (t' := u) (by linarith) (by linarith) (by linarith) (by linarith) h2
      exact this
    have nA : w + pt (2 * u + g) 0 ∉
        Compress_rows (α - g - u) u (0 + d) u (Compress_ks (2 * K) P (2 * Q)) := by
      rintro ⟨m', -, h'⟩
      exact Compress_rect_disj (x := α - g - u) (w := u)
        (x' := α - g - 2 * u + j * B + (B - a) + (2 * u + g)) (w' := a)
        (by linarith) (by linarith) h' h2
    rw [ex_left hL, ex_right nA hR]
    have ev : w + pt (2 * u + g) 0 -
        (pt (u + g) 0 + ((0 : UnitAddCircle), ((H - d : ℝ) : UnitAddCircle))) =
          up (-H) (w + pt u d) := by
      refine Prod.ext ?_ ?_
      · simp only [up, pt, Prod.fst_add, Prod.fst_sub, AddCircle.coe_zero, add_zero]
        rw [add_sub_assoc, ← AddCircle.coe_sub, show 2 * u + g - (u + g) = u by ring]
      · simp only [up, pt, Prod.snd_add, Prod.snd_sub, AddCircle.coe_zero, zero_add, add_zero]
        rw [AddCircle.coe_sub, AddCircle.coe_neg]
        abel
    have key := Compress_slots_per (α := α) (g := g) (B := B) (a := a) (N := N) (Q := 2 * Q)
      hK hHu (dvd_mul_of_dvd_right hPHv 2) (Nat.mul_dvd_mul_left 2 hHvK) (-1) (w + pt u d)
    rw [Int.cast_neg, Int.cast_one, neg_one_mul] at key
    rw [ev, key]
    refine Compress_slots_mem (j := j) (k := m + P) hjN (Compress_mem_ksAll.2 ⟨?_, ?_⟩) ?_
    · have := Compress_ks_top hQP hPK hmks
      omega
    · rw [Nat.add_mod_right]
      exact hmP
    · have := Compress_add_rect (a := u) (b := d) hwm
      have e1 : α - g - u + (j : ℝ) * B + (B - a) = α - g - 2 * u + j * B + (B - a) + u := by ring
      have e2 : (0 : ℝ) + ((m + P : ℕ) : ℝ) * u = 0 + m * u + d := by
        push_cast
        rw [← hP]
        ring
      rw [e1, e2]
      exact this
  · -- a strip of the right half stays
    have hNj : (N : ℝ) * B ≤ j * B :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hjN) hB.le
    have nL : w ∉ Compress_rows (α - g - 2 * u) u 0 u (Compress_ks (2 * K) P (2 * Q)) := by
      rintro ⟨m', -, h'⟩
      exact Compress_rect_disj (x := α - g - 2 * u) (w := u)
        (x' := α - g - 2 * u + j * B + (B - a)) (w' := a) (by linarith) (by linarith) h' hwm
    have nR : w ∉ Compress_rows α u 0 u (Compress_ks (2 * K) P (2 * Q)) := by
      rintro ⟨m', -, h'⟩
      exact Compress_rect_disj (x := α - g - 2 * u + j * B + (B - a)) (w := a) (x' := α)
        (w' := u) (by linarith) (by linarith) hwm h'
    have nA : w ∉ Compress_rows (α - g - u) u (0 + d) u (Compress_ks (2 * K) P (2 * Q)) := by
      rintro ⟨m', hm', h'⟩
      obtain ⟨-, hm'2⟩ := Compress_mem_ks.1 hm'
      have htopm := Compress_ks_top hQP hPK hm'
      have e : (0 : ℝ) + d + m' * u = 0 + ((P + m' : ℕ) : ℝ) * u := by
        push_cast
        rw [← hP]
        ring
      rw [e] at h'
      have htop' : (0 : ℝ) + ((P + m' : ℕ) : ℝ) * u + u ≤ 1 := by
        have : ((m' + P + 1 : ℕ) : ℝ) ≤ ((2 * K : ℕ) : ℝ) := by exact_mod_cast htopm
        push_cast at this hK ⊢
        nlinarith
      have hmt : (0 : ℝ) + m * u + u ≤ 1 := by
        have : ((m + 1 : ℕ) : ℝ) ≤ ((2 * K : ℕ) : ℝ) := by exact_mod_cast hm1
        push_cast at this hK ⊢
        nlinarith
      have hkm := Compress_rect_idx hu le_rfl hmt htop' hwm h'
      have hmod : (P + m') % (2 * P) = P + m' % (2 * P) := by
        have h0 := Nat.div_add_mod m' (2 * P)
        rw [show P + m' = 2 * P * (m' / (2 * P)) + (P + m' % (2 * P)) by omega, Nat.mul_add_mod,
          Nat.mod_eq_of_lt (by omega)]
      rw [hkm, hmod] at hm2
      omega
    rw [ex_none nL nR, ex_none nA nR]
    refine Compress_slots_mem (j := j - N) (k := m) (by omega) hmA ?_
    have e : α - g - u + ((j - N : ℕ) : ℝ) * B + (B - a) = α - g - 2 * u + j * B + (B - a) := by
      rw [Nat.cast_sub hjN, sub_mul, hNB]
      ring
    rw [e]
    exact hwm

end TwoThirds
