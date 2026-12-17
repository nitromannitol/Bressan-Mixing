import TwoThirds.CompressChase4

/-!
# Lemma 3.2: the lines are null, and the packing keeps `ℛ` (`.tex` lines 366, 368)

* Almost every point is off the horizontal lines at the multiples of `B` (`Compress_offB_ae`).
* A height lies in `ℛ` according to its quarter of the period (`Compress_quarter`); two heights of
  one cell of height `2d`, with `2d` dividing `H/4`, are both in `ℛ` or both outside
  (`Compress_rowsR_cell`).
* A packing round moves points only inside such cells, modulo `H`: it keeps `ℛ`
  (`Compress_packStep_rowsR`, `Compress_packAll_rowsR`).
-/

noncomputable section

open Set MeasureTheory

namespace TwoThirds

open Superexponential (TwoTorus column)

theorem Compress_coe_add_int (x : ℝ) (j : ℤ) :
    ((x + j : ℝ) : UnitAddCircle) = (x : UnitAddCircle) := by
  rw [← coe_rep ((x + j : ℝ) : UnitAddCircle), rep_coe, Int.fract_add_intCast, ← rep_coe, coe_rep]

/-- Almost every point is off the lines at the multiples of `B`, when `1 = 2^κ B`. -/
theorem Compress_offB_ae {B : ℝ} {κ : ℕ} (hK : (2 : ℝ) ^ κ * B = 1) :
    ∀ᵐ z : TwoTorus, Compress_offB B z := by
  refine ae_iff.2 (measure_mono_null ?_ (volume_lines Set.finite_empty
    ((Set.finite_Iio (2 ^ κ)).image fun m : ℕ => ((m * B : ℝ) : UnitAddCircle))))
  intro z hz
  simp only [mem_setOf_eq, Compress_offB, not_forall, not_not] at hz
  obtain ⟨n, hn⟩ := hz
  have hp : (0 : ℝ) < 2 ^ κ := by positivity
  have hB : 0 < B := by
    by_contra h
    push_neg at h
    nlinarith [mul_le_mul_of_nonneg_left h hp.le]
  obtain ⟨m', hm'⟩ : ∃ m' : ℤ, (m' : ℝ) * B = Int.fract ((n : ℝ) * B) :=
    ⟨n - ⌊(n : ℝ) * B⌋ * 2 ^ κ, by
      rw [Int.fract]
      push_cast
      linear_combination (-(⌊(n : ℝ) * B⌋ : ℝ)) * hK⟩
  have f0 := Int.fract_nonneg ((n : ℝ) * B)
  have f1 := Int.fract_lt_one ((n : ℝ) * B)
  have r0 : (0 : ℝ) ≤ m' := by
    by_contra h
    push_neg at h
    nlinarith [mul_lt_mul_of_pos_right h hB]
  have r1 : (m' : ℝ) < 2 ^ κ := by
    by_contra h
    push_neg at h
    nlinarith [mul_le_mul_of_nonneg_right h hB.le]
  have z0 : 0 ≤ m' := by exact_mod_cast r0
  have z1 : m' < 2 ^ κ := by exact_mod_cast r1
  refine Or.inr ⟨m'.toNat, ?_, ?_⟩
  · show m'.toNat < 2 ^ κ
    have : ((2 ^ κ : ℕ) : ℤ) = 2 ^ κ := by push_cast; rfl
    omega
  · have hmR : ((m'.toNat : ℕ) : ℝ) = (m' : ℝ) := by exact_mod_cast Int.toNat_of_nonneg z0
    show ((((m'.toNat : ℕ) : ℝ) * B : ℝ) : UnitAddCircle) = z.2
    rw [hn, hmR, hm', Int.fract, sub_eq_add_neg, ← Int.cast_neg, Compress_coe_add_int]

/-- Off the lines at the multiples of `B`, a point is off those at the multiples of `N B`. -/
theorem Compress_offB_mono {B B' : ℝ} {N : ℕ} (hB : B = N * B') {z : TwoTorus}
    (hz : Compress_offB B' z) : Compress_offB B z := by
  intro n h
  apply hz (n * N)
  rw [h, hB]
  congr 1
  push_cast
  ring

/-! ## `ℛ` -/

/-- A height in the quarter `[a H/4, (a + 1) H/4)` of the periods lies in `ℛ` when `a ≡ 1, 2`
modulo `4`. -/
theorem Compress_quarter {H y : ℝ} (hH : 0 < H) {a : ℤ} (h₁ : a * (H / 4) ≤ y)
    (h₂ : y < a * (H / 4) + H / 4) :
    (1 / 4 ≤ Int.fract (y / H) ∧ Int.fract (y / H) < 3 / 4) ↔ (a % 4 = 1 ∨ a % 4 = 2) := by
  have hY1 : (a : ℝ) / 4 ≤ y / H := by rw [le_div_iff₀ hH]; linarith
  have hY2 : y / H < ((a : ℝ) + 1) / 4 := by rw [div_lt_iff₀ hH]; linarith
  have hq : (a : ℝ) = ((a % 4 : ℤ) : ℝ) + 4 * ((a / 4 : ℤ) : ℝ) := by
    exact_mod_cast (by omega : a = a % 4 + 4 * (a / 4))
  have hq0 : (0 : ℝ) ≤ ((a % 4 : ℤ) : ℝ) := by exact_mod_cast Int.emod_nonneg a (by norm_num)
  have hq3 : ((a % 4 : ℤ) : ℝ) ≤ 3 := by exact_mod_cast (by omega : a % 4 ≤ 3)
  have hf : Int.fract (y / H) = y / H - ((a / 4 : ℤ) : ℝ) := by
    rw [Int.fract_eq_iff]
    exact ⟨by linarith, by linarith, a / 4, by ring⟩
  rw [hf]
  have hc : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  rcases hc with h | h | h | h <;> rw [h] at hq <;> push_cast at hq
  · exact ⟨fun hh => absurd hh.1 (not_le.2 (by linarith)), fun hh => by omega⟩
  · exact ⟨fun _ => Or.inl h, fun _ => ⟨by linarith, by linarith⟩⟩
  · exact ⟨fun _ => Or.inr h, fun _ => ⟨by linarith, by linarith⟩⟩
  · exact ⟨fun hh => absurd hh.2 (not_lt.2 (by linarith)), fun hh => by omega⟩

/-- Two heights of one cell `[2P b u, 2P (b + 1) u)`, with `H = 4 M (2 P u)`, are both in `ℛ` or
both outside. -/
theorem Compress_rowsR_cell {H u y y' : ℝ} {P M b : ℕ} (hu : 0 < u) (hP : 0 < P) (hM : 0 < M)
    (hH : H = 4 * M * (2 * P * u))
    (hy : 2 * P * b * u ≤ y ∧ y < 2 * P * b * u + 2 * P * u)
    (hy' : 2 * P * b * u ≤ y' ∧ y' < 2 * P * b * u + 2 * P * u) :
    (1 / 4 ≤ Int.fract (y / H) ∧ Int.fract (y / H) < 3 / 4) ↔
      (1 / 4 ≤ Int.fract (y' / H) ∧ Int.fract (y' / H) < 3 / 4) := by
  have hH0 : 0 < H := by rw [hH]; positivity
  have c₁ : ((b / M : ℕ) : ℝ) * M ≤ b := by exact_mod_cast Nat.div_mul_le_self b M
  have c₂ : (b : ℝ) + 1 ≤ (((b / M : ℕ) : ℝ) + 1) * M := by
    have h := Nat.lt_mul_div_succ b hM
    rw [Nat.mul_comm] at h
    exact_mod_cast Nat.succ_le_of_lt h
  have hPu : (0 : ℝ) ≤ 2 * P * u := by positivity
  have l₁ := mul_le_mul_of_nonneg_right c₁ hPu
  have l₂ := mul_le_mul_of_nonneg_right c₂ hPu
  have e1 := Compress_quarter hH0 (a := ((b / M : ℕ) : ℤ)) (y := y)
    (by rw [Int.cast_natCast, hH]; nlinarith) (by rw [Int.cast_natCast, hH]; nlinarith)
  have e2 := Compress_quarter hH0 (a := ((b / M : ℕ) : ℤ)) (y := y')
    (by rw [Int.cast_natCast, hH]; nlinarith) (by rw [Int.cast_natCast, hH]; nlinarith)
  exact e1.trans e2.symm

theorem Compress_rowsR_pt {H p y : ℝ} (h0 : 0 ≤ y) (h1 : y < 1) :
    pt p y ∈ rowsR H ↔ (1 / 4 ≤ Int.fract (y / H) ∧ Int.fract (y / H) < 3 / 4) := by
  simp only [rowsR, mem_setOf_eq, pt]
  rw [rep_coe_of_mem ⟨h0, h1⟩]

theorem Compress_rowsR_snd {H : ℝ} {z z' : TwoTorus} (h : z.2 = z'.2) :
    z ∈ rowsR H ↔ z' ∈ rowsR H := by
  simp only [rowsR, mem_setOf_eq, h]

theorem Compress_ex_snd {P Q : Set TwoTorus} {v : TwoTorus} (hv : v.2 = 0) (z : TwoTorus) :
    (exchange P Q v z).2 = z.2 := by
  by_cases h1 : z ∈ P
  · rw [ex_left h1, Prod.snd_add, hv, add_zero]
  by_cases h2 : z ∈ Q
  · rw [ex_right h1 h2, Prod.snd_sub, hv, sub_zero]
  · rw [ex_none h1 h2]

/-- The cell facts of an index `k` with `k mod 2P < Q ≤ P`: the pieces `k` and `k + P` lie in the
cell `[2P b u, 2P (b + 1) u)` with `b = k / 2P`. -/
theorem Compress_cell_idx {u : ℝ} {P Q k : ℕ} (hu : 0 < u) (hQP : Q ≤ P) (hk : k % (2 * P) < Q) :
    2 * (P : ℝ) * ((k / (2 * P) : ℕ) : ℝ) * u ≤ k * u ∧
      ((k : ℝ) + P + 1) * u ≤ 2 * (P : ℝ) * ((k / (2 * P) : ℕ) : ℝ) * u + 2 * P * u := by
  have h1 := Nat.div_add_mod k (2 * P)
  have a₁ : 2 * P * (k / (2 * P)) ≤ k := by omega
  have a₂ : k + P + 1 ≤ 2 * P * (k / (2 * P)) + 2 * P := by omega
  have b₁ : ((2 * P * (k / (2 * P)) : ℕ) : ℝ) ≤ k := by exact_mod_cast a₁
  have b₂ : ((k + P + 1 : ℕ) : ℝ) ≤ ((2 * P * (k / (2 * P)) + 2 * P : ℕ) : ℝ) := by
    exact_mod_cast a₂
  push_cast at b₁ b₂
  exact ⟨mul_le_mul_of_nonneg_right b₁ hu.le, by nlinarith⟩

/-- A packing round keeps `ℛ`, when `2d` divides `H/4` and `1/H` is an integer. -/
theorem Compress_packStep_rowsR {α g u d H : ℝ} {K Hu P Q M N : ℕ} (hu : 0 < u) (_hg : 0 ≤ g)
    (hK : (K : ℝ) * u = 1) (hHu : (Hu : ℝ) * u = H) (hP : (P : ℝ) * u = d) (hQP : Q ≤ P)
    (hPHu : 2 * P ∣ Hu) (hHK : Hu ∣ K) (hM : 0 < M) (hHM : H = 4 * M * (2 * P * u))
    (hN : (N : ℝ) * H = 1) (z : TwoTorus) :
    Compress_packStep α g u 0 d (H - d) (Compress_ks K P Q) z ∈ rowsR H ↔ z ∈ rowsR H := by
  have hK0 := Compress_K_pos hK
  have hPK : 2 * P ∣ K := dvd_trans hPHu hHK
  have hP0 : 0 < P := by
    rcases Nat.eq_zero_or_pos P with h | h
    · rw [h] at hHM
      simp at hHM
      rw [hHM] at hN
      simp at hN
    · exact h
  have hH0 : 0 < H := by rw [hHM]; positivity
  have hR' : ∀ w, up (-H) w ∈ Compress_rows α u 0 u (Compress_ks K P Q) ↔
      w ∈ Compress_rows α u 0 u (Compress_ks K P Q) := fun w => by
    have := Compress_ks_per (Q := Q) hK hHu hPHu hHK α 0 (-1) w
    simpa using this
  have up1 : ∀ w, up H w ∈ rowsR H ↔ w ∈ rowsR H := fun w => by
    have := Compress_rowsR_up hH0 hN 1 w
    rwa [Int.cast_one, one_mul] at this
  have upm : ∀ w, up (-H) w ∈ rowsR H ↔ w ∈ rowsR H := fun w => by
    have := Compress_rowsR_up hH0 hN (-1) w
    rwa [Int.cast_neg, Int.cast_one, neg_one_mul] at this
  have top : ∀ k ∈ Compress_ks K P Q, ((k : ℝ) + P + 1) * u ≤ 1 := fun k hk => by
    have h := Compress_ks_top hQP hPK hk
    have h' : ((k + P + 1 : ℕ) : ℝ) * u ≤ K * u :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h) hu.le
    push_cast at h'
    linarith
  have hk0 : ∀ k : ℕ, (0 : ℝ) ≤ k * u := fun k => mul_nonneg (Nat.cast_nonneg k) hu.le
  rw [Compress_packStep_cycle hR']
  simp only [Function.comp_apply]
  rw [Compress_rowsR_snd (Compress_ex_snd (v := pt (2 * u + g) 0) (by simp [pt]) _)]
  by_cases hA : z ∈ Compress_rows (α - g - u) u (0 + d) u (Compress_ks K P Q)
  · rw [ex_left hA]
    obtain ⟨k, hk, hz⟩ := hA
    obtain ⟨p, y, -, ⟨hy₁, hy₂⟩, rfl⟩ := exists_of_mem_rect hz
    have hk2 := (Compress_mem_ks.1 hk).2
    obtain ⟨c₁, c₂⟩ := Compress_cell_idx hu hQP hk2
    have hT := top k hk
    have e : pt p y + (pt (u + g) 0 + ((0 : UnitAddCircle), ((H - d : ℝ) : UnitAddCircle))) =
        up H (pt (p + u + g) (y - d)) := by
      refine Prod.ext ?_ ?_ <;>
        simp only [pt, up, Prod.fst_add, Prod.snd_add, AddCircle.coe_add, AddCircle.coe_sub,
          AddCircle.coe_zero] <;> abel
    have hku := hk0 k
    have hPu0 : (0 : ℝ) ≤ P * u := by positivity
    rw [e, up1, Compress_rowsR_pt (p := p + u + g) (y := y - d) (by linarith) (by linarith),
      Compress_rowsR_pt (p := p) (y := y) (by linarith) (by linarith)]
    exact Compress_rowsR_cell hu hP0 hM hHM ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  by_cases hR : z ∈ Compress_rows α u 0 u (Compress_ks K P Q)
  · rw [ex_right hA hR]
    obtain ⟨k, hk, hz⟩ := hR
    obtain ⟨p, y, -, ⟨hy₁, hy₂⟩, rfl⟩ := exists_of_mem_rect hz
    have hk2 := (Compress_mem_ks.1 hk).2
    obtain ⟨c₁, c₂⟩ := Compress_cell_idx hu hQP hk2
    have hT := top k hk
    have e : pt p y - (pt (u + g) 0 + ((0 : UnitAddCircle), ((H - d : ℝ) : UnitAddCircle))) =
        up (-H) (pt (p - u - g) (y + d)) := by
      refine Prod.ext ?_ ?_ <;>
        simp only [pt, up, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          AddCircle.coe_add, AddCircle.coe_sub, AddCircle.coe_neg, AddCircle.coe_zero] <;> abel
    have hku := hk0 k
    have hPu0 : (0 : ℝ) ≤ P * u := by positivity
    rw [e, upm, Compress_rowsR_pt (p := p - u - g) (y := y + d) (by linarith) (by linarith),
      Compress_rowsR_pt (p := p) (y := y) (by linarith) (by linarith)]
    exact Compress_rowsR_cell hu hP0 hM hHM ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  · rw [ex_none hA hR]

/-- The packing keeps `ℛ`, when `2σ + 2 ≤ η`. -/
theorem Compress_packAll_rowsR {α g B s H : ℝ} {κ η σ : ℕ} (hB : 0 < B) (hg : 0 ≤ g)
    (hK : (2 : ℝ) ^ κ * B = 1) (hH : (2 : ℝ) ^ η * B = H) (hs : (2 : ℝ) ^ σ * B = s)
    (hση : 2 * σ + 2 ≤ η) (hηκ : η ≤ κ) (R : ℕ) (hR : R ≤ σ) (z : TwoTorus) :
    Compress_packAll α g B s H κ σ R z ∈ rowsR H ↔ z ∈ rowsR H := by
  have hpow : ∀ a b : ℕ, b ≤ a → (2 : ℝ) ^ a = 2 ^ (a - b) * 2 ^ b := fun a b h => by
    rw [← pow_add, Nat.sub_add_cancel h]
  induction R generalizing z with
  | zero => exact Iff.rfl
  | succ r ih =>
    have hr : r < σ := by omega
    refine (Compress_packStep_rowsR (α := α) (g := g) (u := B * 2 ^ r) (d := s * 2 ^ r) (H := H)
      (K := 2 ^ (κ - r)) (Hu := 2 ^ (η - r)) (P := 2 ^ σ) (Q := 2 ^ (σ - r))
      (M := 2 ^ (η - (σ + r + 3))) (N := 2 ^ (κ - η)) (mul_pos hB (by positivity)) hg
      (by push_cast; rw [← hK, hpow κ r (by omega)]; ring)
      (by push_cast; rw [← hH, hpow η r (by omega)]; ring)
      (by push_cast; rw [← hs]; ring)
      (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le σ r))
      (by rw [← pow_succ']; exact Nat.pow_dvd_pow 2 (by omega))
      (Nat.pow_dvd_pow 2 (by omega)) (by positivity)
      (by push_cast; rw [← hH, hpow η (σ + r + 3) (by omega), pow_add, pow_add]; ring)
      (by push_cast; rw [← hH, ← hK, hpow κ η hηκ]; ring) _).trans (ih (by omega) z)

end TwoThirds
