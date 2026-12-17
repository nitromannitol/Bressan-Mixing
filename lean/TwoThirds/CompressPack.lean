import TwoThirds.Compress

/-!
# Lemma 3.2 (`l.compress`), part 2

* `lemma_3_2_direct`: the conclusion of `lemma_3_2_statement` when `s ≤ 4 (q + q')`, which holds in
  the case `B ≥ s` of the proof (`.tex` line 364): the columns are exchanged on `ℛ` directly by
  Lemma 2.1 (`Compress_swapcol`), with no vertical exchange.
* Maps equal modulo `H` almost everywhere (`Compress_EqH`): they compose
  (`Compress_EqH_comp`) when the second target map commutes with the moves by multiples of `H`,
  which holds for `swapColumns (rowsR H)` and `compressTarget` (`Compress_swap_up`,
  `Compress_target_up`).
-/

noncomputable section

open Set MeasureTheory

namespace TwoThirds

open Superexponential (TwoTorus column)

theorem Compress_flatMap_move (H : ℝ) (edge : Fin 2 → ℝ) (ms : List Move) :
    (ms.map VStep.move).flatMap (VStep.moves H edge) = ms := by
  induction ms with
  | nil => rfl
  | cons μ ms ih =>
    simp only [List.map_cons, List.flatMap_cons, ih]
    rfl

/-- The direct case: the two exchanges of `compressTarget` by `Compress_swapcol`, at cost `80 r`. -/
theorem Compress_direct_ms (k t : ℕ) {l d₀ d d' : ℝ} (h₀ : IsHalfWidth k t d₀)
    (h₁ : IsHalfWidth k t d) (h₂ : IsHalfWidth k t d') (hd : 0 < d)
    (hl₀ : 0 ≤ l - Par.rho k t / 4) (hl₁ : l + Par.rho k t / 2 + Par.rho k t / 4 ≤ 1) :
    ∃ ms : List Move, (∀ μ ∈ ms, μ.IsHalf ∧ μ.Valid) ∧ totalCost ms ≤ 80 * (Par.rho k t / 2) ∧
      Compress_Local (l - Par.rho k t / 4) (l + Par.rho k t / 2 + Par.rho k t / 4) ms ∧
      ∀ᵐ z, compose ms z = compressTarget (Par.H k t) l (Par.rho k t / 2) d d' z := by
  have hw := Compress_w_pos k t
  have hρ := Compress_rho k t
  have hHw := Compress_H k t
  have hN := Compress_N k t
  obtain ⟨i, hi⟩ := h₁.1
  have hd₀ := h₀.2.1
  have hd' := h₂.2.1
  have hdr := h₁.2.2
  have hd'r := h₂.2.2
  have hρ0 : 0 < Par.rho k t := by rw [hρ]; positivity
  have hi0 : (0 : ℝ) < i := by
    by_contra h
    push Not at h
    nlinarith
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = i := ⟨_, Int.toNat_of_nonneg (by exact_mod_cast hi0.le)⟩
  have hnR : (n : ℝ) = i := by exact_mod_cast hn
  have hn1 : n ≠ 0 := by
    intro h0
    rw [h0, Nat.cast_zero] at hnR
    linarith
  have hL₁ : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn1
  have hL₂ : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hnk : n ≤ 2 ^ (k + 15) := by
    have h3 : (n : ℝ) * (Par.w k t / 2) ≤ 2 ^ (k + 15) * (Par.w k t / 2) := by
      rw [hnR, ← hi]
      have : (2 : ℝ) ^ (k + 25) = 2 ^ (k + 15) * 1024 := by
        rw [show k + 25 = (k + 15) + 10 by ring, pow_add]
        norm_num
      rw [hρ, this] at hdr
      linarith
    exact_mod_cast le_of_mul_le_mul_right h3 hw
  have hLk : Nat.log 2 n ≤ k + 15 :=
    (Nat.log_mono_right hnk).trans (Nat.log_pow (by norm_num) _).le
  obtain ⟨e, he_def⟩ : ∃ e : ℝ, e = 2 ^ Nat.log 2 n * (Par.w k t / 2) := ⟨_, rfl⟩
  have he : 0 < e := by rw [he_def]; positivity
  have hed : e ≤ d := by
    rw [he_def, hi, ← hnR]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hL₁) hw.le
  have hde : d < 2 * e := by
    have : (n : ℝ) < 2 ^ Nat.log 2 n * 2 := by rw [← pow_succ]; exact_mod_cast hL₂
    rw [he_def, hi, ← hnR]
    have h2 := mul_lt_mul_of_pos_right this hw
    linarith
  obtain ⟨M, hM_def⟩ : ∃ M : ℕ, M = 2 ^ (2 * k + 24 - Nat.log 2 n) := ⟨_, rfl⟩
  have hM : 1 ≤ M := by rw [hM_def]; exact Nat.one_le_two_pow
  have hHe : Par.H k t = 2 * M * e := by
    rw [hHw, he_def, hM_def]
    push_cast
    rw [show (2 : ℝ) ^ (2 * k + 25) = 2 * (2 ^ (2 * k + 24 - Nat.log 2 n) * 2 ^ Nat.log 2 n) by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]; ring]
    ring
  obtain ⟨ms₂, v₂, c₂, f₂, a₂⟩ := Compress_swapcol (b := l - d) (a := l + Par.rho k t / 2 + d + d')
    he hed (by linarith) (by linarith) (by linarith) hM hHe hN
  obtain ⟨ms₁, v₁, c₁, f₁, a₁⟩ := Compress_swapcol (b := l) (a := l + Par.rho k t / 2 - 2 * d - d')
    he hed (by linarith) (by linarith) (by linarith) hM hHe hN
  refine ⟨ms₂ ++ ms₁, ?_, ?_,
    (f₂.mono (by linarith) (by linarith)).append (f₁.mono (by linarith) (by linarith)), ?_⟩
  · intro μ hμ
    rcases List.mem_append.1 hμ with h | h
    exacts [v₂ μ h, v₁ μ h]
  · rw [totalCost_append]
    have hNN0 : (0 : ℝ) ≤ ((2 ^ t * 2 ^ k : ℕ) : ℝ) := Nat.cast_nonneg _
    generalize ((2 ^ t * 2 ^ k : ℕ) : ℝ) = NN at c₂ c₁ hN hNN0
    generalize Par.rho k t = ρ at c₂ c₁ hl₀ hl₁ hdr hd'r ⊢
    have hP : 2 * (M : ℝ) * NN * e = 1 := by rw [hHe] at hN; linear_combination hN
    have hP0 : (0 : ℝ) ≤ 2 * M * NN := mul_nonneg (by positivity) hNN0
    have hPd : 2 * (M : ℝ) * NN * d ≤ 2 :=
      calc 2 * (M : ℝ) * NN * d ≤ 2 * M * NN * (2 * e) := mul_le_mul_of_nonneg_left hde.le hP0
        _ = 2 := by linear_combination 2 * hP
    have bound : ∀ X : ℝ, 0 ≤ X → 2 * (M : ℝ) * NN * (20 * d * X) ≤ 40 * X := fun X hX =>
      calc 2 * (M : ℝ) * NN * (20 * d * X) = (20 * X) * (2 * M * NN * d) := by ring
        _ ≤ (20 * X) * 2 := mul_le_mul_of_nonneg_left hPd (by linarith)
        _ = 40 * X := by ring
    have e₂ := bound (l + ρ / 2 + d + d' - (l - d)) (by linarith)
    have e₁ := bound (l + ρ / 2 - 2 * d - d' - l) (by linarith)
    linarith
  · have key := ae_comp3 (f₃ := id) (g₃ := id) (measurePreserving_compose fun μ h => (v₂ μ h).1)
      (measurePreserving_compose fun μ h => (v₁ μ h).1) a₂ a₁ Filter.EventuallyEq.rfl
    filter_upwards [key] with z hz
    simp only [Function.comp_apply, id_eq] at hz
    rw [compose_append, hz, compressTarget,
      Compress_swap_symm (a := l + Par.rho k t / 2 - 2 * d - d') (b := l) (by linarith),
      Compress_swap_symm (a := l + Par.rho k t / 2 + d + d') (b := l - d) (by linarith)]

/-- Lemma 3.2 in the case `s ≤ 4 (q + q')` (in particular when `B ≥ s`, `.tex` line 364), with no
vertical exchange and `C = 10240`. -/
theorem lemma_3_2_direct : ∃ C > (0 : ℝ), ∀ k t : ℕ,
    ∀ l d₀ d d' : ℝ, IsHalfWidth k t d₀ → IsHalfWidth k t d → IsHalfWidth k t d' → 0 < d →
      0 ≤ l - Par.rho k t / 4 → l + Par.rho k t / 2 + Par.rho k t / 4 ≤ 1 →
      Par.rho k t / 2 / 32 ≤ 4 * (4 * (d₀ + d + Par.g k t) + 4 * (d + d' + Par.g k t)) →
      ∃ vs : List VStep, (∀ s ∈ vs, s.Valid) ∧
        (∀ s ∈ vs, s.OffsetOk (Par.H k t) (Par.V k) (Par.e k t)) ∧
        (vs.map VStep.cost).sum ≤
          C * (4 * (d₀ + d + Par.g k t) + 4 * (d + d' + Par.g k t)) * (Par.Lambda k : ℝ) ∧
        vs.countP (VStep.across 0) ≤ 2 * Par.Lambda k ∧
        vs.countP (VStep.across 1) ≤ 2 * Par.Lambda k ∧
        ∀ᵐ z, z ∉ column (l + 4 * (d₀ + d + Par.g k t)) (l + 4 * (d₀ + d + Par.g k t) + Par.g k t) ∪
            column (l + Par.rho k t / 2 + 4 * (d + d' + Par.g k t))
              (l + Par.rho k t / 2 + 4 * (d + d' + Par.g k t) + Par.g k t) →
          ∃ i : ℤ, compose (vs.flatMap (VStep.moves (Par.H k t)
              ![l + 4 * (d₀ + d + Par.g k t) + Par.g k t,
                l + Par.rho k t / 2 + 4 * (d + d' + Par.g k t) + Par.g k t])) z =
            up (i * Par.H k t) (compressTarget (Par.H k t) l (Par.rho k t / 2) d d' z) := by
  refine ⟨10240, by norm_num, ?_⟩
  intro k t l d₀ d d' h₀ h₁ h₂ hd hl₀ hl₁ hB
  obtain ⟨ms, hv, hc, -, hae⟩ := Compress_direct_ms k t h₀ h₁ h₂ hd hl₀ hl₁
  have hc0 : ∀ i : Fin 2, (ms.map VStep.move).countP (VStep.across i) = 0 := fun i =>
    List.countP_eq_zero.2 fun s hs => by
      obtain ⟨μ, -, rfl⟩ := List.mem_map.1 hs
      simp [VStep.across]
  refine ⟨ms.map VStep.move, ?_, ?_, ?_, by rw [hc0]; exact Nat.zero_le _,
    by rw [hc0]; exact Nat.zero_le _, ?_⟩
  · intro s hs
    obtain ⟨μ, hμ, rfl⟩ := List.mem_map.1 hs
    exact (hv μ hμ).2
  · intro s hs
    obtain ⟨μ, -, rfl⟩ := List.mem_map.1 hs
    trivial
  · rw [List.map_map, show VStep.cost ∘ VStep.move = Move.cost from rfl]
    change totalCost ms ≤ _
    have hg0 : 0 ≤ Par.g k t := by
      rw [Par.g]
      exact mul_nonneg (by positivity) (Compress_w_pos k t).le
    have hΛ : (1 : ℝ) ≤ Par.Lambda k := by
      simp only [Par.Lambda]
      push_cast
      linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have hQ : 0 ≤ 4 * (d₀ + d + Par.g k t) + 4 * (d + d' + Par.g k t) := by
      linarith [h₀.2.1, h₂.2.1]
    nlinarith [mul_le_mul_of_nonneg_left hΛ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10240) hQ)]
  · filter_upwards [hae] with z hz
    intro _
    refine ⟨0, ?_⟩
    rw [Compress_flatMap_move, hz]
    simp [up]

/-! ## Maps equal modulo `H` -/

/-- `f = g` modulo multiples of `H`, almost everywhere. -/
def Compress_EqH (H : ℝ) (f g : TwoTorus → TwoTorus) : Prop :=
  ∀ᵐ z, ∃ i : ℤ, f z = up (i * H) (g z)

theorem Compress_up_up (a b : ℝ) (z : TwoTorus) : up a (up b z) = up (a + b) z := by
  refine Prod.ext rfl ?_
  simp only [up, AddCircle.coe_add]
  abel

theorem Compress_EqH_of_ae {H : ℝ} {f g : TwoTorus → TwoTorus} (h : ∀ᵐ z, f z = g z) :
    Compress_EqH H f g := by
  filter_upwards [h] with z hz
  exact ⟨0, by rw [hz]; simp [up]⟩

/-- Composition modulo `H`: the second target map must commute with the moves by multiples of
`H`. -/
theorem Compress_EqH_comp {H : ℝ} {f₁ f₂ g₁ g₂ : TwoTorus → TwoTorus}
    (m₁ : MeasurePreserving f₁ volume volume) (h₁ : Compress_EqH H f₁ g₁)
    (h₂ : Compress_EqH H f₂ g₂) (hg₂ : ∀ (i : ℤ) w, g₂ (up (i * H) w) = up (i * H) (g₂ w)) :
    Compress_EqH H (f₂ ∘ f₁) (g₂ ∘ g₁) := by
  filter_upwards [h₁, m₁.quasiMeasurePreserving.ae h₂] with z ⟨i, hi⟩ ⟨j, hj⟩
  refine ⟨j + i, ?_⟩
  simp only [Function.comp_apply]
  rw [hj, hi, hg₂, Compress_up_up]
  push_cast
  ring_nf

/-- `rowsR H` is invariant under the moves by multiples of `H`, when `1/H` is an integer. -/
theorem Compress_rowsR_up {H : ℝ} {N : ℕ} (hH : 0 < H) (hN : (N : ℝ) * H = 1) (i : ℤ)
    (z : TwoTorus) : up (i * H) z ∈ rowsR H ↔ z ∈ rowsR H := by
  have key : Int.fract (rep (up (i * H) z).2 / H) = Int.fract (rep z.2 / H) := by
    have e₁ : (up (i * H) z).2 = ((rep z.2 + i * H : ℝ) : UnitAddCircle) := by
      simp only [up, AddCircle.coe_add, coe_rep]
    have e₂ : rep (up (i * H) z).2 / H =
        rep z.2 / H + ((i - ⌊rep z.2 + i * H⌋ * N : ℤ) : ℝ) := by
      rw [e₁, rep_coe, Int.fract]
      push_cast
      field_simp
      linear_combination (⌊rep z.2 + i * H⌋ : ℝ) * hN
    rw [e₂, Int.fract_add_intCast]
  simp only [rowsR, mem_setOf_eq, key]

theorem Compress_swap_up {E : Set TwoTorus} {c : ℝ} (hE : ∀ z, up c z ∈ E ↔ z ∈ E)
    (a b d : ℝ) (z : TwoTorus) :
    swapColumns E a b d (up c z) = up c (swapColumns E a b d z) := by
  unfold swapColumns
  have h1 : rep (up c z).1 = rep z.1 := rfl
  rw [h1, hE]
  by_cases hA : z ∈ E ∧ a < rep z.1 ∧ rep z.1 < a + d
  · rw [if_pos hA, if_pos hA]
    try rfl
  · rw [if_neg hA, if_neg hA]
    by_cases hB : z ∈ E ∧ b < rep z.1 ∧ rep z.1 < b + d
    · rw [if_pos hB, if_pos hB]
      try rfl
    · rw [if_neg hB, if_neg hB]
      try rfl

/-- `compressTarget` commutes with the moves by multiples of `H`. -/
theorem Compress_target_up {H : ℝ} {N : ℕ} (hH : 0 < H) (hN : (N : ℝ) * H = 1)
    (l r d d' : ℝ) (i : ℤ) (z : TwoTorus) :
    compressTarget H l r d d' (up (i * H) z) = up (i * H) (compressTarget H l r d d' z) := by
  unfold compressTarget
  rw [Compress_swap_up (Compress_rowsR_up hH hN i), Compress_swap_up (Compress_rowsR_up hH hN i)]

end TwoThirds
