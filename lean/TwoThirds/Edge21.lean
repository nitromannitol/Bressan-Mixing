import TwoThirds.Edge20

/-! # Lemma 3.1, Step 4: the measure of the wrong tiles of one core (tex 300).

For the round `a = 2^(i+1)`: the squares of the first exchange have area `c (2p)² = 4p²/D = 4b`
(`c D = 1`, `p²/D = b`, tex 280), each halving `p²/D = b`, and the column of width `b` area `b`;
so the round leaves at most `(16 + k) b_a` on the left, and `(11 + k) b_a` on the right, whatever
the later shifts (translation preserves measure). Since `Σ_a b_a ≤ w` (tex 284), the wrong tiles of
one core have measure at most `(16 + k) w` on the left and `(11 + k) w` on the right. -/

noncomputable section

open Set MeasureTheory
open scoped symmDiff

namespace TwoThirds

open Superexponential (TwoTorus stripes column)

/-! ## Helpers -/

theorem Edge_volume_up_le (c : ℝ) (A : Set TwoTorus) : volume {z | up c z ∈ A} ≤ volume A := by
  have hm : MeasurePreserving (up c) volume volume :=
    (MeasurePreserving.id volume).prod (measurePreserving_add_right volume (c : UnitAddCircle))
  calc volume {z | up c z ∈ A} ≤ volume (up c ⁻¹' toMeasurable volume A) :=
        measure_mono fun z hz => subset_toMeasurable volume A hz
    _ = volume (toMeasurable volume A) :=
        hm.measure_preimage (measurableSet_toMeasurable _ _).nullMeasurableSet
    _ = volume A := measure_toMeasurable A

theorem Edge_column_volume {α β : ℝ} (h : β - α ≤ 1) :
    volume (column α β) ≤ ENNReal.ofReal (β - α) := by
  set A : Set TwoTorus := (((↑) : ℝ → UnitAddCircle) '' Ioo α (α + (β - α))) ×ˢ
    (univ : Set UnitAddCircle) with hA
  have hL : volume (column α β \ A) = 0 := by
    refine measure_mono_null ?_ (volume_lines (F := ({(α : UnitAddCircle), (β : UnitAddCircle)} :
      Set UnitAddCircle)) (G := ∅) ((finite_singleton _).insert _) finite_empty)
    rintro z ⟨⟨s, ⟨h1, h2⟩, e⟩, hn⟩
    rcases h1.eq_or_lt with h1 | h1
    · left
      show z.1 ∈ ({(α : UnitAddCircle), (β : UnitAddCircle)} : Set UnitAddCircle)
      rw [← e, ← h1]; exact mem_insert _ _
    rcases h2.eq_or_lt with h2 | h2
    · left
      show z.1 ∈ ({(α : UnitAddCircle), (β : UnitAddCircle)} : Set UnitAddCircle)
      rw [← e, h2]; exact mem_insert_of_mem _ (mem_singleton _)
    · exact absurd ⟨⟨s, ⟨h1, by linarith⟩, e⟩, mem_univ _⟩ hn
  have sub : column α β ⊆ A ∪ (column α β \ A) := fun z hz => by
    by_cases h : z ∈ A
    · exact Or.inl h
    · exact Or.inr ⟨hz, h⟩
  refine (measure_mono sub).trans ((measure_union_le _ _).trans ?_)
  rw [hL, add_zero, hA, Measure.volume_eq_prod, Measure.prod_prod, AddCircle.measure_univ,
    ENNReal.ofReal_one, mul_one]
  exact Edge_circle_image_le h

theorem Edge_band_volume {x0 S D : ℝ} {nr : ℕ} (hS : S ≤ 1) :
    volume (Edge_band x0 S D nr) ≤ nr * (ENNReal.ofReal S * ENNReal.ofReal S) := by
  have e : Edge_band x0 S D nr = Edge_bands x0 S 0 S D nr := by
    simp only [Edge_band, Edge_bands, zero_add]
  rw [e]; exact Edge_bands_volume hS hS

theorem Edge_ofReal_nat (n : ℕ) {a b : ℝ} (ha : 0 ≤ a) :
    (n : ENNReal) * (ENNReal.ofReal a * ENNReal.ofReal b) = ENNReal.ofReal (n * (a * b)) := by
  rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]

theorem Edge_rho_le (k t : ℕ) : Par.rho k t ≤ 1 := by
  have h1 : (1 / 2 : ℝ) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h2 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  simp only [Par.rho, Par.H, Par.m]
  rw [div_div, div_le_one (by positivity)]
  calc (1 / 2 : ℝ) ^ t ≤ 1 := h1
    _ ≤ 2 ^ k * 2 ^ k := one_le_mul_of_one_le_of_one_le h2 h2

/-- The scales of the round `a = 2^(i+1)`: `c D = 1`, `p² = b D`, and the sides are at most one. -/
theorem Edge_round_scales (k t i : ℕ) (hi : i < k - 2) :
    ((2 ^ (t + k + (k - i - 1) + 1) : ℕ) : ℝ) * edgeD k t (i + 1) = 1 ∧
    edgeP k t (i + 1) ^ 2 = edgeB k t (i + 1) * edgeD k t (i + 1) ∧
    0 < edgeP k t (i + 1) ∧ 2 * edgeP k t (i + 1) ≤ 1 ∧ 0 ≤ edgeB k t (i + 1) ∧
    edgeB k t (i + 1) ≤ 1 := by
  have hW := Edge_w_pos k t
  have hD0 : 0 < edgeD k t (i + 1) := by rw [Edge_D_eq, Edge_m_eq]; positivity
  have hX : (2 : ℝ) ^ (t + k + (k - i - 1) + 1) * 2 ^ (i + 1) * 2 ^ 23 * 2 ^ k =
      2 ^ (t + 3 * k + 24) := by
    rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
  have hPm : edgeP k t (i + 1) ≤ edgeP k t (k - 2) := Edge_P_mono k t (by omega)
  have hsm := Edge_P_small k t
  have hρ := Edge_rho_le k t
  have hB := Edge_B_le k t (i + 1) (by omega)
  have hWρ : Par.w k t ≤ Par.rho k t := by
    rw [Edge_rho_eq, Edge_m_eq]
    have : (1 : ℝ) ≤ 2 ^ 24 * 2 ^ k := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      (one_le_pow₀ (by norm_num))
    nlinarith
  refine ⟨?_, ?_, ?_, by linarith, Edge_B_nonneg k t _, by linarith⟩
  · rw [Edge_D_eq, Edge_m_eq]; push_cast
    linear_combination (Par.w k t) * hX + Edge_W1 k t
  · have := Edge_P_sq k t (i + 1)
    rw [div_eq_iff hD0.ne'] at this; exact this
  · rw [Edge_P_eq]; positivity

/-! ## The wrong tiles of one core -/

/-- The round `i` leaves at most `(16 + k) b` left of the arm. -/
theorem Edge_okL_round (k t i : ℕ) (hi : i < k - 2) (κ : ℝ) :
    volume (Edge_band (κ - Par.w k t - 2 * edgeP k t (i + 1) + edgeP k t 1)
        (2 * edgeP k t (i + 1)) (edgeD k t (i + 1)) (2 ^ (t + k + (k - i - 1) + 1)) ∪
      (⋃ j ∈ Finset.range (11 + k), Edge_errL (κ - Par.w k t) (edgeP k t (i + 1))
        (edgeP k t (i + 1)) (2 ^ (11 + k)) (2 ^ (t + k + (k - i - 1) + 1)) j) ∪
      column (κ - Par.w k t - edgeB k t (i + 1)) (κ - Par.w k t)) ≤
      ENNReal.ofReal ((16 + k) * edgeB k t (i + 1)) := by
  obtain ⟨hcD, hpb, hp0, hp1, hb0, hb1⟩ := Edge_round_scales k t i hi
  set p := edgeP k t (i + 1)
  set b := edgeB k t (i + 1)
  set c : ℕ := 2 ^ (t + k + (k - i - 1) + 1)
  have hcb : (c : ℝ) * p ^ 2 = b := by rw [hpb]; linear_combination b * hcD
  have h1 : volume (Edge_band (κ - Par.w k t - 2 * p + edgeP k t 1) (2 * p) (edgeD k t (i + 1)) c)
      ≤ ENNReal.ofReal (4 * b) := by
    refine (Edge_band_volume hp1).trans (le_of_eq ?_)
    rw [Edge_ofReal_nat _ (by linarith)]
    congr 1; rw [← hcb]; ring
  have h2 : ∀ j ∈ Finset.range (11 + k), volume (Edge_errL (κ - Par.w k t) p p (2 ^ (11 + k)) c j)
      ≤ ENNReal.ofReal b := fun j _ => by
    have hj : p / 2 ^ (j + 1) ≤ 1 :=
      (div_le_self hp0.le (one_le_pow₀ (by norm_num))).trans (by linarith)
    refine (Edge_errL_volume _ _ _ _ _ _ hj (by linarith)).trans (le_of_eq ?_)
    rw [Edge_ofReal_nat _ (by positivity), ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; rw [← hcb]; push_cast; field_simp; ring
  have h3 : volume (column (κ - Par.w k t - b) (κ - Par.w k t)) ≤ ENNReal.ofReal b := by
    have := Edge_column_volume (α := κ - Par.w k t - b) (β := κ - Par.w k t) (by linarith)
    rwa [show κ - Par.w k t - (κ - Par.w k t - b) = b by ring] at this
  have h2' : volume (⋃ j ∈ Finset.range (11 + k),
      Edge_errL (κ - Par.w k t) p p (2 ^ (11 + k)) c j) ≤ ENNReal.ofReal ((11 + k) * b) := by
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum h2).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    push_cast; rfl
  refine (measure_union_le _ _).trans ((add_le_add ((measure_union_le _ _).trans
    (add_le_add h1 h2')) h3).trans (le_of_eq ?_))
  rw [← ENNReal.ofReal_add (by linarith) (by positivity), ← ENNReal.ofReal_add (by positivity) hb0]
  congr 1; ring

/-- Left of the arm, the wrong tiles of one core have measure at most `(16 + k) w` (tex 300). -/
theorem Edge_okL_volume (k t : ℕ) (hk : 3 ≤ k) (κ : ℝ) :
    volume {z | ¬ Edge_okL k t κ z} ≤ ENNReal.ofReal ((16 + k) * Par.w k t) := by
  have sub : {z | ¬ Edge_okL k t κ z} ⊆ ⋃ i ∈ Finset.range (k - 2),
      (Edge_band (κ - Par.w k t - 2 * edgeP k t (i + 1) + edgeP k t 1)
        (2 * edgeP k t (i + 1)) (edgeD k t (i + 1)) (2 ^ (t + k + (k - i - 1) + 1)) ∪
      (⋃ j ∈ Finset.range (11 + k), Edge_errL (κ - Par.w k t) (edgeP k t (i + 1))
        (edgeP k t (i + 1)) (2 ^ (11 + k)) (2 ^ (t + k + (k - i - 1) + 1)) j) ∪
      column (κ - Par.w k t - edgeB k t (i + 1)) (κ - Par.w k t)) := by
    intro z hz
    simp only [mem_setOf_eq, Edge_okL] at hz
    by_contra hc
    exact hz fun i hi => ⟨fun h => hc (mem_iUnion₂.2 ⟨i, Finset.mem_range.2 hi, Or.inl (Or.inl h)⟩),
      fun j hj h => hc (mem_iUnion₂.2 ⟨i, Finset.mem_range.2 hi,
        Or.inl (Or.inr (mem_iUnion₂.2 ⟨j, Finset.mem_range.2 hj, h⟩))⟩),
      fun h => hc (mem_iUnion₂.2 ⟨i, Finset.mem_range.2 hi, Or.inr h⟩)⟩
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hsum : ∑ i ∈ Finset.range (k - 2), edgeB k t (i + 1) ≤ Par.w k t := by
    have hδ : 0 ≤ edgeDelta k t := div_nonneg (Edge_w_pos k t).le (Edge_m_pos k).le
    linarith [Edge_fill k t (by omega)]
  refine (measure_mono sub).trans ((measure_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum fun i hi => Edge_okL_round k t i (Finset.mem_range.1 hi) κ).trans ?_))
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (by linarith) (Edge_B_nonneg k t _),
    ← Finset.mul_sum]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hsum (by linarith))

/-- Right of the arm, after `n` rounds, the wrong tiles have measure at most the sum of those of
the rounds: the later shifts preserve measure. -/
theorem Edge_okR_volume (k t : ℕ) (κ : ℝ) : ∀ n : ℕ,
    volume {z | ¬ Edge_okR k t κ n z} ≤ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range (11 + k),
      volume (Edge_errR (κ + 2 * Par.w k t) (edgeP k t (i + 1)) (edgeP k t (i + 1)) (2 ^ (11 + k))
        (2 ^ (t + k + (k - i - 1) + 1)) j (11 + k))
  | 0 => by simp [Edge_okR]
  | n + 1 => by
    have sub : {z | ¬ Edge_okR k t κ (n + 1) z} ⊆
        {z | up (edgeD k t (n + 1)) z ∈ {z | ¬ Edge_okR k t κ n z}} ∪
        ⋃ j ∈ Finset.range (11 + k), {z | up (edgeP k t (n + 1)) z ∈
          Edge_errR (κ + 2 * Par.w k t) (edgeP k t (n + 1)) (edgeP k t (n + 1)) (2 ^ (11 + k))
            (2 ^ (t + k + (k - n - 1) + 1)) j (11 + k)} := by
      intro z hz
      by_cases h : Edge_okR k t κ n (up (edgeD k t (n + 1)) z)
      · right
        by_contra hc
        exact hz (Edge_okR_succ.2 ⟨h, fun j hj hj2 =>
          hc (mem_iUnion₂.2 ⟨j, Finset.mem_range.2 hj, hj2⟩)⟩)
      · left; exact h
    calc _ ≤ _ := measure_mono sub
      _ ≤ _ := measure_union_le _ _
      _ ≤ _ := add_le_add ((Edge_volume_up_le _ _).trans (Edge_okR_volume k t κ n))
          ((measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun j _ => Edge_volume_up_le _ _))
      _ = _ := (Finset.sum_range_succ _ _).symm

/-- Right of the arm, the wrong tiles of one core have measure at most `(11 + k) w`, wherever the
later finishes move them (tex 300). -/
theorem Edge_okR_volume_core (k t : ℕ) (hk : 3 ≤ k) (κ s : ℝ) :
    volume {z | ¬ Edge_okR k t κ (k - 2) (up s z)} ≤ ENNReal.ofReal ((11 + k) * Par.w k t) := by
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hsum : ∑ i ∈ Finset.range (k - 2), edgeB k t (i + 1) ≤ Par.w k t := by
    have hδ : 0 ≤ edgeDelta k t := div_nonneg (Edge_w_pos k t).le (Edge_m_pos k).le
    linarith [Edge_fill k t (by omega)]
  have hround : ∀ i ∈ Finset.range (k - 2), ∑ j ∈ Finset.range (11 + k),
      volume (Edge_errR (κ + 2 * Par.w k t) (edgeP k t (i + 1)) (edgeP k t (i + 1)) (2 ^ (11 + k))
        (2 ^ (t + k + (k - i - 1) + 1)) j (11 + k)) ≤
      ENNReal.ofReal ((11 + k) * edgeB k t (i + 1)) := fun i hi => by
    obtain ⟨hcD, hpb, hp0, hp1, hb0, hb1⟩ := Edge_round_scales k t i (Finset.mem_range.1 hi)
    have hcb : ((2 ^ (t + k + (k - i - 1) + 1) : ℕ) : ℝ) * edgeP k t (i + 1) ^ 2 =
        edgeB k t (i + 1) := by rw [hpb]; linear_combination edgeB k t (i + 1) * hcD
    have hj : ∀ j ∈ Finset.range (11 + k), volume (Edge_errR (κ + 2 * Par.w k t)
        (edgeP k t (i + 1)) (edgeP k t (i + 1)) (2 ^ (11 + k)) (2 ^ (t + k + (k - i - 1) + 1)) j
        (11 + k)) ≤ ENNReal.ofReal (edgeB k t (i + 1)) := fun j _ => by
      refine (Edge_errR_volume _ _ _ _ _ _ _
        ((div_le_self hp0.le (one_le_pow₀ (by norm_num))).trans (by linarith))
        (by linarith)).trans (le_of_eq ?_)
      rw [Edge_ofReal_nat _ (by positivity), ← ENNReal.ofReal_ofNat 2,
        ← ENNReal.ofReal_mul (by norm_num)]
      congr 1; rw [← hcb]; push_cast; field_simp; ring
    refine (Finset.sum_le_sum hj).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    push_cast; rfl
  refine (Edge_volume_up_le s _).trans ((Edge_okR_volume k t κ (k - 2)).trans
    ((Finset.sum_le_sum hround).trans ?_))
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (by linarith) (Edge_B_nonneg k t _),
    ← Finset.mul_sum]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hsum (by linarith))

end TwoThirds
