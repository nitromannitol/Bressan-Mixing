import Bressan.TurnsPairsWeakBasic

/-! # The variations of the shears over the arcs of `𝒟`

In the proof of Lemma 4 of the paper *Mixing by turns and shears*, the family `𝒟` of arcs consists
of the circle and of two partitions of the circle for each of fewer than `log₂ (1/ε) ≤ 3L/2`
scales. For a `1`-periodic function `g`, the variations of `g` over the arcs of one partition add
up to at most the variation of `g` over a period. Hence `∑_{Γ ∈ 𝒟} ω(0, N + 1; Γ) ≤ (1 + 3L) σ`. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace Bressan.Turns.PairsWeak

/-- The variations of `g` over consecutive intervals of length `h ≥ 0` add up to at most its
variation over their union. -/
theorem sum_eVariationOn_Ico_le (g : ℝ → ℝ) (c : ℝ) {h : ℝ} (hh : 0 ≤ h) (n : ℕ) :
    ∑ i ∈ Finset.range n, eVariationOn g (Ico (c + i * h) (c + i * h + h)) ≤
      eVariationOn g (Ico c (c + n * h)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hn : (0:ℝ) ≤ n * h := mul_nonneg n.cast_nonneg hh
    calc _ ≤ eVariationOn g (Ico c (c + n * h)) +
          eVariationOn g (Ico (c + n * h) (c + n * h + h)) := add_le_add ih le_rfl
      _ ≤ eVariationOn g (Ico c (c + n * h) ∪ Ico (c + n * h) (c + n * h + h)) :=
          eVariationOn.add_le_union g (fun x hx y hy => hx.2.le.trans hy.1)
      _ = eVariationOn g (Ico c (c + ((n + 1 : ℕ) : ℝ) * h)) := by
          rw [Ico_union_Ico_eq_Ico (by linarith) (by linarith)]
          congr 2
          push_cast
          ring

/-- The variation of a `1`-periodic function over `[c, c + 1)`, for `0 ≤ c ≤ 1`, is at most its
variation over `[0, 1]`. -/
theorem eVariationOn_Ico_period_le {g : ℝ → ℝ} (hg : Function.Periodic g 1) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) : eVariationOn g (Ico c (c + 1)) ≤ eVariationOn g (Icc 0 1) := by
  have h1 : eVariationOn g (Icc 1 (c + 1)) = eVariationOn g (Icc 0 c) := by
    have := eVariationOn.comp_eq_of_monotoneOn g (fun x => x + 1) (t := Icc 0 c)
      (fun x _ y _ h => by simp only; linarith)
    rw [image_add_const_Icc, zero_add] at this
    rw [← this]
    congr 1
    funext x
    exact hg x
  have h2 : eVariationOn g (Icc c (c + 1)) =
      eVariationOn g (Icc c 1) + eVariationOn g (Icc 1 (c + 1)) := by
    have := eVariationOn.Icc_add_Icc g (s := univ) hc1 (by linarith : (1:ℝ) ≤ c + 1)
      (mem_univ _)
    simpa using this.symm
  have h3 : eVariationOn g (Icc 0 c) + eVariationOn g (Icc c 1) = eVariationOn g (Icc 0 1) := by
    simpa using eVariationOn.Icc_add_Icc g (s := univ) hc0 hc1 (mem_univ c)
  calc eVariationOn g (Ico c (c + 1)) ≤ eVariationOn g (Icc c (c + 1)) :=
        eVariationOn.mono g Ico_subset_Icc_self
    _ = _ := by rw [h2, h1, add_comm, h3]

theorem sum_insert_le_ennreal {α : Type*} [DecidableEq α] (f : α → ℝ≥0∞) (a : α)
    (s : Finset α) : ∑ x ∈ insert a s, f x ≤ f a + ∑ x ∈ s, f x := by
  by_cases ha : a ∈ s
  · rw [Finset.insert_eq_of_mem ha]
    exact le_add_self
  · rw [Finset.sum_insert ha]

theorem sum_union_le_ennreal {α : Type*} [DecidableEq α] (f : α → ℝ≥0∞) (s t : Finset α) :
    ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  rw [← Finset.sum_union_inter]
  exact le_self_add

theorem sum_image_le_ennreal {α β : Type*} [DecidableEq β] (f : β → ℝ≥0∞) (g : α → β)
    (s : Finset α) : ∑ x ∈ s.image g, f x ≤ ∑ i ∈ s, f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.image_insert, Finset.sum_insert ha]
    exact (sum_insert_le_ennreal f _ _).trans (add_le_add le_rfl ih)

theorem sum_biUnion_le_ennreal {ι α : Type*} [DecidableEq α] (f : α → ℝ≥0∞) (s : Finset ι)
    (t : ι → Finset α) : ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (sum_union_le_ennreal f _ _).trans (add_le_add le_rfl ih)

/-- For a `1`-periodic `g`, the variations of `g` over the arcs of `𝒟` add up to at most
`1 + 2 #scales` times its variation over a period. -/
theorem sum_arcs_eVariationOn_le {g : ℝ → ℝ} (hg : Function.Periodic g 1) (ε : ℝ) :
    ∑ Γ ∈ arcs ε, eVariationOn g (Ico Γ.1 (Γ.1 + Γ.2)) ≤
      (1 + 2 * ((scales ε).card : ℝ≥0∞)) * eVariationOn g (Icc 0 1) := by
  classical
  set V := eVariationOn g (Icc 0 1)
  set F : ℝ × ℝ → ℝ≥0∞ := fun Γ => eVariationOn g (Ico Γ.1 (Γ.1 + Γ.2)) with hF
  have hscale : ∀ j : ℕ, ∑ Γ ∈ ((Finset.range (2 ^ j)).image
      (fun i : ℕ => ((i : ℝ) * (2:ℝ)⁻¹ ^ j, (2:ℝ)⁻¹ ^ j)) ∪
      (Finset.range (2 ^ j)).image
      (fun i : ℕ => (((i : ℝ) + 1/2) * (2:ℝ)⁻¹ ^ j, (2:ℝ)⁻¹ ^ j))), F Γ ≤ 2 * V := by
    intro j
    set h : ℝ := (2:ℝ)⁻¹ ^ j with hh_def
    have hh : 0 ≤ h := by positivity
    have hh1 : h ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hnh : ((2 ^ j : ℕ) : ℝ) * h = 1 := by
      rw [hh_def]
      push_cast
      rw [← mul_pow]
      norm_num
    refine (sum_union_le_ennreal F _ _).trans ?_
    rw [two_mul]
    refine add_le_add ((sum_image_le_ennreal F _ _).trans ?_)
      ((sum_image_le_ennreal F _ _).trans ?_)
    · have := sum_eVariationOn_Ico_le g 0 hh (2 ^ j)
      simp only [zero_add, hnh] at this
      exact this.trans (eVariationOn.mono g Ico_subset_Icc_self)
    · have := sum_eVariationOn_Ico_le g (h / 2) hh (2 ^ j)
      rw [hnh] at this
      calc ∑ i ∈ Finset.range (2 ^ j), F (((i : ℝ) + 1/2) * h, h)
          = ∑ i ∈ Finset.range (2 ^ j),
              eVariationOn g (Ico (h / 2 + i * h) (h / 2 + i * h + h)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hF]
            simp only
            rw [show ((i : ℝ) + 1/2) * h = h / 2 + i * h by ring]
        _ ≤ _ := this
        _ ≤ V := eVariationOn_Ico_period_le hg (by positivity) (by linarith)
  calc ∑ Γ ∈ arcs ε, F Γ ≤ F (0, 1) + ∑ Γ ∈ (scales ε).biUnion (fun j =>
        (Finset.range (2 ^ j)).image (fun i : ℕ => ((i : ℝ) * (2:ℝ)⁻¹ ^ j, (2:ℝ)⁻¹ ^ j)) ∪
        (Finset.range (2 ^ j)).image
          (fun i : ℕ => (((i : ℝ) + 1/2) * (2:ℝ)⁻¹ ^ j, (2:ℝ)⁻¹ ^ j))), F Γ :=
        sum_insert_le_ennreal F _ _
    _ ≤ V + ∑ j ∈ scales ε, 2 * V := by
        refine add_le_add ?_ ((sum_biUnion_le_ennreal F _ _).trans
          (Finset.sum_le_sum fun j _ => hscale j))
        rw [hF]
        simp only [zero_add]
        exact eVariationOn.mono g Ico_subset_Icc_self
    _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring

/-- For a valid move, the variations of its shear function over the arcs of `𝒟` add up to at
most `1 + 2 #scales` times its shear cost. -/
theorem sum_arcs_variation_le {m : Move} (hm : m.Valid) (ε : ℝ) :
    ∑ Γ ∈ arcs ε, (eVariationOn m.profile (Ico Γ.1 (Γ.1 + Γ.2))).toReal ≤
      (1 + 2 * ((scales ε).card : ℝ)) * m.shearCost := by
  rcases m with ⟨a₁, a₂, s₁, s₂, k⟩ | g
  · simp [Move.profile, Move.shearCost, eVariationOn_zero_fun]
  · obtain ⟨hper, hbv⟩ := hm
    simp only [Move.profile, Move.shearCost]
    have h := sum_arcs_eVariationOn_le hper ε
    have hfin : (1 + 2 * ((scales ε).card : ℝ≥0∞)) * eVariationOn g (Icc 0 1) ≠ ∞ :=
      ENNReal.mul_ne_top (by simp [ENNReal.mul_eq_top]) hbv
    rw [← ENNReal.toReal_sum (fun Γ hΓ => ne_top_of_le_ne_top hfin
      ((Finset.single_le_sum (fun _ _ => bot_le) hΓ).trans h))]
    refine (ENNReal.toReal_mono hfin h).trans_eq ?_
    rw [ENNReal.toReal_mul]
    congr 1

/-- The number of scales is at most `3L/2`. -/
theorem card_scales_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ((scales ε).card : ℝ) ≤ 3 / 2 * Real.log (1/ε) := by
  set L := Real.log (1/ε) with hL_def
  have hL : 0 < L := Real.log_pos (by rw [one_div]; exact (one_lt_inv₀ hε).2 hε1)
  have hlog2 := Real.log_two_gt_d9
  have hmem : ∀ j ∈ scales ε, (j : ℝ) ≤ 3/2 * L := by
    intro j hj
    simp only [scales, Finset.mem_filter] at hj
    obtain ⟨-, -, hj2⟩ := hj
    have h1 : (2:ℝ) ^ j * ε < 1 := by
      have : (2:ℝ) ^ j * (2 * ε) < (2:ℝ) ^ j * (2⁻¹) ^ j :=
        mul_lt_mul_of_pos_left hj2 (by positivity)
      rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow] at this
      have h2j : (0:ℝ) < 2 ^ j := by positivity
      nlinarith
    have h2 : (j : ℝ) * Real.log 2 < L := by
      rw [← Real.log_pow]
      exact Real.log_lt_log (by positivity) ((lt_div_iff₀ hε).2 h1)
    nlinarith [j.cast_nonneg (α := ℝ)]
  calc ((scales ε).card : ℝ) ≤ (Finset.Icc 1 ⌊3/2 * L⌋₊).card := by
        exact_mod_cast Finset.card_le_card (fun j hj => by
          simp only [Finset.mem_Icc]
          exact ⟨(Finset.mem_filter.1 hj).2.1, Nat.le_floor (hmem j hj)⟩)
    _ ≤ 3/2 * L := by
        simp only [Nat.card_Icc, add_tsub_cancel_right]
        exact Nat.floor_le (by positivity)

theorem shearCost_nonneg (ms : List Move) : 0 ≤ shearCost ms := by
  rw [shearCost, sum_map_eq_sum_stepMove]
  exact Finset.sum_nonneg fun k _ => shearCost_move_nonneg _

theorem turnCost_nonneg (ms : List Move) : 0 ≤ turnCost ms := by
  rw [turnCost, sum_map_eq_sum_stepMove]
  exact Finset.sum_nonneg fun k _ => turnCost_move_nonneg _

/-- `∑_{Γ ∈ 𝒟} ω(0, N + 1; Γ) ≤ (1 + 3L) σ`. -/
theorem sum_arcs_omega_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) {ms : List Move}
    (hv : ∀ m ∈ ms, m.Valid) :
    ∑ Γ ∈ arcs ε, omega ms 0 (ms.length + 1) Γ ≤ (1 + 3 * Real.log (1/ε)) * shearCost ms := by
  unfold omega
  rw [Finset.sum_comm]
  have e : Finset.Ioo 0 (ms.length + 1) = Finset.Icc 1 ms.length := by
    ext k
    simp only [Finset.mem_Ioo, Finset.mem_Icc]
    omega
  calc _ ≤ ∑ k ∈ Finset.Ioo 0 (ms.length + 1),
        (1 + 2 * ((scales ε).card : ℝ)) * (stepMove ms k).shearCost :=
        Finset.sum_le_sum fun k _ => sum_arcs_variation_le (stepMove_valid hv k) ε
    _ = (1 + 2 * ((scales ε).card : ℝ)) * shearCost ms := by
        rw [← Finset.mul_sum, e, shearCost, sum_map_eq_sum_stepMove]
    _ ≤ _ := by
        have := card_scales_le hε hε1
        exact mul_le_mul_of_nonneg_right (by linarith) (shearCost_nonneg ms)

end Bressan.Turns.PairsWeak
