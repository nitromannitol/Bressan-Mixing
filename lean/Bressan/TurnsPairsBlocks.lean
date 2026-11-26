import Bressan.TurnsPairsDefs

/-! # Step 2 of the proof of Lemma 4 of the paper *Mixing by turns and shears*

Between two consecutive elements `a₁ < a₂` of `{0} ∪ Λ(z) ∪ Λ(w) ∪ {N + 1}`, every map is a vertical
shear or a turn that fixes both points, so the horizontal coordinates `x₁` of `z_{a₁}` and `x₂` of
`w_{a₁}` do not change and the truncated distance grows by at most
`|∑ (g_k(x₁) - g_k(x₂))| ≤ ω(a₁, a₂; Γ)`, for an arc `Γ` of `𝒟` that contains lifts of `x₁` and `x₂`
and has length at most `4 d_ε(z_{a₁}, w_{a₁})`. Hence the increase over this interval is at most
`log (1 + 4 ω*(a₁, a₃; x₁))`, where `a₃` is the least element of `Λ(z) ∪ {N + 1}` larger than `a₁`
when `a₁ ∈ {0} ∪ Λ(z)` (and symmetrically for `w`), and the sum of the increases at the shear steps
is at most `Ω(z) + Ω(w)`. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace Bressan.Turns

/-! ### Moves that do not turn a point -/

/-- A move maps a point outside the set that it turns to its vertical translate by the function of
the move at the abscissa of the point in `[0, 1)`. -/
private theorem map_of_not_mem_region {m : Move} {p : TwoTorus} (hp : p ∉ m.region) :
    m.map p = (p.1, p.2 + ((m.profile (AddCircle.equivIco 1 0 p.1 : ℝ) : ℝ) : UnitAddCircle)) := by
  rcases m with ⟨a₁, a₂, s₁, s₂, k⟩ | g
  · simp only [Move.region] at hp
    simp [Move.map, hp, Move.profile]
  · rfl

/-- The function of a turn is zero. -/
private theorem profile_of_isTurn {m : Move} (h : m.isTurn = true) : m.profile = 0 := by
  rcases m with ⟨a₁, a₂, s₁, s₂, k⟩ | g
  · rfl
  · simp [Move.isTurn] at h

/-- A step at which `z` is turned is a turn. -/
private theorem isTurn_of_mem_turnSteps {ms : List Move} {z : TwoTorus} {k : ℕ}
    (h : k ∈ turnSteps ms z) : (stepMove ms k).isTurn = true := by
  simp only [turnSteps, Finset.mem_filter] at h
  rcases hk : stepMove ms k with ⟨a₁, a₂, s₁, s₂, t⟩ | g
  · rfl
  · rw [hk] at h
    simp [Move.region] at h

/-- The function of every step of a composition of valid moves is `1`-periodic and of bounded
variation on `[0, 1]`. -/
private theorem profile_stepMove {ms : List Move} (hv : ∀ m ∈ ms, m.Valid) (k : ℕ) :
    Function.Periodic (stepMove ms k).profile 1 ∧
      BoundedVariationOn (stepMove ms k).profile (Icc 0 1) := by
  have h0 : Function.Periodic (0 : ℝ → ℝ) 1 ∧ BoundedVariationOn (0 : ℝ → ℝ) (Icc 0 1) := by
    refine ⟨fun _ => rfl, ?_⟩
    unfold BoundedVariationOn
    rw [eVariationOn.constant_on]
    · exact ENNReal.zero_ne_top
    · rintro _ ⟨_, _, rfl⟩ _ ⟨_, _, rfl⟩
      rfl
  have hm : (stepMove ms k).Valid := by
    unfold stepMove
    split_ifs
    · exact ⟨fun _ => rfl, h0.2⟩
    · rcases lt_or_ge (k - 1) ms.length with h | h
      · rw [List.getD_eq_getElem _ _ h]
        exact hv _ (List.getElem_mem h)
      · rw [List.getD_eq_default _ _ h]
        exact ⟨fun _ => rfl, h0.2⟩
  rcases hk : stepMove ms k with ⟨a₁, a₂, s₁, s₂, t⟩ | g
  · exact h0
  · rw [hk] at hm
    exact hm

/-- If no turn moves `z` at the steps `a < k ≤ m`, then `z_m` is the vertical translate of `z_a`
by the sum of the functions of these steps at the abscissa of `z_a`. -/
private theorem traj_block {ms : List Move} {z : TwoTorus} {a : ℕ} (m : ℕ) (ham : a ≤ m)
    (h : ∀ k, a < k → k ≤ m → traj ms (k - 1) z ∉ (stepMove ms k).region) :
    traj ms m z = ((traj ms a z).1, (traj ms a z).2 +
      ((∑ k ∈ Finset.Ioc a m,
        (stepMove ms k).profile (AddCircle.equivIco 1 0 (traj ms a z).1 : ℝ) : ℝ) :
          UnitAddCircle)) := by
  induction m, ham using Nat.le_induction with
  | base => simp
  | succ m ham ih =>
    have ih' := ih (fun k hk1 hk2 => h k hk1 (by omega))
    have hm := h (m + 1) (by omega) le_rfl
    rw [Nat.add_sub_cancel] at hm
    rw [traj_succ, map_of_not_mem_region hm, ih', Finset.sum_Ioc_succ_top ham, AddCircle.coe_add,
      add_assoc]

/-- A turn that does not turn `z_{k-1}` fixes it. -/
private theorem traj_eq_of_isTurn {ms : List Move} {z : TwoTorus} {k : ℕ} (hk : 1 ≤ k)
    (ht : (stepMove ms k).isTurn = true) (hr : traj ms (k - 1) z ∉ (stepMove ms k).region) :
    traj ms k z = traj ms (k - 1) z := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hr ⊢
  rw [traj_succ, map_of_not_mem_region hr, profile_of_isTurn ht]
  simp

/-! ### The truncated distance -/

private theorem truncDist_pos {ε : ℝ} (hε : 0 < ε) (z w : TwoTorus) : 0 < truncDist ε z w :=
  lt_max_of_lt_right hε

private theorem truncDist_comm (ε : ℝ) (z w : TwoTorus) : truncDist ε z w = truncDist ε w z := by
  simp [truncDist, tdist, dist_comm]

/-- The truncated distance is at least `ε` and at least the distance of the abscissas. -/
private theorem max_dist_fst_le_truncDist (ε : ℝ) (z w : TwoTorus) :
    max ε (dist z.1 w.1) ≤ truncDist ε z w := by
  refine max_le (le_max_right _ _) (le_trans ?_ (le_max_left _ _))
  exact (le_abs_self _).trans (Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))

/-- Translating two points vertically by `s` and `t` increases their truncated distance by at most
`|s - t|`. -/
private theorem truncDist_shift_le (ε : ℝ) (z w : TwoTorus) (s t : ℝ) :
    truncDist ε (z.1, z.2 + (s : UnitAddCircle)) (w.1, w.2 + (t : UnitAddCircle)) ≤
      truncDist ε z w + |s - t| := by
  unfold truncDist tdist
  have h1 : dist (z.2 + (s : UnitAddCircle)) (w.2 + (t : UnitAddCircle)) ≤ dist z.2 w.2 + |s - t| := by
    refine (dist_add_add_le _ _ _ _).trans (add_le_add_right ?_ _)
    rw [dist_eq_norm, ← AddCircle.coe_sub]
    exact QuotientAddGroup.norm_mk_le_norm.trans_eq (Real.norm_eq_abs _)
  have h2 : dist z.2 w.2 ≤ √(dist z.1 w.1 ^ 2 + dist z.2 w.2 ^ 2) :=
    (le_abs_self _).trans (Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg _)))
  have hsq := Real.sq_sqrt (by positivity : 0 ≤ dist z.1 w.1 ^ 2 + dist z.2 w.2 ^ 2)
  have h3 : √(dist z.1 w.1 ^ 2 + dist (z.2 + (s : UnitAddCircle)) (w.2 + (t : UnitAddCircle)) ^ 2) ≤
      √(dist z.1 w.1 ^ 2 + dist z.2 w.2 ^ 2) + |s - t| := by
    rw [Real.sqrt_le_left (by positivity)]
    have e0 := dist_nonneg (x := z.2 + (s : UnitAddCircle)) (y := w.2 + (t : UnitAddCircle))
    have e1 := abs_nonneg (s - t)
    have e2 := dist_nonneg (x := z.2) (y := w.2)
    nlinarith [mul_nonneg (sub_nonneg.2 h2) e1, mul_nonneg (sub_nonneg.2 h1) (add_nonneg e0 (add_nonneg e2 e1))]
  calc max (√(dist z.1 w.1 ^ 2 + dist (z.2 + (s : UnitAddCircle)) (w.2 + (t : UnitAddCircle)) ^ 2)) ε
      ≤ max (√(dist z.1 w.1 ^ 2 + dist z.2 w.2 ^ 2) + |s - t|) ε := max_le_max h3 le_rfl
    _ ≤ max (√(dist z.1 w.1 ^ 2 + dist z.2 w.2 ^ 2)) ε + |s - t| :=
        max_le (add_le_add (le_max_left _ _) le_rfl)
          (le_add_of_le_of_nonneg (le_max_right _ _) (abs_nonneg _))

/-! ### Variation of a periodic function on an arc -/

/-- A `1`-periodic function has the same variation on `[n, n + 1]` as on `[0, 1]`. -/
private theorem eVariationOn_Icc_int {g : ℝ → ℝ} (hg : Function.Periodic g 1) (n : ℤ) :
    eVariationOn g (Icc (n : ℝ) (n + 1)) = eVariationOn g (Icc 0 1) := by
  have e : g ∘ (fun x => x + (n : ℝ)) = g := funext fun x => by
    simpa using hg.int_mul n x
  calc eVariationOn g (Icc (n : ℝ) (n + 1))
      = eVariationOn g ((fun x => x + (n : ℝ)) '' Icc 0 1) := by
        rw [Set.image_add_const_Icc, zero_add, add_comm 1]
    _ = eVariationOn (g ∘ fun x => x + (n : ℝ)) (Icc 0 1) :=
        (eVariationOn.comp_eq_of_monotoneOn g _ (fun a _ b _ hab => by simpa using hab)).symm
    _ = _ := by rw [e]

/-- A `1`-periodic function of bounded variation on `[0, 1]` has finite variation on every
interval of length at most `1`. -/
private theorem eVariationOn_Ico_ne_top {g : ℝ → ℝ} (hg : Function.Periodic g 1)
    (hbv : BoundedVariationOn g (Icc 0 1)) {α ℓ : ℝ} (hℓ : ℓ ≤ 1) :
    eVariationOn g (Ico α (α + ℓ)) ≠ ∞ := by
  have h1 : Ico α (α + ℓ) ⊆ Icc (⌊α⌋ : ℝ) (⌊α⌋ + 2) := by
    intro x hx
    exact ⟨by linarith [Int.floor_le α, hx.1], by linarith [Int.lt_floor_add_one α, hx.2]⟩
  have h2 : eVariationOn g (Icc (⌊α⌋ : ℝ) (⌊α⌋ + 2)) =
      eVariationOn g (Icc 0 1) + eVariationOn g (Icc 0 1) := by
    have := eVariationOn.Icc_add_Icc g (s := Icc (⌊α⌋ : ℝ) (⌊α⌋ + 2)) (a := ⌊α⌋) (b := ⌊α⌋ + 1)
      (c := ⌊α⌋ + 2) (by linarith) (by linarith) ⟨by linarith, by linarith⟩
    rw [inter_eq_right.2 (Icc_subset_Icc le_rfl (by linarith)),
      inter_eq_right.2 (Icc_subset_Icc (by linarith) le_rfl), inter_self] at this
    rw [← this, eVariationOn_Icc_int hg ⌊α⌋]
    have h3 := eVariationOn_Icc_int hg (⌊α⌋ + 1)
    push_cast at h3
    rw [show (⌊α⌋ : ℝ) + 1 + 1 = ⌊α⌋ + 2 by ring] at h3
    rw [h3]
  exact ne_top_of_le_ne_top (by rw [h2]; exact ENNReal.add_ne_top.2 ⟨hbv, hbv⟩)
    (eVariationOn.mono g h1)

/-- The difference of the values of a function at two points of a set is at most its variation on
the set, when this variation is finite. -/
private theorem abs_sub_le_eVariationOn {g : ℝ → ℝ} {s : Set ℝ} (hs : eVariationOn g s ≠ ∞)
    {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) : |g x - g y| ≤ (eVariationOn g s).toReal := by
  rw [← Real.dist_eq, dist_edist]
  exact ENNReal.toReal_mono hs (eVariationOn.edist_le g hx hy)

/-- A `1`-periodic function takes the same value at two lifts of a point of the circle. -/
private theorem periodic_eq_of_coe_eq {g : ℝ → ℝ} (hg : Function.Periodic g 1) {x y : ℝ}
    (h : (x : UnitAddCircle) = (y : UnitAddCircle)) : g x = g y := by
  have := congrArg hg.lift h
  simpa only [Function.Periodic.lift_coe] using this

/-! ### Choice of the arc -/

/-- If `max ε δ < 1/4`, then for `0 ≤ x₀ < 1` some dyadic arc of `𝒟`, or its translate by half its
length, of length at most `4 max ε δ`, contains `x₀` and `x₀ + δ`. -/
private theorem exists_dyadic_arc {ε : ℝ} (hε : 0 < ε) {x₀ δ : ℝ} (h0 : 0 ≤ x₀) (h1 : x₀ < 1)
    (hδ : 0 ≤ δ) (hr : max ε δ < 1 / 4) :
    ∃ Γ ∈ arcs ε, 0 < Γ.2 ∧ Γ.2 ≤ 1 ∧ Γ.2 ≤ 4 * max ε δ ∧
      x₀ ∈ Ico Γ.1 (Γ.1 + Γ.2) ∧ x₀ + δ ∈ Ico Γ.1 (Γ.1 + Γ.2) := by
  have hr0 : 0 < max ε δ := lt_max_of_lt_left hε
  have hεr : ε ≤ max ε δ := le_max_left _ _
  have hδr : δ ≤ max ε δ := le_max_right _ _
  have hex : ∃ n : ℕ, (2:ℝ)⁻¹ ^ (n + 2) ≤ max ε δ := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hr0 (by norm_num : (2:ℝ)⁻¹ < 1)
    exact ⟨n, le_of_lt (lt_of_le_of_lt
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) hn)⟩
  classical
  obtain ⟨j, hj, hjmin⟩ : ∃ j : ℕ, (2:ℝ)⁻¹ ^ (j + 2) ≤ max ε δ ∧
      ∀ i < j, ¬ (2:ℝ)⁻¹ ^ (i + 2) ≤ max ε δ :=
    ⟨Nat.find hex, Nat.find_spec hex, fun i hi => Nat.find_min hex hi⟩
  have hj0 : j ≠ 0 := by
    rintro rfl
    have : (2:ℝ)⁻¹ ^ (0 + 2) = 1 / 4 := by norm_num
    linarith
  have hj1 : max ε δ < (2:ℝ)⁻¹ ^ (j + 1) := by
    have := hjmin (j - 1) (by omega)
    rw [show j - 1 + 2 = j + 1 by omega] at this
    exact lt_of_not_ge this
  have hq : (2:ℝ)⁻¹ ^ (j + 2) = (2:ℝ)⁻¹ ^ j / 4 := by ring
  have hq' : (2:ℝ)⁻¹ ^ (j + 1) = (2:ℝ)⁻¹ ^ j / 2 := by ring
  have h2j : (2:ℝ) ^ j * (2:ℝ)⁻¹ ^ j = 1 := by rw [← mul_pow]; norm_num
  rw [hq] at hj
  rw [hq'] at hj1
  set h := (2:ℝ)⁻¹ ^ j with hh
  have hpos : 0 < h := by positivity
  have hle1 : h ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hscale : j ∈ scales ε := by
    unfold scales
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, by omega, by linarith⟩
    have hle : (j : ℝ) ≤ Real.logb 2 (1 / ε) := by
      rw [Real.le_logb_iff_rpow_le one_lt_two (by positivity), Real.rpow_natCast,
        le_div_iff₀ hε]
      have := mul_lt_mul_of_pos_left (show 2 * ε < h by linarith) (pow_pos two_pos j)
      linarith
    have : j ≤ ⌈Real.logb 2 (1 / ε)⌉₊ := by
      exact_mod_cast hle.trans (Nat.le_ceil _)
    omega
  set i := ⌊x₀ / h⌋₊ with hi
  have hi1 : (i : ℝ) * h ≤ x₀ := by
    have := Nat.floor_le (div_nonneg h0 hpos.le)
    rwa [← hi, le_div_iff₀ hpos] at this
  have hi2 : x₀ < ((i : ℝ) + 1) * h := by
    have := Nat.lt_floor_add_one (x₀ / h)
    rwa [← hi, div_lt_iff₀ hpos] at this
  have hi3 : i < 2 ^ j := by
    have : (i : ℝ) < 2 ^ j := lt_of_mul_lt_mul_right (by linarith : (i : ℝ) * h < 2 ^ j * h) hpos.le
    exact_mod_cast this
  by_cases hx : x₀ < ((i : ℝ) + 1 / 2) * h
  · refine ⟨((i : ℝ) * h, h), ?_, hpos, hle1, by linarith, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · unfold arcs
      exact Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨j, hscale, Finset.mem_union_left _
        (Finset.mem_image.2 ⟨i, Finset.mem_range.2 hi3, rfl⟩)⟩)
    all_goals simp only; linarith
  · push Not at hx
    refine ⟨(((i : ℝ) + 1 / 2) * h, h), ?_, hpos, hle1, by linarith, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · unfold arcs
      exact Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨j, hscale, Finset.mem_union_right _
        (Finset.mem_image.2 ⟨i, Finset.mem_range.2 hi3, rfl⟩)⟩)
    all_goals simp only; linarith

/-- For two points `x₁, x₂` of the circle there is an arc `Γ` of `𝒟` with
`|Γ| ≤ 4 max ε (dist x₁ x₂)` that contains lifts of `x₁` and `x₂`. -/
private theorem exists_arc {ε : ℝ} (hε : 0 < ε) (x₁ x₂ : UnitAddCircle) :
    ∃ Γ ∈ arcs ε, 0 < Γ.2 ∧ Γ.2 ≤ 1 ∧ Γ.2 ≤ 4 * max ε (dist x₁ x₂) ∧
      ∃ y₁ ∈ Ico Γ.1 (Γ.1 + Γ.2), ∃ y₂ ∈ Ico Γ.1 (Γ.1 + Γ.2),
        (y₁ : UnitAddCircle) = x₁ ∧ (y₂ : UnitAddCircle) = x₂ := by
  by_cases hr : max ε (dist x₁ x₂) < 1 / 4
  · obtain ⟨s, hs, hs'⟩ : ∃ s : ℝ, |s| = dist x₁ x₂ ∧ ((s : ℝ) : UnitAddCircle) = x₂ - x₁ := by
      obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (x₂ - x₁)
      refine ⟨t - round t, ?_, ?_⟩
      · rw [dist_comm, dist_eq_norm, ← ht, ← UnitAddCircle.norm_eq]
      · have hz : (((round t : ℤ) : ℝ) : UnitAddCircle) = 0 :=
          (AddCircle.coe_eq_zero_iff (p := (1:ℝ))).2 ⟨round t, by simp⟩
        rw [AddCircle.coe_sub, hz, sub_zero]
        exact ht
    rcases le_or_gt 0 s with h0 | h0
    · rw [abs_of_nonneg h0] at hs
      have hm := (AddCircle.equivIco 1 0 x₁).2
      obtain ⟨Γ, hΓ, h1, h2, h3, h4, h5⟩ := exists_dyadic_arc hε (x₀ := AddCircle.equivIco 1 0 x₁) (δ := s)
        hm.1 (by simpa using hm.2) h0 (by rwa [hs])
      refine ⟨Γ, hΓ, h1, h2, by rwa [← hs], _, h4, _, h5, by simp, ?_⟩
      rw [AddCircle.coe_add, hs', AddCircle.coe_equivIco]
      abel
    · rw [abs_of_neg h0] at hs
      have hm := (AddCircle.equivIco 1 0 x₂).2
      obtain ⟨Γ, hΓ, h1, h2, h3, h4, h5⟩ := exists_dyadic_arc hε (x₀ := AddCircle.equivIco 1 0 x₂) (δ := -s)
        hm.1 (by simpa using hm.2) (by linarith) (by rwa [hs])
      refine ⟨Γ, hΓ, h1, h2, by rwa [← hs], _, h5, _, h4, ?_, by simp⟩
      rw [AddCircle.coe_add, AddCircle.coe_neg, hs', AddCircle.coe_equivIco]
      abel
  · refine ⟨(0, 1), Finset.mem_insert_self _ _, one_pos, le_rfl, by linarith [not_lt.1 hr],
      _, (AddCircle.equivIco 1 0 x₁).2, _, (AddCircle.equivIco 1 0 x₂).2, by simp, by simp⟩

/-! ### The bound on one interval -/

private theorem omega_nonneg (ms : List Move) (a b : ℕ) (Γ : ℝ × ℝ) : 0 ≤ omega ms a b Γ :=
  Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg

private theorem omega_mono (ms : List Move) {a b c : ℕ} (hbc : b ≤ c) (Γ : ℝ × ℝ) :
    omega ms a b Γ ≤ omega ms a c Γ :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioo_subset_Ioo_right hbc)
    (fun _ _ _ => ENNReal.toReal_nonneg)

private theorem omegaStar_nonneg (ε : ℝ) (ms : List Move) (a b : ℕ) (x : UnitAddCircle) :
    0 ≤ omegaStar ε ms a b x := by
  unfold omegaStar
  refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_insert_self (0, 1) _))
  split_ifs
  · exact div_nonneg (omega_nonneg _ _ _ _) zero_le_one
  · exact le_rfl

/-- The bound on one interval in Step 2 of the proof of Lemma 4: if no turn moves `z` or `w` at the
steps `a < k < b`, and `b ≤ c`, then
`log (d_ε(z_{b-1}, w_{b-1}) / d_ε(z_a, w_a)) ≤ log (1 + 4 ω*(a, c; x(z_a)))`. -/
private theorem block_bound {ε : ℝ} (hε : 0 < ε) {ms : List Move} (hv : ∀ m ∈ ms, m.Valid)
    (z w : TwoTorus) {a b c : ℕ} (hab : a < b) (hbc : b ≤ c)
    (hz : ∀ k, a < k → k < b → traj ms (k - 1) z ∉ (stepMove ms k).region)
    (hw : ∀ k, a < k → k < b → traj ms (k - 1) w ∉ (stepMove ms k).region) :
    Real.log (truncDist ε (traj ms (b - 1) z) (traj ms (b - 1) w) /
      truncDist ε (traj ms a z) (traj ms a w)) ≤
      Real.log (1 + 4 * omegaStar ε ms a c (traj ms a z).1) := by
  have hIoc : Finset.Ioc a (b - 1) = Finset.Ioo a b := by
    ext k
    simp only [Finset.mem_Ioc, Finset.mem_Ioo]
    omega
  have tz := traj_block (ms := ms) (z := z) (b - 1) (by omega) (fun k h1 h2 => hz k h1 (by omega))
  have tw := traj_block (ms := ms) (z := w) (b - 1) (by omega) (fun k h1 h2 => hw k h1 (by omega))
  rw [hIoc] at tz tw
  rw [tz, tw]
  set p := traj ms a z
  set q := traj ms a w
  obtain ⟨Γ, hΓ, hℓ0, hℓ1, hℓr, y₁, hy₁, y₂, hy₂, e₁, e₂⟩ := exists_arc hε p.1 q.1
  have hsum : |∑ k ∈ Finset.Ioo a b, (stepMove ms k).profile (AddCircle.equivIco 1 0 p.1 : ℝ) -
      ∑ k ∈ Finset.Ioo a b, (stepMove ms k).profile (AddCircle.equivIco 1 0 q.1 : ℝ)| ≤
        omega ms a c Γ := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ (omega_mono ms hbc Γ))
    refine Finset.sum_le_sum fun k _ => ?_
    obtain ⟨hper, hbv⟩ := profile_stepMove hv k
    rw [periodic_eq_of_coe_eq hper (x := (AddCircle.equivIco 1 0 p.1 : ℝ)) (y := y₁)
        (by rw [e₁, AddCircle.coe_equivIco]),
      periodic_eq_of_coe_eq hper (x := (AddCircle.equivIco 1 0 q.1 : ℝ)) (y := y₂)
        (by rw [e₂, AddCircle.coe_equivIco])]
    exact abs_sub_le_eVariationOn (eVariationOn_Ico_ne_top hper hbv hℓ1) hy₁ hy₂
  have hd0 : 0 < truncDist ε p q := truncDist_pos hε p q
  have hd1 := max_dist_fst_le_truncDist ε p q
  have hd' : truncDist ε
      (p.1, p.2 + ((∑ k ∈ Finset.Ioo a b,
        (stepMove ms k).profile (AddCircle.equivIco 1 0 p.1 : ℝ) : ℝ) : UnitAddCircle))
      (q.1, q.2 + ((∑ k ∈ Finset.Ioo a b,
        (stepMove ms k).profile (AddCircle.equivIco 1 0 q.1 : ℝ) : ℝ) : UnitAddCircle)) ≤
      truncDist ε p q + omega ms a c Γ :=
    (truncDist_shift_le ε p q _ _).trans (add_le_add le_rfl hsum)
  have hstar : omega ms a c Γ / Γ.2 ≤ omegaStar ε ms a c p.1 := by
    unfold omegaStar
    refine le_trans ?_ (Finset.le_sup' _ hΓ)
    rw [if_pos ⟨y₁, hy₁, e₁⟩]
  have hω0 := omega_nonneg ms a c Γ
  have hω : omega ms a c Γ ≤ 4 * truncDist ε p q * (omega ms a c Γ / Γ.2) := by
    rw [mul_div_assoc', le_div_iff₀ hℓ0]
    nlinarith
  apply Real.log_le_log (div_pos (truncDist_pos hε _ _) hd0)
  rw [div_le_iff₀ hd0]
  have := mul_le_mul_of_nonneg_left hstar (by linarith : 0 ≤ 4 * truncDist ε p q)
  nlinarith

/-! ### The steps and the intervals between consecutive turns -/

private theorem nextStep_spec (ms : List Move) (z : TwoTorus) (a : ℕ) :
    a < nextStep ms z a ∧ (nextStep ms z a ∈ turnSteps ms z ∨ ms.length < nextStep ms z a) := by
  unfold nextStep
  exact Nat.find_spec (p := fun k => a < k ∧ (k ∈ turnSteps ms z ∨ ms.length < k)) _

private theorem nextStep_le (ms : List Move) (z : TwoTorus) {a k : ℕ} (hak : a < k)
    (hk : k ∈ turnSteps ms z ∨ ms.length < k) : nextStep ms z a ≤ k := by
  unfold nextStep
  exact Nat.find_min' (p := fun k => a < k ∧ (k ∈ turnSteps ms z ∨ ms.length < k)) _ ⟨hak, hk⟩

/-- No turn moves `z` at a step strictly between `a` and the next element of `Λ(z) ∪ {N + 1}`. -/
private theorem not_mem_region_of_lt_nextStep {ms : List Move} {z : TwoTorus} {a k : ℕ}
    (hak : a < k) (hk : k < nextStep ms z a) : traj ms (k - 1) z ∉ (stepMove ms k).region := by
  intro hmem
  have hk' : ¬ (a < k ∧ (k ∈ turnSteps ms z ∨ ms.length < k)) := by
    unfold nextStep at hk
    exact Nat.find_min (p := fun k => a < k ∧ (k ∈ turnSteps ms z ∨ ms.length < k)) _ hk
  apply hk'
  refine ⟨hak, ?_⟩
  by_cases hN : ms.length < k
  · exact Or.inr hN
  · left
    simp only [turnSteps, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, by omega⟩, hmem⟩

private theorem turnSteps_le {ms : List Move} {z : TwoTorus} {k : ℕ} (h : k ∈ turnSteps ms z) :
    1 ≤ k ∧ k ≤ ms.length := by
  simp only [turnSteps, Finset.mem_filter, Finset.mem_Icc] at h
  exact h.1

/-- The sum of the increases of `log d_ε` at the steps `a < k ≤ m` telescopes. -/
private theorem sum_stepIncrease_Ioc {ε : ℝ} (hε : 0 < ε) (ms : List Move) (z w : TwoTorus)
    {a : ℕ} (m : ℕ) (ham : a ≤ m) :
    ∑ k ∈ Finset.Ioc a m, stepIncrease ε ms k z w =
      Real.log (truncDist ε (traj ms m z) (traj ms m w) /
        truncDist ε (traj ms a z) (traj ms a w)) := by
  induction m, ham using Nat.le_induction with
  | base => simp [div_self (truncDist_pos hε _ _).ne']
  | succ m ham ih =>
    rw [Finset.sum_Ioc_succ_top ham, ih, stepIncrease, Nat.add_sub_cancel,
      Real.log_div (truncDist_pos hε _ _).ne' (truncDist_pos hε _ _).ne',
      Real.log_div (truncDist_pos hε _ _).ne' (truncDist_pos hε _ _).ne',
      Real.log_div (truncDist_pos hε _ _).ne' (truncDist_pos hε _ _).ne']
    ring

/-- Step 2 of the proof of Lemma 4: the sum of the increases of `log d_ε` at the steps at which a
vertical shear acts is at most `Ω(z) + Ω(w)`. -/
theorem shear_steps_le {ε : ℝ} (hε : 0 < ε) {ms : List Move} (hv : ∀ m ∈ ms, m.Valid)
    (z w : TwoTorus) :
    ∑ k ∈ (Finset.Icc 1 ms.length).filter (fun k => (stepMove ms k).isTurn = false),
      stepIncrease ε ms k z w ≤ bigOmega ε ms z + bigOmega ε ms w := by
  classical
  set U := turnSteps ms z ∪ turnSteps ms w with hU
  set B := insert 0 U with hB
  set nxt : ℕ → ℕ := fun a => min (nextStep ms z a) (nextStep ms w a) with hnxt
  set blk : ℕ → Finset ℕ := fun a =>
    (Finset.Ioo a (nxt a)).filter (fun k => (stepMove ms k).isTurn = false) with hblk
  -- the next element of `Λ(z) ∪ Λ(w) ∪ {N + 1}`
  have hn1 : ∀ a, a < nxt a := fun a =>
    lt_min (nextStep_spec ms z a).1 (nextStep_spec ms w a).1
  have hn2 : ∀ a, nxt a ∈ U ∨ ms.length < nxt a := by
    intro a
    rcases min_choice (nextStep ms z a) (nextStep ms w a) with h | h
    · rcases (nextStep_spec ms z a).2 with h' | h'
      · exact Or.inl (Finset.mem_union_left _ (by simpa [hnxt, h] using h'))
      · exact Or.inr (by simpa [hnxt, h] using h')
    · rcases (nextStep_spec ms w a).2 with h' | h'
      · exact Or.inl (Finset.mem_union_right _ (by simpa [hnxt, h] using h'))
      · exact Or.inr (by simpa [hnxt, h] using h')
  have hn3 : ∀ a k, a < k → k < nxt a →
      traj ms (k - 1) z ∉ (stepMove ms k).region ∧ traj ms (k - 1) w ∉ (stepMove ms k).region :=
    fun a k hak hk => ⟨not_mem_region_of_lt_nextStep hak (lt_min_iff.1 hk).1,
      not_mem_region_of_lt_nextStep hak (lt_min_iff.1 hk).2⟩
  have hn4 : ∀ a k, a < k → k ∈ U → nxt a ≤ k := by
    intro a k hak hk
    rcases Finset.mem_union.1 hk with h | h
    · exact (min_le_left _ _).trans (nextStep_le ms z hak (Or.inl h))
    · exact (min_le_right _ _).trans (nextStep_le ms w hak (Or.inl h))
  have hn5 : ∀ a, a ≤ ms.length → nxt a ≤ ms.length + 1 := by
    intro a ha
    exact (min_le_left _ _).trans (nextStep_le ms z (by omega) (Or.inr (by omega)))
  have hUle : ∀ k ∈ U, 1 ≤ k ∧ k ≤ ms.length := by
    intro k hk
    rcases Finset.mem_union.1 hk with h | h
    · exact turnSteps_le h
    · exact turnSteps_le h
  have hBle : ∀ a ∈ B, a ≤ ms.length := by
    intro a ha
    rcases Finset.mem_insert.1 ha with h | h
    · omega
    · exact (hUle a h).2
  have hUturn : ∀ k ∈ U, (stepMove ms k).isTurn = true := by
    intro k hk
    rcases Finset.mem_union.1 hk with h | h
    · exact isTurn_of_mem_turnSteps h
    · exact isTurn_of_mem_turnSteps h
  -- the shear steps are the shear steps of the intervals between consecutive turns
  have hS : (Finset.Icc 1 ms.length).filter (fun k => (stepMove ms k).isTurn = false) =
      B.biUnion blk := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_biUnion, hblk, Finset.mem_Ioo]
    constructor
    · rintro ⟨⟨hk1, hkN⟩, hks⟩
      have hne : (B.filter (· < k)).Nonempty :=
        ⟨0, Finset.mem_filter.2 ⟨Finset.mem_insert_self _ _, by omega⟩⟩
      set a := (B.filter (· < k)).max' hne
      have ha := Finset.mem_filter.1 (Finset.max'_mem _ hne)
      refine ⟨a, ha.1, ⟨ha.2, ?_⟩, hks⟩
      by_contra hle
      push Not at hle
      rcases hn2 a with h | h
      · rcases hle.lt_or_eq with hlt | heq
        · have hmem : nxt a ∈ B.filter (· < k) :=
            Finset.mem_filter.2 ⟨Finset.mem_insert_of_mem h, hlt⟩
          have := Finset.le_max' _ _ hmem
          have := hn1 a
          omega
        · rw [heq] at h
          rw [hUturn k h] at hks
          exact Bool.noConfusion hks
      · omega
    · rintro ⟨a, ha, ⟨hak, hkn⟩, hks⟩
      have := hn5 a (hBle a ha)
      exact ⟨⟨by omega, by omega⟩, hks⟩
  have hdisj : (B : Set ℕ).PairwiseDisjoint blk := by
    intro a ha a' ha' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro k hk hk'
    simp only [hblk, Finset.mem_filter, Finset.mem_Ioo] at hk hk'
    have key : ∀ b ∈ B, ∀ b' ∈ B, b < b' → b < k → k < nxt b → b' < k → False := by
      intro b _ b' hb' hbb' hbk hkb hb'k
      have hb'U : b' ∈ U := by
        rcases Finset.mem_insert.1 hb' with h | h
        · omega
        · exact h
      have := hn4 b b' hbb' hb'U
      omega
    rcases lt_or_gt_of_ne hne with h | h
    · exact key a ha a' ha' h hk.1.1 hk.1.2 hk'.1.1
    · exact key a' ha' a ha h hk'.1.1 hk'.1.2 hk.1.1
  rw [hS, Finset.sum_biUnion hdisj]
  -- the terms of `Ω(z)` and `Ω(w)`
  set Tz : ℕ → ℝ := fun a => Real.log (1 + 4 * omegaStar ε ms a (nextStep ms z a) (traj ms a z).1)
    with hTz
  set Tw : ℕ → ℝ := fun a => Real.log (1 + 4 * omegaStar ε ms a (nextStep ms w a) (traj ms a w).1)
    with hTw
  have hTz0 : ∀ a, 0 ≤ Tz a := fun a =>
    Real.log_nonneg (by linarith [omegaStar_nonneg ε ms a (nextStep ms z a) (traj ms a z).1])
  have hTw0 : ∀ a, 0 ≤ Tw a := fun a =>
    Real.log_nonneg (by linarith [omegaStar_nonneg ε ms a (nextStep ms w a) (traj ms a w).1])
  -- the bound on each interval
  have hblock : ∀ a ∈ B, ∑ k ∈ blk a, stepIncrease ε ms k z w ≤
      if a ∈ insert 0 (turnSteps ms z) then Tz a else Tw a := by
    intro a ha
    have hsum : ∑ k ∈ blk a, stepIncrease ε ms k z w =
        ∑ k ∈ Finset.Ioo a (nxt a), stepIncrease ε ms k z w := by
      refine Finset.sum_filter_of_ne fun k hk hne => ?_
      by_contra ht
      simp only [Bool.not_eq_false] at ht
      apply hne
      rw [Finset.mem_Ioo] at hk
      obtain ⟨hrz, hrw⟩ := hn3 a k hk.1 hk.2
      rw [stepIncrease, traj_eq_of_isTurn (by omega) ht hrz, traj_eq_of_isTurn (by omega) ht hrw,
        div_self (truncDist_pos hε _ _).ne', Real.log_one]
    have hIoo : Finset.Ioo a (nxt a) = Finset.Ioc a (nxt a - 1) := by
      ext k
      simp only [Finset.mem_Ioc, Finset.mem_Ioo]
      have := hn1 a
      omega
    rw [hsum, hIoo, sum_stepIncrease_Ioc hε ms z w _ (by have := hn1 a; omega)]
    split_ifs
    · exact block_bound hε hv z w (hn1 a) (min_le_left _ _)
        (fun k h1 h2 => (hn3 a k h1 h2).1) (fun k h1 h2 => (hn3 a k h1 h2).2)
    · rw [truncDist_comm, truncDist_comm ε (traj ms a z)]
      exact block_bound hε hv w z (hn1 a) (min_le_right _ _)
        (fun k h1 h2 => (hn3 a k h1 h2).2) (fun k h1 h2 => (hn3 a k h1 h2).1)
  refine (Finset.sum_le_sum hblock).trans ?_
  rw [Finset.sum_ite]
  refine add_le_add (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun a _ _ => hTz0 a))
    (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun a _ _ => hTw0 a))
  · intro a ha
    exact (Finset.mem_filter.1 ha).2
  · intro a ha
    obtain ⟨ha1, ha2⟩ := Finset.mem_filter.1 ha
    rcases Finset.mem_insert.1 ha1 with h | h
    · exact absurd (Finset.mem_insert.2 (Or.inl h)) ha2
    · rcases Finset.mem_union.1 h with h' | h'
      · exact absurd (Finset.mem_insert_of_mem h') ha2
      · exact Finset.mem_insert_of_mem h'

end Bressan.Turns
