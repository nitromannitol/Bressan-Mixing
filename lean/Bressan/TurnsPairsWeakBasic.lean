import Bressan.TurnsPairsDefs

/-! # Measurability and areas for Steps 3 and 4 of the proof of Lemma 4

Facts about the objects of the proof of Lemma 4 of the paper *Mixing by turns and shears*: the
moves `φ_k` are valid, the horizontal coordinate of `z_k` does not change between consecutive
elements of `{0} ∪ Λ(z) ∪ {N + 1}`, the maps `z ↦ z_k` preserve area, the functions `nextStep`,
`ω*` and the sets `Λ(z)` depend measurably on `z`, an arc of length `ℓ` has area at most `ℓ`, and
the integral of `#Λ(z)` is at most the cost `ρ` of the turns. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace Bressan.Turns.PairsWeak

/-- The shear by `0` is valid. -/
theorem shear_zero_valid : (Move.shear 0).Valid := by
  refine ⟨fun _ => rfl, ?_⟩
  have : eVariationOn (0 : ℝ → ℝ) (Icc 0 1) = 0 :=
    eVariationOn.constant_on ((Set.subsingleton_singleton (a := (0:ℝ))).anti
      (by rintro _ ⟨x, -, rfl⟩; rfl))
  simp [BoundedVariationOn, this]

/-- The variation of the function of a turn, or of the shear by `0`, vanishes. -/
theorem eVariationOn_zero_fun (s : Set ℝ) : eVariationOn (0 : ℝ → ℝ) s = 0 :=
  eVariationOn.constant_on ((Set.subsingleton_singleton (a := (0:ℝ))).anti
    (by rintro _ ⟨x, -, rfl⟩; rfl))

/-- Every move `φ_k` of a composition of valid moves is valid. -/
theorem stepMove_valid {ms : List Move} (hv : ∀ m ∈ ms, m.Valid) (k : ℕ) :
    (stepMove ms k).Valid := by
  unfold stepMove
  split_ifs
  · exact shear_zero_valid
  · rcases lt_or_ge (k - 1) ms.length with h | h
    · rw [List.getD_eq_getElem _ _ h]
      exact hv _ (List.getElem_mem h)
    · rw [List.getD_eq_default _ _ h]
      exact shear_zero_valid

/-- For `k > N`, the move `φ_k` is the shear by `0`. -/
theorem stepMove_of_length_lt {ms : List Move} {k : ℕ} (hk : ms.length < k) :
    stepMove ms k = .shear 0 := by
  unfold stepMove
  rw [if_neg (by omega), List.getD_eq_default _ _ (by omega)]

/-- A move does not change the horizontal coordinate of a point outside the set it turns. -/
theorem fst_map_of_not_mem_region {m : Move} {z : TwoTorus} (h : z ∉ m.region) :
    (m.map z).1 = z.1 := by
  rcases m with ⟨a₁, a₂, s₁, s₂, k⟩ | g
  · simp only [Move.region] at h
    simp [Move.map, h]
  · rfl

theorem mem_turnSteps {ms : List Move} {z : TwoTorus} {k : ℕ} :
    k ∈ turnSteps ms z ↔
      (1 ≤ k ∧ k ≤ ms.length) ∧ traj ms (k - 1) z ∈ (stepMove ms k).region := by
  simp [turnSteps]

/-- The elements of `Λ(z)` lie between `1` and `N`. -/
theorem turnSteps_subset (ms : List Move) (z : TwoTorus) :
    insert 0 (turnSteps ms z) ⊆ Finset.range (ms.length + 1) := by
  intro k hk
  rw [Finset.mem_insert] at hk
  rw [Finset.mem_range]
  rcases hk with rfl | hk
  · omega
  · have := (mem_turnSteps.1 hk).1
    omega

theorem lt_nextStep (ms : List Move) (z : TwoTorus) (a : ℕ) : a < nextStep ms z a := by
  unfold nextStep
  exact (Nat.find_spec (p := fun k => a < k ∧ (k ∈ turnSteps ms z ∨ ms.length < k))
    ⟨max a ms.length + 1, by omega, Or.inr (by omega)⟩).1

/-- The steps strictly between `a` and `nextStep a` are at most `N` and do not lie in `Λ(z)`. -/
theorem not_mem_turnSteps_of_lt_nextStep {ms : List Move} {z : TwoTorus} {a k : ℕ} (hak : a < k)
    (hk : k < nextStep ms z a) : k ∉ turnSteps ms z ∧ k ≤ ms.length := by
  unfold nextStep at hk
  have := Nat.find_min (p := fun k => a < k ∧ (k ∈ turnSteps ms z ∨ ms.length < k))
    ⟨max a ms.length + 1, by omega, Or.inr (by omega)⟩ hk
  simp only [not_and, not_or, not_lt] at this
  exact this hak

/-- The horizontal coordinate of `z_k` is that of `z_a` for `a ≤ k < nextStep a`. -/
theorem traj_fst_eq_of_lt_nextStep {ms : List Move} {z : TwoTorus} {a k : ℕ} (hak : a ≤ k)
    (hk : k < nextStep ms z a) : (traj ms k z).1 = (traj ms a z).1 := by
  induction k, hak using Nat.le_induction with
  | base => rfl
  | succ k hak ih =>
    obtain ⟨hnot, hle⟩ := not_mem_turnSteps_of_lt_nextStep (by omega) hk
    rw [traj_succ, fst_map_of_not_mem_region, ih (by omega)]
    intro hmem
    exact hnot (mem_turnSteps.2 ⟨⟨by omega, hle⟩, by simpa using hmem⟩)

/-- For `a ∈ {0} ∪ Λ(z)`, no element of `{0} ∪ Λ(z)` lies strictly between `a` and
`nextStep a`. -/
theorem not_mem_of_lt_nextStep {ms : List Move} {z : TwoTorus} {a a' : ℕ} (haa' : a < a')
    (ha' : a' < nextStep ms z a) : a' ∉ insert 0 (turnSteps ms z) := by
  intro h
  rw [Finset.mem_insert] at h
  rcases h with rfl | h
  · omega
  · exact (not_mem_turnSteps_of_lt_nextStep haa' ha').1 h

/-- The map `z ↦ z_k` preserves area. -/
theorem traj_measurePreserving {ms : List Move} (hv : ∀ m ∈ ms, m.Valid) (k : ℕ) :
    MeasurePreserving (traj ms k) volume volume :=
  measurePreserving_compose (fun m hm => hv m (List.mem_of_mem_take hm))

theorem traj_measurable {ms : List Move} (hv : ∀ m ∈ ms, m.Valid) (k : ℕ) :
    Measurable (traj ms k) :=
  (traj_measurePreserving hv k).measurable

/-- The image in the torus of an open rectangle is open. -/
theorem isOpen_rect (a₁ a₂ s₁ s₂ : ℝ) : IsOpen (rect a₁ a₂ s₁ s₂) :=
  (QuotientAddGroup.isOpenMap_coe.prodMap QuotientAddGroup.isOpenMap_coe) _
    (isOpen_Ioo.prod isOpen_Ioo)

theorem measurableSet_region (m : Move) : MeasurableSet m.region := by
  rcases m with ⟨a₁, a₂, s₁, s₂, k⟩ | g
  · exact (isOpen_rect a₁ a₂ s₁ s₂).measurableSet
  · exact MeasurableSet.empty

theorem measurableSet_mem_turnSteps {ms : List Move} (hv : ∀ m ∈ ms, m.Valid) (k : ℕ) :
    MeasurableSet {z | k ∈ turnSteps ms z} := by
  simp only [mem_turnSteps]
  by_cases hk : 1 ≤ k ∧ k ≤ ms.length
  · simp only [hk, true_and]
    exact (traj_measurable hv (k - 1)) (measurableSet_region _)
  · simp [hk]

theorem measurableSet_mem_insert_turnSteps {ms : List Move} (hv : ∀ m ∈ ms, m.Valid) (k : ℕ) :
    MeasurableSet {z | k ∈ insert 0 (turnSteps ms z)} := by
  simp only [Finset.mem_insert, setOf_or]
  exact (MeasurableSet.const _).union (measurableSet_mem_turnSteps hv k)

theorem measurable_nextStep {ms : List Move} (hv : ∀ m ∈ ms, m.Valid) (a : ℕ) :
    Measurable fun z => nextStep ms z a := by
  unfold nextStep
  refine measurable_find _ fun k => ?_
  exact measurableSet_setOf.2 (measurable_const.and
    ((measurableSet_setOf.1 (measurableSet_mem_turnSteps hv k)).or measurable_const))

/-- The points of an arc form a measurable set. -/
theorem measurableSet_inArc (Γ : ℝ × ℝ) : MeasurableSet {x | inArc x Γ} := by
  have e : {x | inArc x Γ} = ((↑) : ℝ → UnitAddCircle) '' Ico Γ.1 (Γ.1 + Γ.2) := rfl
  rw [e]
  by_cases h : Γ.1 < Γ.1 + Γ.2
  · rw [← Ioo_insert_left h, image_insert_eq]
    exact ((QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo).measurableSet).insert _
  · rw [Ico_eq_empty h, image_empty]
    exact MeasurableSet.empty

/-- For fixed `a₁ < a₂`, `ω*(a₁, a₂; ·)` is measurable. -/
theorem measurable_omegaStar (ε : ℝ) (ms : List Move) (a₁ a₂ : ℕ) :
    Measurable (omegaStar ε ms a₁ a₂) := by
  classical
  have h := Finset.measurable_sup' (s := arcs ε) ⟨(0, 1), Finset.mem_insert_self _ _⟩
    (f := fun Γ (x : UnitAddCircle) => if inArc x Γ then omega ms a₁ a₂ Γ / Γ.2 else 0)
    (fun Γ _ => Measurable.ite (measurableSet_inArc Γ) measurable_const measurable_const)
  convert h using 1
  funext x
  rw [Finset.sup'_apply]
  rfl

/-- The function `z ↦ ω*(a, nextStep a; x(z_a))` is measurable. -/
theorem measurable_omegaStar_nextStep (ε : ℝ) {ms : List Move} (hv : ∀ m ∈ ms, m.Valid) (a : ℕ) :
    Measurable fun z => omegaStar ε ms a (nextStep ms z a) (traj ms a z).1 := by
  have h : Measurable fun p : ℕ × UnitAddCircle => omegaStar ε ms a p.1 p.2 :=
    measurable_from_prod_countable_right fun b => measurable_omegaStar ε ms a b
  exact h.comp ((measurable_nextStep hv a).prodMk (measurable_fst.comp (traj_measurable hv a)))

/-- An arc `[α, α + ℓ)` of the circle has measure at most `ℓ`. -/
theorem volume_coe_Ico_le (α ℓ : ℝ) :
    volume (((↑) : ℝ → UnitAddCircle) '' Ico α (α + ℓ)) ≤ ENNReal.ofReal ℓ := by
  have hsub : ((↑) : ℝ → UnitAddCircle) '' Ico α (α + ℓ) ⊆
      Metric.closedBall ((α + ℓ / 2 : ℝ) : UnitAddCircle) (ℓ / 2) := by
    rintro _ ⟨y, hy, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm, ← QuotientAddGroup.mk_sub]
    refine (QuotientAddGroup.norm_mk_le_norm).trans ?_
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hy.1, hy.2]
  refine (measure_mono hsub).trans ?_
  rw [AddCircle.volume_closedBall]
  exact ENNReal.ofReal_le_ofReal (by rw [min_le_iff]; right; linarith)

/-- The points of an arc of length `ℓ` have measure at most `ℓ`. -/
theorem volume_inArc_le (Γ : ℝ × ℝ) :
    volume {x | inArc x Γ} ≤ ENNReal.ofReal Γ.2 :=
  volume_coe_Ico_le Γ.1 Γ.2

/-- The image in the torus of a rectangle with sides `s₁ ≥ 0` and `s₂` has area at most
`s₁ s₂`. -/
theorem volume_rect_le (a₁ a₂ : ℝ) {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) :
    volume (rect a₁ a₂ s₁ s₂) ≤ ENNReal.ofReal (s₁ * s₂) := by
  have e : rect a₁ a₂ s₁ s₂ = (((↑) : ℝ → UnitAddCircle) '' Ioo a₁ (a₁ + s₁)) ×ˢ
      (((↑) : ℝ → UnitAddCircle) '' Ioo a₂ (a₂ + s₂)) := Set.prod_image_image_eq.symm
  rw [e, Measure.volume_eq_prod, Measure.prod_prod, ENNReal.ofReal_mul hs₁]
  exact mul_le_mul' ((measure_mono (image_mono Ioo_subset_Ico_self)).trans
    (volume_coe_Ico_le _ _)) ((measure_mono (image_mono Ioo_subset_Ico_self)).trans
    (volume_coe_Ico_le _ _))

theorem turnCost_move_nonneg (m : Move) : 0 ≤ m.turnCost := by
  rcases m with ⟨a₁, a₂, s₁, s₂, k⟩ | g
  · exact sq_nonneg _
  · exact le_rfl

theorem shearCost_move_nonneg (m : Move) : 0 ≤ m.shearCost := by
  rcases m with ⟨a₁, a₂, s₁, s₂, k⟩ | g
  · exact le_rfl
  · exact ENNReal.toReal_nonneg

/-- The set turned by a valid move has area at most its turn cost. -/
theorem volume_region_le {m : Move} (hm : m.Valid) :
    volume m.region ≤ ENNReal.ofReal m.turnCost := by
  rcases m with ⟨a₁, a₂, s₁, s₂, k⟩ | g
  · obtain ⟨hs₁, hs₂, -⟩ := hm
    refine (volume_rect_le a₁ a₂ hs₁.1.le).trans (ENNReal.ofReal_le_ofReal ?_)
    simp only [Move.turnCost, sq]
    exact mul_le_mul (le_max_left _ _) (le_max_right _ _) hs₂.1.le
      (hs₁.1.le.trans (le_max_left _ _))
  · simp [Move.region]

/-- The sum over the moves of a composition, as a sum over the steps `1 ≤ k ≤ N`. -/
theorem sum_map_eq_sum_stepMove (f : Move → ℝ) (ms : List Move) :
    (ms.map f).sum = ∑ k ∈ Finset.Icc 1 ms.length, f (stepMove ms k) := by
  have h : ∀ l : List Move,
      (l.map f).sum = ∑ k ∈ Finset.range l.length, f (l.getD k (.shear 0)) := by
    intro l
    induction l with
    | nil => simp
    | cons m l ih =>
      rw [List.map_cons, List.sum_cons, ih, List.length_cons, Finset.sum_range_succ']
      simp [add_comm]
  rw [h, Finset.range_eq_Ico]
  have e : Finset.Icc 1 ms.length = Finset.Ico (0 + 1) (ms.length + 1) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [e, ← Finset.sum_Ico_add']
  simp [stepMove_succ]

/-- The area of `{z : x(z) ∈ E}` is the measure of `E`. -/
theorem volume_fst_mem (E : Set UnitAddCircle) :
    volume {z : TwoTorus | z.1 ∈ E} = volume E := by
  have e : {z : TwoTorus | z.1 ∈ E} = E ×ˢ univ := by ext; simp
  rw [e, Measure.volume_eq_prod, Measure.prod_prod, UnitAddCircle.measure_univ, mul_one]

theorem volume_univ_torus : volume (univ : Set TwoTorus) = 1 := by
  rw [← univ_prod_univ, Measure.volume_eq_prod, Measure.prod_prod, UnitAddCircle.measure_univ,
    mul_one]

open scoped Classical in
/-- The integral of the number of `i ∈ s` such that `P i z` holds is the sum of the areas of the
sets `{z : P i z}`. -/
theorem lintegral_card_filter {ι : Type*} (s : Finset ι) (P : ι → TwoTorus → Prop)
    (hP : ∀ i ∈ s, MeasurableSet {z | P i z}) :
    ∫⁻ z, ((s.filter fun i => P i z).card : ℝ≥0∞) = ∑ i ∈ s, volume {z | P i z} := by
  have h : ∀ z, ((s.filter fun i => P i z).card : ℝ≥0∞) = ∑ i ∈ s, {z | P i z}.indicator 1 z := by
    intro z
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : P i z <;> simp [hi, Set.indicator]
  simp_rw [h]
  rw [lintegral_finsetSum _ (fun i hi => measurable_one.indicator (hP i hi))]
  exact Finset.sum_congr rfl fun i hi => lintegral_indicator_one (hP i hi)

open scoped Classical in
theorem measurable_card_filter {ι : Type*} (s : Finset ι) (P : ι → TwoTorus → Prop)
    (hP : ∀ i ∈ s, MeasurableSet {z | P i z}) :
    Measurable fun z => ((s.filter fun i => P i z).card : ℝ≥0∞) := by
  have h : (fun z => ((s.filter fun i => P i z).card : ℝ≥0∞)) =
      fun z => ∑ i ∈ s, {z | P i z}.indicator 1 z := by
    funext z
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : P i z <;> simp [hi, Set.indicator]
  rw [h]
  exact Finset.measurable_sum _ fun i hi => measurable_one.indicator (hP i hi)

/-- The integral of `#Λ(z)` is at most the cost `ρ` of the turns. -/
theorem lintegral_card_turnSteps_le {ms : List Move} (hv : ∀ m ∈ ms, m.Valid) :
    ∫⁻ z, ((turnSteps ms z).card : ℝ≥0∞) ≤ ENNReal.ofReal (turnCost ms) := by
  classical
  have e : ∀ z, turnSteps ms z = (Finset.Icc 1 ms.length).filter
      fun k => traj ms (k - 1) z ∈ (stepMove ms k).region := by
    intro z
    unfold turnSteps
    convert rfl
  simp_rw [e]
  rw [lintegral_card_filter _ _ (fun k _ => (traj_measurable hv (k - 1)) (measurableSet_region _)),
    turnCost, sum_map_eq_sum_stepMove,
    ENNReal.ofReal_sum_of_nonneg (fun k _ => turnCost_move_nonneg _)]
  refine Finset.sum_le_sum fun k _ => ?_
  change volume (traj ms (k - 1) ⁻¹' (stepMove ms k).region) ≤ _
  rw [(traj_measurePreserving hv (k - 1)).measure_preimage
    (measurableSet_region _).nullMeasurableSet]
  exact volume_region_le (stepMove_valid hv k)

/-- The set of `z` with `x(z_k)` in an arc of length `ℓ` has area at most `ℓ`. -/
theorem volume_traj_inArc_le {ms : List Move} (hv : ∀ m ∈ ms, m.Valid) (k : ℕ) (Γ : ℝ × ℝ) :
    volume {z | inArc (traj ms k z).1 Γ} ≤ ENNReal.ofReal Γ.2 := by
  change volume (traj ms k ⁻¹' (Prod.fst ⁻¹' {x | inArc x Γ})) ≤ _
  rw [(traj_measurePreserving hv k).measure_preimage
    (measurable_fst (measurableSet_inArc Γ)).nullMeasurableSet]
  exact (volume_fst_mem _).trans_le (volume_inArc_le Γ)

theorem measurableSet_traj_inArc {ms : List Move} (hv : ∀ m ∈ ms, m.Valid) (k : ℕ)
    (Γ : ℝ × ℝ) : MeasurableSet {z | inArc (traj ms k z).1 Γ} :=
  (measurable_fst.comp (traj_measurable hv k)) (measurableSet_inArc Γ)

end Bressan.Turns.PairsWeak
