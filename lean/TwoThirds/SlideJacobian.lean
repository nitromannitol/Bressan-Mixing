import TwoThirds.SlideNull

/-!
# The slide is piecewise affine with determinant one

`SlideAff d S f`: on `S`, the map `f` agrees with an affine map of determinant `d` on each of
countably many disjoint measurable pieces. Such a map multiplies areas by at most `|d|`
(`slideAff_image_le`). The class is closed under `if` (`slideAff_ite`) and composition
(`slideAff_comp`, determinants multiply).

The slide is `slidePos ∘ slideRot ∘ slidePhi` (`slideLocal_eq_comp`): the level and phase
`(u, v) ↦ (c, σ)` is affine with determinant `1/a` on each of the four sides (`slidePhi_aff`), the
time `σ ↦ σ ± 1 - n P(c)` has determinant `1` (`slideRot_aff`), and `(c, σ) ↦ slidePos c σ` has
determinant `a` on each side (`slidePos_aff`). So the slide is `SlideAff 1` where `P(c) ≠ 0`
(`slideLocal_aff`, `slideG_aff`).
-/

noncomputable section

open Set MeasureTheory Function

namespace TwoThirds

/-! ### Affine maps of the plane -/

/-- The linear map `(u, v) ↦ (α u + β v, γ u + δ v)`. -/
def lin2 (α β γ δ : ℝ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun p := (α * p.1 + β * p.2, γ * p.1 + δ * p.2)
  map_add' p q := by ext <;> simp <;> ring
  map_smul' r p := by ext <;> simp <;> ring

theorem lin2_apply (α β γ δ : ℝ) (p : ℝ × ℝ) :
    lin2 α β γ δ p = (α * p.1 + β * p.2, γ * p.1 + δ * p.2) := rfl

theorem lin2_det (α β γ δ : ℝ) : LinearMap.det (lin2 α β γ δ) = α * δ - β * γ := by
  rw [← LinearMap.det_conj (lin2 α β γ δ) (LinearEquiv.finTwoArrow ℝ ℝ).symm,
    ← Matrix.det_fin_two_of, ← LinearMap.det_toLin']
  congr 1
  refine LinearMap.ext fun v => funext fun i => ?_
  fin_cases i <;>
    simp [lin2_apply, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- On `S`, `f` agrees with an affine map of determinant `d` on each of countably many disjoint
measurable pieces. -/
def SlideAff (d : ℝ) (S : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ × ℝ) : Prop :=
  ∃ (ι : Type) (_ : Countable ι) (P : ι → Set (ℝ × ℝ)) (L : ι → (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))
    (t : ι → ℝ × ℝ), (∀ i, MeasurableSet (P i)) ∧ Pairwise (Disjoint on P) ∧
    (∀ i, LinearMap.det (L i) = d) ∧ S ⊆ ⋃ i, P i ∧ ∀ i, ∀ x ∈ P i, x ∈ S → f x = t i + L i x

theorem slideAff_aff2 (S : Set (ℝ × ℝ)) (α β γ δ t₁ t₂ : ℝ) :
    SlideAff (α * δ - β * γ) S (fun p => (α * p.1 + β * p.2 + t₁, γ * p.1 + δ * p.2 + t₂)) := by
  refine ⟨Unit, inferInstance, fun _ => univ, fun _ => lin2 α β γ δ, fun _ => (t₁, t₂),
    fun _ => MeasurableSet.univ, fun i j hij => absurd (Subsingleton.elim i j) hij,
    fun _ => lin2_det α β γ δ, fun x _ => mem_iUnion.2 ⟨(), mem_univ x⟩, fun _ x _ _ => ?_⟩
  rw [lin2_apply]
  ext <;> simp <;> ring

theorem slideAff_congr {d : ℝ} {S : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ × ℝ} (hf : SlideAff d S f)
    (h : ∀ x ∈ S, g x = f x) : SlideAff d S g := by
  obtain ⟨ι, hι, P, L, t, h1, h2, h3, h4, h5⟩ := hf
  exact ⟨ι, hι, P, L, t, h1, h2, h3, h4, fun i x hx hxS => (h x hxS).trans (h5 i x hx hxS)⟩

theorem slideAff_det_eq {d d' : ℝ} {S : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ × ℝ} (h : d = d')
    (hf : SlideAff d S f) : SlideAff d' S f := h ▸ hf

theorem slideAff_mono {d : ℝ} {S S' : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ × ℝ} (hS : S' ⊆ S)
    (hf : SlideAff d S f) : SlideAff d S' f := by
  obtain ⟨ι, hι, P, L, t, h1, h2, h3, h4, h5⟩ := hf
  exact ⟨ι, hι, P, L, t, h1, h2, h3, hS.trans h4, fun i x hx hxS => h5 i x hx (hS hxS)⟩

theorem slideAff_ite {d : ℝ} {S : Set (ℝ × ℝ)} {p : ℝ × ℝ → Prop} [DecidablePred p]
    (hp : MeasurableSet {x | p x}) {f g : ℝ × ℝ → ℝ × ℝ} (hf : SlideAff d S f)
    (hg : SlideAff d S g) : SlideAff d S (fun x => if p x then f x else g x) := by
  obtain ⟨ι, hι, P, L, t, hP, hPd, hL, hPc, hPf⟩ := hf
  obtain ⟨κ, hκ, Q, M, u, hQ, hQd, hM, hQc, hQf⟩ := hg
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim (fun i => P i ∩ {x | p x}) (fun j => Q j ∩ {x | ¬ p x}),
    Sum.elim L M, Sum.elim t u, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (i | j)
    · exact (hP i).inter hp
    · exact (hQ j).inter hp.compl
  · rintro (i | j) (i' | j') hne
    · exact Set.disjoint_left.2 fun x hx hx' =>
        Set.disjoint_left.1 (hPd (fun e => hne (congrArg Sum.inl e)) : Disjoint (P i) (P i'))
          hx.1 hx'.1
    · exact Set.disjoint_left.2 fun x hx hx' => hx'.2 hx.2
    · exact Set.disjoint_left.2 fun x hx hx' => hx.2 hx'.2
    · exact Set.disjoint_left.2 fun x hx hx' =>
        Set.disjoint_left.1 (hQd (fun e => hne (congrArg Sum.inr e)) : Disjoint (Q j) (Q j'))
          hx.1 hx'.1
  · rintro (i | j)
    · exact hL i
    · exact hM j
  · intro x hx
    by_cases hpx : p x
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hPc hx)
      exact mem_iUnion.2 ⟨Sum.inl i, hi, hpx⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.1 (hQc hx)
      exact mem_iUnion.2 ⟨Sum.inr j, hj, hpx⟩
  · rintro (i | j) x ⟨hx, hpx⟩ hxS
    · show (if p x then f x else g x) = t i + L i x
      rw [if_pos (show p x from hpx)]; exact hPf i x hx hxS
    · show (if p x then f x else g x) = u j + M j x
      rw [if_neg (show ¬ p x from hpx)]; exact hQf j x hx hxS

theorem slideAff_comp {d₁ d₂ : ℝ} {S S' : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ × ℝ}
    (hf : SlideAff d₁ S f) (hg : SlideAff d₂ S' g) (hfS : MapsTo f S S') :
    SlideAff (d₂ * d₁) S (fun x => g (f x)) := by
  obtain ⟨ι, hι, P, L, t, hP, hPd, hL, hPc, hPf⟩ := hf
  obtain ⟨κ, hκ, Q, M, u, hQ, hQd, hM, hQc, hQf⟩ := hg
  refine ⟨ι × κ, inferInstance, fun k => P k.1 ∩ (fun x => t k.1 + L k.1 x) ⁻¹' Q k.2,
    fun k => M k.2 ∘ₗ L k.1, fun k => u k.2 + M k.2 (t k.1), fun k => ?_, ?_, fun k => ?_, ?_, ?_⟩
  · exact (hP k.1).inter
      ((continuous_const.add (L k.1).continuous_of_finiteDimensional).measurable (hQ k.2))
  · rintro ⟨i, j⟩ ⟨i', j'⟩ hne
    show Disjoint (P i ∩ (fun x => t i + L i x) ⁻¹' Q j) (P i' ∩ (fun x => t i' + L i' x) ⁻¹' Q j')
    by_cases hi : i = i'
    · subst hi
      have hj : j ≠ j' := fun e => hne (by rw [e])
      exact Set.disjoint_left.2 fun x hx hx' =>
        Set.disjoint_left.1 (hQd hj : Disjoint (Q j) (Q j')) hx.2 hx'.2
    · exact Set.disjoint_left.2 fun x hx hx' =>
        Set.disjoint_left.1 (hPd hi : Disjoint (P i) (P i')) hx.1 hx'.1
  · show LinearMap.det (M k.2 ∘ₗ L k.1) = d₂ * d₁
    rw [LinearMap.det_comp, hM, hL]
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hPc hx)
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hQc (hfS hx))
    refine mem_iUnion.2 ⟨(i, j), hi, ?_⟩
    show t i + L i x ∈ Q j
    rw [← hPf i x hi hx]; exact hj
  · rintro ⟨i, j⟩ x ⟨hx, hxQ⟩ hxS
    have e1 := hPf i x hx hxS
    have hxQ' : f x ∈ Q j := by rw [e1]; exact hxQ
    show g (f x) = u j + M j (t i) + (M j ∘ₗ L i) x
    rw [hQf j (f x) hxQ' (hfS hxS), e1, map_add, LinearMap.comp_apply, add_assoc]

theorem slideAff_measurable {d : ℝ} {f : ℝ × ℝ → ℝ × ℝ} (hf : SlideAff d univ f) :
    Measurable f := by
  obtain ⟨ι, hι, P, L, t, hP, -, -, hPc, hPf⟩ := hf
  intro s hs
  have e : f ⁻¹' s = ⋃ i, P i ∩ (fun x => t i + L i x) ⁻¹' s := by
    ext x
    simp only [mem_preimage, mem_iUnion, mem_inter_iff]
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hPc (mem_univ x))
      exact ⟨i, hi, by rw [← hPf i x hi (mem_univ x)]; exact hx⟩
    · rintro ⟨i, hi, hx⟩
      rw [hPf i x hi (mem_univ x)]; exact hx
  rw [e]
  exact MeasurableSet.iUnion fun i => (hP i).inter
    ((continuous_const.add (L i).continuous_of_finiteDimensional).measurable hs)

/-- A map in `SlideAff d` multiplies areas by at most `|d|`. -/
theorem slideAff_image_le {d : ℝ} {S : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ × ℝ} (hf : SlideAff d S f)
    {C : Set (ℝ × ℝ)} (hC : MeasurableSet C) (hCS : C ⊆ S) :
    volume (f '' C) ≤ ENNReal.ofReal |d| * volume C := by
  obtain ⟨ι, hι, P, L, t, hP, hPd, hL, hPc, hPf⟩ := hf
  calc volume (f '' C) ≤ volume (⋃ i, (fun x => t i + L i x) '' (C ∩ P i)) := by
        refine measure_mono ?_
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨i, hi⟩ := mem_iUnion.1 (hPc (hCS hx))
        exact mem_iUnion.2 ⟨i, x, ⟨hx, hi⟩, (hPf i x hi (hCS hx)).symm⟩
    _ ≤ ∑' i, volume ((fun x => t i + L i x) '' (C ∩ P i)) := measure_iUnion_le _
    _ = ∑' i, ENNReal.ofReal |d| * volume (C ∩ P i) := by
        congr 1; funext i
        rw [← image_image (fun x => t i + x) (L i), image_add_left, measure_preimage_add,
          Measure.addHaar_image_linearMap, hL]
    _ = ENNReal.ofReal |d| * volume (⋃ i, C ∩ P i) := by
        rw [ENNReal.tsum_mul_left, measure_iUnion
          (fun i j hij => Set.disjoint_left.2 fun x hx hx' =>
            Set.disjoint_left.1 (hPd hij : Disjoint (P i) (P j)) hx.2 hx'.2)
          (fun i => hC.inter (hP i))]
    _ ≤ ENNReal.ofReal |d| * volume C := by
        gcongr; exact iUnion_subset fun i => inter_subset_left

/-! ### The three stages of the slide -/

section
variable {W h a : ℝ}

/-- The level and the phase of `p`. -/
def slidePhi (W h a : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (slideLev W h a p.1 p.2, slidePhase W h a (slideLev W h a p.1 p.2) p.1 p.2)

/-- The time after the slide by `δ = ±1`. -/
def slideRot (W h a δ : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (q.1, if slidePer W h a q.1 = 0 then 0 else
    Int.fract ((q.2 + δ) / slidePer W h a q.1) * slidePer W h a q.1)

theorem slideLocal_eq_comp (W h a : ℝ) (b : Bool) (p : ℝ × ℝ) :
    slideLocal W h a b p.1 p.2 =
      slidePos W h a (slideRot W h a (if b then 1 else -1) (slidePhi W h a p)).1
        (slideRot W h a (if b then 1 else -1) (slidePhi W h a p)).2 := by
  rw [slideLocal_eq]
  cases b <;> simp only [slideRot, slidePhi, Bool.false_eq_true, ↓reduceIte, sub_eq_add_neg]

theorem slidePhi_aff (ha : 0 < a) (hh : 0 < h) : SlideAff (1 / a) univ (slidePhi W h a) := by
  have hc : Continuous fun p : ℝ × ℝ => slideLev W h a p.1 p.2 := by unfold slideLev; fun_prop
  have m1 : MeasurableSet {p : ℝ × ℝ | slideLev W h a p.1 p.2 = p.2} :=
    measurableSet_eq_fun hc.measurable measurable_snd
  have m2 : MeasurableSet {p : ℝ × ℝ | slideLev W h a p.1 p.2 = h * p.1 / a} :=
    measurableSet_eq_fun hc.measurable (by fun_prop)
  have m3 : MeasurableSet {p : ℝ × ℝ | slideLev W h a p.1 p.2 = h - p.2} :=
    measurableSet_eq_fun hc.measurable (by fun_prop)
  have ha' := ha.ne'
  have hh' := hh.ne'
  have A0 := slideAff_det_eq (d' := 1 / a) (by field_simp; try ring)
    (slideAff_aff2 univ 0 1 (-1 / a) (-1 / h) 0 (W / a))
  have A1 := slideAff_det_eq (d' := 1 / a) (by field_simp; try ring)
    (slideAff_aff2 univ (h / a) 0 (-3 / a) (1 / h) 0 (W / a))
  have A2 := slideAff_det_eq (d' := 1 / a) (by field_simp; try ring)
    (slideAff_aff2 univ 0 (-1) (1 / a) (5 / h) h (W / a - 4))
  have A3 := slideAff_det_eq (d' := 1 / a) (by field_simp; try ring)
    (slideAff_aff2 univ (-h / a) 0 (7 / a) (-1 / h) (h * W / a) (2 - 5 * W / a))
  refine slideAff_congr (slideAff_ite m1 A0 (slideAff_ite m2 A1 (slideAff_ite m3 A2 A3)))
    fun p _ => ?_
  rcases p with ⟨u, v⟩
  dsimp only
  have hcs := slide_lev_cases W h a u v
  simp only [slidePhi, slidePhase, slideTh, slideTv]
  generalize slideLev W h a u v = c at hcs ⊢
  split_ifs with h1 h2 h3
  · rw [h1]
    refine Prod.ext ?_ ?_ <;> dsimp only <;> (try field_simp) <;> ring
  · rw [h2]
    refine Prod.ext ?_ ?_ <;> dsimp only <;> (try field_simp) <;> ring
  · rw [h3]
    refine Prod.ext ?_ ?_ <;> dsimp only <;> (try field_simp) <;> ring
  · have h4 : c = h * (W - u) / a := by
      rcases hcs with e | e | e | e
      · exact absurd e h1
      · exact absurd e h3
      · exact absurd e h2
      · exact e
    rw [h4]
    refine Prod.ext ?_ ?_ <;> dsimp only <;> (try field_simp) <;> ring

theorem slidePer_eq (ha : 0 < a) (hh : 0 < h) (c : ℝ) :
    slidePer W h a c = 2 * W / a + 2 - 8 / h * c := by
  unfold slidePer slideTh slideTv
  field_simp
  ring

theorem slideRot_aff (ha : 0 < a) (hh : 0 < h) (δ : ℝ) :
    SlideAff 1 {q : ℝ × ℝ | slidePer W h a q.1 ≠ 0} (slideRot W h a δ) := by
  have hPc : Continuous fun q : ℝ × ℝ => slidePer W h a q.1 := by
    simp only [slidePer_eq ha hh]; fun_prop
  refine ⟨ℤ, inferInstance, fun n => {q : ℝ × ℝ | slidePer W h a q.1 ≠ 0} ∩
      {q | ⌊(q.2 + δ) / slidePer W h a q.1⌋ = n},
    fun n => lin2 1 0 (8 * n / h) 1, fun n => (0, δ - n * (2 * W / a + 2)), fun n => ?_, ?_,
    fun n => ?_, ?_, ?_⟩
  · exact (measurableSet_eq_fun hPc.measurable measurable_const).compl.inter
      ((Int.measurable_floor.comp ((measurable_snd.add measurable_const).div hPc.measurable))
        (measurableSet_singleton n))
  · intro n m hnm
    exact Set.disjoint_left.2 fun q hq hq' => hnm (hq.2.symm.trans hq'.2)
  · show LinearMap.det (lin2 1 0 (8 * n / h) 1) = 1
    rw [lin2_det]; ring
  · intro q hq
    exact mem_iUnion.2 ⟨_, hq, rfl⟩
  · intro n q hq _
    obtain ⟨hq0, hqn⟩ := hq
    have hq0' : slidePer W h a q.1 ≠ 0 := hq0
    have hqn' : ⌊(q.2 + δ) / slidePer W h a q.1⌋ = n := hqn
    refine Prod.ext ?_ ?_
    · show q.1 = 0 + (1 * q.1 + 0 * q.2); ring
    · show (if slidePer W h a q.1 = 0 then 0 else
          Int.fract ((q.2 + δ) / slidePer W h a q.1) * slidePer W h a q.1) =
        δ - (n : ℝ) * (2 * W / a + 2) + (8 * (n : ℝ) / h * q.1 + 1 * q.2)
      rw [if_neg hq0', Int.fract, hqn', sub_mul, div_mul_cancel₀ _ hq0', slidePer_eq ha hh]
      ring

theorem slidePos_aff (ha : 0 < a) (hh : 0 < h) :
    SlideAff a univ (fun q : ℝ × ℝ => slidePos W h a q.1 q.2) := by
  have hth : Continuous fun q : ℝ × ℝ => slideTh W h a q.1 := by unfold slideTh; fun_prop
  have htv : Continuous fun q : ℝ × ℝ => slideTv h q.1 := by unfold slideTv; fun_prop
  have m1 : MeasurableSet {q : ℝ × ℝ | q.2 < slideTh W h a q.1} :=
    measurableSet_lt measurable_snd hth.measurable
  have m2 : MeasurableSet {q : ℝ × ℝ | q.2 < slideTh W h a q.1 + slideTv h q.1} :=
    measurableSet_lt measurable_snd (hth.add htv).measurable
  have m3 : MeasurableSet {q : ℝ × ℝ | q.2 < 2 * slideTh W h a q.1 + slideTv h q.1} :=
    measurableSet_lt measurable_snd ((continuous_const.mul hth).add htv).measurable
  have ha' := ha.ne'
  have hh' := hh.ne'
  have B0 := slideAff_det_eq (d' := a) (by ring) (slideAff_aff2 univ (-a / h) (-a) 1 0 W 0)
  have B1 := slideAff_det_eq (d' := a) (by field_simp; try ring)
    (slideAff_aff2 univ (a / h) 0 3 h 0 (-h * W / a))
  have B2 := slideAff_det_eq (d' := a) (by ring)
    (slideAff_aff2 univ (5 * a / h) a (-1) 0 (-W - a) h)
  have B3 := slideAff_det_eq (d' := a) (by field_simp; try ring)
    (slideAff_aff2 univ (-a / h) 0 (-7) (-h) W (2 * h + 2 * h * W / a))
  refine slideAff_congr (slideAff_ite m1 B0 (slideAff_ite m2 B1 (slideAff_ite m3 B2 B3)))
    fun q _ => ?_
  rcases q with ⟨c, σ⟩
  dsimp only
  simp only [slidePos, slideTh, slideTv]
  split_ifs <;> refine Prod.ext ?_ ?_ <;> dsimp only <;> (try field_simp) <;> ring

/-- The slide in local coordinates is `SlideAff 1` where the period `P(c)` is not zero. -/
theorem slideLocal_aff (ha : 0 < a) (hh : 0 < h) (b : Bool) :
    SlideAff 1 {p : ℝ × ℝ | slidePer W h a (slideLev W h a p.1 p.2) ≠ 0}
      (fun p : ℝ × ℝ => slideLocal W h a b p.1 p.2) := by
  have h1 := slideAff_comp (slideAff_mono (subset_univ _) (slidePhi_aff (W := W) ha hh))
    (slideRot_aff (W := W) ha hh (if b then 1 else -1))
    (S := {p : ℝ × ℝ | slidePer W h a (slideLev W h a p.1 p.2) ≠ 0}) (fun p hp => hp)
  have h2 := slideAff_comp h1 (slidePos_aff (W := W) ha hh) (mapsTo_univ _ _)
  exact slideAff_det_eq (by field_simp)
    (slideAff_congr h2 fun p _ => slideLocal_eq_comp W h a b p)

theorem slideLocal_measurable (ha : 0 < a) (hh : 0 < h) (b : Bool) :
    Measurable (fun p : ℝ × ℝ => slideLocal W h a b p.1 p.2) := by
  have hPc : Continuous fun q : ℝ × ℝ => slidePer W h a q.1 := by
    simp only [slidePer_eq ha hh]; fun_prop
  have m1 : Measurable (slidePhi W h a) := slideAff_measurable (slidePhi_aff ha hh)
  have m2 : Measurable (slideRot W h a (if b then 1 else -1)) :=
    measurable_fst.prodMk (Measurable.ite (measurableSet_eq_fun hPc.measurable measurable_const)
      measurable_const ((measurable_fract.comp ((measurable_snd.add measurable_const).div
        hPc.measurable)).mul hPc.measurable))
  have m3 : Measurable (fun q : ℝ × ℝ => slidePos W h a q.1 q.2) :=
    slideAff_measurable (slidePos_aff ha hh)
  have e : (fun p : ℝ × ℝ => slideLocal W h a b p.1 p.2) =
      (fun q : ℝ × ℝ => slidePos W h a q.1 q.2) ∘ slideRot W h a (if b then 1 else -1) ∘
        slidePhi W h a := funext fun p => slideLocal_eq_comp W h a b p
  rw [e]
  exact m3.comp (m2.comp m1)

end

/-- The slide in the plane is `SlideAff 1` off the level `P(c) = 0`. -/
theorem slideG_aff {W h a : ℝ} (ha : 0 < a) (hh : 0 < h) (α β : ℝ) (b : Bool) :
    SlideAff 1 {p : ℝ × ℝ | slidePer W h a (slideLev W h a (p.1 - α) (p.2 - β)) ≠ 0}
      (slideG α β W h a b) := by
  have t1 := slideAff_aff2
    {p : ℝ × ℝ | slidePer W h a (slideLev W h a (p.1 - α) (p.2 - β)) ≠ 0} 1 0 0 1 (-α) (-β)
  have c1 := slideAff_comp t1 (slideLocal_aff (W := W) ha hh b) (fun p hp => by
    show slidePer W h a (slideLev W h a (1 * p.1 + 0 * p.2 + -α) (0 * p.1 + 1 * p.2 + -β)) ≠ 0
    rw [show 1 * p.1 + 0 * p.2 + -α = p.1 - α by ring,
      show 0 * p.1 + 1 * p.2 + -β = p.2 - β by ring]
    exact hp)
  have c2 := slideAff_comp c1 (slideAff_aff2 univ 1 0 0 1 α β) (mapsTo_univ _ _)
  refine slideAff_det_eq (by norm_num) (slideAff_congr c2 fun p _ => ?_)
  dsimp only
  rw [show 1 * p.1 + 0 * p.2 + -α = p.1 - α by ring,
    show 0 * p.1 + 1 * p.2 + -β = p.2 - β by ring]
  simp only [slideG]
  refine Prod.ext ?_ ?_ <;> dsimp only <;> ring

end TwoThirds
