import Bressan.SpeedFlows
import Bressan.BandsTorus

/-! # The selection of the separated points

Section 3, Step 2 of the paper on Conjecture 2. Let `F` be a measure-preserving bijection of the
torus, the inverse of a map `G` that carries `A_1` to within area `η` of the stripes `A_h`, where
`1/h` is a positive integer. Let `Θ` be the vertical translation by an odd multiple `ρ` of `h/2`,
which maps `A_h` onto the complement of `A_h` up to their boundaries. The points `z` of `A_h` with
`0 < x < 1` and `1/3 < y < 2/3` such that the height of `F(z)` lies in `(a, 1/2 - a)` and the height
of `F(Θz)` lies in `(1/2 + a, 1 - a)`, modulo one, form an open set of area at least
`1/6 - h/4 - η - 4a`. Here `F` is given by a continuous lift to the plane. -/
noncomputable section
open Set MeasureTheory
open scoped symmDiff
namespace Bressan.Separation
open Bressan.Repair Bressan.Chord

namespace Selection

/-- The points of the torus whose height, in `[0,1)`, lies in `T`. -/
def heightSet (T : Set ℝ) : Set Torus := {x | (AddCircle.measurableEquivIco 1 0 x.2 : ℝ) ∈ T}

theorem heightSet_measurable {T : Set ℝ} (hT : MeasurableSet T) : MeasurableSet (heightSet T) :=
  (measurable_subtype_coe.comp ((AddCircle.measurableEquivIco 1 0).measurable.comp
    measurable_snd)) hT

theorem project_mem_heightSet (p : Plane) (T : Set ℝ) :
    project p ∈ heightSet T ↔ Int.fract (p 1) ∈ T := by
  change ((AddCircle.equivIco 1 0 (QuotientAddGroup.mk (p 1)) : ℝ) ∈ T) ↔ _
  rw [AddCircle.coe_equivIco_mk_apply]
  simp

/-- The projection carries the part of a measurable set of the torus over a half-open unit square
of the plane onto that set, preserving area. -/
theorem square_lift (s t : ℝ) {T : Set Torus} (hT : MeasurableSet T) :
    volume ({p : Plane | p 0 ∈ Ioc s (s+1) ∧ p 1 ∈ Ioc t (t+1)} ∩ project ⁻¹' T) = volume T := by
  have mp : MeasurePreserving wrap
      ((volume.restrict (Ioc s (s+1))).prod (volume.restrict (Ioc t (t+1)))) volume :=
    (UnitAddCircle.measurePreserving_mk _).prod (UnitAddCircle.measurePreserving_mk _)
  have m := mp.measure_preimage hT.nullMeasurableSet
  rw [Measure.prod_restrict, Measure.restrict_apply (mp.measurable hT)] at m
  refine Eq.trans ?_ ((Shear.coords_preserves.measure_preimage_equiv _).trans m)
  congr 1
  ext p
  exact and_comm

/-- A set of heights on the torus that lifts, in `(0,1]`, into an interval of length `a` has area
at most `a`. -/
theorem heightSet_volume_le {T : Set ℝ} (hT : MeasurableSet T) {c a : ℝ}
    (hsub : ∀ y ∈ Ioc (0:ℝ) 1, Int.fract y ∈ T → y ∈ Icc c (c + a)) :
    volume (heightSet T) ≤ ENNReal.ofReal a := by
  rw [← square_lift 0 0 (heightSet_measurable hT)]
  calc _ ≤ volume (Shear.coords ⁻¹' (Icc 0 1 ×ˢ Icc c (c + a))) := by
        apply measure_mono
        rintro p ⟨⟨h0, h1⟩, h2⟩
        rw [mem_preimage, project_mem_heightSet] at h2
        rw [zero_add] at h0 h1
        exact ⟨⟨h0.1.le, h0.2⟩, hsub _ h1 h2⟩
    _ = ENNReal.ofReal a := by
        rw [Shear.coords_preserves.measure_preimage_equiv, Measure.volume_eq_prod,
          Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
        simp

/-- The stripes `A_h` occupy length at least `1/6 - h/4` of the interval `(1/3, 2/3)`. -/
theorem blue_length {h : ℝ} (hh : 0 < h) :
    ENNReal.ofReal (1/6 - h/4) ≤ volume (Ioo (1/3:ℝ) (2/3) ∩ {y | Bands.stripe (h/2) y}) := by
  set St := {y : ℝ | Bands.stripe (h/2) y} with hSt
  have mS : MeasurableSet St := measurable_stripe h
  have fin : volume (Ioo (1/3:ℝ) (2/3)) ≠ ⊤ := measure_Ioo_lt_top.ne
  have signed_eq : signed h = fun y => St.indicator (fun _ => (1:ℝ)) y - 1/2 := by
    funext y
    by_cases hy : y ∈ St <;> simp [signed, St] at hy ⊢ <;> norm_num [hy]
  have ei : IntegrableOn (St.indicator (fun _ => (1:ℝ))) (Ioo (1/3:ℝ) (2/3)) :=
    (integrableOn_const (C := (1:ℝ)) fin).indicator mS
  have eq : (∫ y in (1/3:ℝ)..(2/3), signed h y) =
      volume.real (Ioo (1/3:ℝ) (2/3) ∩ St) - 1/6 := by
    rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo, signed_eq,
      integral_sub ei (integrableOn_const (C := (1/2:ℝ)) fin), setIntegral_indicator mS,
      setIntegral_const, setIntegral_const, Real.volume_real_Ioo_of_le (by norm_num)]
    simp only [smul_eq_mul, mul_one]
    norm_num
  have d := interval_discrepancy hh (1/3) (2/3)
  rw [eq] at d
  have := (abs_le.mp d).1
  rw [ENNReal.ofReal_le_iff_le_toReal (ne_top_of_le_ne_top fin (measure_mono inter_subset_left))]
  change _ ≤ volume.real _
  linarith

/-- The translation by an odd multiple of `h/2` maps the stripes `A_h` into their complement. -/
theorem stripe_shift {h ρ y : ℝ} (hh : 0 < h) (hρ : ∃ j : ℤ, ρ = (2*j+1) * h / 2)
    (hy : Bands.stripe (h/2) y) : ¬ Bands.stripe (h/2) (y + ρ) := by
  obtain ⟨j, rfl⟩ := hρ
  rw [Bands.stripe_fract (by positivity), show 2*(h/2) = h by ring] at hy ⊢
  rw [show (y + (2*j+1)*h/2)/h = (y/h + 1/2) + j by field_simp; ring, Int.fract_add_intCast]
  have e : Int.fract (y/h + 1/2) = Int.fract (y/h) + 1/2 := by
    rw [Int.fract_eq_iff]
    refine ⟨by linarith [Int.fract_nonneg (y/h)], by linarith, ⌊y/h⌋, ?_⟩
    rw [← Int.self_sub_fract]
    ring
  rw [e]
  linarith [Int.fract_nonneg (y/h)]

/-- The points where the fractional part of a continuous function lies in a subinterval of
`[0,1]` form an open set. -/
theorem isOpen_fract_mem {f : Plane → ℝ} (hf : Continuous f) {a b : ℝ} (ha : 0 ≤ a)
    (hb : b ≤ 1) : IsOpen {p | Int.fract (f p) ∈ Ioo a b} := by
  have : {p | Int.fract (f p) ∈ Ioo a b} = ⋃ k : ℤ, f ⁻¹' Ioo (k + a) (k + b) := by
    ext p
    simp only [mem_setOf_eq, mem_iUnion, mem_preimage, mem_Ioo]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨⌊f p⌋, ?_, ?_⟩ <;> linarith [Int.floor_add_fract (f p)]
    · rintro ⟨k, h1, h2⟩
      have hk : ⌊f p⌋ = k := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
      rw [← Int.self_sub_floor, hk]
      constructor <;> linarith
  rw [this]
  exact isOpen_iUnion fun k => isOpen_Ioo.preimage hf

end Selection

open Selection

/-- The selected set of the paper on Conjecture 2. -/
theorem selection {Φ₁ : Plane → Plane} (hΦ : Continuous Φ₁) (M : Torus ≃ᵐ Torus)
    (hM : MeasurePreserving M volume volume) (proj : ∀ p, project (Φ₁ p) = M.symm (project p))
    {K : ℕ} (hK : 0 < K) {η a ρ : ℝ} (ha : 0 < a)
    (err : volume.real ((M '' quotientHalfBand) ∆ quotientStripes (1/(K:ℝ))) < η)
    (hρ : ∃ j : ℤ, ρ = (2*j+1) * (1/(K:ℝ)) / 2) :
    ∃ S : Set Plane, IsOpen S ∧ S ⊆ {p | 0 < p 0 ∧ p 0 < 1 ∧ 1/3 < p 1 ∧ p 1 < 2/3} ∧
      ENNReal.ofReal (1/6 - 1/(4*K) - η - 4*a) ≤ volume S ∧
      ∀ p ∈ S, Int.fract (Φ₁ p 1) ∈ Ioo a (1/2 - a) ∧
        Int.fract (Φ₁ (p + EuclideanSpace.single 1 ρ) 1) ∈ Ioo (1/2 + a) (1 - a) := by
  set h : ℝ := 1/(K:ℝ) with hh_def
  have hh : 0 < h := by positivity
  set v : Plane := EuclideanSpace.single 1 ρ with hv
  set Q := {p : Plane | 0 < p 0 ∧ p 0 < 1 ∧ 1/3 < p 1 ∧ p 1 < 2/3} with hQ
  set S := {p : Plane | p ∈ Q ∧ Int.fract (Φ₁ p 1) ∈ Ioo a (1/2 - a) ∧
    Int.fract (Φ₁ (p + v) 1) ∈ Ioo (1/2 + a) (1 - a)} with hS
  refine ⟨S, ?_, fun p hp => hp.1, ?_, fun p hp => hp.2⟩
  · -- The set is open.
    have c1 : Continuous (fun p : Plane => Φ₁ p 1) := by fun_prop
    have c2 : Continuous (fun p : Plane => Φ₁ (p + v) 1) := by fun_prop
    have oQ : IsOpen Q := by
      simp only [hQ, setOf_and]
      refine ((isOpen_lt ?_ ?_).inter ((isOpen_lt ?_ ?_).inter ((isOpen_lt ?_ ?_).inter
        (isOpen_lt ?_ ?_)))) <;> fun_prop
    simp only [hS, setOf_and, setOf_mem_eq]
    exact oQ.inter ((isOpen_fract_mem c1 ha.le (by linarith)).inter
      (isOpen_fract_mem c2 (by linarith) (by linarith)))
  · -- The area bound.
    rcases le_or_gt (1/4) a with big | small
    · have : 0 ≤ η := le_trans measureReal_nonneg err.le
      have : 0 ≤ 1/(4*(K:ℝ)) := by positivity
      rw [ENNReal.ofReal_eq_zero.mpr (by linarith)]
      simp
    set MH := M '' quotientHalfBand with hMH
    set qS := quotientStripes h with hqS
    have mMH : MeasurableSet MH := M.measurableSet_image.mpr quotientHalfBand_measurable
    have mqS : MeasurableSet qS := measurable_quotientStripes h
    have MHeq : MH = M.symm ⁻¹' heightSet (Ioo 0 (1/2)) := by
      rw [hMH, M.image_eq_preimage_symm]; rfl
    -- Heights of the images under `F`.
    have key : ∀ w T, project w ∈ M.symm ⁻¹' heightSet T ↔ Int.fract (Φ₁ w 1) ∈ T := by
      intro w T
      rw [mem_preimage, ← proj, project_mem_heightSet]
    have stripes : ∀ w, project w ∈ qS ↔ Bands.stripe (h/2) (w 1) := by
      intro w
      rw [← mem_preimage, hqS, hh_def, project_quotientStripes hK]
      rfl
    set B₀ := {p : Plane | p 0 ∈ Ioc 0 (0+1) ∧ p 1 ∈ Ioc 0 (0+1)} with hB₀
    set Bρ := {p : Plane | p 0 ∈ Ioc 0 (0+1) ∧ p 1 ∈ Ioc ρ (ρ+1)} with hBρ
    set T₃ := M.symm ⁻¹' heightSet (Ioc 0 a)
    set T₄ := M.symm ⁻¹' heightSet (Ico (1/2 - a) (1/2))
    set T₅ := M.symm ⁻¹' heightSet (Icc (1/2) (1/2 + a))
    set T₆ := M.symm ⁻¹' heightSet (Ioo 0 (1 - a))ᶜ
    set E₁ := B₀ ∩ project ⁻¹' (qS \ MH)
    set E₂ := (· + v) ⁻¹' (Bρ ∩ project ⁻¹' (MH \ qS))
    set E₃ := B₀ ∩ project ⁻¹' T₃
    set E₄ := B₀ ∩ project ⁻¹' T₄
    set E₅ := (· + v) ⁻¹' (Bρ ∩ project ⁻¹' T₅)
    set E₆ := (· + v) ⁻¹' (Bρ ∩ project ⁻¹' T₆)
    -- The points of `Q ∩ A_h` outside `S` lie in one of six sets of small area.
    have cover : Q ∩ {p | Bands.stripe (h/2) (p 1)} ⊆ S ∪ E₁ ∪ E₂ ∪ E₃ ∪ E₄ ∪ E₅ ∪ E₆ := by
      rintro z ⟨hzQ, hzA⟩
      have zB : z ∈ B₀ := ⟨⟨hzQ.1, by linarith [hzQ.2.1]⟩, ⟨by linarith [hzQ.2.2.1],
        by linarith [hzQ.2.2.2]⟩⟩
      have v0 : (z + v) 0 = z 0 := by simp [hv]
      have v1 : (z + v) 1 = z 1 + ρ := by simp [hv]
      have zvB : z + v ∈ Bρ := by
        refine ⟨?_, ?_⟩
        · rw [v0]; exact zB.1
        · rw [v1]; constructor <;> linarith [hzQ.2.2.1, hzQ.2.2.2]
      have zS : project z ∈ qS := (stripes z).mpr hzA
      have zvS : project (z + v) ∉ qS := by
        rw [stripes, v1]
        exact stripe_shift hh (by simpa [hh_def] using hρ) hzA
      by_cases c1 : Int.fract (Φ₁ z 1) ∈ Ioo 0 (1/2)
      swap
      · refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨zB, zS, ?_⟩)))))
        rw [MHeq, key]; exact c1
      by_cases c3 : Int.fract (Φ₁ z 1) ≤ a
      · refine Or.inl (Or.inl (Or.inl (Or.inr ⟨zB, ?_⟩)))
        show project z ∈ T₃
        rw [key]; exact ⟨c1.1, c3⟩
      by_cases c4 : 1/2 - a ≤ Int.fract (Φ₁ z 1)
      · refine Or.inl (Or.inl (Or.inr ⟨zB, ?_⟩))
        show project z ∈ T₄
        rw [key]; exact ⟨c4, c1.2⟩
      by_cases c2 : Int.fract (Φ₁ (z + v) 1) ∈ Ioo 0 (1/2)
      · refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨zvB, ?_, zvS⟩))))
        rw [MHeq, key]; exact c2
      by_cases c5 : Int.fract (Φ₁ (z + v) 1) ∈ Icc (1/2) (1/2 + a)
      · refine Or.inl (Or.inr ⟨zvB, ?_⟩)
        show project (z + v) ∈ T₅
        rw [key]; exact c5
      by_cases c6 : Int.fract (Φ₁ (z + v) 1) ∈ (Ioo 0 (1 - a))ᶜ
      · refine Or.inr ⟨zvB, ?_⟩
        show project (z + v) ∈ T₆
        rw [key]; exact c6
      refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨hzQ, ?_, ?_⟩)))))
      · exact ⟨lt_of_not_ge c3, lt_of_not_ge c4⟩
      · have h6 : Int.fract (Φ₁ (z + v) 1) ∈ Ioo 0 (1 - a) := not_not.mp c6
        refine ⟨lt_of_not_ge fun hle => ?_, h6.2⟩
        by_cases hy : Int.fract (Φ₁ (z + v) 1) < 1/2
        · exact c2 ⟨h6.1, hy⟩
        · exact c5 ⟨le_of_not_gt hy, hle⟩
    -- The areas of the six sets.
    have vol_box₀ : ∀ T, MeasurableSet T → volume (B₀ ∩ project ⁻¹' T) = volume T :=
      fun T hT => square_lift 0 0 hT
    have vol_boxρ : ∀ T, MeasurableSet T →
        volume ((· + v) ⁻¹' (Bρ ∩ project ⁻¹' T)) = volume T := by
      intro T hT
      rw [measure_preimage_add_right]
      exact square_lift 0 ρ hT
    have hMs : MeasurePreserving M.symm volume volume := hM.symm
    have height_le : ∀ {T : Set ℝ}, MeasurableSet T → ∀ c,
        (∀ y ∈ Ioc (0:ℝ) 1, Int.fract y ∈ T → y ∈ Icc c (c + a)) →
        volume (M.symm ⁻¹' heightSet T) ≤ ENNReal.ofReal a := by
      intro T hT c hsub
      rw [hMs.measure_preimage (heightSet_measurable hT).nullMeasurableSet]
      exact heightSet_volume_le hT hsub
    have fract_cases : ∀ y ∈ Ioc (0:ℝ) 1, (y = 1 ∧ Int.fract y = 0) ∨ (y < 1 ∧ Int.fract y = y) := by
      intro y hy
      rcases eq_or_lt_of_le hy.2 with rfl | hlt
      · exact Or.inl ⟨rfl, by simp⟩
      · exact Or.inr ⟨hlt, Int.fract_eq_self.mpr ⟨hy.1.le, hlt⟩⟩
    have v₃ : volume E₃ ≤ ENNReal.ofReal a := by
      rw [vol_box₀ _ (hMs.measurable (heightSet_measurable measurableSet_Ioc))]
      refine height_le measurableSet_Ioc 0 fun y hy hT => ?_
      rcases fract_cases y hy with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] at hT
      · exact absurd hT.1 (lt_irrefl 0)
      · exact ⟨hT.1.le, by linarith [hT.2]⟩
    have v₄ : volume E₄ ≤ ENNReal.ofReal a := by
      rw [vol_box₀ _ (hMs.measurable (heightSet_measurable measurableSet_Ico))]
      refine height_le measurableSet_Ico (1/2 - a) fun y hy hT => ?_
      rcases fract_cases y hy with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] at hT
      · linarith [hT.1]
      · exact ⟨hT.1, by linarith [hT.2]⟩
    have v₅ : volume E₅ ≤ ENNReal.ofReal a := by
      rw [vol_boxρ _ (hMs.measurable (heightSet_measurable measurableSet_Icc))]
      refine height_le measurableSet_Icc (1/2) fun y hy hT => ?_
      rcases fract_cases y hy with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] at hT
      · linarith [hT.1]
      · exact hT
    have v₆ : volume E₆ ≤ ENNReal.ofReal a := by
      rw [vol_boxρ _ (hMs.measurable (heightSet_measurable measurableSet_Ioo.compl))]
      refine height_le measurableSet_Ioo.compl (1 - a) fun y hy hT => ?_
      rcases fract_cases y hy with ⟨rfl, -⟩ | ⟨hlt, e⟩
      · exact ⟨by linarith, by linarith⟩
      · rw [e] at hT
        simp only [mem_compl_iff, mem_Ioo, not_and_or, not_lt] at hT
        rcases hT with h1 | h1
        · linarith [hy.1]
        · exact ⟨h1, by linarith⟩
    have v₁₂ : volume E₁ + volume E₂ ≤ ENNReal.ofReal η := by
      rw [vol_box₀ _ (mqS.diff mMH), vol_boxρ _ (mMH.diff mqS), add_comm,
        ← measure_symmDiff_eq mMH.nullMeasurableSet mqS.nullMeasurableSet,
        ← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal err.le
    have total : volume (Q ∩ {p | Bands.stripe (h/2) (p 1)}) ≤ volume S + volume E₁ +
        volume E₂ + volume E₃ + volume E₄ + volume E₅ + volume E₆ := by
      refine (measure_mono cover).trans ?_
      refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
      refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
      refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
      refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
      refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
      exact measure_union_le _ _
    -- Collect the bounds.
    have blue : ENNReal.ofReal (1/6 - h/4) ≤ volume (Q ∩ {p | Bands.stripe (h/2) (p 1)}) := by
      have eqQ : Q ∩ {p | Bands.stripe (h/2) (p 1)} = Shear.coords ⁻¹'
          (Ioo 0 1 ×ˢ (Ioo (1/3) (2/3) ∩ {y | Bands.stripe (h/2) y})) := by
        ext p
        change ((0 < p 0 ∧ p 0 < 1 ∧ 1/3 < p 1 ∧ p 1 < 2/3) ∧ Bands.stripe (h/2) (p 1)) ↔
          ((0 < p 0 ∧ p 0 < 1) ∧ ((1/3 < p 1 ∧ p 1 < 2/3) ∧ Bands.stripe (h/2) (p 1)))
        tauto
      rw [eqQ, Shear.coords_preserves.measure_preimage_equiv, Measure.volume_eq_prod,
        Measure.prod_prod, Real.volume_Ioo]
      simpa using blue_length hh
    have η0 : 0 ≤ η := le_trans measureReal_nonneg err.le
    have h4 : ENNReal.ofReal (η + 4*a) = ENNReal.ofReal η + ENNReal.ofReal a + ENNReal.ofReal a +
        ENNReal.ofReal a + ENNReal.ofReal a := by
      rw [show η + 4*a = η + a + a + a + a by ring, ENNReal.ofReal_add (by linarith) ha.le,
        ENNReal.ofReal_add (by linarith) ha.le, ENNReal.ofReal_add (by linarith) ha.le,
        ENNReal.ofReal_add η0 ha.le]
    have bound : volume (Q ∩ {p | Bands.stripe (h/2) (p 1)}) ≤
        volume S + ENNReal.ofReal (η + 4*a) := by
      refine total.trans ?_
      rw [h4]
      calc volume S + volume E₁ + volume E₂ + volume E₃ + volume E₄ + volume E₅ + volume E₆
          = volume S + (volume E₁ + volume E₂) + volume E₃ + volume E₄ + volume E₅ +
            volume E₆ := by ring
        _ ≤ volume S + ENNReal.ofReal η + ENNReal.ofReal a + ENNReal.ofReal a + ENNReal.ofReal a +
            ENNReal.ofReal a := by gcongr
        _ = _ := by ring
    have e : 1/6 - 1/(4*(K:ℝ)) - η - 4*a = (1/6 - h/4) - (η + 4*a) := by
      rw [hh_def]; ring
    rw [e, ENNReal.ofReal_sub _ (by linarith), tsub_le_iff_right]
    exact blue.trans bound

end Bressan.Separation
