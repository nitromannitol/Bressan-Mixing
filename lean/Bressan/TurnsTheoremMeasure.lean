import Bressan.TurnsBasic
import Bressan.TurnsGeometry

/-! # Pairs of nearby points on the torus

Lemmas for the proof of Theorem 1 of the paper *Mixing by turns and shears*, assuming Lemma 4. The
pairs `(z, w)` with `d(z, w) < ε`, `z ∈ F` and `w ∈ G` have area `∫_F |K(z, ε) ∩ G| dz`, which is
`π ε² |F|` when `G` is the whole torus. If `E` is `κ`-mixed at scale `ε`, the pairs with `z ∈ E` and
`w ∉ E` have area at least `κ π ε² |E|`. The band of the points of `A_1` whose height lies in
`[κ/16, 1/2 - κ/16]` has area `1/2 - κ/8`, and each of its points is at distance at least `κ/16`
from every point outside `A_1`. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal symmDiff
namespace Bressan.Turns
namespace TheoremOne

/-! ### Distances -/

theorem tdist_comm (z w : TwoTorus) : tdist z w = tdist w z := by
  unfold tdist
  rw [dist_comm z.1, dist_comm z.2]

theorem continuous_tdist : Continuous (fun p : TwoTorus × TwoTorus => tdist p.1 p.2) := by
  unfold tdist
  exact Real.continuous_sqrt.comp
    (((continuous_fst.fst.dist continuous_snd.fst).pow 2).add
      ((continuous_fst.snd.dist continuous_snd.snd).pow 2))

/-- The distance of two points of the circle `ℝ/ℤ` is at most `1/2`. -/
theorem dist_circle_le (a b : UnitAddCircle) : dist a b ≤ 1/2 := by
  rw [dist_eq_norm]
  have h := AddCircle.norm_le_half_period (p := (1:ℝ)) (x := a - b) one_ne_zero
  simpa using h

theorem tdist_le_one (z w : TwoTorus) : tdist z w ≤ 1 := by
  unfold tdist
  have h1 := dist_circle_le z.1 w.1
  have h2 := dist_circle_le z.2 w.2
  have h1' := dist_nonneg (x := z.1) (y := w.1)
  have h2' := dist_nonneg (x := z.2) (y := w.2)
  exact (Real.sqrt_le_sqrt (by nlinarith : _ ≤ (1:ℝ))).trans_eq Real.sqrt_one

/-- The distance of two points of the torus is at least the distance of their second
coordinates. -/
theorem dist_snd_le_tdist (z w : TwoTorus) : dist z.2 w.2 ≤ tdist z w := by
  unfold tdist
  calc dist z.2 w.2 = Real.sqrt (dist z.2 w.2 ^ 2) := (Real.sqrt_sq dist_nonneg).symm
    _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (dist z.1 w.1)])

theorem continuous_truncDist (ε : ℝ) :
    Continuous (fun p : TwoTorus × TwoTorus => truncDist ε p.1 p.2) := by
  show Continuous (fun p : TwoTorus × TwoTorus => max (tdist p.1 p.2) ε)
  exact continuous_tdist.max continuous_const

theorem measurable_truncDist_comp (ε : ℝ) {Ψ : TwoTorus → TwoTorus} (hΨ : Measurable Ψ) :
    Measurable (fun p : TwoTorus × TwoTorus => truncDist ε (Ψ p.1) (Ψ p.2)) := by
  have h1 : Measurable (fun p : TwoTorus × TwoTorus => (Ψ p.1, Ψ p.2)) :=
    (hΨ.comp measurable_fst).prodMk (hΨ.comp measurable_snd)
  show Measurable (fun p : TwoTorus × TwoTorus => max (tdist (Ψ p.1) (Ψ p.2)) ε)
  exact (continuous_tdist.measurable.comp h1).max measurable_const

theorem truncDist_mem (ε : ℝ) (hε : ε ≤ 1) (z w : TwoTorus) :
    ε ≤ truncDist ε z w ∧ truncDist ε z w ≤ 1 :=
  ⟨le_max_right _ _, max_le (tdist_le_one z w) hε⟩

/-- The logarithm of the ratio of two truncated distances is bounded by `log (1/ε)`. -/
theorem abs_log_div_truncDist_le {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1) (z w z' w' : TwoTorus) :
    |Real.log (truncDist ε z w / truncDist ε z' w')| ≤ Real.log (1/ε) := by
  obtain ⟨a0, a1⟩ := truncDist_mem ε hε z w
  obtain ⟨b0, b1⟩ := truncDist_mem ε hε z' w'
  have ha : 0 < truncDist ε z w := lt_of_lt_of_le hε0 a0
  have hb : 0 < truncDist ε z' w' := lt_of_lt_of_le hε0 b0
  rw [Real.log_div ha.ne' hb.ne', one_div, Real.log_inv]
  have la0 := Real.log_le_log hε0 a0
  have lb0 := Real.log_le_log hε0 b0
  have la1 := Real.log_nonpos ha.le a1
  have lb1 := Real.log_nonpos hb.le b1
  rw [abs_le]
  constructor <;> linarith

/-! ### Pairs of nearby points -/

/-- The pairs of points at distance less than `ε`. -/
def near (ε : ℝ) : Set (TwoTorus × TwoTorus) := {p | tdist p.1 p.2 < ε}

theorem measurableSet_near (ε : ℝ) : MeasurableSet (near ε) :=
  measurableSet_lt continuous_tdist.measurable measurable_const

/-- The pairs `(z, w)` with `d(z, w) < ε`, `z ∈ F` and `w ∈ G` have area `∫_F |K(z, ε) ∩ G| dz`. -/
theorem volume_near_inter_prod (ε : ℝ) {F G : Set TwoTorus} (hF : MeasurableSet F)
    (hG : MeasurableSet G) :
    volume (near ε ∩ F ×ˢ G) = ∫⁻ z in F, volume (disk z ε ∩ G) := by
  have hs : MeasurableSet (near ε ∩ F ×ˢ G) := (measurableSet_near ε).inter (hF.prod hG)
  rw [Measure.volume_eq_prod TwoTorus TwoTorus, Measure.prod_apply hs, ← lintegral_indicator hF]
  congr 1
  funext z
  by_cases hz : z ∈ F
  · rw [indicator_of_mem hz]
    congr 1
    ext w
    simp [near, disk, hz, tdist_comm z w]
  · rw [indicator_of_notMem hz]
    have e : Prod.mk z ⁻¹' (near ε ∩ F ×ˢ G) = ∅ := by
      ext w
      simp [hz]
    rw [e, measure_empty]

theorem volume_near_inter_prod_univ {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1/2) {F : Set TwoTorus}
    (hF : MeasurableSet F) :
    volume (near ε ∩ F ×ˢ univ) = ENNReal.ofReal (Real.pi * ε ^ 2) * volume F := by
  rw [volume_near_inter_prod ε hF MeasurableSet.univ]
  simp_rw [inter_univ, volume_disk _ hε0 hε]
  rw [setLIntegral_const]

theorem volume_near_inter_univ_prod {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1/2) {G : Set TwoTorus}
    (hG : MeasurableSet G) :
    volume (near ε ∩ univ ×ˢ G) = ENNReal.ofReal (Real.pi * ε ^ 2) * volume G := by
  have e : near ε ∩ univ ×ˢ G = Prod.swap ⁻¹' (near ε ∩ G ×ˢ univ) := by
    ext ⟨z, w⟩
    simp [near, tdist_comm z w]
  rw [e, ← volume_near_inter_prod_univ hε0 hε hG]
  exact (Measure.measurePreserving_swap (μ := (volume : Measure TwoTorus))
    (ν := (volume : Measure TwoTorus))).measure_preimage
    ((measurableSet_near ε).inter (hG.prod MeasurableSet.univ)).nullMeasurableSet

theorem measureReal_near_inter_prod_univ {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1/2)
    {F : Set TwoTorus} (hF : MeasurableSet F) :
    volume.real (near ε ∩ F ×ˢ univ) = Real.pi * ε ^ 2 * volume.real F := by
  rw [measureReal_def, volume_near_inter_prod_univ hε0 hε hF, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), measureReal_def]

theorem measureReal_near_inter_univ_prod {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1/2)
    {G : Set TwoTorus} (hG : MeasurableSet G) :
    volume.real (near ε ∩ univ ×ˢ G) = Real.pi * ε ^ 2 * volume.real G := by
  rw [measureReal_def, volume_near_inter_univ_prod hε0 hε hG, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), measureReal_def]

/-- If `E` is `κ`-mixed at scale `ε`, the pairs `(z, w)` with `d(z, w) < ε`, `z ∈ E` and `w ∉ E`
have area at least `κ π ε² |E|`. -/
theorem measureReal_near_mixed {κ ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1/2) {E : Set TwoTorus}
    (hE : MeasurableSet E) (hmix : Mixed E κ ε) :
    κ * (Real.pi * ε ^ 2) * volume.real E ≤ volume.real (near ε ∩ E ×ˢ Eᶜ) := by
  have pt : ∀ z : TwoTorus, ENNReal.ofReal (κ * (Real.pi * ε ^ 2)) ≤ volume (disk z ε ∩ Eᶜ) := by
    intro z
    have hd : volume.real (disk z ε) = Real.pi * ε ^ 2 := by
      rw [measureReal_def, volume_disk z hε0 hε, ENNReal.toReal_ofReal (by positivity)]
    have hsplit := measureReal_sdiff_add_inter (μ := volume) (s := disk z ε) hE
    have hup := (hmix z).2
    rw [← sdiff_eq, ← ofReal_measureReal]
    apply ENNReal.ofReal_le_ofReal
    rw [hd] at hsplit hup
    linarith
  have key : ENNReal.ofReal (κ * (Real.pi * ε ^ 2)) * volume E ≤ volume (near ε ∩ E ×ˢ Eᶜ) := by
    rw [volume_near_inter_prod ε hE hE.compl, ← setLIntegral_const]
    exact lintegral_mono pt
  by_cases hκ : 0 ≤ κ
  · have := ENNReal.toReal_mono (measure_ne_top _ _) key
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this
  · have h1 : κ * (Real.pi * ε ^ 2) * volume.real E ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hκ) (by positivity)) measureReal_nonneg
    exact h1.trans measureReal_nonneg

/-! ### The measure on pairs -/

/-- The measure with density `(π ε²)⁻¹` on a set of pairs at distance less than `ε`. -/
def pairMeasure (ε : ℝ) (P : Set (TwoTorus × TwoTorus)) : Measure (TwoTorus × TwoTorus) :=
  ENNReal.ofReal ((Real.pi * ε ^ 2)⁻¹) • volume.restrict P

/-- A measure with density `(π ε²)⁻¹` on a set of pairs at distance less than `ε ≤ 1/2` has
marginals at most Lebesgue measure. -/
theorem marginalsLe_pairMeasure {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1/2)
    {P : Set (TwoTorus × TwoTorus)} (hP : P ⊆ near ε) : MarginalsLe (pairMeasure ε P) := by
  have hc : ENNReal.ofReal ((Real.pi * ε ^ 2)⁻¹) * ENNReal.ofReal (Real.pi * ε ^ 2) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]
  intro F hF
  constructor
  · rw [pairMeasure, Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply (hF.prod MeasurableSet.univ)]
    calc ENNReal.ofReal ((Real.pi * ε ^ 2)⁻¹) * volume (F ×ˢ univ ∩ P)
        ≤ ENNReal.ofReal ((Real.pi * ε ^ 2)⁻¹) * volume (near ε ∩ F ×ˢ univ) := by
          have hsub : F ×ˢ univ ∩ P ⊆ near ε ∩ F ×ˢ univ := fun p hp => ⟨hP hp.2, hp.1⟩
          exact mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le
      _ = volume F := by
          rw [volume_near_inter_prod_univ hε0.le hε hF, ← mul_assoc, hc, one_mul]
  · rw [pairMeasure, Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply (MeasurableSet.univ.prod hF)]
    calc ENNReal.ofReal ((Real.pi * ε ^ 2)⁻¹) * volume (univ ×ˢ F ∩ P)
        ≤ ENNReal.ofReal ((Real.pi * ε ^ 2)⁻¹) * volume (near ε ∩ univ ×ˢ F) := by
          have hsub : univ ×ˢ F ∩ P ⊆ near ε ∩ univ ×ˢ F := fun p hp => ⟨hP hp.2, hp.1⟩
          exact mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le
      _ = volume F := by
          rw [volume_near_inter_univ_prod hε0.le hε hF, ← mul_assoc, hc, one_mul]

theorem isFiniteMeasure_pairMeasure {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1/2)
    {P : Set (TwoTorus × TwoTorus)} (hP : P ⊆ near ε) : IsFiniteMeasure (pairMeasure ε P) := by
  refine ⟨lt_of_le_of_lt ?_ (measure_lt_top (volume : Measure TwoTorus) univ)⟩
  have h := ((marginalsLe_pairMeasure hε0 hε hP) univ MeasurableSet.univ).1
  rwa [univ_prod_univ] at h

theorem measureReal_pairMeasure_univ (ε : ℝ) (P : Set (TwoTorus × TwoTorus)) :
    (pairMeasure ε P).real univ = (Real.pi * ε ^ 2)⁻¹ * volume.real P := by
  rw [measureReal_def, pairMeasure, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply MeasurableSet.univ, univ_inter, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), measureReal_def]

/-- If `a ≤ f` almost everywhere for a finite measure `μ` and `f` is integrable, then
`μ(univ) a ≤ ∫ f dμ`. -/
theorem mass_mul_le_integral {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Integrable f μ) {a : ℝ} (h : ∀ᵐ x ∂μ, a ≤ f x) :
    μ.real univ * a ≤ ∫ x, f x ∂μ := by
  have := integral_mono_ae (integrable_const a) hf h
  rwa [integral_const, smul_eq_mul] at this

/-! ### Heights and the band -/

/-- The height of a point of the torus, taken in `[0, 1)`. -/
def height (z : TwoTorus) : ℝ := (AddCircle.equivIco 1 0 z.2 : ℝ)

theorem height_mem (z : TwoTorus) : 0 ≤ height z ∧ height z < 1 := by
  obtain ⟨h0, h1⟩ := (AddCircle.equivIco 1 0 z.2).2
  exact ⟨h0, by unfold height; linarith⟩

theorem coe_height (z : TwoTorus) : ((height z : ℝ) : UnitAddCircle) = z.2 :=
  AddCircle.coe_equivIco

theorem measurable_height : Measurable height :=
  measurable_subtype_coe.comp ((AddCircle.measurableEquivIco 1 0).measurable.comp measurable_snd)

theorem mem_stripes_one (z : TwoTorus) : z ∈ stripes 1 ↔ height z < 1/2 := by
  have h := height_mem z
  change Int.fract (height z / 1) < 1/2 ↔ _
  rw [div_one, Int.fract_eq_self.2 h]

/-- The points of the torus whose height lies in `I ⊆ (0, 1)` form a set of area `|I|`. -/
theorem volume_height_mem {I : Set ℝ} (hI : MeasurableSet I) (hsub : I ⊆ Ioo 0 1) :
    volume {z : TwoTorus | height z ∈ I} = volume I := by
  set U : Set UnitAddCircle := {u | (AddCircle.equivIco 1 0 u : ℝ) ∈ I} with hU_def
  have hU : MeasurableSet U :=
    (measurable_subtype_coe.comp (AddCircle.measurableEquivIco 1 0).measurable) hI
  have e : {z : TwoTorus | height z ∈ I} = univ ×ˢ U := by
    ext z
    simp [height, U]
  have e2 : QuotientAddGroup.mk ⁻¹' U ∩ Ioc 0 (0 + 1) = I := by
    ext x
    simp only [U, mem_inter_iff, mem_preimage, mem_setOf_eq, zero_add, mem_Ioc]
    rw [AddCircle.coe_equivIco_mk_apply, div_one, mul_one]
    constructor
    · rintro ⟨hx, h0, h1⟩
      rcases lt_or_eq_of_le h1 with h1 | rfl
      · rwa [Int.fract_eq_self.2 ⟨h0.le, h1⟩] at hx
      · rw [Int.fract_one] at hx
        exact absurd (hsub hx).1 (lt_irrefl 0)
    · intro hx
      have h := hsub hx
      rw [Int.fract_eq_self.2 ⟨h.1.le, h.2⟩]
      exact ⟨hx, h.1, h.2.le⟩
  rw [e, Measure.volume_eq_prod, Measure.prod_prod, UnitAddCircle.measure_univ, one_mul,
    AddCircle.add_projection_respects_measure 1 0 hU, e2]

/-- The band of the points of `A_1` whose height lies in `[κ/16, 1/2 - κ/16]`. -/
def band (κ : ℝ) : Set TwoTorus := {z | height z ∈ Icc (κ/16) (1/2 - κ/16)}

theorem measurableSet_band (κ : ℝ) : MeasurableSet (band κ) :=
  measurable_height measurableSet_Icc

theorem band_subset {κ : ℝ} (hκ : 0 < κ) : band κ ⊆ stripes 1 := by
  intro z hz
  rw [mem_stripes_one]
  have := hz.2
  linarith

theorem measureReal_band {κ : ℝ} (hκ0 : 0 < κ) (hκ : κ < 1/2) :
    volume.real (band κ) = 1/2 - κ/8 := by
  rw [measureReal_def, band, volume_height_mem measurableSet_Icc, Real.volume_Icc,
    ENNReal.toReal_ofReal (by linarith)]
  · ring
  · intro y hy
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩

theorem measureReal_stripes_one_diff_band {κ : ℝ} (hκ0 : 0 < κ) (hκ : κ < 1/2) :
    volume.real (stripes 1 \ band κ) = κ/8 := by
  rw [measureReal_sdiff (band_subset hκ0) (measurableSet_band κ), measureReal_band hκ0 hκ,
    measureReal_def, volume_stripes_one]
  norm_num

/-- A point of the band is at distance at least `κ/16` from every point outside `A_1`. -/
theorem le_tdist_of_band {κ : ℝ} {a b : TwoTorus} (ha : a ∈ band κ) (hb : b ∉ stripes 1) :
    κ/16 ≤ tdist a b := by
  refine le_trans ?_ (dist_snd_le_tdist a b)
  rw [mem_stripes_one, not_lt] at hb
  have hb1 := (height_mem b).2
  obtain ⟨ha1, ha2⟩ := ha
  rw [← coe_height a, ← coe_height b, dist_eq_norm, ← AddCircle.coe_sub,
    UnitAddCircle.norm_eq]
  set t := height a - height b
  rcases le_or_gt 0 (round t) with hn | hn
  · have hn' : (0:ℝ) ≤ (round t : ℝ) := by exact_mod_cast hn
    rw [abs_sub_comm, le_abs]
    left
    linarith
  · have hn' : (round t : ℝ) ≤ -1 := by
      have : round t ≤ -1 := by omega
      exact_mod_cast this
    rw [le_abs]
    left
    linarith

/-! ### Costs -/

theorem turnCost_nonneg (ms : List Move) : 0 ≤ turnCost ms := by
  apply List.sum_nonneg
  intro x hx
  obtain ⟨m, -, rfl⟩ := List.mem_map.1 hx
  cases m with
  | turn a₁ a₂ s₁ s₂ k => exact sq_nonneg _
  | shear g => exact le_rfl

theorem shearCost_nonneg (ms : List Move) : 0 ≤ shearCost ms := by
  apply List.sum_nonneg
  intro x hx
  obtain ⟨m, -, rfl⟩ := List.mem_map.1 hx
  cases m with
  | turn a₁ a₂ s₁ s₂ k => exact le_rfl
  | shear g => exact ENNReal.toReal_nonneg

/-! ### An elementary inequality -/

/-- For `a ≥ 1`, `s ≥ 0` and `K ≥ 0`, `a log (1 + K s/a) ≤ s + (a + s) log (1 + K)`. -/
theorem mul_log_le {a s K : ℝ} (ha : 1 ≤ a) (hs : 0 ≤ s) (hK : 0 ≤ K) :
    a * Real.log (1 + K * s / a) ≤ s + (a + s) * Real.log (1 + K) := by
  have ha0 : 0 < a := by linarith
  have hlK : 0 ≤ Real.log (1 + K) := Real.log_nonneg (by linarith)
  have hpos : 0 < 1 + K * s / a := by positivity
  rcases le_or_gt s a with hsa | hsa
  · have h1 : K * s / a ≤ K := by
      rw [div_le_iff₀ ha0]
      exact mul_le_mul_of_nonneg_left hsa hK
    have h2 : Real.log (1 + K * s / a) ≤ Real.log (1 + K) := Real.log_le_log hpos (by linarith)
    nlinarith
  · have hq : 1 ≤ s / a := by rw [le_div_iff₀ ha0]; linarith
    have h1 : 1 + K * s / a ≤ (1 + K) * (s / a) := by
      rw [add_mul, one_mul, mul_div_assoc]
      linarith
    have h2 : Real.log (1 + K * s / a) ≤ Real.log (1 + K) + Real.log (s / a) := by
      rw [← Real.log_mul (by linarith) (by positivity)]
      exact Real.log_le_log hpos h1
    have h3 : Real.log (s / a) ≤ s / a - 1 := Real.log_le_sub_one_of_pos (by positivity)
    have h4 : a * (s / a - 1) = s - a := by field_simp
    nlinarith

/-- The second inequality of Theorem 1 follows from the first. -/
theorem second_of_first {κ ε ρ σ : ℝ} (hκ0 : 0 < κ) (hκ : κ < 1/2) (hε0 : 0 < ε)
    (hεsq : ε < (κ/16)^2) (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ)
    (h1 : κ/8 * Real.log (κ/(16*ε)) ≤ 10 * ρ + 2 * (1 + ρ) *
      (1 + Real.log (1 + 4 * (1 + 3 * Real.log (1/ε)) * σ / (1 + ρ)))) :
    κ * Real.log (1/ε) / (32 * (6 + Real.log (1 + 32 * Real.log (1/ε)))) - 1 ≤ ρ + σ := by
  set L := Real.log (1/ε) with hL
  have hε1 : ε < 1/1024 := by nlinarith
  have h1024 : (1024:ℝ) < 1/ε := (lt_one_div (by norm_num) hε0).2 hε1
  have hL1 : 1 < L := by
    rw [hL, Real.lt_log_iff_exp_lt (by positivity)]
    linarith [Real.exp_one_lt_d9]
  have hK : 0 ≤ 4 * (1 + 3 * L) := by linarith
  have hml := mul_log_le (a := 1 + ρ) (s := σ) (K := 4 * (1 + 3 * L)) (by linarith) hσ hK
  have hlog32 : Real.log (1 + 4 * (1 + 3 * L)) ≤ Real.log (1 + 32 * L) :=
    Real.log_le_log (by linarith) (by linarith)
  have hR : 10 * ρ + 2 * (1 + ρ) * (1 + Real.log (1 + 4 * (1 + 3 * L) * σ / (1 + ρ))) ≤
      (1 + ρ + σ) * (12 + 2 * Real.log (1 + 32 * L)) := by
    have : (1 + ρ + σ) * Real.log (1 + 4 * (1 + 3 * L)) ≤
        (1 + ρ + σ) * Real.log (1 + 32 * L) :=
      mul_le_mul_of_nonneg_left hlog32 (by linarith)
    nlinarith
  have hlogk : L / 2 < Real.log (κ/(16*ε)) := by
    have hk : 0 < κ/16 := by positivity
    have e1 : Real.log (κ/(16*ε)) = Real.log (κ/16) + L := by
      rw [hL, ← Real.log_mul hk.ne' (by positivity), div_mul_div_comm, mul_one]
    have e2 : Real.log ε = -L := by rw [hL, one_div, Real.log_inv, neg_neg]
    have e3 := Real.log_lt_log hε0 hεsq
    rw [Real.log_pow] at e3
    push_cast at e3
    linarith
  have hD : 0 < 6 + Real.log (1 + 32 * L) := by
    have := Real.log_nonneg (show (1:ℝ) ≤ 1 + 32 * L by linarith)
    linarith
  rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
  have : κ / 8 * (L / 2) < κ/8 * Real.log (κ/(16*ε)) :=
    mul_lt_mul_of_pos_left hlogk (by positivity)
  nlinarith

end TheoremOne
end Bressan.Turns
