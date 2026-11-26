import Bressan.SpeedFlows
import Bressan.TorusArea
import Bressan.PeriodicQuotient

/-! # Running a flow at a smaller spatial scale

Section 2, Step 3 of the paper on Conjecture 2. For a positive integer `N` the field
`v_N(t,z) = v(t,Nz)/N` has the flow `z ↦ X_t(Nz)/N`, which projects to the flow of `v` under the map
`z ↦ Nz` of the torus. The cost is unchanged, the speed is divided by `N`, and stripes of period `d`
become stripes of period `d/N`. -/
noncomputable section
open Set MeasureTheory
open scoped symmDiff ContDiff
namespace Bressan.Speed
open Bressan.Repair Bressan.Chord

namespace Rescale

/-! ### Lifting points of the torus and descending maps of the plane -/

/-- A point of the plane over a point of the torus. -/
def lift (x : Torus) : Plane := Shear.coords.symm (representative x)

theorem project_lift (x : Torus) : project (lift x) = x := by
  change wrap (Shear.coords (Shear.coords.symm (representative x))) = x
  rw [MeasurableEquiv.apply_symm_apply, wrap_representative]

theorem lift_measurable : Measurable lift :=
  Shear.coords.symm.measurable.comp representative_measurable

theorem project_surjective : Function.Surjective project :=
  fun x => ⟨lift x, project_lift x⟩

/-- A map of the plane that commutes with the integer translations respects the projection. -/
theorem project_equivariant {F : Plane → Plane} (hF : ∀ p k, F (p + lattice k) = F p + lattice k)
    {p q : Plane} (h : project p = project q) : project (F p) = project (F q) := by
  obtain ⟨k, rfl⟩ := Periodization.lattice_of_project_eq h
  rw [hF, Periodization.project_lattice]

theorem symm_equivariant (Φ : Plane ≃ᵐ Plane) (hΦ : ∀ p k, Φ (p + lattice k) = Φ p + lattice k)
    (p : Plane) (k : Fin 2 → ℤ) : Φ.symm (p + lattice k) = Φ.symm p + lattice k := by
  apply Φ.injective
  rw [hΦ, Φ.apply_symm_apply, Φ.apply_symm_apply]

/-- The measurable bijection of the torus induced by a measurable bijection of the plane that
commutes with the integer translations. -/
def descend (Φ : Plane ≃ᵐ Plane) (hΦ : ∀ p k, Φ (p + lattice k) = Φ p + lattice k) :
    Torus ≃ᵐ Torus where
  toFun x := project (Φ (lift x))
  invFun x := project (Φ.symm (lift x))
  left_inv x := by
    change project (Φ.symm (lift (project (Φ (lift x))))) = x
    rw [project_equivariant (symm_equivariant Φ hΦ) (project_lift _), Φ.symm_apply_apply,
      project_lift]
  right_inv x := by
    change project (Φ (lift (project (Φ.symm (lift x))))) = x
    rw [project_equivariant hΦ (project_lift _), Φ.apply_symm_apply, project_lift]
  measurable_toFun := TorusArea.project_measurable.comp (Φ.measurable.comp lift_measurable)
  measurable_invFun := TorusArea.project_measurable.comp (Φ.symm.measurable.comp lift_measurable)

theorem descend_project (Φ : Plane ≃ᵐ Plane) (hΦ : ∀ p k, Φ (p + lattice k) = Φ p + lattice k)
    (p : Plane) : descend Φ hΦ (project p) = project (Φ p) :=
  project_equivariant hΦ (project_lift _)

/-- A measure-preserving map of the plane that commutes with the integer translations does not
change the area in the unit cell of a periodic measurable set. -/
theorem cell_invariant {F : Plane → Plane} (hF : MeasurePreserving F volume volume)
    (hequiv : ∀ p k, F (p + lattice k) = F p + lattice k) {P : Set Plane} (hP : MeasurableSet P)
    (hper : ∀ p k, p + lattice k ∈ P ↔ p ∈ P) :
    volume (F ⁻¹' P ∩ unitCell) = volume (P ∩ unitCell) := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let G := (Submodule.span ℤ (range b)).toAddSubgroup
  have hfd : IsAddFundamentalDomain G unitCell volume := by
    have h := ZSpan.isAddFundamentalDomain' b volume
    have eq : ZSpan.fundamentalDomain b = unitCell := by
      ext p
      simp [ZSpan.fundamentalDomain, unitCell, b]
    rwa [eq] at h
  have mem (g : G) : ∃ k, (g : Plane) = lattice k := by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp g.2
    refine ⟨c, ?_⟩
    rw [← hc]
    ext i
    fin_cases i <;> simp [b, lattice, Fin.sum_univ_two]
  haveI : Countable G := by
    choose k hk using mem
    exact Function.Injective.countable (f := k) (fun g h e => Subtype.ext (by rw [hk g, hk h, e]))
  have hfd' : IsAddFundamentalDomain G (F ⁻¹' unitCell) volume := by
    refine hfd.preimage_of_equiv hF.quasiMeasurePreserving (e := id) Function.bijective_id ?_
    intro g x
    obtain ⟨k, hk⟩ := mem g
    change F ((g : Plane) + x) = (g : Plane) + F x
    rw [hk, add_comm, hequiv, add_comm]
  have inv : ∀ g : G, (fun x => g +ᵥ x) ⁻¹' (F ⁻¹' P) = F ⁻¹' P := by
    intro g
    obtain ⟨k, hk⟩ := mem g
    ext x
    change F ((g : Plane) + x) ∈ P ↔ F x ∈ P
    rw [hk, add_comm, hequiv, hper]
  calc volume (F ⁻¹' P ∩ unitCell) = volume (F ⁻¹' P ∩ F ⁻¹' unitCell) :=
        (hfd'.measure_set_eq hfd (hF.measurable hP) inv).symm
    _ = volume (P ∩ unitCell) :=
        hF.measure_preimage (hP.inter TorusArea.unitCell_measurable).nullMeasurableSet

theorem descend_preserving (Φ : Plane ≃ᵐ Plane) (hΦ : ∀ p k, Φ (p + lattice k) = Φ p + lattice k)
    (hm : MeasurePreserving Φ volume volume) : MeasurePreserving (descend Φ hΦ) volume volume := by
  refine ⟨(descend Φ hΦ).measurable, Measure.ext fun T hT => ?_⟩
  have hT' := (descend Φ hΦ).measurable hT
  rw [Measure.map_apply (descend Φ hΦ).measurable hT, ← TorusArea.cell_volume hT',
    ← TorusArea.cell_volume hT]
  have pre : project ⁻¹' (descend Φ hΦ ⁻¹' T) = Φ ⁻¹' (project ⁻¹' T) := by
    ext p
    change descend Φ hΦ (project p) ∈ T ↔ project (Φ p) ∈ T
    rw [descend_project]
  rw [pre]
  refine cell_invariant hm hΦ (TorusArea.project_measurable hT) (fun p k => ?_)
  change project (p + lattice k) ∈ T ↔ project p ∈ T
  rw [Periodization.project_lattice]

/-- A continuous bijection of the plane is a measurable bijection. -/
def planeEquiv {f : Plane → Plane} (hc : Continuous f) (hb : Function.Bijective f) :
    Plane ≃ᵐ Plane where
  toEquiv := Equiv.ofBijective f hb
  measurable_toFun := hc.measurable
  measurable_invFun := by
    intro s hs
    rw [← Equiv.image_eq_preimage_symm]
    exact (hc.measurableEmbedding hb.1).measurableSet_image' hs

/-! ### Multiplication by `N` on the torus -/

/-- Multiplication by `N` on the torus. -/
def mulN (N : ℕ) : Torus → Torus :=
  Prod.map (fun y : UnitAddCircle => N • y) (fun y : UnitAddCircle => N • y)

theorem nsmul_preserving {N : ℕ} (hN : 0 < N) :
    MeasurePreserving (fun y : UnitAddCircle => N • y) volume volume := by
  rcases Nat.lt_or_ge 1 N with h | h
  · exact (AddCircle.ergodic_nsmul h).toMeasurePreserving
  · obtain rfl : N = 1 := by omega
    simp only [one_nsmul]
    exact MeasurePreserving.id volume

theorem mulN_preserving {N : ℕ} (hN : 0 < N) : MeasurePreserving (mulN N) volume volume :=
  (nsmul_preserving hN).prod (nsmul_preserving hN)

theorem project_smul (N : ℕ) (p : Plane) : project ((N:ℝ) • p) = mulN N (project p) := by
  have coord (x : ℝ) : (((N:ℝ) * x : ℝ) : UnitAddCircle) = N • (x : UnitAddCircle) := by
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
  exact Prod.ext (coord (p 0)) (coord (p 1))

theorem mulN_preimage_stripes {N d : ℕ} (hN : 0 < N) (hd : 0 < d) :
    mulN N ⁻¹' quotientStripes (1/(d:ℝ)) = quotientStripes (1/((N:ℝ)*d)) := by
  have hNd : 0 < N * d := Nat.mul_pos hN hd
  apply (preimage_injective.mpr project_surjective)
  have e := project_quotientStripes hNd
  push_cast at e
  rw [e, ← preimage_comp]
  have comp : mulN N ∘ project = project ∘ (fun p : Plane => (N:ℝ) • p) := by
    funext p
    exact (project_smul N p).symm
  rw [comp, preimage_comp, project_quotientStripes hd]
  ext p
  change Bands.stripe ((1/(d:ℝ))/2) (((N:ℝ) • p) 1) ↔ Bands.stripe ((1/((N:ℝ)*d))/2) (p 1)
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  have hdr : (0:ℝ) < d := by exact_mod_cast hd
  unfold Bands.stripe
  rw [show ((N:ℝ) • p) 1 / ((1/(d:ℝ))/2) = p 1 / ((1/((N:ℝ)*d))/2) by
    rw [PiLp.smul_apply, smul_eq_mul]
    field_simp]

/-! ### The rescaled flow -/

theorem smul_lattice (c : ℕ) (k : Fin 2 → ℤ) :
    (c:ℝ) • lattice k = lattice (fun i => (c:ℤ) * k i) := by
  ext i
  simp [lattice]

theorem inv_smul_lattice {c : ℕ} (hc : 0 < c) (k : Fin 2 → ℤ) :
    (c:ℝ)⁻¹ • lattice (fun i => (c:ℤ) * k i) = lattice k := by
  rw [← smul_lattice, inv_smul_smul₀ (by exact_mod_cast hc.ne')]

theorem fderiv_scaled {f : Plane → Plane} (hf : Differentiable ℝ f) {c : ℝ} (hc : c ≠ 0)
    (p : Plane) : fderiv ℝ (fun q => c⁻¹ • f (c • q)) p = fderiv ℝ f (c • p) := by
  have h1 : HasFDerivAt (fun q : Plane => c • q) (c • ContinuousLinearMap.id ℝ Plane) p :=
    (hasFDerivAt_id p).const_smul c
  have h2 : HasFDerivAt (fun q => c⁻¹ • f (c • q))
      (c⁻¹ • (fderiv ℝ f (c • p)).comp (c • ContinuousLinearMap.id ℝ Plane)) p :=
    ((hf (c • p)).hasFDerivAt.comp p h1).const_smul c⁻¹
  rw [h2.fderiv]
  refine ContinuousLinearMap.ext fun u => ?_
  simp [smul_smul, inv_mul_cancel₀ hc]

theorem scaled_preserving {f : Plane → Plane} (hf : MeasurePreserving f volume volume) {c : ℝ}
    (hc : c ≠ 0) : MeasurePreserving (fun q => c⁻¹ • f (c • q)) volume volume := by
  have hs (r : ℝ) (hr : r ≠ 0) : MeasurePreserving (fun q : Plane => r • q) volume
      (ENNReal.ofReal |(r ^ Module.finrank ℝ Plane)⁻¹| • volume) :=
    ⟨(continuous_const_smul r).measurable, Measure.map_addHaar_smul volume hr⟩
  let a := ENNReal.ofReal |(c ^ Module.finrank ℝ Plane)⁻¹|
  have h := ((hs c⁻¹ (inv_ne_zero hc)).smul_measure a).comp ((hf.smul_measure a).comp (hs c hc))
  rwa [smul_smul, ← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul, inv_pow, inv_inv,
    inv_mul_cancel₀ (pow_ne_zero _ hc), abs_one, ENNReal.ofReal_one, one_smul] at h

variable (X : IncompressibleFlow) {N : ℕ} (hN : 0 < N)

/-- The velocity `v(t,Nz)/N`. -/
def velocity (N : ℕ) (t : ℝ) (p : Plane) : Plane := (N:ℝ)⁻¹ • X.velocity t ((N:ℝ) • p)

/-- The trajectories `X_t(Nz)/N`. -/
def trajectory (N : ℕ) (t : ℝ) (p : Plane) : Plane := (N:ℝ)⁻¹ • X.trajectory t ((N:ℝ) • p)

include hN in
theorem trajectory_equivariant (t : ℝ) (p : Plane) (k : Fin 2 → ℤ) :
    trajectory X N t (p + lattice k) = trajectory X N t p + lattice k := by
  unfold trajectory
  rw [smul_add, smul_lattice, X.equivariant, smul_add, inv_smul_lattice hN]

theorem smooth_at_time (t : ℝ) : ContDiff ℝ ∞ (X.trajectory t) :=
  X.smoothTrajectory.comp (contDiff_const.prodMk contDiff_id :
    ContDiff ℝ ∞ (fun p : Plane => (t,p)))

theorem velocity_at_time (t : ℝ) : ContDiff ℝ ∞ (X.velocity t) :=
  X.smoothVelocity.comp (contDiff_const.prodMk contDiff_id :
    ContDiff ℝ ∞ (fun p : Plane => (t,p)))

/-- The flow `X_t(Nz)/N` of the field `v(t,Nz)/N`. -/
def flow : IncompressibleFlow where
  velocity := velocity X N
  trajectory := trajectory X N
  smoothVelocity := by
    have h : ContDiff ℝ ∞ (fun q : ℝ × Plane => (N:ℝ)⁻¹ • X.velocity q.1 ((N:ℝ) • q.2)) :=
      (X.smoothVelocity.comp
        (contDiff_fst.prodMk (contDiff_snd.const_smul (N:ℝ)))).const_smul (N:ℝ)⁻¹
    exact h
  smoothTrajectory := by
    have h : ContDiff ℝ ∞ (fun q : ℝ × Plane => (N:ℝ)⁻¹ • X.trajectory q.1 ((N:ℝ) • q.2)) :=
      (X.smoothTrajectory.comp
        (contDiff_fst.prodMk (contDiff_snd.const_smul (N:ℝ)))).const_smul (N:ℝ)⁻¹
    exact h
  periodic := by
    intro t p k
    unfold velocity
    rw [smul_add, smul_lattice, X.periodic]
  equivariant := trajectory_equivariant X hN
  initial := by
    funext p
    unfold trajectory
    rw [X.initial, id, inv_smul_smul₀ (by exact_mod_cast hN.ne'), id]
  solves := by
    intro t ht p
    have h := (X.solves t ht ((N:ℝ) • p)).const_smul (N:ℝ)⁻¹
    unfold velocity trajectory
    rwa [smul_inv_smul₀ (by exact_mod_cast hN.ne')]
  jacobian := by
    intro t ht p
    unfold trajectory
    rw [fderiv_scaled ((smooth_at_time X t).differentiable (by simp))
      (by exact_mod_cast hN.ne')]
    exact X.jacobian t ht _
  preservesArea := fun t ht =>
    scaled_preserving (X.preservesArea t ht) (by exact_mod_cast hN.ne')

/-- The time-one map of a realized flow is a bijection of the plane. -/
theorem trajectory_bijective (R : Realized) : Function.Bijective (R.flow.trajectory 1) := by
  constructor
  · intro p q h
    have hp : R.map (project p) = R.map (project q) := by rw [← R.projects, ← R.projects, h]
    obtain ⟨k, hk⟩ := Periodization.lattice_of_project_eq (R.map.injective hp)
    rw [hk, R.flow.equivariant] at h
    have hk0 : lattice k = 0 := by
      have := congrArg (fun z => z - R.flow.trajectory 1 q) h
      simpa using this
    rw [hk, hk0, add_zero]
  · intro w
    obtain ⟨x, hx⟩ := R.map.surjective (project w)
    obtain ⟨p, rfl⟩ := project_surjective x
    obtain ⟨k, hk⟩ := Periodization.lattice_of_project_eq ((R.projects p).trans hx)
    refine ⟨p - lattice k, ?_⟩
    have e := R.flow.equivariant 1 (p - lattice k) k
    rw [sub_add_cancel, hk] at e
    exact (add_right_cancel e).symm

/-- The integral over the unit cell of a periodic continuous function is unchanged by the
substitution `p ↦ N p`. -/
theorem cell_integral_smul {G : Plane → ℝ} (hG : Continuous G)
    (hper : ∀ p k, G (p + lattice k) = G p) {N : ℕ} (hN : 0 < N) :
    ∫ p in unitCell, G ((N:ℝ) • p) = ∫ p in unitCell, G p := by
  let Gbar : Torus → ℝ := fun x => G (lift x)
  have hm : Measurable Gbar := hG.measurable.comp lift_measurable
  have desc (p : Plane) : G p = Gbar (project p) := by
    obtain ⟨k, hk⟩ := Periodization.lattice_of_project_eq (project_lift (project p))
    change G p = G (lift (project p))
    rw [hk, hper]
  have transfer {α : Type} [MeasurableSpace α] {μ : Measure α} {f : α → Torus}
      (hf : MeasurePreserving f μ volume) : ∫ x, Gbar (f x) ∂μ = ∫ y, Gbar y := by
    rw [← hf.map_eq, integral_map hf.measurable.aemeasurable hm.aestronglyMeasurable]
  calc ∫ p in unitCell, G ((N:ℝ) • p) = ∫ p in unitCell, Gbar (mulN N (project p)) := by
        congr 1; funext p; rw [desc, project_smul]
    _ = ∫ y, Gbar y := transfer ((mulN_preserving hN).comp TorusArea.project_preserving)
    _ = ∫ p in unitCell, Gbar (project p) := (transfer TorusArea.project_preserving).symm
    _ = ∫ p in unitCell, G p := by congr 1; funext p; rw [desc]

include hN in
theorem cost_flow : cost (flow X hN) = cost X := by
  unfold cost
  congr 1
  funext t
  have dv := (velocity_at_time X t).differentiable (by simp)
  have fd (p : Plane) : fderiv ℝ ((flow X hN).velocity t) p = fderiv ℝ (X.velocity t) ((N:ℝ) • p) :=
    fderiv_scaled dv (c := (N:ℝ)) (by exact_mod_cast hN.ne') p
  simp_rw [fd]
  refine cell_integral_smul (G := fun q => gradientSize (fderiv ℝ (X.velocity t) q)) ?_ ?_ hN
  · exact Concatenation.gradientSize_cont.comp
      ((velocity_at_time X t).continuous_fderiv (by simp))
  · intro p k
    rw [← fderiv_comp_add_right]
    congr 2
    funext q
    exact X.periodic t q k

include hN in
theorem speed_flow {V : ℝ} (h : SpeedIntegralBound X V) :
    SpeedIntegralBound (flow X hN) (V / N) := by
  obtain ⟨σ, sσ, nσ, bσ, iσ⟩ := h
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  refine ⟨fun t => σ t / N, sσ.div_const _, fun t => div_nonneg (nσ t) hNr.le, ?_, ?_⟩
  · intro t ht p
    change ‖(N:ℝ)⁻¹ • X.velocity t ((N:ℝ) • p)‖ ≤ σ t / N
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hNr.le), inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (bσ t ht _) hNr.le
  · rw [intervalIntegral.integral_div]
    exact div_le_div_of_nonneg_right iσ hNr.le

end Rescale

open Rescale in
/-- The rescaled flow carries `A_{1/N}` to within area `η` of `A_{1/(Nd)}` whenever the original
flow carries `A_1` to within area `η` of `A_{1/d}`. -/
theorem rescale (R : Realized) (N : ℕ) (hN : 0 < N) :
    ∃ S : Realized, cost S.flow = cost R.flow ∧
      (∀ V, SpeedIntegralBound R.flow V → SpeedIntegralBound S.flow (V / N)) ∧
      ∀ d : ℕ, 0 < d →
        volume.real ((S.map '' quotientStripes (1/(N:ℝ))) ∆ quotientStripes (1/((N*d:ℕ):ℝ))) =
          volume.real ((R.map '' quotientStripes 1) ∆ quotientStripes (1/(d:ℝ))) := by
  let X := R.flow
  let Y := flow X hN
  have hNr : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have cont : Continuous (Y.trajectory 1) := (smooth_at_time Y 1).continuous
  have bij : Function.Bijective (Y.trajectory 1) := by
    have hb := trajectory_bijective R
    constructor
    · intro p q h
      have h' := congrArg (fun z => (N:ℝ) • z) h
      simp only [Y, flow, trajectory, smul_inv_smul₀ hNr] at h'
      exact smul_right_injective Plane hNr (hb.1 h')
    · intro w
      obtain ⟨p, hp⟩ := hb.2 ((N:ℝ) • w)
      refine ⟨(N:ℝ)⁻¹ • p, ?_⟩
      change (N:ℝ)⁻¹ • X.trajectory 1 ((N:ℝ) • (N:ℝ)⁻¹ • p) = w
      rw [smul_inv_smul₀ hNr, hp, inv_smul_smul₀ hNr]
  let Φ := planeEquiv cont bij
  have hΦ : ∀ p k, Φ (p + lattice k) = Φ p + lattice k := trajectory_equivariant X hN 1
  let S : Realized :=
    { flow := Y
      map := descend Φ hΦ
      preserving := descend_preserving Φ hΦ (Y.preservesArea 1 (by simp))
      projects := fun p => (descend_project Φ hΦ p).symm }
  refine ⟨S, cost_flow X hN, fun V h => speed_flow X hN h, fun d hd => ?_⟩
  -- Multiplication by `N` intertwines the two maps of the torus.
  have comm (w : Torus) : mulN N (S.map w) = R.map (mulN N w) := by
    obtain ⟨p, rfl⟩ := project_surjective w
    change mulN N (descend Φ hΦ (project p)) = _
    rw [descend_project, ← project_smul, ← project_smul, ← R.projects]
    change project ((N:ℝ) • ((N:ℝ)⁻¹ • X.trajectory 1 ((N:ℝ) • p))) = _
    rw [smul_inv_smul₀ hNr]
  have image (A : Set Torus) : S.map '' (mulN N ⁻¹' A) = mulN N ⁻¹' (R.map '' A) := by
    ext z
    rw [S.map.image_eq_preimage_symm, R.map.image_eq_preimage_symm]
    change mulN N (S.map.symm z) ∈ A ↔ R.map.symm (mulN N z) ∈ A
    have := comm (S.map.symm z)
    rw [S.map.apply_symm_apply] at this
    rw [this, R.map.symm_apply_apply]
  have h1 : quotientStripes (1/(N:ℝ)) = mulN N ⁻¹' quotientStripes 1 := by
    have := mulN_preimage_stripes hN Nat.one_pos
    simp only [Nat.cast_one, div_one, mul_one] at this
    exact this.symm
  have hdN : quotientStripes (1/((N*d:ℕ):ℝ)) = mulN N ⁻¹' quotientStripes (1/(d:ℝ)) := by
    rw [mulN_preimage_stripes hN hd]
    push_cast
    rfl
  rw [h1, hdN, image, ← preimage_symmDiff]
  have hE : MeasurableSet ((R.map '' quotientStripes 1) ∆ quotientStripes (1/(d:ℝ))) :=
    (R.map.measurableSet_image.mpr (measurable_quotientStripes 1)).symmDiff
      (measurable_quotientStripes _)
  exact congrArg ENNReal.toReal ((mulN_preserving hN).measure_preimage hE.nullMeasurableSet)

end Bressan.Speed
