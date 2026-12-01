import Superexponential.Ambrosio.FlowOfField
import Superexponential.Ambrosio.Assembly

/-!
# The time-one map of a flow descends to the torus

`flowsDescend : FlowsDescend`. A measure-preserving, `ℤ²`-equivariant map `F` of the plane
descends to a measure-preserving map of the torus. The area statement uses that `ℤ²` acts on the
plane with the unit cell as a fundamental domain, and that the preimage of a fundamental domain
under an equivariant, measure-preserving map is again one
(`MeasureTheory.IsAddFundamentalDomain.preimage_of_equiv`, `measure_set_eq`).
-/

noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace Superexponential.Ambrosio.Descend

open Superexponential.Smoothing

/-- The standard basis of the plane. -/
def stdBasis : Module.Basis (Fin 2) ℝ Plane := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis

theorem fundamentalDomain_eq : ZSpan.fundamentalDomain stdBasis = unitCell := by
  ext p
  simp [ZSpan.mem_fundamentalDomain, unitCell, stdBasis]

theorem isFundamentalDomain_unitCell :
    IsAddFundamentalDomain (Submodule.span ℤ (range stdBasis)).toAddSubgroup unitCell volume := by
  have := ZSpan.isAddFundamentalDomain' stdBasis (volume : Measure Plane)
  rwa [fundamentalDomain_eq] at this

instance : Countable (Submodule.span ℤ (range stdBasis)).toAddSubgroup :=
  inferInstanceAs (Countable (Submodule.span ℤ (range stdBasis)))

theorem exists_lattice_of_mem_span (g : (Submodule.span ℤ (range stdBasis)).toAddSubgroup) :
    ∃ k : Fin 2 → ℤ, (g : Plane) = lattice k := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 g.2
  refine ⟨c, ?_⟩
  rw [← hc]
  ext i
  fin_cases i <;> simp [lattice, stdBasis]

/-- A measurable `ℤ²`-periodic set has the same area in the unit cell and in the preimage of the
unit cell under an equivariant measure-preserving map `F`; hence the preimage of the set under
`F` has the same area in the unit cell. -/
theorem volume_preimage_inter_cell {F : Plane → Plane} (hF : MeasurePreserving F volume volume)
    (heq : ∀ p k, F (p + lattice k) = F p + lattice k) {A : Set Plane} (hA : MeasurableSet A)
    (hper : ∀ p k, p + lattice k ∈ A ↔ p ∈ A) :
    volume (F ⁻¹' A ∩ unitCell) = volume (A ∩ unitCell) := by
  have hD : IsAddFundamentalDomain (Submodule.span ℤ (range stdBasis)).toAddSubgroup (F ⁻¹' unitCell) volume :=
    isFundamentalDomain_unitCell.preimage_of_equiv (e := id) hF.quasiMeasurePreserving
      Function.bijective_id fun g x => by
        obtain ⟨k, hk⟩ := exists_lattice_of_mem_span g
        change F ((g : Plane) + x) = (g : Plane) + F x
        rw [hk, add_comm, heq, add_comm]
  have hA' : MeasurableSet (F ⁻¹' A) := hF.measurable hA
  have key := isFundamentalDomain_unitCell.measure_set_eq hD hA' (A := F ⁻¹' A) (by
    intro g
    obtain ⟨k, hk⟩ := exists_lattice_of_mem_span g
    ext x
    change F ((g : Plane) + x) ∈ A ↔ F x ∈ A
    rw [hk, add_comm, heq, hper])
  rw [key, ← preimage_inter]
  exact hF.measure_preimage (hA.inter Smoothing.TorusArea.unitCell_measurable).nullMeasurableSet

/-! ### The torus map -/

theorem project_add_lattice (p : Plane) (k : Fin 2 → ℤ) : project (p + lattice k) = project p := by
  have coord (x : ℝ) (n : ℤ) : ((x + (n : ℝ) : ℝ) : UnitAddCircle) = (x : UnitAddCircle) := by
    rw [AddCircle.coe_add]
    have eq : ((n : ℝ) : UnitAddCircle) = 0 := (AddCircle.coe_eq_zero_iff 1).mpr ⟨n, by simp⟩
    rw [eq, add_zero]
  exact Prod.ext (coord _ _) (coord _ _)

theorem exists_lattice_of_project_eq {p q : Plane} (h : project p = project q) :
    ∃ k : Fin 2 → ℤ, p = q + lattice k := by
  have eq (i : Fin 2) : ((p i : ℝ) : UnitAddCircle) = (q i : ℝ) := by
    fin_cases i
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
  have witness (i : Fin 2) : ∃ n : ℤ, p i = q i + (n : ℝ) := by
    have hz : ((p i - q i : ℝ) : UnitAddCircle) = 0 := by rw [AddCircle.coe_sub, eq i, sub_self]
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff 1).mp hz
    have nn : (n : ℝ) = p i - q i := by simpa using hn
    exact ⟨n, by linarith⟩
  choose k hk using witness
  exact ⟨k, by ext i; exact hk i⟩

/-- A point of the unit cell over each point of the torus. -/
def lift (z : TwoTorus) : Plane :=
  Smoothing.Shear.coords.symm
    ((AddCircle.measurableEquivIco 1 0 z.1 : ℝ), (AddCircle.measurableEquivIco 1 0 z.2 : ℝ))

theorem lift_measurable : Measurable lift :=
  Smoothing.Shear.coords.symm.measurable.comp
    ((measurable_subtype_coe.comp ((AddCircle.measurableEquivIco 1 0).measurable.comp
      measurable_fst)).prodMk
    (measurable_subtype_coe.comp ((AddCircle.measurableEquivIco 1 0).measurable.comp
      measurable_snd)))

theorem project_lift (z : TwoTorus) : project (lift z) = z := by
  have h0 : (lift z) 0 = (AddCircle.measurableEquivIco 1 0 z.1 : ℝ) := rfl
  have h1 : (lift z) 1 = (AddCircle.measurableEquivIco 1 0 z.2 : ℝ) := rfl
  ext1
  · change (((lift z) 0 : ℝ) : UnitAddCircle) = z.1
    rw [h0]; exact AddCircle.coe_equivIco
  · change (((lift z) 1 : ℝ) : UnitAddCircle) = z.2
    rw [h1]; exact AddCircle.coe_equivIco

/-- An equivariant map of the plane maps equivalent points to equivalent points. -/
theorem project_map_eq {H : Plane → Plane} (heq : ∀ p k, H (p + lattice k) = H p + lattice k)
    {p q : Plane} (h : project p = project q) : project (H p) = project (H q) := by
  obtain ⟨k, hk⟩ := exists_lattice_of_project_eq h
  rw [hk, heq, project_add_lattice]

/-- The torus map induced by an equivariant map of the plane. -/
def quotientMap (H : Plane → Plane) (z : TwoTorus) : TwoTorus := project (H (lift z))

theorem quotientMap_project {H : Plane → Plane} (heq : ∀ p k, H (p + lattice k) = H p + lattice k)
    (p : Plane) : quotientMap H (project p) = project (H p) :=
  project_map_eq heq (project_lift _)

theorem quotientMap_measurable {H : Plane → Plane} (hH : Measurable H) :
    Measurable (quotientMap H) :=
  Smoothing.TorusArea.project_measurable.comp (hH.comp lift_measurable)

/-- A measure-preserving equivariant bijection of the plane descends to a measure-preserving
equivalence of the torus. -/
theorem exists_descent {F G : Plane → Plane} (hF : MeasurePreserving F volume volume)
    (hG : Measurable G) (hGF : ∀ p, G (F p) = p) (hFG : ∀ p, F (G p) = p)
    (hFeq : ∀ p k, F (p + lattice k) = F p + lattice k)
    (hGeq : ∀ p k, G (p + lattice k) = G p + lattice k) :
    ∃ Φ : TwoTorus ≃ᵐ TwoTorus, MeasurePreserving Φ volume volume ∧
      ∀ p, project (F p) = Φ (project p) := by
  let Φ : TwoTorus ≃ᵐ TwoTorus :=
    { toFun := quotientMap F
      invFun := quotientMap G
      left_inv := fun z => by
        rw [← project_lift z]
        rw [quotientMap_project hFeq, quotientMap_project hGeq, hGF]
      right_inv := fun z => by
        rw [← project_lift z]
        rw [quotientMap_project hGeq, quotientMap_project hFeq, hFG]
      measurable_toFun := quotientMap_measurable hF.measurable
      measurable_invFun := quotientMap_measurable hG }
  refine ⟨Φ, ⟨Φ.measurable, Measure.ext fun T hT => ?_⟩, fun p => (quotientMap_project hFeq p).symm⟩
  rw [Measure.map_apply Φ.measurable hT]
  have hA : MeasurableSet (project ⁻¹' T) := Smoothing.TorusArea.project_measurable hT
  have step := volume_preimage_inter_cell hF hFeq hA (fun p k => by
    simp only [mem_preimage, project_add_lattice])
  have e : project ⁻¹' (Φ ⁻¹' T) = F ⁻¹' (project ⁻¹' T) := by
    ext p
    change Φ (project p) ∈ T ↔ project (F p) ∈ T
    rw [show Φ (project p) = project (F p) from quotientMap_project hFeq p]
  have c1 : volume (project ⁻¹' (Φ ⁻¹' T) ∩ unitCell) = volume (Φ ⁻¹' T) :=
    Smoothing.TorusArea.cell_volume (Φ.measurable hT)
  have c2 : volume (project ⁻¹' T ∩ unitCell) = volume T := Smoothing.TorusArea.cell_volume hT
  rw [← c1, e, step, c2]

end Superexponential.Ambrosio.Descend

namespace Superexponential.Ambrosio

open ODE

/-- **Flows descend** (`FlowsDescend`): the time-one map of a flow of a smooth periodic
divergence-free field descends to a measure-preserving bijection of the torus. -/
theorem flowsDescend : FlowsDescend := by
  intro w hw hper hdiv φ hφ
  obtain ⟨φ', hφs, hφ0, hφd⟩ := smoothFlows w hw hper
  obtain ⟨-, K, hK⟩ := bounded_lipschitz_of_periodic hw hper
  have hφ' : IsGlobalFlow w φ' := ⟨hφ0, hφd⟩
  have hone : ∀ p, φ 1 p = φ' 1 p := fun p =>
    traj_eqOn_Icc hK (hφ.2 p) (fun t _ => (hφd t p).hasDerivWithinAt) (by rw [hφ.1, hφ0])
      ⟨zero_le_one, le_rfl⟩
  have hφt : ∀ s, ContDiff ℝ ∞ (φ' s) := fun s =>
    hφs.comp (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ (fun p : Plane => (s, p)))
  have hdet : ∀ s p, (fderiv ℝ (φ' s) p).toLinearMap.det = 1 := fun s p =>
    flow_det_eq_one hφs hw hφd hφ0 hdiv s p
  have hF : MeasurePreserving (φ' 1) volume volume :=
    measurePreserving_of_det ((hφt 1).differentiable (by simp)) (flow_bijective hK hφ' 1)
      (hdet 1)
  obtain ⟨Φ, hΦ, hc⟩ := Descend.exists_descent (F := φ' 1) (G := φ' (-1)) hF
    ((hφt (-1)).continuous.measurable)
    (fun p => by rw [flow_comp hK hφ', neg_add_cancel, hφ0])
    (fun p => by rw [flow_comp hK hφ', add_neg_cancel, hφ0])
    (fun p k => flow_equivariant hK hper hφ' 1 p k)
    (fun p k => flow_equivariant hK hper hφ' (-1) p k)
  exact ⟨Φ, hΦ, fun p => by rw [hone]; exact hc p⟩

end Superexponential.Ambrosio
