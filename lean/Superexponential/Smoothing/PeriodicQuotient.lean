import Superexponential.Smoothing.PeriodicFlow
import Superexponential.Smoothing.RepairDescent
import Superexponential.Smoothing.ShearFlow

/-! Descent of the repeated local flow using the same representatives as the finite map.

Adapted from `lean/Bressan/PeriodicQuotient.lean`,
in the formalization of the earlier papers in this repository.
-/
noncomputable section
open Set MeasureTheory
namespace Superexponential.Smoothing.Periodization
open Superexponential.Smoothing.Repair

theorem project_lattice (q : Plane) (k : Fin 2 → ℤ) : project (q + lattice k) = project q := by
  have coord (x : ℝ) (n : ℤ) : ((x+(n:ℝ):ℝ) : UnitAddCircle) = (x : UnitAddCircle) := by
    rw [AddCircle.coe_add]
    have eq : ((n:ℝ) : UnitAddCircle) = 0 := (AddCircle.coe_eq_zero_iff 1).mpr ⟨n,by simp⟩
    rw [eq,add_zero]
  exact Prod.ext (coord _ _) (coord _ _)

theorem lattice_of_project_eq {p q : Plane} (h : project p = project q) :
    ∃ k : Fin 2 → ℤ, p = q+lattice k := by
  have eq (i : Fin 2) : ((p i : ℝ) : UnitAddCircle) = (q i : ℝ) := by
    fin_cases i
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
  have witness (i : Fin 2) : ∃ n : ℤ, p i = q i+(n:ℝ) := by
    have hz : ((p i-q i:ℝ) : UnitAddCircle) = 0 := by rw [AddCircle.coe_sub,eq i,sub_self]
    obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff 1).mp hz
    have nn : (n:ℝ)=p i-q i := by simpa using hn
    exact ⟨n,by linarith⟩
  choose k hk using witness
  exact ⟨k,by ext i; exact hk i⟩

theorem motion_on_closed_cell (X : LocalFlow) (t : ℝ) {q : Plane}
    (mem : ∀ i, q i ∈ Icc (0:ℝ) 1) : motion X.F t q = X.F t q := by
  by_cases inside : q ∈ unitCell
  · simp [motion,extend,frac_id inside,displacement]
  · obtain ⟨i,hi⟩ : ∃ i : Fin 2, q i = 1 := by
      by_contra! h
      exact inside (fun i => ⟨(mem i).1,lt_of_le_of_ne (mem i).2 (h i)⟩)
    have hq : X.F t q = q := sub_eq_zero.mp (X.motionSupport t q i (by rw [hi]; exact fun h => X.interior.not_ge h.2))
    have hfrac : X.F t (frac q) = frac q := sub_eq_zero.mp (X.motionSupport t (frac q) i (by
      rw [frac_apply,hi,Int.fract_one]; exact fun h => X.positive.not_ge h.1))
    simp [motion,extend,displacement,hq,hfrac]

theorem project_motion (X : LocalFlow) (t : ℝ) (p : Plane) :
    project (X.periodicFlow.trajectory t p) =
      wrap (Shear.coords (X.F t (Shear.coords.symm (representative (project p))))) := by
  let q := Shear.coords.symm (representative (project p))
  have proj (z : Plane) : project z = wrap (Shear.coords z) := rfl
  have eq : project p = project q := by
    rw [proj q,show Shear.coords q = representative (project p) from Shear.coords.apply_symm_apply _,wrap_representative]
  obtain ⟨k,hk⟩ := lattice_of_project_eq eq
  have closed : ∀ i, q i ∈ Icc (0:ℝ) 1 := by
    intro i
    have hm := representative_mem (project p)
    have hq := Shear.coords.apply_symm_apply (representative (project p))
    change (q 0,q 1) = _ at hq
    have h0 : q 0 = (representative (project p)).1 := congrArg Prod.fst hq
    have h1 : q 1 = (representative (project p)).2 := congrArg Prod.snd hq
    have box : (representative (project p)).1 ∈ Ioc (0:ℝ) 1 ∧
        (representative (project p)).2 ∈ Ioc (0:ℝ) 1 := by simpa [unitRoot,SquareCell.region] using hm
    fin_cases i
    · change q 0 ∈ Icc (0:ℝ) 1; rw [h0]; exact ⟨box.1.1.le,box.1.2⟩
    · change q 1 ∈ Icc (0:ℝ) 1; rw [h1]; exact ⟨box.2.1.le,box.2.2⟩
  change project (motion X.F t p) = project (X.F t q)
  conv_lhs => rw [hk,motion_equivariant,project_lattice]
  rw [motion_on_closed_cell X t closed]

end Superexponential.Smoothing.Periodization
