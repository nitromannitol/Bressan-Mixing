import Bressan.TwoDirectionsAreaPlaneDefs
import Bressan.TwoDirectionsAreaCutList

/-! # Factoring a periodic step shear into half-plane shifts

All shifts in one factorization test the same transverse coordinate. Thus their
signed displacements add, and so do the cut weights in a band about that coordinate. -/

noncomputable section
open Set
open scoped Classical
namespace Bressan.TwoDirections
namespace PlaneWord

def applyWord (w : PlaneWord) (z : ℝ × ℝ) := w.foldl (fun x s => s.map x) z

theorem verticalMass_cons (s : HalfPlaneShear) (w : PlaneWord) :
    verticalMass (s::w) = |s.vertJump| + w.verticalMass := by
  simp [verticalMass, Fin.sum_univ_succ]

theorem horizontalMass_cons (s : HalfPlaneShear) (w : PlaneWord) :
    horizontalMass (s::w) = |s.horizJump| + w.horizontalMass := by
  simp [horizontalMass, Fin.sum_univ_succ]

theorem vertBand_cons (s : HalfPlaneShear) (w : PlaneWord) (z : ℝ × ℝ) (d : ℝ) :
    vertBand (s::w) z d = (if |z.1-s.cut| ≤ d then |s.vertJump| else 0) +
      w.vertBand (s.map z) d := by
  simp [vertBand, trajectory, Fin.sum_univ_succ]

theorem horizBand_cons (s : HalfPlaneShear) (w : PlaneWord) (z : ℝ × ℝ) (e : ℝ) :
    horizBand (s::w) z e = (if |z.2-s.cut| ≤ e then |s.horizJump| else 0) +
      w.horizBand (s.map z) e := by
  simp [horizBand, trajectory, Fin.sum_univ_succ]

theorem verticalMass_append (w v : PlaneWord) :
    (w++v).verticalMass = w.verticalMass + v.verticalMass := by
  induction w with
  | nil => change verticalMass v = verticalMass [] + verticalMass v
           rw [show verticalMass [] = 0 by simp [verticalMass], zero_add]
  | cons s w ih => simp only [List.cons_append, verticalMass_cons, ih, add_assoc]

theorem horizontalMass_append (w v : PlaneWord) :
    (w++v).horizontalMass = w.horizontalMass + v.horizontalMass := by
  induction w with
  | nil => change horizontalMass v = horizontalMass [] + horizontalMass v
           rw [show horizontalMass [] = 0 by simp [horizontalMass], zero_add]
  | cons s w ih => simp only [List.cons_append, horizontalMass_cons, ih, add_assoc]

theorem vertBand_append (w v : PlaneWord) (z : ℝ × ℝ) (d : ℝ) :
    (w++v).vertBand z d = w.vertBand z d + v.vertBand (w.applyWord z) d := by
  induction w generalizing z with
  | nil => change vertBand v z d = vertBand [] z d + vertBand v z d
           rw [show vertBand [] z d = 0 by simp [vertBand], zero_add]
  | cons s w ih => simp only [List.cons_append, vertBand_cons, ih, applyWord, List.foldl_cons, add_assoc]

theorem horizBand_append (w v : PlaneWord) (z : ℝ × ℝ) (e : ℝ) :
    (w++v).horizBand z e = w.horizBand z e + v.horizBand (w.applyWord z) e := by
  induction w generalizing z with
  | nil => change horizBand v z e = horizBand [] z e + horizBand v z e
           rw [show horizBand [] z e = 0 by simp [horizBand], zero_add]
  | cons s w ih => simp only [List.cons_append, horizBand_cons, ih, applyWord, List.foldl_cons, add_assoc]

end PlaneWord
namespace StepShear

private def verticalList (cuts : List (ℝ × ℝ)) : PlaneWord :=
  cuts.map (fun a => HalfPlaneShear.vertical a.1 a.2)

private def horizontalList (cuts : List (ℝ × ℝ)) : PlaneWord :=
  cuts.map (fun a => HalfPlaneShear.horizontal a.1 a.2)

private theorem vertical_list_eq (s : List (ℝ × ℝ)) (z : ℝ × ℝ) (d e : ℝ) :
    let w := verticalList s
    w.verticalMass = (s.map fun a => |a.2|).sum ∧ w.horizontalMass = 0 ∧
    w.vertBand z d = (s.map fun a => if |z.1-a.1| ≤ d then |a.2| else 0).sum ∧
    w.horizBand z e = 0 ∧ w.applyWord z =
      (z.1,z.2+(s.map fun a => if a.1 ≤ z.1 then a.2 else 0).sum) := by
  induction s generalizing z with
  | nil => simp [verticalList, PlaneWord.verticalMass, PlaneWord.horizontalMass, PlaneWord.vertBand,
      PlaneWord.horizBand, PlaneWord.applyWord]
  | cons t s ih =>
    dsimp only [verticalList, List.map_cons, List.sum_cons]
    rw [PlaneWord.verticalMass_cons, PlaneWord.horizontalMass_cons, PlaneWord.vertBand_cons,
      PlaneWord.horizBand_cons]
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := ih ((HalfPlaneShear.vertical t.1 t.2).map z)
    dsimp only [verticalList] at h₁ h₂ h₃ h₄ h₅
    simp only [PlaneWord.applyWord, List.foldl_cons] at h₅ ⊢
    rw [h₁,h₂,h₃,h₄,h₅]
    simp [HalfPlaneShear.vertJump, HalfPlaneShear.horizJump, HalfPlaneShear.cut, HalfPlaneShear.map,
      add_assoc]
    exact ⟨rfl, rfl⟩

private theorem horizontal_list_eq (s : List (ℝ × ℝ)) (z : ℝ × ℝ) (d e : ℝ) :
    let w := horizontalList s
    w.verticalMass = 0 ∧ w.horizontalMass = (s.map fun a => |a.2|).sum ∧
    w.vertBand z d = 0 ∧
    w.horizBand z e = (s.map fun a => if |z.2-a.1| ≤ e then |a.2| else 0).sum ∧
    w.applyWord z = (z.1+(s.map fun a => if a.1 ≤ z.2 then a.2 else 0).sum,z.2) := by
  induction s generalizing z with
  | nil => simp [horizontalList, PlaneWord.verticalMass, PlaneWord.horizontalMass, PlaneWord.vertBand,
      PlaneWord.horizBand, PlaneWord.applyWord]
  | cons t s ih =>
    dsimp only [horizontalList, List.map_cons, List.sum_cons]
    rw [PlaneWord.verticalMass_cons, PlaneWord.horizontalMass_cons, PlaneWord.vertBand_cons,
      PlaneWord.horizBand_cons]
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := ih ((HalfPlaneShear.horizontal t.1 t.2).map z)
    dsimp only [horizontalList] at h₁ h₂ h₃ h₄ h₅
    simp only [PlaneWord.applyWord, List.foldl_cons] at h₅ ⊢
    rw [h₁,h₂,h₃,h₄,h₅]
    simp [HalfPlaneShear.vertJump, HalfPlaneShear.horizJump, HalfPlaneShear.cut, HalfPlaneShear.map,
      add_assoc]
    exact ⟨rfl, rfl⟩

/-- The half-plane shifts reproducing the step shear on the chosen integer periods. -/
def factor (l u : ℤ) : StepShear → PlaneWord
  | .vertical f => verticalList (f.liftedCuts l u)
  | .horizontal f => horizontalList (f.liftedCuts l u)

def liftMap : StepShear → ℝ × ℝ → ℝ × ℝ
  | .vertical f, z => (z.1, z.2 + f.value z.1)
  | .horizontal f, z => (z.1 + f.value z.2, z.2)

def baseCost : StepShear → ℝ
  | .vertical f | .horizontal f => |f.base|

theorem factor_costs (s : StepShear) (l u : ℤ) :
    (s.factor l u).verticalMass ≤ ((Finset.Ico l u).card : ℝ) * verticalVariation [s] + s.baseCost ∧
    (s.factor l u).horizontalMass ≤ ((Finset.Ico l u).card : ℝ) * horizontalVariation [s] + s.baseCost := by
  cases s with
  | vertical f =>
    obtain ⟨h₁,h₂,_⟩ := vertical_list_eq (f.liftedCuts l u) 0 0 0
    simp only [factor, h₁, h₂, f.liftedCuts_cost, verticalVariation, horizontalVariation, baseCost,
      add_zero, mul_zero, zero_add]
    exact ⟨by linarith, abs_nonneg _⟩
  | horizontal f =>
    obtain ⟨h₁,h₂,_⟩ := horizontal_list_eq (f.liftedCuts l u) 0 0 0
    simp only [factor, h₁, h₂, f.liftedCuts_cost, verticalVariation, horizontalVariation, baseCost,
      add_zero, mul_zero, zero_add]
    exact ⟨abs_nonneg _, by linarith⟩

def project (z : ℝ × ℝ) : Turns.TwoTorus := ((z.1 : UnitAddCircle),(z.2 : UnitAddCircle))

private theorem rep_coe (x : ℝ) : (AddCircle.equivIco 1 0 (x:UnitAddCircle) : ℝ) = Int.fract x := by
  simp [AddCircle.coe_equivIco_mk_apply]

theorem project_lift (s : StepShear) (z : ℝ × ℝ) : project (s.liftMap z) = s.map (project z) := by
  cases s <;> simp [liftMap, project, map, StepProfile.value]

private theorem bandMass_rep (f : StepProfile) (x r : ℝ) :
    f.bandMass (AddCircle.equivIco 1 0 (x:UnitAddCircle)) r = f.bandMass x r := by
  rw [rep_coe, ← f.bandMass_add_int (Int.fract x) r ⌊x⌋, Int.fract_add_floor]

/-- Factorization preserves the transverse tests and includes all cuts in the specified bands. -/
theorem factor_agrees (s : StepShear) {l u : ℤ} {z : ℝ × ℝ} {R d e : ℝ}
    (hx : (l:ℝ) ≤ z.1-R ∧ z.1+R < (u:ℝ)) (hy : (l:ℝ) ≤ z.2-R ∧ z.2+R < (u:ℝ))
    (hR : 0 ≤ R) (hd : d ≤ R) (he : e ≤ R) :
    let w := s.factor l u
    w.applyWord z = s.liftMap z ∧
    verticalBand [s] (project z) d ≤ w.vertBand z d ∧
    horizontalBand [s] (project z) e ≤ w.horizBand z e := by
  have hx' : z.1 ∈ Ico (l:ℝ) (u:ℝ) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hy' : z.2 ∈ Ico (l:ℝ) (u:ℝ) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  rcases s with f | f
  · obtain ⟨_,_,h₁,h₂,h₃⟩ := vertical_list_eq (f.liftedCuts l u) z d e
    simp only [factor, liftMap, h₁, h₂, h₃, f.liftedCuts_value hx', verticalBand, horizontalBand,
      project, bandMass_rep, add_zero, le_refl, and_true, true_and]
    exact f.bandMass_le_liftedCuts (by linarith [hx.1]) (by linarith [hx.2])
  · obtain ⟨_,_,h₁,h₂,h₃⟩ := horizontal_list_eq (f.liftedCuts l u) z d e
    simp only [factor, liftMap, h₁, h₂, h₃, f.liftedCuts_value hy', verticalBand, horizontalBand,
      project, bandMass_rep, add_zero, le_refl, true_and]
    exact f.bandMass_le_liftedCuts (by linarith [hy.1]) (by linarith [hy.2])

end StepShear
end Bressan.TwoDirections
