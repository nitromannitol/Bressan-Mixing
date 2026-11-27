import Bressan.TwoDirectionsStretchPortions
import Bressan.TwoDirectionsAreaProfile


/-! # Lifted coordinate differences between hit turns -/

noncomputable section
open Set MeasureTheory
open scoped Classical
namespace Bressan.TwoDirections.Stretch

/-- The variation in a transverse band of the slot, in each shear direction. -/
def verticalMass (m : StepMove) (z : Turns.TwoTorus) (d : ℝ) : ℝ :=
  match m with
  | .shear (.vertical f) => f.bandMass (AddCircle.equivIco 1 0 z.1 : ℝ) d
  | _ => 0

def horizontalMass (m : StepMove) (z : Turns.TwoTorus) (e : ℝ) : ℝ :=
  match m with
  | .shear (.horizontal f) => f.bandMass (AddCircle.equivIco 1 0 z.2 : ℝ) e
  | _ => 0

def project : (ℝ × ℝ) →+ Turns.TwoTorus where
  toFun p := (p.1, p.2)
  map_zero' := rfl
  map_add' _ _ := by ext <;> simp

theorem map_of_miss (m : StepMove) (z : Turns.TwoTorus) (hz : z ∉ m.region) :
    m.toMove.map z = z + project (m.displacement z) := by
  cases m with
  | turn a b u v k =>
    change (Turns.Move.turn a b u v k).map z = z + project 0
    simpa using Turns.Step1.turn_map_of_not_mem (k := k) hz
  | shear s =>
    cases s <;> ext <;> simp [StepMove.toMove, StepMove.displacement, Move.map, Turns.Move.map,project]
  | idle => ext <;> simp [StepMove.toMove, StepMove.displacement, Move.map, Turns.Move.map,project]

theorem trajectory_succ (w : List StepMove) (i : ℕ) (z : Turns.TwoTorus) :
    trajectory w (i+1) z = (w.getD i .idle).toMove.map (trajectory w i z) := by
  by_cases hi : i < w.length
  · rw [List.getD_eq_getElem _ _ hi]
    unfold trajectory
    rw [List.take_add_one, List.getElem?_eq_getElem hi, List.map_append]
    exact List.foldl_append ..
  · rw [List.getD_eq_default _ _ (by omega)]
    have h : w.take i = w := List.take_of_length_le (by omega)
    have h' : w.take (i+1) = w := List.take_of_length_le (by omega)
    simp [trajectory,h,h',StepMove.toMove, Move.map, Turns.Move.map]

theorem liftedDiff_succ (w : List StepMove) (p : Pair) {a i : ℕ} (hi : a ≤ i) :
    liftedDiff w p a (i+1) = liftedDiff w p a i +
      ((w.getD i .idle).displacement (trajectory w i p.2) -
        (w.getD i .idle).displacement (trajectory w i p.1)) := by
  simp only [liftedDiff, Finset.sum_Ico_succ_top hi, add_assoc]

theorem project_liftedDiff {w : List StepMove} {p : Pair} {a b : ℕ} (hab : a ≤ b)
    (hfree : ∀ i ∈ Finset.Ico a b, ¬ hit w p i) :
    project (liftedDiff w p a b) = trajectory w b p.2 - trajectory w b p.1 := by
  induction b, hab using Nat.le_induction with
  | base =>
    simp only [liftedDiff, Finset.Ico_self, Finset.sum_empty, add_zero]
    ext <;> exact Turns.Step1.coe_rep (-1/2) _
  | succ i hi ih =>
    have h := hfree i (Finset.mem_Ico.2 ⟨hi,Nat.lt_succ_self _⟩)
    have h₁ : trajectory w i p.1 ∉ (w.getD i .idle).region := fun h' => h (Or.inl h')
    have h₂ : trajectory w i p.2 ∉ (w.getD i .idle).region := fun h' => h (Or.inr h')
    rw [liftedDiff_succ _ _ hi, map_add, map_sub, ih (fun j hj => hfree j (Finset.mem_Ico.2
      ⟨(Finset.mem_Ico.1 hj).1, Nat.lt_succ_of_lt (Finset.mem_Ico.1 hj).2⟩)),
      trajectory_succ, trajectory_succ, map_of_miss _ _ h₂, map_of_miss _ _ h₁]
    abel

private theorem profile_value_rep_coe (f : StepProfile) (x : ℝ) :
    f.value (AddCircle.equivIco 1 0 (x : UnitAddCircle) : ℝ) = f.value x := by
  simp [StepProfile.value, AddCircle.coe_equivIco_mk_apply]

private theorem profile_diff_le {f : StepProfile} {x y : UnitAddCircle} {d r : ℝ}
    (hd : (d : UnitAddCircle) = y-x) (hr : |d| ≤ r) :
    |f.value (AddCircle.equivIco 1 0 y : ℝ) - f.value (AddCircle.equivIco 1 0 x : ℝ)| ≤
      f.bandMass (AddCircle.equivIco 1 0 x : ℝ) r := by
  let t : ℝ := AddCircle.equivIco 1 0 x
  have hx : (t : UnitAddCircle) = x := Turns.Step1.coe_rep 0 x
  have hcoe : ((t+d:ℝ) : UnitAddCircle) = y := by rw [AddCircle.coe_add, hx, hd]; abel
  have hy : f.value (AddCircle.equivIco 1 0 y : ℝ) = f.value (t+d) := by
    rw [← hcoe, profile_value_rep_coe]
  rw [hy]
  change _ ≤ f.bandMass t r
  apply f.abs_value_sub_le_bandMass
  change |t + d - t| ≤ r
  simpa only [add_sub_cancel_left] using hr

theorem slot_diff_le {m : StepMove} {z y : Turns.TwoTorus} {q : ℝ × ℝ}
    (hq : project q = y-z) {d e : ℝ} (hd : |q.1| ≤ d) (he : |q.2| ≤ e) :
    |(m.displacement y).2 - (m.displacement z).2| ≤ verticalMass m z d ∧
    |(m.displacement y).1 - (m.displacement z).1| ≤ horizontalMass m z e := by
  cases m with
  | shear s =>
    cases s with
    | vertical f => exact ⟨profile_diff_le (congrArg Prod.fst hq) hd, by simp [StepMove.displacement,horizontalMass]⟩
    | horizontal f => exact ⟨by simp [verticalMass,StepMove.displacement], profile_diff_le (congrArg Prod.snd hq) he⟩
  | idle | turn => simp [StepMove.displacement,verticalMass,horizontalMass]

theorem verticalMass_nonneg (m : StepMove) (z : Turns.TwoTorus) (r : ℝ) : 0 ≤ verticalMass m z r := by
  rcases m with ⟨a,b,u,v,k⟩ | (f|f) | _ <;> simp only [verticalMass]
  all_goals first | exact le_rfl | exact Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)

theorem horizontalMass_nonneg (m : StepMove) (z : Turns.TwoTorus) (r : ℝ) : 0 ≤ horizontalMass m z r := by
  rcases m with ⟨a,b,u,v,k⟩ | (f|f) | _ <;> simp only [horizontalMass]
  all_goals first | exact le_rfl | exact Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)

theorem liftedDiff_bounds {ε : ℝ} (w : List StepMove) (p : Pair) {a b : ℕ} (hab : a ≤ b)
    (hfree : ∀ i ∈ Finset.Ico a b, ¬ hit w p i) {d e : ℝ}
    (hd : ∀ i ∈ Finset.Ico a b, |(liftedDiff w p a i).1| ≤ d)
    (he : ∀ i ∈ Finset.Ico a b, |(liftedDiff w p a i).2| ≤ e) :
    |(liftedDiff w p a b).2| ≤ startRadius ε w p a +
      ∑ i ∈ Finset.Ico a b, verticalMass (w.getD i .idle) (trajectory w i p.1) d ∧
    |(liftedDiff w p a b).1| ≤ startRadius ε w p a +
      ∑ i ∈ Finset.Ico a b, horizontalMass (w.getD i .idle) (trajectory w i p.1) e := by
  induction b, hab using Nat.le_induction with
  | base => simpa only [Finset.Ico_self,Finset.sum_empty,add_zero] using (liftedDiff_start w p a).symm
  | succ b hab ih =>
    have hs : Finset.Ico a b ⊆ Finset.Ico a (b+1) := Finset.Ico_subset_Ico_right (Nat.le_succ _)
    have h := ih (fun i hi => hfree i (hs hi)) (fun i hi => hd i (hs hi)) (fun i hi => he i (hs hi))
    have hb := Finset.mem_Ico.2 ⟨hab,Nat.lt_succ_self _⟩
    have hs' := slot_diff_le (m := w.getD b .idle) (project_liftedDiff hab (fun i hi => hfree i (hs hi)))
      (hd b hb) (he b hb)
    simp only [liftedDiff_succ _ _ hab, Prod.snd_add, Prod.fst_add, Prod.snd_sub, Prod.fst_sub,
      Finset.sum_Ico_succ_top hab, ← add_assoc]
    exact ⟨(abs_add_le ..).trans (add_le_add h.1 hs'.1), (abs_add_le ..).trans (add_le_add h.2 hs'.2)⟩

end Bressan.TwoDirections.Stretch
