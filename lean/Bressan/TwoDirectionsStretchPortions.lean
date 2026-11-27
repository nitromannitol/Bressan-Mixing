import Bressan.TwoDirectionsStretchTurns

/-! # The stopping rule on a finite grid

The portion containing slot $i$ starts no later than $i$. A completion uses
at least two slots, since a shear changes only one coordinate. -/

noncomputable section
open Set MeasureTheory
open scoped Classical
namespace Bressan.TwoDirections.Stretch

theorem portionStart_le (ε : ℝ) (w : List StepMove) (p : Pair) (i : ℕ) :
    portionStart ε w p i ≤ i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => rw [portionStart]; split_ifs <;> omega

theorem portionStart_mono (ε : ℝ) (w : List StepMove) (p : Pair) : Monotone (portionStart ε w p) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [portionStart]
  split_ifs
  · exact (portionStart_le _ _ _ _).trans (Nat.le_succ _)
  · rfl

theorem portionStart_self (ε : ℝ) (w : List StepMove) (p : Pair) (i : ℕ) :
    portionStart ε w p (portionStart ε w p i) = portionStart ε w p i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    by_cases h : hit w p i ∨ reached ε w p (portionStart ε w p i) (i+1)
    · have h' : portionStart ε w p (i+1) = i+1 := by rw [portionStart, if_pos h]
      rw [h',h']
    · have h' : portionStart ε w p (i+1) = portionStart ε w p i := by rw [portionStart, if_neg h]
      rw [h']; exact ih

theorem portionStart_eq_of_between {ε : ℝ} {w : List StepMove} {p : Pair} {i j : ℕ}
    (ha : portionStart ε w p i ≤ j) (hj : j ≤ i) : portionStart ε w p j = portionStart ε w p i := by
  apply le_antisymm (portionStart_mono ε w p hj)
  simpa only [portionStart_self] using portionStart_mono ε w p ha

theorem no_reset_before {ε : ℝ} {w : List StepMove} {p : Pair} {i j : ℕ}
    (ha : portionStart ε w p i ≤ j) (hj : j < i) :
    ¬hit w p j ∧ ¬reached ε w p (portionStart ε w p i) (j+1) := by
  rw [← not_or]
  intro h
  have e := portionStart_eq_of_between ha hj.le
  rw [← e] at h
  have hh : portionStart ε w p (j+1) = j+1 := by rw [portionStart, if_pos h]
  have h' := portionStart_mono ε w p (show j+1 ≤ i by omega)
  omega

theorem completion_reset {ε : ℝ} {w : List StepMove} {p : Pair} {i : ℕ}
    (h : completed ε w p i) : portionStart ε w p (i+1) = i+1 := by
  rw [portionStart, if_pos (Or.inr h.2)]

theorem shortest_abs (x : UnitAddCircle) : |shortest x| = ‖x‖ := by
  let r := shortest x
  have hr := (AddCircle.equivIco 1 (-1 / 2) x).2
  calc |shortest x| = ‖(r : UnitAddCircle)‖ := by
        apply Eq.symm
        apply (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2
        rw [abs_le, abs_one]
        constructor <;> dsimp [r,shortest] <;> linarith [hr.1,hr.2]
    _ = ‖x‖ := congrArg _ (Turns.Step1.coe_rep (-1/2) x)

theorem liftedDiff_start {ε : ℝ} (w : List StepMove) (p : Pair) (a : ℕ) :
    |(liftedDiff w p a a).1| ≤ startRadius ε w p a ∧
    |(liftedDiff w p a a).2| ≤ startRadius ε w p a := by
  simp only [liftedDiff, Finset.Ico_self, Finset.sum_empty, add_zero, shortest_abs, ← dist_eq_norm]
  rw [dist_comm (trajectory w a p.2).1, dist_comm (trajectory w a p.2).2]
  exact ⟨(Turns.Step1.dist_fst_le_tdist _ _).trans (le_max_left _ _),
    (Turns.Step1.dist_snd_le_tdist _ _).trans (le_max_left _ _)⟩

theorem completed_length {ε : ℝ} (hε : 0 < ε) {w : List StepMove} {p : Pair} {i : ℕ}
    (h : completed ε w p i) : 2 ≤ i+1 - portionStart ε w p i := by
  have ha := portionStart_le ε w p i
  have hr : 0 < startRadius ε w p i := lt_max_of_lt_right hε
  by_contra! hs
  have e : portionStart ε w p i = i := by omega
  obtain ⟨_,⟨j,hj,hx⟩,k,hk,hy⟩ := h.2
  rw [e] at hx hy hj hk
  rw [Finset.mem_Icc] at hj hk
  obtain ⟨hb₁,hb₂⟩ := liftedDiff_start (ε := ε) w p i
  have hj' : j = i+1 := by
    rcases eq_or_lt_of_le hj.1 with rfl | hj'
    · linarith
    · omega
  have hk' : k = i+1 := by
    rcases eq_or_lt_of_le hk.1 with rfl | hk'
    · linarith
    · omega
  subst j k
  have hstep : (liftedDiff w p i (i+1)).1 = (liftedDiff w p i i).1 ∨
      (liftedDiff w p i (i+1)).2 = (liftedDiff w p i i).2 := by
    simp only [liftedDiff, Finset.Ico_self, Finset.sum_empty, add_zero,
      Nat.Ico_succ_singleton, Finset.sum_singleton, Prod.fst_add, Prod.snd_add,
      Prod.fst_sub, Prod.snd_sub]
    cases hm : w.getD i .idle with
    | shear s => cases s <;> simp [StepMove.displacement]
    | turn | idle => simp [StepMove.displacement]
  rcases hstep with hstep | hstep
  · rw [hstep] at hx; linarith
  · rw [hstep] at hy; linarith

theorem measurable_liftedDiff (w : List StepMove) (hw : ∀ m ∈ w, m.Valid) (a b : ℕ) :
    Measurable (fun p => liftedDiff w p a b) := by
  have h (i : ℕ) := (measurePreserving_traj w hw i).measurable
  have hd (m : StepMove) : Measurable m.displacement := by
    cases m with
    | shear s =>
      cases s with
      | vertical f => exact measurable_const.prodMk (((measurable_value f).comp (measurable_rep 0)).comp measurable_fst)
      | horizontal f => exact (((measurable_value f).comp (measurable_rep 0)).comp measurable_snd).prodMk measurable_const
    | idle | turn => exact measurable_const
  unfold liftedDiff
  apply Measurable.add
  · exact ((measurable_rep _).comp (((h a).fst.comp measurable_snd).sub ((h a).fst.comp measurable_fst))).prodMk
      ((measurable_rep _).comp (((h a).snd.comp measurable_snd).sub ((h a).snd.comp measurable_fst)))
  · exact Finset.measurable_fun_sum _ fun i _ =>
      (((hd _).comp (h i)).comp measurable_snd).sub (((hd _).comp (h i)).comp measurable_fst)

theorem measurableSet_reached (ε : ℝ) (w : List StepMove) (hw : ∀ m ∈ w, m.Valid) (a b : ℕ) :
    MeasurableSet {p | reached ε w p a b} := by
  have hr := Turns.TheoremOne.measurable_truncDist_comp ε (measurePreserving_traj w hw a).measurable
  change MeasurableSet ({p | startRadius ε w p a < 1 / 4} ∩
    ({p | ∃ i ∈ Finset.Icc a b, 2 * startRadius ε w p a ≤ |(liftedDiff w p a i).1|} ∩
     {p | ∃ i ∈ Finset.Icc a b, 2 * startRadius ε w p a ≤ |(liftedDiff w p a i).2|}))
  simp only [setOf_exists, setOf_and]
  apply (measurableSet_lt hr measurable_const).inter
  apply MeasurableSet.inter <;> apply MeasurableSet.iUnion <;> intro i <;>
    exact (MeasurableSet.const _).inter (measurableSet_le (measurable_const.mul hr)
      (by first | exact (measurable_liftedDiff w hw a i).fst.abs | exact (measurable_liftedDiff w hw a i).snd.abs))

private theorem measurable_selected {α : Type*} [MeasurableSpace α] {s : α → ℕ} (hs : Measurable s)
    {P : ℕ → α → Prop} (hP : ∀ n, MeasurableSet {x | P n x}) : MeasurableSet {x | P (s x) x} := by
  have e : {x | P (s x) x} = ⋃ n : ℕ, s ⁻¹' {n} ∩ {x | P n x} := by ext x; simp
  rw [e]
  exact .iUnion fun n => (hs (measurableSet_singleton _)).inter (hP n)

theorem measurable_portionStart (ε : ℝ) (w : List StepMove) (hw : ∀ m ∈ w, m.Valid) (i : ℕ) :
    Measurable (fun p => portionStart ε w p i) := by
  induction i with
  | zero => exact measurable_const
  | succ i ih =>
    apply Measurable.ite _ measurable_const ih
    exact (measurableSet_hit w hw i).union (measurable_selected ih (fun a => measurableSet_reached ε w hw a (i+1)))

theorem measurableSet_charged (ε : ℝ) (w : List StepMove) (hw : ∀ m ∈ w, m.Valid) (a j i : ℕ) :
    MeasurableSet (charged ε w a j i) := by
  unfold charged completions completed
  simp only [Finset.mem_filter, setOf_exists, setOf_and]
  refine .iUnion fun n => .inter (.inter (.const _) <| .inter (measurableSet_hit w hw n).compl
    (measurable_selected (measurable_portionStart ε w hw n) fun b => measurableSet_reached ε w hw b (n+1))) ?_
  exact (measurableSet_le measurable_const (measurable_portionStart ε w hw n)).inter
    ((measurableSet_lt (measurable_portionStart ε w hw n) measurable_const).inter ((MeasurableSet.const _).inter (.const _)))

end Bressan.TwoDirections.Stretch
