import Bressan.TwoDirectionsStretchLifts


/-! # A completed interval gives a shear-band witness at the cell midpoint -/

noncomputable section
open Set MeasureTheory
open scoped Classical
namespace Bressan.TwoDirections.Stretch

def runShears (s : List StepShear) (z : Turns.TwoTorus) := s.foldl (fun p m => m.map p) z

private def runBack (s : List StepShear) (z : Turns.TwoTorus) :=
  s.reverse.foldl (fun p m => undoShear m p) z

private theorem undo_map (s : StepShear) (z : Turns.TwoTorus) : undoShear s (s.map z) = z := by
  cases s <;> cases z <;> simp [StepShear.map,undoShear]

private theorem map_undo (s : StepShear) (z : Turns.TwoTorus) : s.map (undoShear s z) = z := by
  cases s <;> cases z <;> simp [StepShear.map,undoShear]

private theorem runShears_runBack (s : List StepShear) (z : Turns.TwoTorus) :
    runShears s (runBack s z) = z := by
  induction s generalizing z with
  | nil => rfl
  | cons m s ih =>
    have h : runBack (m::s) z = undoShear m (runBack s z) := by
      simp [runBack,List.foldl_append]
    rw [h]
    change runShears s (m.map (undoShear m (runBack s z))) = _
    rw [map_undo,ih]

private theorem runShears_injective (s : List StepShear) : Function.Injective (runShears s) := by
  induction s with
  | nil => exact Function.injective_id
  | cons m s ih => exact ih.comp (Function.LeftInverse.injective (undo_map m))

private theorem runShears_append (u v : List StepShear) (z : Turns.TwoTorus) :
    runShears (u++v) z = runShears v (runShears u z) := List.foldl_append ..

private theorem vertical_append (u v : List StepShear) (z : Turns.TwoTorus) (d : ℝ) :
    verticalBand (u++v) z d = verticalBand u z d + verticalBand v (runShears u z) d := by
  induction u generalizing z with
  | nil => simp [verticalBand,runShears]
  | cons m u ih =>
    cases m <;> simp only [List.cons_append,verticalBand,ih,runShears,List.foldl_cons,add_assoc]

private theorem horizontal_append (u v : List StepShear) (z : Turns.TwoTorus) (d : ℝ) :
    horizontalBand (u++v) z d = horizontalBand u z d + horizontalBand v (runShears u z) d := by
  induction u generalizing z with
  | nil => simp [horizontalBand,runShears]
  | cons m u ih =>
    cases m <;> simp only [List.cons_append,horizontalBand,ih,runShears,List.foldl_cons,add_assoc]

private theorem band_nonneg (u : List StepShear) (z : Turns.TwoTorus) (d : ℝ) :
    0 ≤ verticalBand u z d ∧ 0 ≤ horizontalBand u z d := by
  induction u generalizing z with
  | nil => exact ⟨le_rfl,le_rfl⟩
  | cons m u ih =>
    cases m with
    | vertical f => exact ⟨add_nonneg (verticalMass_nonneg (.shear (.vertical f)) z d) (ih _).1,(ih _).2⟩
    | horizontal f => exact ⟨(ih _).1,add_nonneg (horizontalMass_nonneg (.shear (.horizontal f)) z d) (ih _).2⟩

private theorem subword_succ (w : List StepMove) {a b : ℕ} (hab : a ≤ b) (hbl : b < w.length) :
    shearSubword w a (b+1) = shearSubword w a b ++ (w.getD b .idle).shear?.toList := by
  unfold shearSubword
  rw [show b+1-a = (b-a)+1 by omega, List.take_add_one, List.filterMap_append,
    List.getElem?_drop, Nat.add_sub_of_le hab, List.getElem?_eq_getElem hbl, List.getD_eq_getElem _ _ hbl]
  apply congrArg (List.append _)
  change List.filterMap _ [w[b]] = _
  cases h : w[b].shear? <;> simp [h]

private theorem subword_split (w : List StepMove) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (hcl : c ≤ w.length) : shearSubword w a c = shearSubword w a b ++ shearSubword w b c := by
  induction c, hbc using Nat.le_induction with
  | base => simp [shearSubword]
  | succ c hbc ih =>
    rw [subword_succ w (hab.trans hbc) (by omega), ih (by omega), subword_succ w hbc (by omega),
      List.append_assoc]

private theorem step_run (m : StepMove) (z : Turns.TwoTorus) (h : z ∉ m.region) :
    runShears m.shear?.toList z = m.toMove.map z := by
  cases m with
  | turn a b u v k => exact (Turns.Step1.turn_map_of_not_mem (k:=k) h).symm
  | shear s => cases s <;> cases z <;> rfl
  | idle => simp [StepMove.shear?,runShears,StepMove.toMove,Move.map,Turns.Move.map]

private theorem step_mass (m : StepMove) (z : Turns.TwoTorus) (d : ℝ) :
    verticalBand m.shear?.toList z d = verticalMass m z d ∧
    horizontalBand m.shear?.toList z d = horizontalMass m z d := by
  rcases m with ⟨a,b,u,v,k⟩ | (f|f) | _ <;>
    simp [StepMove.shear?,verticalBand,horizontalBand,verticalMass,horizontalMass]

private theorem subword_tracks {w : List StepMove} {p : Pair} {a b : ℕ} (hab : a ≤ b) (hb : b ≤ w.length)
    (hfree : ∀ i ∈ Finset.Ico a b, ¬ hit w p i) (d e : ℝ) :
    let u := shearSubword w a b
    let z := trajectory w a p.1
    runShears u z = trajectory w b p.1 ∧
    verticalBand u z d = ∑ i ∈ Finset.Ico a b, verticalMass (w.getD i .idle) (trajectory w i p.1) d ∧
    horizontalBand u z e = ∑ i ∈ Finset.Ico a b, horizontalMass (w.getD i .idle) (trajectory w i p.1) e := by
  induction b, hab using Nat.le_induction with
  | base => simp [shearSubword,runShears,verticalBand,horizontalBand]
  | succ b hab ih =>
    have h := ih (by omega) (fun i hi => hfree i (Finset.Ico_subset_Ico_right (Nat.le_succ _) hi))
    have hm : trajectory w b p.1 ∉ (w.getD b .idle).region := fun h' =>
      hfree b (Finset.mem_Ico.2 ⟨hab,Nat.lt_succ_self _⟩) (Or.inl h')
    dsimp only at h ⊢
    rw [subword_succ w hab (by omega), runShears_append, horizontal_append, vertical_append,
      h.1, step_run _ _ hm, ← trajectory_succ, h.2.1, h.2.2, (step_mass _ _ _).1, (step_mass _ _ _).2,
      Finset.sum_Ico_succ_top hab, Finset.sum_Ico_succ_top hab]
    exact ⟨rfl,rfl,rfl⟩

theorem completion_witness {ε : ℝ} (hε : 0 < ε) (w : List StepMove)
    {p : Pair} {n : ℕ} (hn : n ∈ completions ε w p) :
    let s := portionStart ε w p n
    trajectory w s p.1 ∈ shearWitnessSet (shearSubword w s (n+1)) 2 := by
  let s := portionStart ε w p n
  let t := n+1
  have h := (Finset.mem_filter.1 hn).2
  change completed ε w p n at h
  have hnl := Finset.mem_range.1 (Finset.mem_filter.1 hn).1
  have hst : s ≤ t := (portionStart_le ..).trans (Nat.le_succ _)
  have htlen : t ≤ w.length := by omega
  have hf : ∀ i ∈ Finset.Ico s t, ¬hit w p i := by
    intro i hi
    have hi' := Finset.mem_Ico.1 hi
    by_cases eq : i = n
    · subst i; exact h.1
    · exact (no_reset_before hi'.1 (by dsimp [t] at hi'; omega)).1
  let I := Finset.Icc s t
  have hI : I.Nonempty := ⟨s,Finset.mem_Icc.2 ⟨le_rfl,hst⟩⟩
  let dx (i : ℕ) := |(liftedDiff w p s i).1|
  let dy (i : ℕ) := |(liftedDiff w p s i).2|
  let d := I.sup' hI dx
  let e := I.sup' hI dy
  let r := startRadius ε w p s
  have hr : 0 < r := lt_max_of_lt_right hε
  obtain ⟨_,⟨ix,hix,hx⟩,iy,hiy,hy⟩ := h.2
  have hd : 2*r ≤ d := hx.trans (Finset.le_sup' dx hix)
  have he : 2*r ≤ e := hy.trans (Finset.le_sup' dy hiy)
  refine ⟨d,by linarith,e,by linarith,?_,?_⟩
  all_goals
    have hsum := subword_tracks hst htlen hf d e
    have bounds (j : ℕ) (hj : j ∈ I) := by
      have hab := (Finset.mem_Icc.1 hj).1
      have hsub : Finset.Ico s j ⊆ Finset.Ico s t := Finset.Ico_subset_Ico_right (Finset.mem_Icc.1 hj).2
      have hsub' : Finset.Ico s j ⊆ I := hsub.trans Finset.Ico_subset_Icc_self
      exact liftedDiff_bounds (ε:=ε) (d := d) (e := e) w p hab (fun k hk => hf k (hsub hk))
        (fun k hk => Finset.le_sup' dx (hsub' hk)) (fun k hk => Finset.le_sup' dy (hsub' hk))
  · obtain ⟨j,hj,hej⟩ := I.exists_mem_eq_sup' hI dy
    have h' := (bounds j hj).1.trans (add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Ico_subset_Ico_right (Finset.mem_Icc.1 hj).2) fun k _ _ => verticalMass_nonneg _ _ _))
    change dy j ≤ r + _ at h'
    change e = dy j at hej
    dsimp only at hsum
    rw [← hsum.2.1] at h'
    change e ≤ 2*verticalBand _ _ d
    linarith
  · obtain ⟨j,hj,hdj⟩ := I.exists_mem_eq_sup' hI dx
    have h' := (bounds j hj).2.trans (add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Ico_subset_Ico_right (Finset.mem_Icc.1 hj).2) fun k _ _ => horizontalMass_nonneg _ _ _))
    change dx j ≤ r + _ at h'
    change d = dx j at hdj
    dsimp only at hsum
    rw [← hsum.2.2] at h'
    change d ≤ 2*horizontalBand _ _ e
    linarith


/-- The shear trajectory from the reference label attains the observed position at
every point of the completed interval containing the cell midpoint. -/
theorem charged_gives_witness {ε : ℝ} (hε : 0 < ε) (w : List StepMove)
    {a j i : ℕ} (hl : w.length = 2^a) (hj : j < a) (hi : i < 2^j) :
    charged ε w a j i ⊆ (fun p : Pair => referenceLabel w a j i p.1) ⁻¹'
      shearWitnessSet (shearSubword w (cellLeft a j i) (cellRight a j i)) 2 := by
  intro p hp
  obtain ⟨n,hn,hlS,hsQ,hQt,htR⟩ := hp
  let l := cellLeft a j i
  let q := cellMid a j i
  let b := cellRight a j i
  let s := portionStart ε w p n
  let t := n+1
  let z := referenceLabel w a j i p.1
  have hlS : l ≤ s := hlS
  have hsQ : s ≤ q := hsQ.le
  have hQt : q ≤ n := by omega
  have htR : t ≤ b := htR
  have hst : s ≤ t := (portionStart_le ..).trans (Nat.le_succ _)
  have hbl : b ≤ w.length := by
    rw [hl]
    change (i+1)*2^(a-j) ≤ 2^a
    calc (i+1)*2^(a-j) ≤ 2^j*2^(a-j) := Nat.mul_le_mul_right _ hi
         _ = 2^a := by rw [← pow_add, Nat.add_sub_of_le hj.le]
  have hql : q ≤ w.length := by dsimp [t] at htR; omega
  have hsl : s ≤ w.length := by omega
  have hf : ∀ k ∈ Finset.Ico s q, ¬hit w p k := fun k hk =>
    (no_reset_before (Finset.mem_Ico.1 hk).1 (lt_of_lt_of_le (Finset.mem_Ico.1 hk).2 hQt)).1
  have hm : runShears (shearSubword w l s) z = trajectory w s p.1 := by
    apply runShears_injective (shearSubword w s q)
    rw [← runShears_append, ← subword_split w hlS hsQ hql, (subword_tracks hsQ hql hf 0 0).1]
    exact runShears_runBack _ _
  obtain ⟨d,hd,e,he,hV,hH⟩ := completion_witness hε w hn
  refine ⟨d,hd,e,he,?_,?_⟩
  · change e ≤ 2 * verticalBand (shearSubword w l b) z d
    rw [subword_split w hlS (hst.trans htR) hbl, subword_split w hst htR hbl]
    rw [vertical_append,hm,vertical_append]
    have h₁ := (band_nonneg (shearSubword w l s) z d).1
    have h₂ := (band_nonneg (shearSubword w t b) (runShears (shearSubword w s t) (trajectory w s p.1)) d).1
    change e ≤ 2*verticalBand (shearSubword w s t) (trajectory w s p.1) d at hV
    linarith
  · change d ≤ 2*horizontalBand (shearSubword w l b) z e
    rw [subword_split w hlS (hst.trans htR) hbl, subword_split w hst htR hbl]
    rw [horizontal_append,hm,horizontal_append]
    have h₁ := (band_nonneg (shearSubword w l s) z e).2
    have h₂ := (band_nonneg (shearSubword w t b) (runShears (shearSubword w s t) (trajectory w s p.1)) e).2
    change d ≤ 2*horizontalBand (shearSubword w s t) (trajectory w s p.1) e at hH
    linarith

end Bressan.TwoDirections.Stretch
