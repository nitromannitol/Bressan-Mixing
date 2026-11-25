import Bressan.RepairRecursion

/-! # The finite area-costed word realizing dyadic repairs -/
noncomputable section
namespace Bressan.Repair
open Set MeasureTheory
open scoped ENNReal

/-- A genuine Cartesian cyclic displacement supported in one rectangle.
In native coordinates the shifted interval is `(a,a+width]`, its transverse
extent is `(lo,hi]`, and the cut is sent to the lower endpoint. -/
structure Stroke where
  vertical : Bool
  a : ℝ
  width : ℝ
  lo : ℝ
  hi : ℝ
  cut : ℝ
  admissible : cut ∈ Icc a (a+width)
  extent : lo ≤ hi

def Stroke.rectangle (u : Stroke) : Set ProductPlane :=
  if u.vertical then Ioc u.lo u.hi ×ˢ Ioc u.a (u.a+u.width)
  else Ioc u.a (u.a+u.width) ×ˢ Ioc u.lo u.hi

def Stroke.price (u : Stroke) : ℝ := (max u.width (u.hi-u.lo))^2

def Stroke.map (u : Stroke) : BoxMap :=
  let e := cycleEquiv u.a u.width u.cut (Ioc u.lo u.hi) measurableSet_Ioc u.admissible
  let f : BoxMap := MeasurableEquiv.prodComm
  if u.vertical then f.trans (e.trans f.symm) else e

theorem Stroke.preserves (u : Stroke) : MeasurePreserving u.map volume volume := by
  have he := horizontalCycle_preserving u.a u.width u.cut (Ioc u.lo u.hi) measurableSet_Ioc u.admissible
  let f : BoxMap := MeasurableEquiv.prodComm
  have hf : MeasurePreserving f volume volume := Measure.measurePreserving_swap
  unfold map
  split
  · exact hf.symm.comp (he.comp hf)
  · exact he

def run (w : List Stroke) := mapWord (w.map Stroke.map)
def price (w : List Stroke) := (w.map Stroke.price).sum

theorem run_preserving (w : List Stroke) : MeasurePreserving (run w) volume volume := by
  induction w with
  | nil => exact MeasurePreserving.id _
  | cons u us ih => exact ih.comp u.preserves

theorem run_append (u v : List Stroke) : run (u++v) = (run u).trans (run v) := by
  induction u with
  | nil => rfl
  | cons a us ih =>
    ext1
    funext x
    change run (us++v) (a.map x) = _
    rw [ih]
    rfl

theorem price_append (u v : List Stroke) : price (u++v) = price u + price v := by
  simp [price]

/-- The specific three coordinate shifts that equalize four quadrants;
their summed squared maximal side lengths are at most three parent areas. -/
theorem quarter_word (s : SquareCell) (E : Set ProductPlane) (hE : MeasurableSet E) :
    ∃ W : List Stroke, price W ≤ 3*s.side^2 ∧
      (∀ u ∈ W, u.rectangle ⊆ s.region) ∧ fixesOff (run W) s.region ∧
      ∀ i, volume.real ((run W '' E) ∩ (s.child i).region) = volume.real (E ∩ s.region)/4 := by
  let w := s.side/2
  have hw : 0 ≤ w := by dsimp [w]; linarith [s.pos]
  have dbl : 2*w=s.side := by dsimp [w]; ring
  let Xl := Ioc s.x (s.x+w)
  let Xr := Ioc (s.x+w) (s.x+2*w)
  let Y := Ioc s.y (s.y+2*w)
  let Yb := Ioc s.y (s.y+w)
  let Yt := Ioc (s.y+w) (s.y+2*w)
  let Q := Ioc s.x (s.x+2*w) ×ˢ Y
  have eqQ : Q=s.region := by simp [Q,Y,SquareCell.region,dbl]
  have finQ : volume Q ≠ ∞ := eqQ ▸ s.finite_area
  have subL : Xl ×ˢ Y ⊆ Q := by
    apply prod_mono_left
    exact Ioc_subset_Ioc_right (by linarith)
  have subR : Xr ×ˢ Y ⊆ Q := by
    apply prod_mono_left
    exact Ioc_subset_Ioc_left (by linarith)
  have dis : Disjoint (Xl ×ˢ Y) (Xr ×ˢ Y) := by
    apply Set.disjoint_left.mpr
    rintro ⟨x,y⟩ ⟨⟨_,hx⟩,_⟩ ⟨⟨hy,_⟩,_⟩
    exact hy.not_ge hx
  obtain ⟨p,⟨a,ha,ap⟩,hp⟩ := horizontal_bisection_with_cut E hE s.x w hw Y measurableSet_Ioc finQ
  obtain ⟨l,⟨b,hb,bl⟩,hl⟩ := vertical_bisection_with_cut (p '' E) (p.measurableSet_image.mpr hE)
    s.y w hw Xl measurableSet_Ioc (measure_ne_top_of_subset subL finQ)
  obtain ⟨r,⟨c,hc,cr⟩,hr⟩ := vertical_bisection_with_cut (l '' (p '' E))
    (l.measurableSet_image.mpr (p.measurableSet_image.mpr hE))
    s.y w hw Xr measurableSet_Ioc (measure_ne_top_of_subset subR finQ)
  have sB : Xl ×ˢ Yb ⊆ Xl ×ˢ Y := prod_mono_right (Ioc_subset_Ioc_right (by linarith))
  have sT : Xl ×ˢ Yt ⊆ Xl ×ˢ Y := prod_mono_right (Ioc_subset_Ioc_left (by linarith))
  obtain ⟨mp,fixQ,lb,lt,rb,rt⟩ := compose_bisections subL subR dis sB sT hp hl hr
  let A : Stroke := ⟨false,s.x,2*w,s.y,s.y+2*w,a,ha,by linarith⟩
  let B : Stroke := ⟨true,s.y,2*w,s.x,s.x+w,b,hb,by linarith⟩
  let C : Stroke := ⟨true,s.y,2*w,s.x+w,s.x+2*w,c,hc,by linarith⟩
  have mA : A.map = p := ap.symm
  have mB : B.map = l := bl.symm
  have mC : C.map = r := cr.symm
  let W := [A,B,C]
  have endpt : run W = p.trans (l.trans r) := by
    change A.map.trans (B.map.trans (C.map.trans (MeasurableEquiv.refl _))) = _
    rw [mA,mB,mC]
    rfl
  refine ⟨W,?_,?_,endpt ▸ eqQ ▸ fixQ,fun i => ?_⟩
  · have a₁ : s.y+2*w-s.y = 2*w := by ring
    have a₂ : s.x+w-s.x = w := by ring
    have a₃ : s.x+2*w-(s.x+w) = w := by ring
    change (max (2*w) (s.y+2*w-s.y))^2 + ((max (2*w) (s.x+w-s.x))^2 +
      ((max (2*w) (s.x+2*w-(s.x+w)))^2 + 0)) ≤ _
    rw [a₁,a₂,a₃,max_self,max_eq_left (by linarith : w ≤ 2*w),dbl]
    linarith
  · intro u hu
    simp only [W,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl
    · exact eqQ.subset
    · exact subL.trans eqQ.subset
    · exact subR.trans eqQ.subset
  rw [endpt]
  have ix : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by fin_cases i <;> decide
  have mid (a : ℝ) : a+s.side/2+s.side/2=a+s.side := by ring
  rcases ix with rfl|rfl|rfl|rfl
  · simpa [SquareCell.child,SquareCell.region,Xl,Yb,w,eqQ] using lb
  · simpa [SquareCell.child,SquareCell.region,Xl,Yt,eqQ,dbl,w,mid,show 2*(s.side/2)=s.side by ring] using lt
  · simpa [SquareCell.child,SquareCell.region,Xr,Yb,eqQ,dbl,w,mid,show 2*(s.side/2)=s.side by ring] using rb
  · simpa [SquareCell.child,SquareCell.region,Xr,Yt,eqQ,dbl,w,mid,show 2*(s.side/2)=s.side by ring] using rt


def staysIn (W : List Stroke) (Q : Set ProductPlane) := ∀ u ∈ W, u.rectangle ⊆ Q

theorem Stroke.fixes (u : Stroke) : fixesOff u.map u.rectangle := by
  intro p hp
  unfold rectangle at hp
  unfold map
  split
  · rename_i hv
    simp only [hv, if_true] at hp
    let f : BoxMap := MeasurableEquiv.prodComm
    change f.symm (horizontalCycle u.a u.width u.cut (Ioc u.lo u.hi) (f p)) = p
    rw [cycle_fixes_outside _ _ _ _ _ (by
      rintro ⟨a,b⟩
      exact hp ⟨b,a⟩), f.symm_apply_apply]
  · rename_i hv
    simp only [hv] at hp
    exact cycle_fixes_outside _ _ _ _ _ hp

theorem run_fixes {W : List Stroke} {Q : Set ProductPlane} (h : staysIn W Q) : fixesOff (run W) Q := by
  induction W with
  | nil => exact fun _ _ => rfl
  | cons a as ih =>
    intro x hx
    change run as (a.map x) = x
    rw [a.fixes x (fun inside => hx (h a (by simp) inside))]
    exact ih (fun u hu => h u (by simp [hu])) _ hx

def joinChildren (f : Fin 4 → List Stroke) : List Stroke := f 0 ++ f 1 ++ f 2 ++ f 3

theorem join_price (f : Fin 4 → List Stroke) :
    price (joinChildren f) = price (f 0) + price (f 1) + price (f 2) + price (f 3) := by
  simp only [joinChildren,price_append]

private lemma join_stays (f : Fin 4 → List Stroke) (s : SquareCell)
    (h : ∀ i, staysIn (f i) (s.child i).region) : staysIn (joinChildren f) s.region := by
  intro u hu
  simp only [joinChildren, List.mem_append] at hu
  rcases hu with ((h₀|h₁)|h₂)|h₃
  · exact (h 0 u h₀).trans (s.child_subset 0)
  · exact (h 1 u h₁).trans (s.child_subset 1)
  · exact (h 2 u h₂).trans (s.child_subset 2)
  · exact (h 3 u h₃).trans (s.child_subset 3)

private lemma join_local (f : Fin 4 → List Stroke) (s : SquareCell)
    (h : ∀ i, staysIn (f i) (s.child i).region) (E : Set ProductPlane) (n : ℕ) (i : Fin 4) :
    fractions (run (joinChildren f) '' E) n (s.child i) = fractions (run (f i) '' E) n (s.child i) := by
  let e := fun j => run (f j)
  let g := mapWord ((List.finRange 4).map e)
  have eq : run (joinChildren f) = g := by
    simp only [joinChildren,run_append]
    rfl
  have fixE : ∀ j, fixesOff (e j) (s.child j).region := fun j => run_fixes (h j)
  obtain ⟨_,_,gon⟩ := child_word_explicit s e (fun j => run_preserving _) fixE
  rw [eq]
  exact fractions_of_children_word s e g fixE gon E n i

/-- Full-depth redistribution emits three shifts per active parent. Across any
one depth the parents cover at most the original area. -/
theorem uniform_word (E : Set ProductPlane) (hE : MeasurableSet E) (n : ℕ) (s : SquareCell) :
    ∃ W : List Stroke, price W ≤ 3*n*s.side^2 ∧ staysIn W s.region ∧
      fractions (run W '' E) n s = uniform n (volume.real (E ∩ s.region) / s.side^2) := by
  induction n generalizing E s with
  | zero =>
    refine ⟨[],by simp [price],by simp [staysIn],?_⟩
    simp [fractions,uniform,run,mapWord]
  | succ n ih =>
    obtain ⟨A,pa,sa,_,qa⟩ := quarter_word s E hE
    choose f cost inside goal using fun i => ih (run A '' E) ((run A).measurableSet_image.mpr hE) (s.child i)
    refine ⟨A ++ joinChildren f,?_,?_,?_⟩
    · rw [price_append,join_price,Nat.cast_succ]
      have q (i : Fin 4) : price (f i) ≤ 3*n*(s.side/2)^2 := cost i
      nlinarith [q 0,q 1,q 2,q 3]
    · intro u hu
      rcases List.mem_append.mp hu with h | h
      · exact sa u h
      · exact join_stays f s inside u h
    · rw [run_append]
      have wf : ((run A).trans (run (joinChildren f))) '' E = run (joinChildren f) '' (run A '' E) := by
        rw [image_image]; rfl
      simp only [wf,fractions,uniform,Grid.split.injEq]
      funext i
      rw [join_local f s inside,goal i,qa i]
      congr 1
      change _ / (s.side/2)^2 = _
      field_simp [s.pos.ne']; ring

/-- The sparse repair produces an explicit finite list of rectangle rotations
of a coordinate interval. Its normalized price is precisely bounded by three
times the stopping-tree work times the physical parent area. -/
theorem repair_word (E : Set ProductPlane) (hE : MeasurableSet E) (n : ℕ) (s : SquareCell) :
    ∃ W : List Stroke, price W ≤ 3 * work (fractions E n s) * s.side^2 ∧ staysIn W s.region ∧
      fractions (run W '' E) n s = repair (fractions E n s) := by
  induction n generalizing E s with
  | zero =>
    refine ⟨[],by simp [price,fractions,work],by simp [staysIn],?_⟩
    simp [fractions,repair,run,mapWord]
  | succ n ih =>
    by_cases dense : ∃ i, 1/2 < bad (fractions E n (s.child i))
    · obtain ⟨W,pw,sw,uw⟩ := uniform_word E hE (n+1) s
      refine ⟨W,?_,sw,uw.trans ?_⟩
      · simpa only [fractions,work,if_pos dense] using pw
      · change _ = if ∃ i, 1/2 < bad (fractions E n (s.child i)) then _ else _
        rw [if_pos dense]
        change _ = uniform (n+1) (blue (fractions E (n+1) s))
        rw [average_fractions E hE]
    · choose f pc ins fc using fun i => ih E hE (s.child i)
      refine ⟨joinChildren f,?_,join_stays f s ins,?_⟩
      · simp only [join_price,fractions,work,if_neg dense,mean]
        have b (i : Fin 4) : price (f i) ≤ 3*work (fractions E n (s.child i))*(s.side/2)^2 := pc i
        nlinarith [b 0,b 1,b 2,b 3]
      · simp only [fractions,repair,if_neg dense,Grid.split.injEq]
        funext i
        exact (join_local f s ins E n i).trans (fc i)

/-- The paper's area-by-depth cost estimate and its 1/8 lower bound on both
leaf colors hold for the same constructed word of planar operations. -/
theorem sparse_word (E : Set ProductPlane) (hE : MeasurableSet E) (n : ℕ) (s : SquareCell)
    (hb : bad (fractions E n s) ≤ 1/2) :
    ∃ W : List Stroke, price W ≤ 24*n*bad (fractions E n s)*s.side^2 ∧ staysIn W s.region ∧
      allLeaves (fun p => 1/8 ≤ p ∧ p ≤ 7/8) (fractions (run W '' E) n s) := by
  obtain ⟨W,pw,sw,fw⟩ := repair_word E hE n s
  refine ⟨W,pw.trans ?_,sw,?_⟩
  · have h := work_bound (fractions E n s)
    have h' := mul_le_mul_of_nonneg_left (repair_footprint (fractions E n s)) (Nat.cast_nonneg n : (0:ℝ) ≤ n)
    nlinarith [mul_nonneg (sub_nonneg.mpr (le_trans h h')) (sq_nonneg s.side)]
  · rw [fw]
    exact repaired_leaves _ (densities_valid _ _ _) hb

end Bressan.Repair
