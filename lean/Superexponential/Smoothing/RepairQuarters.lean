import Superexponential.Smoothing.RepairCyclic
import Superexponential.Smoothing.RepairErrors

/-! # Area-preserving bisection operations in planar rectangles

Adapted from `lean/Bressan/RepairQuarters.lean`,
in the formalization of the earlier papers in this repository.
-/
noncomputable section
namespace Superexponential.Smoothing.Repair
open MeasureTheory Set
open scoped ENNReal
abbrev ProductPlane := ℝ × ℝ
abbrev BoxMap := ProductPlane ≃ᵐ ProductPlane

def fixesOff (e : BoxMap) (S : Set ProductPlane) := ∀ p ∉ S, e p = p

theorem preimage_box {e : BoxMap} {Q : Set ProductPlane} (he : fixesOff e Q) :
    e ⁻¹' Q = Q := by
  ext x
  constructor
  · intro h
    by_contra ho
    exact ho ((he x ho) ▸ (show e x ∈ Q from h))
  · intro hx
    by_contra h
    have eq := e.injective (he (e x) h)
    exact h (show e x ∈ Q by rw [eq]; exact hx)

theorem image_inter_box {e : BoxMap} {Q : Set ProductPlane} (he : fixesOff e Q)
    (E : Set ProductPlane) : (e '' E) ∩ Q = e '' (E ∩ Q) := by
  rw [← image_inter_preimage,preimage_box he]

theorem image_inter_untouched {e : BoxMap} {Q D : Set ProductPlane} (he : fixesOff e Q)
    (hd : Disjoint D Q) (E : Set ProductPlane) : (e '' E) ∩ D = E ∩ D := by
  ext x
  constructor
  · rintro ⟨⟨y,hy,rfl⟩,hdx⟩
    have out := disjoint_left.mp hd hdx
    have same := e.injective (he (e y) out)
    exact ⟨by rw [same]; exact hy, hdx⟩
  · rintro ⟨hx,hdx⟩
    exact ⟨⟨x,hx,he x (disjoint_left.mp hd hdx)⟩,hdx⟩

/-- Two equal blue masses in the two child sets, with the rest of the plane fixed. -/
def bisects (E Q L R : Set ProductPlane) (e : BoxMap) : Prop :=
  MeasurePreserving e volume volume ∧ fixesOff e Q ∧
  volume.real ((e '' E) ∩ L) = volume.real (E ∩ Q) / 2 ∧
  volume.real ((e '' E) ∩ R) = volume.real (E ∩ Q) / 2

theorem horizontal_bisection_with_cut (E : Set ProductPlane) (hE : MeasurableSet E)
    (a w : ℝ) (hw : 0 ≤ w) (Y : Set ℝ) (hY : MeasurableSet Y)
    (finite : volume (Ioc a (a+2*w) ×ˢ Y) ≠ ∞) :
    ∃ e, (∃ (t : ℝ) (ht : t ∈ Icc a (a+2*w)), e = cycleEquiv a (2*w) t Y hY ht) ∧
      bisects E (Ioc a (a+2*w) ×ˢ Y) (Ioc a (a+w) ×ˢ Y)
      (Ioc (a+w) (a+2*w) ×ˢ Y) e := by
  let Q := Ioc a (a+2*w) ×ˢ Y
  let L := Ioc a (a+w) ×ˢ Y
  let R := Ioc (a+w) (a+2*w) ×ˢ Y
  have mQ : MeasurableSet Q := measurableSet_Ioc.prod hY
  obtain ⟨e,cut,mp,fixQ,half⟩ := balanced_cycle_with_cut (E ∩ Q) (hE.inter mQ)
    (measure_ne_top_of_subset inter_subset_right finite) Y hY a w hw inter_subset_right
  have covers : L ∪ R = Q := by
    change _ ∪ _ = _ ×ˢ _
    rw [← union_prod, Ioc_union_Ioc_eq_Ioc (by linarith) (by linarith)]
  have subL : L ⊆ Q := covers ▸ subset_union_left
  have subR : R ⊆ Q := covers ▸ subset_union_right
  have dis : Disjoint L R := by
    apply disjoint_left.mpr
    rintro ⟨x,y⟩ ⟨⟨_,hx⟩,_⟩ ⟨⟨hy,_⟩,_⟩
    exact hy.not_ge hx
  have pop := image_inter_box fixQ E
  have popL : (e '' E) ∩ L = e '' (E ∩ Q) ∩ L := by
    rw [← pop, inter_assoc, inter_eq_right.mpr subL]
  have blueL : volume.real ((e '' E) ∩ L) = volume.real (E ∩ Q)/2 := popL ▸ half
  have blueQ : volume.real ((e '' E) ∩ Q) = volume.real (E ∩ Q) := by
    rw [pop]
    exact congrArg ENNReal.toReal (ApproxStage.measure_image_equiv mp _)
  have add : volume.real ((e '' E) ∩ Q) =
      volume.real ((e '' E) ∩ L) + volume.real ((e '' E) ∩ R) := by
    rw [← covers, inter_union_distrib_left]
    exact measureReal_union (dis.mono inter_subset_right inter_subset_right)
      ((e.measurableSet_image.mpr hE).inter (measurableSet_Ioc.prod hY))
      (measure_ne_top_of_subset (inter_subset_right.trans subL) finite)
      (measure_ne_top_of_subset (inter_subset_right.trans subR) finite)
  exact ⟨e,cut,mp,fixQ,blueL,by linarith⟩


theorem horizontal_bisection (E : Set ProductPlane) (hE : MeasurableSet E)
    (a w : ℝ) (hw : 0 ≤ w) (Y : Set ℝ) (hY : MeasurableSet Y)
    (finite : volume (Ioc a (a+2*w) ×ˢ Y) ≠ ∞) :
    ∃ e, bisects E (Ioc a (a+2*w) ×ˢ Y) (Ioc a (a+w) ×ˢ Y)
      (Ioc (a+w) (a+2*w) ×ˢ Y) e := by
  obtain ⟨e,_,facts⟩ := horizontal_bisection_with_cut E hE a w hw Y hY finite
  exact ⟨e,facts⟩

private theorem conjugate_bisection (f e : BoxMap) (hf : MeasurePreserving f volume volume)
    (E Q L R : Set ProductPlane) (h : bisects (f '' E) (f '' Q) (f '' L) (f '' R) e) :
    bisects E Q L R (f.trans (e.trans f.symm)) := by
  obtain ⟨he,fixE,hal,har⟩ := h
  let g := f.trans (e.trans f.symm)
  have area (S T : Set ProductPlane) :
      volume.real (f '' S ∩ f '' T) = volume.real (S ∩ T) := by
    rw [← Set.image_inter f.injective]
    exact congrArg ENNReal.toReal (ApproxStage.measure_image_equiv hf _)
  have action : f '' (g '' E) = e '' (f '' E) := by
    ext x
    constructor
    · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
      exact ⟨f y,⟨y,hy,rfl⟩,by simp [g]⟩
    · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
      exact ⟨g y,⟨y,hy,rfl⟩,by simp [g]⟩
  have idem : fixesOff g Q := by
    intro x hx
    have out : f x ∉ f '' Q := by simpa using hx
    change f.symm (e (f x)) = x
    rw [fixE _ out, f.symm_apply_apply]
  refine ⟨hf.symm.comp (he.comp hf),idem,?_,?_⟩
  · change volume.real ((g '' E) ∩ L) = _
    rw [← area (g '' E) L, action, hal, area]
  · change volume.real ((g '' E) ∩ R) = _
    rw [← area (g '' E) R, action, har, area]

theorem vertical_bisection_with_cut (E : Set ProductPlane) (hE : MeasurableSet E)
    (b h : ℝ) (hh : 0 ≤ h) (X : Set ℝ) (hX : MeasurableSet X)
    (finite : volume (X ×ˢ Ioc b (b+2*h)) ≠ ∞) :
    ∃ e, (∃ (t : ℝ) (ht : t ∈ Icc b (b+2*h)),
      let f : BoxMap := MeasurableEquiv.prodComm
      e = f.trans ((cycleEquiv b (2*h) t X hX ht).trans f.symm)) ∧
      bisects E (X ×ˢ Ioc b (b+2*h)) (X ×ˢ Ioc b (b+h))
      (X ×ˢ Ioc (b+h) (b+2*h)) e := by
  let f : BoxMap := MeasurableEquiv.prodComm
  have hf : MeasurePreserving f volume volume := Measure.measurePreserving_swap
  have qf (A B : Set ℝ) : f '' (A ×ˢ B) = B ×ˢ A := image_swap_prod A B
  have fin : volume (Ioc b (b+2*h) ×ˢ X) ≠ ∞ := by
    rw [← qf X (Ioc b (b+2*h)), ApproxStage.measure_image_equiv hf]
    exact finite
  obtain ⟨e,cut,he⟩ := horizontal_bisection_with_cut (f '' E) (f.measurableSet_image.mpr hE) b h hh X hX fin
  obtain ⟨t,ht,eq⟩ := cut
  refine ⟨f.trans (e.trans f.symm),⟨t,ht,by rw [eq]⟩, conjugate_bisection f e hf E _ _ _ ?_⟩
  simpa only [qf] using he

theorem vertical_bisection (E : Set ProductPlane) (hE : MeasurableSet E)
    (b h : ℝ) (hh : 0 ≤ h) (X : Set ℝ) (hX : MeasurableSet X)
    (finite : volume (X ×ˢ Ioc b (b+2*h)) ≠ ∞) :
    ∃ e, bisects E (X ×ˢ Ioc b (b+2*h)) (X ×ˢ Ioc b (b+h))
      (X ×ˢ Ioc (b+h) (b+2*h)) e := by
  obtain ⟨e,_,facts⟩ := vertical_bisection_with_cut E hE b h hh X hX finite
  exact ⟨e,facts⟩

/-- Three successive bisections, first of the parent and then inside its
two disjoint halves. This tracks the actual final measurable bijection. -/
theorem compose_bisections {E Q L R L₀ L₁ R₀ R₁ : Set ProductPlane} {p l r : BoxMap}
    (hL : L ⊆ Q) (hR : R ⊆ Q) (hd : Disjoint L R)
    (hl₀ : L₀ ⊆ L) (hl₁ : L₁ ⊆ L)
    (hp : bisects E Q L R p)
    (hl : bisects (p '' E) L L₀ L₁ l) (hr : bisects (l '' (p '' E)) R R₀ R₁ r) :
    let g := p.trans (l.trans r)
    let final := g '' E
    MeasurePreserving g volume volume ∧ fixesOff g Q ∧
    volume.real (final ∩ L₀) = volume.real (E ∩ Q)/4 ∧
    volume.real (final ∩ L₁) = volume.real (E ∩ Q)/4 ∧
    volume.real (final ∩ R₀) = volume.real (E ∩ Q)/4 ∧
    volume.real (final ∩ R₁) = volume.real (E ∩ Q)/4 := by
  obtain ⟨hp0,hpf,hpl,hpr⟩ := hp
  obtain ⟨hl0,hlf,hll,hlr⟩ := hl
  obtain ⟨hr0,hrf,hrl,hrr⟩ := hr
  have final : (p.trans (l.trans r)) '' E = r '' (l '' (p '' E)) := by
    simp only [Set.image_image]
    rfl
  have right := image_inter_untouched hlf hd.symm (p '' E)
  have left₀ := image_inter_untouched hrf (hd.mono_left hl₀) (l '' (p '' E))
  have left₁ := image_inter_untouched hrf (hd.mono_left hl₁) (l '' (p '' E))
  dsimp only
  rw [final]
  refine ⟨hr0.comp (hl0.comp hp0), ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    change r (l (p x)) = x
    rw [hpf x hx, hlf x (fun h => hx (hL h)), hrf x (fun h => hx (hR h))]
  · rw [left₀, hll, hpl]; ring
  · rw [left₁, hlr, hpl]; ring
  · rw [hrl, right, hpr]; ring
  · rw [hrr, right, hpr]; ring


structure SquareCell where
  x : ℝ
  y : ℝ
  side : ℝ
  pos : 0 < side

def SquareCell.region (s : SquareCell) : Set ProductPlane :=
  Ioc s.x (s.x+s.side) ×ˢ Ioc s.y (s.y+s.side)

/-- Quadrants in the order lower left, upper left, lower right, upper right. -/
def SquareCell.child (s : SquareCell) (i : Fin 4) : SquareCell where
  x := if i.val < 2 then s.x else s.x+s.side/2
  y := if i.val % 2 = 0 then s.y else s.y+s.side/2
  side := s.side/2
  pos := by linarith [s.pos]

theorem SquareCell.region_measurable (s : SquareCell) : MeasurableSet s.region :=
  measurableSet_Ioc.prod measurableSet_Ioc

theorem SquareCell.finite_area (s : SquareCell) : volume s.region ≠ ∞ := by
  change volume (_ ×ˢ _) ≠ ∞
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  simp only [Real.volume_Ioc]
  finiteness

theorem SquareCell.area (s : SquareCell) : volume.real s.region = s.side ^ 2 := by
  change (volume (_ ×ˢ _)).toReal = _
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc]
  simp [ENNReal.toReal_mul, ENNReal.toReal_ofReal s.pos.le, pow_two]

private theorem square_index (i : Fin 4) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by
  fin_cases i <;> decide

theorem SquareCell.child_subset (s : SquareCell) (i : Fin 4) :
    (s.child i).region ⊆ s.region := by
  rintro ⟨x,y⟩ ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩
  have hp := s.pos
  rcases square_index i with rfl|rfl|rfl|rfl <;>
    norm_num [child,region,Set.mem_Ioc,Set.mem_prod] at * <;>
    constructor <;> constructor <;> linarith

theorem SquareCell.children_disjoint (s : SquareCell) {i j : Fin 4} (hne : i ≠ j) :
    Disjoint (s.child i).region (s.child j).region := by
  apply Set.disjoint_left.mpr
  rintro ⟨x,y⟩ ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ ⟨⟨u₁,u₂⟩,⟨u₃,u₄⟩⟩
  rcases square_index i with rfl|rfl|rfl|rfl <;> rcases square_index j with rfl|rfl|rfl|rfl <;>
    norm_num [child] at * <;> linarith

/-- A single smooth-approximable word of horizontal and vertical cyclic
bijections quarters the actual blue area of an arbitrary measurable set. -/
theorem square_quartering (s : SquareCell) (E : Set ProductPlane) (hE : MeasurableSet E) :
    ∃ e : BoxMap, MeasurePreserving e volume volume ∧ fixesOff e s.region ∧
      ∀ i, volume.real ((e '' E) ∩ (s.child i).region) = volume.real (E ∩ s.region)/4 := by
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
  obtain ⟨p,hp⟩ := horizontal_bisection E hE s.x w hw Y measurableSet_Ioc finQ
  obtain ⟨l,hl⟩ := vertical_bisection (p '' E) (p.measurableSet_image.mpr hE)
    s.y w hw Xl measurableSet_Ioc (measure_ne_top_of_subset subL finQ)
  obtain ⟨r,hr⟩ := vertical_bisection (l '' (p '' E))
    (l.measurableSet_image.mpr (p.measurableSet_image.mpr hE))
    s.y w hw Xr measurableSet_Ioc (measure_ne_top_of_subset subR finQ)
  have sB : Xl ×ˢ Yb ⊆ Xl ×ˢ Y := prod_mono_right (Ioc_subset_Ioc_right (by linarith))
  have sT : Xl ×ˢ Yt ⊆ Xl ×ˢ Y := prod_mono_right (Ioc_subset_Ioc_left (by linarith))
  obtain ⟨mp,fixQ,lb,lt,rb,rt⟩ := compose_bisections subL subR dis sB sT hp hl hr
  refine ⟨_,mp,eqQ ▸ fixQ,fun i => ?_⟩
  have mid (a : ℝ) : a+s.side/2+s.side/2=a+s.side := by ring
  rcases square_index i with rfl|rfl|rfl|rfl
  · simpa [SquareCell.child,SquareCell.region,Xl,Yb,w,eqQ] using lb
  · simpa [SquareCell.child,SquareCell.region,Xl,Yt,eqQ,dbl,w,mid,show 2*(s.side/2)=s.side by ring] using lt
  · simpa [SquareCell.child,SquareCell.region,Xr,Yb,eqQ,dbl,w,mid,show 2*(s.side/2)=s.side by ring] using rb
  · simpa [SquareCell.child,SquareCell.region,Xr,Yt,eqQ,dbl,w,mid,show 2*(s.side/2)=s.side by ring] using rt

end Superexponential.Smoothing.Repair
