import Superexponential.Smoothing.SpeedConcurrent
import Superexponential.Smoothing.AffineTiles
import Superexponential.Smoothing.SignedShear

/-! # Speed of the elementary flows

The smooth rotations of Lemma 4 of the paper on Conjecture 1 move along the level sets of
`H(z) = ½ ‖z‖_{2p}²` on the square `(-1,1)²`, with `|∇H| ≤ 1` there, for a time at most `2π`. After
the affine change of variables onto a rectangle with longest side `s`, the speed is at most a
constant times `s`. The smoothed translation of a vertical strip by `k` moves at speed at most `|k|`.
These are the bounds on the elementary flows used in Section 2 of the paper on Conjecture 2. The
realizations are localized in the periodic copies of the rectangle they turn.

Adapted from `lean/Bressan/SpeedTiles.lean`,
in the formalization of the earlier papers in this repository. -/
noncomputable section
open Set MeasureTheory
open scoped ContDiff ENNReal
namespace Superexponential.Smoothing.Speed
open Superexponential.Smoothing.Repair Superexponential.Smoothing.Bands Superexponential.Smoothing.Smooth

section Helpers
open Superexponential.Smoothing.AffineRect Superexponential.Smoothing.Periodization

/-- The energy profile takes values at most one. -/
theorem energyProfile_le_one {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (hβ : β < 1/2) (E : ℝ) :
    (energyProfile hα hαβ hβ).g E ≤ 1 :=
  (Cutoff.window_range (by linarith : 0 < α/2) (by linarith : 0 < (1/2-β)/2)
    (by linarith : α/2+α/2 ≤ β) E).2

/-- One profile with values at most one leaves less than the prescribed area of the open square
off its plateau, with the uniform bound on the integrated gradient of its rotation field. -/
theorem square_profile_le_one {δ : ℝ} (hδ : 0 < δ) :
    ∃ (p : ℕ) (_ : 0 < p) (P : Profile),
      volume {z | z ∈ rect (-1) 1 (-1) 1 ∧ P.g (Hp p z) ≠ 1} < ENNReal.ofReal δ ∧
      (∫⁻ z, ENNReal.ofReal (entrySum (fderiv ℝ (rotField p P.g) z))) ≤ 64 ∧
      ∀ E, P.g E ≤ 1 := by
  set δ₁ := min δ 1 with hδ₁
  have hδ₁0 : 0 < δ₁ := lt_min hδ one_pos
  have hδ₁1 : δ₁ ≤ 1 := min_le_right _ _
  have hδ₁δ : δ₁ ≤ δ := min_le_left _ _
  set p : ℕ := ⌈12 / δ₁⌉₊ + 1 with hp_def
  have hp : 0 < p := Nat.succ_pos _
  have hp_gt : 12 / δ₁ < p := by
    rw [hp_def]; push_cast; linarith [Nat.le_ceil (12 / δ₁)]
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have h4p : 4 / (p : ℝ) < δ₁ / 3 := by
    rw [div_lt_iff₀ hpR]; rw [div_lt_iff₀ hδ₁0] at hp_gt; nlinarith
  set a' := δ₁ / 48
  set a := δ₁ / 96
  set b' := 1 / 2 - δ₁ / 48
  set b := 1 / 2 - δ₁ / 96
  have ha : 0 < a := by positivity
  have haa : a < a' := by simp only [a, a']; linarith
  have hab : a' < b' := by simp only [a', b']; linarith
  have hbb : b' < b := by simp only [b', b]; linarith
  have hb : b < 1 / 2 := by simp only [b]; linarith
  let P := energyProfile (ha.trans haa) hab.le (hbb.trans hb)
  let S := {z | z ∈ rect (-1) 1 (-1) 1 ∧ P.g (Hp p z) ≠ 1}
  have hsub : S ⊆ (rect (-1) 1 (-1) 1 \ Kp p) ∪ {z | Hp p z < a'} ∪
      {z | b' ≤ Hp p z ∧ Hp p z < 1/2} := by
    intro z hz
    rcases lt_or_ge (Hp p z) a' with lower|lower
    · exact Or.inl (Or.inr lower)
    rcases le_or_gt (Hp p z) b' with upper|upper
    · exact False.elim (hz.2 (profile_plateau _ _ _ ⟨lower,upper⟩))
    by_cases inside : z ∈ Kp p
    · exact Or.inr ⟨upper.le,inside⟩
    · exact Or.inl (Or.inl ⟨hz.1,inside⟩)
  refine ⟨p,hp,P,?_,uniform_rotation_gradient _ _ _ hp,energyProfile_le_one _ _ _⟩
  have hv1 := volume_square_diff_Kp_le hp
  have ha' : 0 < a' := ha.trans haa
  have hv2 : volume {z : ℝ × ℝ | Hp p z < a'} ≤ ENNReal.ofReal (8 * a') := by
    rw [volume_Hp_lt hp ha']
    calc
      _ ≤ ENNReal.ofReal (2*a') * 4 := mul_le_mul_right (volume_Kp_le hp) _
      _ = ENNReal.ofReal ((2*a')*4) := by
        rw [ENNReal.ofReal_mul (show 0 ≤ 2*a' by positivity)]; norm_num
      _ = _ := by congr 1; ring
  have hv3 := volume_band_le hp (c := b') (by unfold b'; linarith) (by unfold b'; linarith)
  have hmax := (measure_union_le ((rect (-1) 1 (-1) 1 \ Kp p) ∪ {z | Hp p z < a'})
    {z | b' ≤ Hp p z ∧ Hp p z < 1/2} (μ:=volume)).trans
    (add_le_add (measure_union_le _ _) le_rfl)
  apply (measure_mono hsub).trans_lt
  apply (hmax.trans (add_le_add (add_le_add hv1 hv2) hv3)).trans_lt
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (show 0 ≤ 4*(1-2*b') by unfold b'; linarith),
      ENNReal.ofReal_lt_ofReal_iff hδ]
  unfold a' b'; linarith

/-- For a profile with values at most one, the rotation field has sup norm at most one. -/
theorem rotField_norm_le {p : ℕ} (hp : 0 < p) (P : Profile) (hg : ∀ E, P.g E ≤ 1) (z : Pair) :
    ‖rotField p P.g z‖ ≤ 1 := by
  by_cases h : P.b < Hp p z
  · rw [rotField_eq_zero_of_Hp_gt P h, norm_zero]; exact zero_le_one
  · have hN : Np p z < 1 := (Hp_lt_half_iff hp z).mp (lt_of_le_of_lt (not_lt.mp h) P.b_lt)
    have g0 := P.nonneg (Hp p z)
    have g1 := hg (Hp p z)
    have bx := abs_dHx_le_Np hp z
    have byy := abs_dHy_le_Np hp z
    have hx : |P.g (Hp p z) * dHx p z| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg g0]
      nlinarith [mul_nonneg (sub_nonneg.mpr g1) (abs_nonneg (dHx p z))]
    have hy : |P.g (Hp p z) * dHy p z| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg g0]
      nlinarith [mul_nonneg (sub_nonneg.mpr g1) (abs_nonneg (dHy p z))]
    rw [rotField, norm_prod_le_iff, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg]
    exact ⟨hy, hx⟩

/-- The choice of a profile for a chart, with values at most one. -/
theorem choose_profile_le_one (c : Chart) {error : ℝ} (positive : 0<error) :
    ∃ (p : ℕ) (_ : 0<p) (P : Profile),
      volume (c.unplace ⁻¹' missed p P) < ENNReal.ofReal error ∧
      (∫⁻ z, ENNReal.ofReal (entrySum (fderiv ℝ (rotField p P.g) z))) ≤ 64 ∧
      ∀ E, P.g E ≤ 1 := by
  have pos : 0<c.a*c.b := mul_pos c.ha c.hb
  have delta := div_pos positive pos
  obtain ⟨p,hp,P,exception,cost,le1⟩ := square_profile_le_one delta
  refine ⟨p,hp,P,?_,cost,le1⟩
  rw [c.volume_unplace_preimage (missed_measurable p P)]
  calc
    _ < ENNReal.ofReal (c.a*c.b)*ENNReal.ofReal (error/(c.a*c.b)) := by
      exact ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr pos).ne' ENNReal.ofReal_ne_top exception
    _ = _ := by
      rw [← ENNReal.ofReal_mul pos.le,mul_comm (c.a*c.b) (error/(c.a*c.b)),
        div_mul_cancel₀ error pos.ne']

/-- The projection of the plane onto the torus is continuous. -/
theorem continuous_project : Continuous project :=
  ((AddCircle.continuous_mk' 1).comp (EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ).continuous).prodMk
    ((AddCircle.continuous_mk' 1).comp (EuclideanSpace.proj 1 : Plane →L[ℝ] ℝ).continuous)

/-- The covering map of the torus is open. -/
theorem isOpenMap_wrap : IsOpenMap wrap :=
  (QuotientAddGroup.isOpenMap_coe (N := AddSubgroup.zmultiples (1:ℝ))).prodMap
    (QuotientAddGroup.isOpenMap_coe (N := AddSubgroup.zmultiples (1:ℝ)))

/-- The periodic copies of an open rectangle form an open set. -/
theorem isOpen_periodic_rect (x₀ x₁ y₀ y₁ : ℝ) :
    IsOpen (project ⁻¹' (wrap '' rect x₀ x₁ y₀ y₁)) :=
  (isOpenMap_wrap _ (isOpen_Ioo.prod isOpen_Ioo)).preimage continuous_project

/-- A point whose reduction to the unit cell is placed by the chart from the square `[-r,r]²`,
with `r < 1`, lies in the periodic copies of the open rectangle of the chart. -/
theorem mem_periodic_rect (c : Chart) {r : ℝ} (hr : r < 1) {p : Plane}
    (h : c.unplace (frac p) ∈ Chart.inner r) :
    p ∈ project ⁻¹' (wrap '' rect c.left c.right c.bottom c.top) := by
  refine ⟨coord (frac p), ?_, ?_⟩
  · rw [← c.place_unplace (frac p), c.mem_rect_place, mem_rect]
    exact ⟨by linarith [h.1.1], by linarith [h.1.2], by linarith [h.2.1], by linarith [h.2.2]⟩
  · have e : p = frac p + lattice (cellIndex p) := by rw [frac_eq_sub]; abel
    conv_rhs => rw [e]
    rw [project_lattice]
    rfl

/-- The periodic extension of a reference flow placed by a chart is localized in the periodic
copies of the open rectangle of the chart. -/
theorem localFlow_localized (c : Chart) (fit : c.Fits) (R : ReferenceFlow) :
    Localized (c.localFlow fit R).periodicFlow
      (project ⁻¹' (wrap '' rect c.left c.right c.bottom c.top)) where
  isOpen := isOpen_periodic_rect _ _ _ _
  velocity_zero t p hp := by
    change c.field R.v (frac p) = 0
    exact c.field_zero (R.field_support _ (fun h => hp (mem_periodic_rect c R.r_small h)))
  fixes t p hp := by
    change p + (c.motion R.F t (frac p) - frac p) = p
    rw [c.motion_fixed (R.motion_support t _ (fun h => hp (mem_periodic_rect c R.r_small h))),
      sub_self, add_zero]
  injective t ht :=
    (bijective_motion (fun _ h => fixes_off_cell (c.localFlow fit R).positive
      (c.localFlow fit R).interior (c.localFlow fit R).motionSupport t h)
      ((c.localFlow fit R).bijective t ht)).1

/-- If the reference velocity has sup norm at most `M`, the periodic extension of the flow placed
by a chart has speed at most `2 max(a,b) M`. -/
theorem localFlow_speed (c : Chart) (fit : c.Fits) (R : ReferenceFlow) {M : ℝ}
    (hM : ∀ z, ‖R.v z‖ ≤ M) (t : ℝ) (p : Plane) :
    ‖(c.localFlow fit R).periodicFlow.velocity t p‖ ≤ 2 * max c.a c.b * M := by
  change ‖c.linear (R.v (c.unplace (frac p)))‖ ≤ _
  exact (c.linear_norm_le _).trans (mul_le_mul_of_nonneg_left (hM _)
    (mul_nonneg zero_le_two (c.ha.le.trans (le_max_left _ _))))

/-- The rotation tiles of `AffineRect.implement_at`, with the backward flow localized in the
periodic copies of the open rectangle and with speed at most `8 s`, where `s = 2 max(a,b)` is the
longest side of the rectangle. -/
theorem implement_at_speed (c : Chart) (fit : c.Fits) {s : ℝ} (hs : 2*max c.a c.b = s)
    (T : ℕ → ℝ) (hT : ∀ p, 0<p → |T p| ≤ 2*Real.pi) (ideal : Pair → Pair)
    (agree : ∀ (p : ℕ) (_ : 0<p) (P : Profile) (z : Pair), z ∉ missed p P →
      coord (c.place (scaledMotion p P (T p) 1 z))=ideal (coord (c.place z)))
    {error : ℝ} (hε : 0<error) :
    ∃ I : SignedImplementation (fun q => wrap (ideal (representative q)))
        ((128*Real.pi)*s^2) error,
      Localized I.backward (project ⁻¹' (wrap '' rect c.left c.right c.bottom c.top)) ∧
      SpeedBound I.backward (fun _ => 8 * s) := by
  subst hs
  obtain ⟨p,hp,P,area,cost,le1⟩ := choose_profile_le_one c hε
  let X := c.rounded fit hp P (T p)
  let Y := c.rounded fit hp P (-(T p))
  have inv := c.rounded_inverse fit hp P (T p)
  let D : Set Plane := c.unplace ⁻¹' missed p P
  have hD : MeasurableSet D :=
    (missed_measurable p P).preimage c.smooth_unplace.continuous.measurable
  refine ⟨⟨quotientEndpoint X Y inv.1 inv.2,quotientEndpoint_preserving X Y inv.1 inv.2,
    Y.periodicFlow,?_,?_,quotientException D,quotientException_measurable hD,?_,?_⟩,?_,?_⟩
  · intro z
    rw [Periodization.project_motion]
    rfl
  · apply c.signed_turn_action fit hp P _ _ cost
    rw [abs_neg]; exact hT p hp
  · have bound := (quotientException_volume hD).trans area.le
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top bound).trans_eq (ENNReal.toReal_ofReal hε.le)
  · intro q good
    let a := coord.symm (representative q)
    have inside : c.unplace a ∉ missed p P := good
    have h := agree p hp P (c.unplace a) inside
    rw [c.place_unplace] at h
    change wrap (coord (c.place (scaledMotion p P (T p) 1 (c.unplace a)))) =
      wrap (ideal (representative q))
    apply congrArg wrap
    exact h.trans (congrArg ideal (coord.apply_symm_apply _))
  · exact localFlow_localized c fit _
  · intro t _ q
    have hM : ∀ z, ‖(roundedReference hp P (-(T p))).v z‖ ≤ 2*Real.pi := by
      intro z
      change ‖(-(T p)) • rotField p P.g z‖ ≤ 2*Real.pi
      rw [norm_smul, Real.norm_eq_abs, abs_neg]
      calc
        _ ≤ 2*Real.pi*1 := mul_le_mul (hT p hp) (rotField_norm_le hp P le1 z) (norm_nonneg _)
            (by positivity)
        _ = 2*Real.pi := mul_one _
    refine (localFlow_speed c fit _ hM t q).trans ?_
    have hm : 0 ≤ max c.a c.b := c.ha.le.trans (le_max_left _ _)
    nlinarith [Real.pi_le_four]

end Helpers

/-- A smooth half-turn of a rectangle in the closed unit square, localized in the periodic copies
of the open rectangle, with speed at most eight times its longest side. -/
theorem half_turn_speed {x₀ x₁ y₀ y₁ ε : ℝ} (xl : 0 ≤ x₀) (hx : x₀ < x₁) (xr : x₁ ≤ 1)
    (yb : 0 ≤ y₀) (hy : y₀ < y₁) (yt : y₁ ≤ 1) (hε : 0 < ε) :
    ∃ I : SignedImplementation (fun q => wrap (halfTurn x₀ x₁ y₀ y₁ (representative q)))
        ((128*Real.pi)*(max (x₁-x₀) (y₁-y₀))^2) ε,
      Localized I.backward (project ⁻¹' (wrap '' rect x₀ x₁ y₀ y₁)) ∧
      SpeedBound I.backward (fun _ => 8 * max (x₁-x₀) (y₁-y₀)) := by
  open Superexponential.Smoothing.AffineRect in
  obtain ⟨L,R,B,U⟩ := corners_bounds hx hy
  have hT : ∀ p, 0<p → |(fun p => 2*Tq p) p| ≤ 2*Real.pi := by
    intro p hp
    change |2*Tq p| ≤ 2*Real.pi
    rw [abs_of_pos (mul_pos (by norm_num) (Tq_pos hp))]
    linarith [Tq_le_pi hp]
  open Superexponential.Smoothing.AffineRect in
  have agree : ∀ (p : ℕ) (_ : 0<p) (P : Profile) (z : Pair), z ∉ missed p P →
      coord ((corners hx hy).place (scaledMotion p P ((fun p => 2*Tq p) p) 1 z)) =
        halfTurn x₀ x₁ y₀ y₁ (coord ((corners hx hy).place z)) := by
    intro p hp P z good
    rw [scaledMotion_half hp P z good,(corners hx hy).halfTurn_conjugate,L,R,B,U]
  open Superexponential.Smoothing.AffineRect in
  obtain ⟨I,hl,hs⟩ := implement_at_speed (corners hx hy) (corners_fit xl hx xr yb hy yt)
    (corners_width hx hy) (fun p => 2*Tq p) hT (halfTurn x₀ x₁ y₀ y₁) agree hε
  rw [L,R,B,U] at hl
  exact ⟨I,hl,hs⟩

/-- A smooth counterclockwise quarter turn of a square of side `s` in the closed unit square,
localized in the periodic copies of the open square, with speed at most `8 s`. -/
theorem quarter_turn_speed {x y s ε : ℝ} (xl : 0 ≤ x) (yb : 0 ≤ y) (hs : 0 < s)
    (xr : x + s ≤ 1) (yt : y + s ≤ 1) (hε : 0 < ε) :
    ∃ I : SignedImplementation (fun q => wrap (Smooth.quarterTurn x y s (representative q)))
        ((128*Real.pi)*s^2) ε,
      Localized I.backward (project ⁻¹' (wrap '' rect x (x+s) y (y+s))) ∧
      SpeedBound I.backward (fun _ => 8 * s) := by
  have hx : x<x+s := by linarith
  have hy : y<y+s := by linarith
  open Superexponential.Smoothing.AffineRect in
  obtain ⟨L,R,B,U⟩ := corners_bounds hx hy
  open Superexponential.Smoothing.AffineRect in
  have eq : (corners hx hy).a=(corners hx hy).b := by dsimp [corners]; ring
  open Superexponential.Smoothing.AffineRect in
  have side : 2*(corners hx hy).a=s := by dsimp [corners]; ring
  open Superexponential.Smoothing.AffineRect in
  have price : 2*max (corners hx hy).a (corners hx hy).b=s := by rw [← eq,max_self,side]
  have hT : ∀ p, 0<p → |Tq p| ≤ 2*Real.pi := by
    intro p hp
    rw [abs_of_pos (Tq_pos hp)]
    linarith [Tq_le_pi hp,Real.pi_pos]
  open Superexponential.Smoothing.AffineRect in
  have agree : ∀ (p : ℕ) (_ : 0<p) (P : Profile) (z : Pair), z ∉ missed p P →
      coord ((corners hx hy).place (scaledMotion p P (Tq p) 1 z)) =
        Smooth.quarterTurn x y s (coord ((corners hx hy).place z)) := by
    intro p hp P z good
    rw [scaledMotion_quarter hp P z good,(corners hx hy).quarterTurn_conjugate eq,side,L,B]
  open Superexponential.Smoothing.AffineRect in
  obtain ⟨I,hl,hs⟩ := implement_at_speed (corners hx hy) (corners_fit xl hx xr yb hy yt)
    price Tq hT (Smooth.quarterTurn x y s) agree hε
  rw [L,R,B,U] at hl
  exact ⟨I,hl,hs⟩

/-- A smoothed vertical translation by `k` of the strip `a < x < b`, with speed at most `|k|`. -/
theorem strip_speed {a b k ε : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (hε : 0 < ε) :
    ∃ I : SignedImplementation
        (fun x : Torus => wrap ((representative x).1, (representative x).2 +
          if (representative x).1 ∈ Ioo a b then k else 0)) (2*|k|) ε,
      SpeedBound I.backward (fun _ => |k|) := by
  let δ := min ((b-a)/8) (ε/8)
  have hd : 0 < δ := lt_min (by linarith) (by linarith)
  have d1 : δ ≤ (b-a)/8 := min_le_left _ _
  have d2 : δ ≤ ε/8 := min_le_right _ _
  let l := a+δ
  let r := b-2*δ
  have hl : 0 < l := by dsimp [l]; linarith
  have hg : l+δ ≤ r := by dsimp [l,r]; linarith
  have hr : r+δ < 1 := by dsimp [r]; linarith
  let f := fun x => k * Cutoff.periodicWindow l δ r δ x
  have hf : ContDiff ℝ ∞ f := contDiff_const.mul (Cutoff.smooth_periodicWindow hl hd hd hg hr)
  have per : ∀ x (n:ℤ), f (x+n) = f x := by intro x n; simp [f,Cutoff.periodicWindow_add_int]
  let F := fun x : UnitAddCircle => ((f (Shear.repX x)) : UnitAddCircle)
  have mF : Measurable F := (AddCircle.continuous_mk' 1).measurable.comp
      (hf.continuous.measurable.comp Shear.repX_measurable)
  let back := Shear.flow (fun x => -f x) hf.neg (fun x n => by rw [per])
  let U := Icc a (l+δ) ∪ Icc r b
  let E := (fun x : Torus => Shear.repX x.1) ⁻¹' U
  have mU : MeasurableSet U := measurableSet_Icc.union measurableSet_Icc
  have eqE : E = representative ⁻¹' (U ×ˢ (univ : Set ℝ)) := by
    ext x; change Shear.repX x.1 ∈ U ↔ (representative x).1 ∈ U ∧ (representative x).2 ∈ (univ : Set ℝ)
    rw [and_iff_left (Set.mem_univ _)]
    rfl
  have budget : volume E ≤ ENNReal.ofReal ε := by
    rw [eqE,representative_preserving.measure_preimage (mU.prod MeasurableSet.univ).nullMeasurableSet,
      Measure.restrict_apply (mU.prod MeasurableSet.univ)]
    have inc : (U ×ˢ (univ : Set ℝ)) ∩ unitRoot.region ⊆ U ×ˢ Ioc (0:ℝ) 1 :=
      fun _ h => ⟨h.1.1,by simpa [unitRoot,SquareCell.region] using h.2.2⟩
    apply (measure_mono inc).trans
    rw [Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ioc]
    simp only [sub_zero,ENNReal.ofReal_one,mul_one]
    apply (measure_union_le _ _).trans
    rw [Real.volume_Icc,Real.volume_Icc,← ENNReal.ofReal_add (show 0 ≤ l+δ-a by dsimp [l]; linarith)
      (show 0 ≤ b-r by dsimp [r]; linarith)]
    exact ENNReal.ofReal_le_ofReal (by dsimp [l,r]; linarith)
  refine ⟨⟨Shear.onCircle F mF,Shear.onCircle_preserving F mF,back,?_,?_,E,mU.preimage
    (Shear.repX_measurable.comp measurable_fst),?_,?_⟩,?_⟩
  · intro p
    have h : f (Shear.repX ((p 0 : ℝ) : UnitAddCircle)) = f (p 0) :=
      Shear.periodic_eq_of_coe per (AddCircle.coe_equivIoc (a:=(0:ℝ)) (p:=(1:ℝ)))
    ext1
    · change (((Shear.move (fun x => -f x) 1 p) 0 : ℝ) : UnitAddCircle) =
        ((p 0 : ℝ) : UnitAddCircle)
      exact congrArg (fun u : ℝ => (u : UnitAddCircle)) (Shear.move_horizontal _ _ _)
    · change (((Shear.move (fun x => -f x) 1 p) 1 : ℝ) : UnitAddCircle) = _ - F _
      simp [Shear.move,Shear.velocity,PiLp.add_apply,PiLp.smul_apply,F,h,project,planePair,wrap,
        sub_eq_add_neg]
  · obtain ⟨Y,hv,bd⟩ := Shear.pulse_cost hl hd hd hg hr (-k)
    have eq : cost back = cost Y := by
      simp only [cost,hv]; congr 1; ext t; congr 1; ext p
      change gradientSize (fderiv ℝ (Shear.velocity (fun x => -f x)) p) = _
      simp [f,neg_mul]
    simpa [eq] using (show cost back ≤ 2*|-k| from eq.le.trans bd)
  · exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top budget).trans_eq (ENNReal.toReal_ofReal hε.le)
  · intro x hx
    let u := Shear.repX x.1
    have hu : u ∈ Ioc 0 1 := by
      simpa [u,Shear.repX] using ((AddCircle.measurableEquivIoc 1 0) x.1).property
    have exc : u ∉ U := hx
    have value : f u = if u ∈ Ioo a b then k else 0 := by
      by_cases endpt : u = 1
      · have hh : (1:ℝ) ∉ Ioo a b := fun h => by linarith [h.2]
        simp [endpt,f,Cutoff.periodicWindow,hh,Cutoff.outside_window hd hd hg (t:=0) (Or.inl hl.le)]
      have fract : Int.fract u = u := Int.fract_eq_self.2 ⟨hu.1.le,lt_of_le_of_ne hu.2 endpt⟩
      simp only [f,Cutoff.periodicWindow,fract]
      by_cases inside : u ∈ Ioo a b
      · have interior : u ∈ Icc (l+δ) r :=
          ⟨(lt_of_not_ge (fun h => exc (Or.inl ⟨inside.1.le,h⟩))).le,
            (lt_of_not_ge (fun h => exc (Or.inr ⟨h,inside.2.le⟩))).le⟩
        rw [if_pos inside,Cutoff.plateau hd hd interior,mul_one]
      · have outside : u ≤ l ∨ r+δ ≤ u := by
          by_cases left : u ≤ a
          · exact Or.inl (by dsimp [l]; linarith)
          · have hh : b ≤ u := le_of_not_gt (fun h => inside ⟨lt_of_not_ge left,h⟩)
            exact Or.inr (by dsimp [r]; linarith)
        rw [if_neg inside,Cutoff.outside_window hd hd hg outside,mul_zero]
    have ident := wrap_representative x
    ext1
    · exact (congrArg Prod.fst ident).symm
    · change x.2 + ((f u : ℝ) : UnitAddCircle) =
        ((((representative x).2 + (if u ∈ Ioo a b then k else 0)) : ℝ) : UnitAddCircle)
      rw [AddCircle.coe_add, value]
      exact congrArg₂ (· + ·) (congrArg Prod.snd ident).symm rfl
  · intro t _ p
    change ‖(-f (Shear.horizontal p)) • Shear.vertical‖ ≤ |k|
    have w := Cutoff.window_range hd hd hg (Int.fract (Shear.horizontal p))
    have hv : ‖Shear.vertical‖ = 1 := by simp [Shear.vertical]
    rw [norm_smul, hv, mul_one, norm_neg, Real.norm_eq_abs]
    change |k * Cutoff.window l δ r δ (Int.fract (Shear.horizontal p))| ≤ |k|
    rw [abs_mul, abs_of_nonneg w.1]
    exact mul_le_of_le_one_right (abs_nonneg k) w.2

end Superexponential.Smoothing.Speed
