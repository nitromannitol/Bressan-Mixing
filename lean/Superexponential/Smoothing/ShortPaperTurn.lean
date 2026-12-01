import Superexponential.Smoothing.Base
import Superexponential.Smoothing.SpeedTiles
import Superexponential.Smoothing.TurnsConstructionMoves
import Superexponential.Smoothing.TurnsStep1
import Superexponential.Smoothing.FlowDivergence
import Superexponential.Smoothing.TorusArea

/-! Smooth turns on arbitrary rectangles are translations of the local realizations. -/
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal Interval Topology

namespace Superexponential.Smoothing.ShortPaper
open Superexponential.Smoothing.Turns

private def realization (m : Turns.Move) (Z : Set Turns.TwoTorus) (η price : ℝ) : Prop :=
  ∃ (X : IncompressibleFlow) (G : Set Turns.TwoTorus),
    MeasurableSet G ∧ volume.real G < η ∧
    (∀ t p, project p ∉ Z → X.velocity t p = 0) ∧
    (∀ p, project p ∉ G → project (X.trajectory 1 p) = m.map (project p)) ∧
    cost X ≤ price

private theorem project_eq (p : Plane) : project p = Repair.project p := rfl

private theorem project_add (p q : Plane) : project (p + q) = project p + project q := by
  exact Prod.ext (AddCircle.coe_add 1 _ _) (AddCircle.coe_add 1 _ _)

private theorem project_sub (p q : Plane) : project (p - q) = project p - project q := by
  exact Prod.ext (AddCircle.coe_sub 1 _ _) (AddCircle.coe_sub 1 _ _)

private theorem realize_inverse {m : Turns.Move} (hm : m.Valid) {Z : Set Turns.TwoTorus}
    {η price : ℝ} (hη : 0 < η)
    {f : Turns.TwoTorus → Turns.TwoTorus}
    (I : Bands.SignedImplementation f price (η / 2)) (eq : f = m.inv.map)
    (loc : Speed.Localized I.backward (project ⁻¹' Z)) : realization m Z η price := by
  let G := m.map ⁻¹' I.exception
  have hG := (Turns.Move.measurePreserving hm).measurable I.measurableException
  refine ⟨I.backward, G, hG, ?_, loc.velocity_zero, ?_, I.paid⟩
  · rw [measureReal_def, (Turns.Move.measurePreserving hm).measure_preimage
      I.measurableException.nullMeasurableSet, ← measureReal_def]
    exact I.area.trans_lt (by linarith)
  · intro p hp
    rw [project_eq, I.projects, ← project_eq]
    apply I.forward.injective
    rw [MeasurableEquiv.apply_symm_apply, I.agrees _ hp, eq, Turns.Move.inv_map hm]

private theorem origin_half {s t η : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) (ht : t ∈ Ioc (0 : ℝ) 1)
    (hη : 0 < η) :
    realization (.turn 0 0 s t .half) (Turns.rect 0 0 s t) η ((128 * Real.pi) * max s t ^ 2) := by
  have hz : (0 : ℝ) ≤ 0 := le_rfl
  obtain ⟨I, loc, _⟩ := Speed.half_turn_speed hz hs.1 hs.2 hz ht.1 ht.2
    (show 0 < η / 2 by positivity)
  have eq : (fun q => Repair.wrap (Smooth.halfTurn 0 s 0 t (Repair.representative q))) =
      (Turns.Move.turn 0 0 s t .half).inv.map := by
    funext q
    change _ = (Turns.Move.turn 0 0 s t .half).map q
    simpa only [zero_add] using (Turns.turn_map_eq_tc .half hz (by simpa using hs.2)
      hz (by simpa using ht.2) (Smooth.halfTurn 0 (0+s) 0 (0+t))
      (Turns.halfTurn_rotate_tc 0 0 s t) (fun _ hz => Smooth.halfTurn_of_not_mem hz) q).symm
  have hm : (Turns.Move.turn 0 0 s t .half).Valid := ⟨hs, ht, Or.inl rfl⟩
  simpa only [sub_zero] using realize_inverse hm hη I eq (by
    change Speed.Localized I.backward (Repair.project ⁻¹' (Repair.wrap '' Smooth.rect 0 (0 + s) 0 (0 + t)))
    simpa only [zero_add] using loc)

private theorem origin_cw {s η : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) (hη : 0 < η) :
    realization (.turn 0 0 s s .cw) (Turns.rect 0 0 s s) η ((128 * Real.pi) * s ^ 2) := by
  have hz : (0 : ℝ) ≤ 0 := le_rfl
  obtain ⟨I, loc, _⟩ := Speed.quarter_turn_speed hz hz hs.1 (by simpa using hs.2)
    (by simpa using hs.2) (show 0 < η / 2 by positivity)
  have eq : (fun q => Repair.wrap (Smooth.quarterTurn 0 0 s (Repair.representative q))) =
      (Turns.Move.turn 0 0 s s .cw).inv.map := by
    funext q
    change _ = (Turns.Move.turn 0 0 s s .ccw).map q
    exact (Turns.turn_map_eq_tc .ccw hz (by simpa using hs.2) hz (by simpa using hs.2)
      (Smooth.quarterTurn 0 0 s) (Turns.quarterTurn_rotate_tc 0 0 s)
      (fun _ hz => Smooth.quarterTurn_of_not_mem hz) q).symm
  have hm : (Turns.Move.turn 0 0 s s .cw).Valid := ⟨hs, hs, Or.inr rfl⟩
  exact realize_inverse hm hη I eq (by
    exact loc)

private theorem cw_three {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) (q : Turns.TwoTorus) :
    let r := (Turns.Move.turn 0 0 s s .cw).map
    r (r (r q)) = (Turns.Move.turn 0 0 s s .ccw).map q := by
  let m := Turns.Move.turn 0 0 s s .cw
  have hm : m.Valid := ⟨hs, hs, Or.inr rfl⟩
  let Z := Turns.rect 0 0 s s
  have maps (z : Turns.TwoTorus) (hz : z ∈ Z) : m.map z ∈ Z := by
    by_contra hn
    have e := Turns.Move.inv_map hm z
    change (Turns.Move.turn 0 0 s s .ccw).map (m.map z) = z at e
    rw [Turns.Step1.turn_map_of_not_mem hn] at e
    apply hn
    rwa [e]
  change m.map (m.map (m.map q)) = _
  by_cases hq : q ∈ Z
  · rw [Turns.Step1.turn_map_of_mem (maps _ (maps _ hq)), Turns.Step1.turn_map_of_mem (maps _ hq),
      Turns.Step1.turn_map_of_mem hq, Turns.Step1.turn_map_of_mem hq]
    apply Prod.ext <;> simp only [Turns.TurnKind.rotate] <;> abel
  · rw [Turns.Step1.turn_map_of_not_mem hq, Turns.Step1.turn_map_of_not_mem hq,
      Turns.Step1.turn_map_of_not_mem hq, Turns.Step1.turn_map_of_not_mem hq]

private theorem origin_ccw {s η : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) (hη : 0 < η) :
    realization (.turn 0 0 s s .ccw) (Turns.rect 0 0 s s) η ((384 * Real.pi) * s ^ 2) := by
  obtain ⟨X, G, hG, area, loc, agree, paid⟩ := origin_cw hs (show 0 < η / 3 by positivity)
  let m := Turns.Move.turn 0 0 s s .cw
  have preserve := Turns.Move.measurePreserving (m := m) ⟨hs, hs, Or.inr rfl⟩
  let G₁ := m.map ⁻¹' G
  let G₂ := m.map ⁻¹' G₁
  have hG₁ := preserve.measurable hG
  have hG₂ := preserve.measurable hG₁
  let Y := Concatenation.append X (Concatenation.append X X)
  refine ⟨Y, (G ∪ G₁) ∪ G₂, (hG.union hG₁).union hG₂, ?_, ?_, ?_, ?_⟩
  · have a₁ : volume.real G₁ = volume.real G :=
      congrArg ENNReal.toReal (preserve.measure_preimage hG.nullMeasurableSet)
    have a₂ : volume.real G₂ = volume.real G₁ :=
      congrArg ENNReal.toReal (preserve.measure_preimage hG₁.nullMeasurableSet)
    have h₁ := measureReal_union_le (μ := volume) (G ∪ G₁) G₂
    have h₂ := measureReal_union_le (μ := volume) G G₁
    linarith
  · intro t p hp
    change Concatenation.field X (Concatenation.append X X) t p = 0
    simp [Concatenation.field, Concatenation.append, loc _ p hp]
  · intro p hp
    have hg₀ : project p ∉ G := fun h => hp (Or.inl (Or.inl h))
    have hg₁ : m.map (project p) ∉ G := fun h => hp (Or.inl (Or.inr h))
    have hg₂ : m.map (m.map (project p)) ∉ G := fun h => hp (Or.inr h)
    have h₀ := agree p hg₀
    change project (X.trajectory 1 p) = m.map (project p) at h₀
    have h₁ := agree (X.trajectory 1 p) (by rw [h₀]; exact hg₁)
    change project (X.trajectory 1 (X.trajectory 1 p)) = m.map (project (X.trajectory 1 p)) at h₁
    rw [h₀] at h₁
    have h₂ := agree (X.trajectory 1 (X.trajectory 1 p)) (by rw [h₁]; exact hg₂)
    change project (X.trajectory 1 (X.trajectory 1 (X.trajectory 1 p))) =
      m.map (project (X.trajectory 1 (X.trajectory 1 p))) at h₂
    rw [h₁] at h₂
    change project (Concatenation.motion X (Concatenation.append X X) 1 p) = _
    rw [Concatenation.endpoint_motion]
    change project (Concatenation.motion X X 1 (X.trajectory 1 p)) = _
    rw [Concatenation.endpoint_motion, h₂]
    exact cw_three hs (project p)
  · dsimp only [Y]
    rw [Concatenation.cost_append, Concatenation.cost_append]
    linarith

private theorem translateRectangle (a b s t : ℝ) (u : Turns.TwoTorus) :
    u ∈ Turns.rect a b s t ↔ u - ((a : UnitAddCircle), (b : UnitAddCircle)) ∈ Turns.rect 0 0 s t := by
  constructor
  · rintro ⟨⟨x,y⟩, h, rfl⟩
    refine ⟨(x-a, y-b), ?_, by
      exact Prod.ext (AddCircle.coe_sub 1 _ _) (AddCircle.coe_sub 1 _ _)⟩
    constructor <;> constructor
    · linarith [h.1.1]
    · linarith [h.1.2]
    · linarith [h.2.1]
    · linarith [h.2.2]
  · rintro ⟨⟨x,y⟩, h, e⟩
    refine ⟨(x+a, y+b), ?_, ?_⟩
    · constructor <;> constructor
      · linarith [h.1.1]
      · linarith [h.1.2]
      · linarith [h.2.1]
      · linarith [h.2.2]
    · have k := congrArg (fun v : Turns.TwoTorus =>
        v + ((a : UnitAddCircle), (b : UnitAddCircle))) e
      rw [sub_add_cancel] at k
      exact (Prod.ext (AddCircle.coe_add 1 _ _) (AddCircle.coe_add 1 _ _)).trans k

private theorem translated_turn (a b s t : ℝ) (k : Turns.TurnKind) (z : Turns.TwoTorus) :
    (Turns.Move.turn 0 0 s t k).map (z - ((a : UnitAddCircle), (b : UnitAddCircle))) +
      ((a : UnitAddCircle), (b : UnitAddCircle)) = (Turns.Move.turn a b s t k).map z := by
  let v : Turns.TwoTorus := ((a : UnitAddCircle), (b : UnitAddCircle))
  have eq := translateRectangle a b s t z
  by_cases hz : z ∈ Turns.rect a b s t
  · rw [Turns.Step1.turn_map_of_mem (eq.mp hz), Turns.Step1.turn_map_of_mem hz]
    cases k <;> apply Prod.ext <;>
      simp only [Turns.TurnKind.rotate, zero_add, Prod.fst_add, Prod.snd_add,
        Prod.fst_sub, Prod.snd_sub, AddCircle.coe_add] <;> abel
  · rw [Turns.Step1.turn_map_of_not_mem (mt eq.mpr hz), Turns.Step1.turn_map_of_not_mem hz,
      sub_add_cancel]

private def translate (X : IncompressibleFlow) (v : Plane) : IncompressibleFlow where
  velocity := fun t p => X.velocity t (p - v)
  trajectory := fun t p => X.trajectory t (p - v) + v
  smoothVelocity := X.smoothVelocity.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const))
  smoothTrajectory := (X.smoothTrajectory.comp
    (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const))).add contDiff_const
  periodic := fun t p k => by rw [show p + lattice k - v = (p - v) + lattice k by abel, X.periodic]
  equivariant := fun t p k => by
    rw [show p + lattice k - v = (p - v) + lattice k by abel, X.equivariant]
    abel
  initial := by funext p; rw [X.initial]; exact sub_add_cancel _ _
  solves := fun t ht p => by simpa using (X.solves t ht (p - v)).add_const v
  jacobian := fun t ht p => by
    change (fderiv ℝ (fun z => X.trajectory t (z - v) + v) p).toLinearMap.det = 1
    have h := ((Concatenation.smooth_at_time X t).differentiable (by simp) (p - v)).hasFDerivAt
    have d := (h.comp p ((hasFDerivAt_id p).sub_const v)).add_const v
    have eq := d.fderiv
    simp only [ContinuousLinearMap.comp_id] at eq
    change fderiv ℝ (fun z : Plane => X.trajectory t (z - v) + v) p = _ at eq
    rw [eq]
    exact X.jacobian t ht (p - v)
  preservesArea := fun t ht =>
    (measurePreserving_add_right volume v).comp
      ((X.preservesArea t ht).comp (measurePreserving_sub_right volume v))

private theorem translate_cost (X : IncompressibleFlow) (v : Plane) : cost (translate X v) = cost X := by
  unfold cost
  apply intervalIntegral.integral_congr
  intro t _
  let f (p : Plane) := gradientSize (fderiv ℝ (X.velocity t) p)
  have per (p : Plane) (k : Fin 2 → ℤ) : f (p + lattice k) = f p := by
    have eq := fderiv_comp_add_right (𝕜 := ℝ) (f := X.velocity t) (x := p) (lattice k)
    rw [show (fun x => X.velocity t (x + lattice k)) = X.velocity t from funext fun x => X.periodic t x k]
      at eq
    exact congrArg gradientSize eq.symm
  let F (z : Turns.TwoTorus) := f (AffineRect.coord.symm (Repair.representative z))
  have Fm : Measurable F := (Speed.continuous_gradientSize X t).measurable.comp
    (AffineRect.coord.symm.continuous.measurable.comp Repair.representative_measurable)
  have lift (p : Plane) : f p = F (project p) := by
    have eq : Repair.project (AffineRect.coord.symm (Repair.representative (project p))) =
        Repair.project p := by
      change Repair.wrap (Repair.representative (project p)) = project p
      exact Repair.wrap_representative _
    obtain ⟨k, hk⟩ := Periodization.lattice_of_project_eq eq.symm
    conv_lhs => rw [hk]
    exact per _ _
  have deriv_eq (p : Plane) : gradientSize (fderiv ℝ ((translate X v).velocity t) p) =
      f (p - v) := by
    change gradientSize (fderiv ℝ (fun q => X.velocity t (q - v)) p) = _
    rw [show (fun q => X.velocity t (q - v)) = (fun q => X.velocity t (q + -v)) from
      funext (fun q => by rw [sub_eq_add_neg]), fderiv_comp_add_right]
    rfl
  let T : Turns.TwoTorus → Turns.TwoTorus := fun z => z - project v
  have hT : MeasurePreserving T (volume : Measure Turns.TwoTorus) volume :=
    (measurePreserving_sub_right volume (project v).1).prod
      (measurePreserving_sub_right volume (project v).2)
  have pm : MeasurePreserving project (volume.restrict unitCell) volume := TorusArea.project_preserving
  have pushed : MeasurePreserving (T ∘ project) (volume.restrict unitCell) volume := hT.comp pm
  simp_rw [deriv_eq]
  change (∫ p in unitCell, f (p - v)) = ∫ p in unitCell, f p
  simp_rw [lift, project_sub]
  change (∫ p, F ((T ∘ project) p) ∂volume.restrict unitCell) =
    ∫ p, F (project p) ∂volume.restrict unitCell
  have left := integral_map (μ := volume.restrict unitCell)
    pushed.measurable.aemeasurable Fm.aestronglyMeasurable
  have right := integral_map (μ := volume.restrict unitCell)
    pm.measurable.aemeasurable Fm.aestronglyMeasurable
  rw [pushed.map_eq] at left
  rw [pm.map_eq] at right
  exact left.symm.trans right

private theorem translate_realization {a b s t η price : ℝ} {k : Turns.TurnKind}
    (H : realization (.turn 0 0 s t k) (Turns.rect 0 0 s t) η price) :
    realization (.turn a b s t k) (Turns.rect a b s t) η price := by
  obtain ⟨X, G, hG, area, loc, agree, paid⟩ := H
  let v := AffineRect.coord.symm (a, b)
  let T : Turns.TwoTorus → Turns.TwoTorus := fun z => z - project v
  have hT : MeasurePreserving T (volume : Measure Turns.TwoTorus) volume :=
    (measurePreserving_sub_right volume (project v).1).prod
      (measurePreserving_sub_right volume (project v).2)
  have pv : project v = ((a : UnitAddCircle), (b : UnitAddCircle)) := rfl
  refine ⟨translate X v, T ⁻¹' G, hT.measurable hG, ?_, ?_, ?_, ?_⟩
  · rwa [measureReal_def, hT.measure_preimage hG.nullMeasurableSet, ← measureReal_def]
  · intro τ p hp
    change X.velocity τ (p - v) = 0
    apply loc
    rw [project_sub, pv, ← translateRectangle]
    exact hp
  · intro p hp
    have h : project (p - v) ∉ G := by rw [project_sub]; exact hp
    change project (X.trajectory 1 (p - v) + v) = _
    rw [project_add, agree _ h, project_sub, pv]
    exact translated_turn a b s t k (project p)
  · rwa [translate_cost]

/-- Lemma 3.1, smooth realization of a turn on any open torus rectangle. -/
theorem lemma_3_1 :
    ∃ C > (0 : ℝ), ∀ (a₁ a₂ s₁ s₂ : ℝ) (k : Turns.TurnKind),
      (Turns.Move.turn a₁ a₂ s₁ s₂ k).Valid → ∀ η > (0 : ℝ),
        ∃ (X : IncompressibleFlow) (G : Set Turns.TwoTorus),
          MeasurableSet G ∧ volume.real G < η ∧
          (∀ t ∈ Icc (0 : ℝ) 1, ∀ p, divergence (X.velocity t) p = 0) ∧
          (∀ t p, t ∉ Icc (0 : ℝ) 1 ∨ project p ∉ Turns.rect a₁ a₂ s₁ s₂ →
            X.velocity t p = 0) ∧
          (∀ p, project p ∉ G →
            project (X.trajectory 1 p) = (Turns.Move.turn a₁ a₂ s₁ s₂ k).map (project p)) ∧
          cost X ≤ C * max s₁ s₂ ^ 2 := by
  refine ⟨384 * Real.pi, by positivity, ?_⟩
  intro a b s t k hm η hη
  obtain ⟨hs, ht, hk⟩ := hm
  have base : realization (.turn 0 0 s t k) (Turns.rect 0 0 s t) η
      ((384 * Real.pi) * max s t ^ 2) := by
    cases k with
    | half =>
      obtain ⟨X, G, hG, area, loc, agree, paid⟩ := origin_half hs ht hη
      exact ⟨X, G, hG, area, loc, agree, paid.trans (by nlinarith [Real.pi_pos, sq_nonneg (max s t)])⟩
    | ccw =>
      have eq : s = t := hk.resolve_left (by intro h; cases h)
      subst t
      simpa only [max_self] using origin_ccw hs hη
    | cw =>
      have eq : s = t := hk.resolve_left (by intro h; cases h)
      subst t
      obtain ⟨X, G, hG, area, loc, agree, paid⟩ := origin_cw hs hη
      exact ⟨X, G, hG, area, loc, agree,
        paid.trans (by rw [max_self]; nlinarith [Real.pi_pos, sq_nonneg s])⟩
  obtain ⟨X, G, hG, area, loc, agree, paid⟩ := translate_realization (a := a) (b := b) base
  let Y := Concatenation.append X Concatenation.stationary
  refine ⟨Y, G, hG, area, Y.divergence_free, ?_, ?_, ?_⟩
  · intro t p ht
    change deriv Concatenation.first t • X.velocity (Concatenation.first t) p +
      deriv Concatenation.second t • Concatenation.stationary.velocity (Concatenation.second t) p = 0
    have hzero : Concatenation.stationary.velocity (Concatenation.second t) p = 0 := rfl
    rw [hzero, smul_zero, add_zero]
    rcases ht with outside | outside
    · have d : deriv Concatenation.first t = 0 := by
        rcases lt_or_ge t 0 with h | h
        · have eq : Concatenation.first =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) := by
            filter_upwards [gt_mem_nhds h] with x hx
            exact Real.smoothTransition.zero_of_nonpos (by linarith)
          rw [eq.deriv_eq, deriv_const]
        · have ht' : 1 / 3 < t := by
            have : 1 < t := lt_of_not_ge (fun le => outside ⟨h, le⟩)
            linarith
          rw [(Concatenation.first_done ht').deriv_eq, deriv_const]
      rw [d, zero_smul]
    · rw [loc _ _ outside, smul_zero]
  · intro p hp
    change project (Concatenation.motion X Concatenation.stationary 1 p) = _
    rw [Concatenation.endpoint_motion]
    exact agree p hp
  · simpa only [Y, Concatenation.cost_append, Concatenation.stationary_cost, add_zero] using paid

end Superexponential.Smoothing.ShortPaper
