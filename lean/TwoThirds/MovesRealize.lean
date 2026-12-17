import TwoThirds.MovesMeasure
import TwoThirds.AmbrosioShift
import TwoThirds.AmbrosioHalfStab
import TwoThirds.HalfFieldTV
import Superexponential.Ambrosio.Main

/-!
# The approximate realization of a single move: the shift and the half turn (Ambrosio route)

`MovesM_approxCompose` reduces `ApproxCompose` to `∃ C > 0, ∀ m, m.Valid → MoveRealizable C m`.

* `MovesR_of_field`: the proof of Superexponential's `approxRealizes_move` for one field `v`.
  Suppose `v` is measurable, bounded and divergence-free, `|Dv|(𝕋²) ≤ c`, and the flows of its
  mollifications converge in measure to `f`. Then `f` is realized approximately at cost `c`, through the
  proved `mollifySmooth`, `mollifyDivergenceFree`, `mollifyCost`, `flowsOfFields` and `flowsDescend`.
* `shift_realizable`: the field `shiftField α β (-s)`, of total variation `≤ 2|s| = cost`
  (`totalVariation_shiftField_le`), and `shift_stability`.
* `half_realizable`: the field `halfField`, of total variation `≤ 16 max(w, h)² = 16 cost`
  (`halfField_tv`), and `half_stability`.
* `approxCompose_of_slide`: `ApproxCompose`, if every valid slide is realizable with some constant.
  The constant used is `max C 16`.
-/

noncomputable section

open Set MeasureTheory

namespace TwoThirds

open Superexponential (TwoTorus Plane project shiftField)
open Superexponential.Ambrosio (ApproxRealizes MollifiedFlowsConverge)

/-- A move is realized approximately, to every precision, at cost `C` times its cost. -/
def MoveRealizable (C : ℝ) (m : Move) : Prop :=
  ∀ ε > (0 : ℝ), ApproxRealizes m.map ε ε (C * m.cost)

open Superexponential Superexponential.Ambrosio in
/-- **One field** (the proof of `approxRealizes_move`). Suppose a measurable, bounded, divergence-free field
has total variation at most `c`, and the flows of its mollifications converge to `f`. Then `f` is realized
approximately at cost `c`. -/
theorem MovesR_of_field {f : TwoTorus → TwoTorus} (hf : Measurable f) {v : TwoTorus → Plane}
    (meas : Measurable v) (bd : ∃ B, ∀ z, ‖v z‖ ≤ B) (div : DivergenceFree v) {c : ℝ}
    (hc : 0 ≤ c) (tv : totalVariation v ≤ ENNReal.ofReal c)
    (conv : MollifiedFlowsConverge (v ∘ project) (fun x => f (project x))) {ε : ℝ} (hε : 0 < ε) :
    ApproxRealizes f ε ε c := by
  obtain ⟨δ₀, hδ₀, conv⟩ := conv ε hε
  set δ := δ₀ / 2 with hδdef
  have hδ : δ ∈ Ioo (0 : ℝ) δ₀ := ⟨by positivity, by linarith⟩
  set w := mollify δ (v ∘ project) with hw
  obtain ⟨wsmooth, wper⟩ := mollifySmooth v meas bd δ hδ.1
  have wdiv := mollifyDivergenceFree v meas bd div δ hδ.1
  have wcost := mollifyCost v meas bd δ hδ.1
  obtain ⟨X, hXcost, φ, hφ, hXφ⟩ := flowsOfFields w wsmooth wper wdiv
  obtain ⟨Φ, hΦ, hcomm⟩ := flowsDescend w wsmooth wper wdiv φ hφ
  refine ⟨X, Φ, hΦ, fun p => by rw [hXφ, hcomm], ?_, ?_⟩
  · have hS : MeasurableSet {z | ε ≤ dist (Φ z) (f z)} :=
      measurableSet_le measurable_const (Φ.measurable.dist hf)
    have hcell := Smoothing.TorusArea.cell_volume hS
    have heq : project ⁻¹' {z | ε ≤ dist (Φ z) (f z)} ∩ unitCell =
        {x | x ∈ unitCell ∧ ε ≤ dist (project (φ 1 x)) (f (project x))} := by
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_setOf_eq, hcomm]
      exact and_comm
    have hfin : volume {x | x ∈ unitCell ∧ ε ≤ dist (project (φ 1 x)) (f (project x))} ≠ ⊤ :=
      ne_top_of_le_ne_top volume_unitCell_ne_top (measure_mono fun x hx => hx.1)
    have hbound := conv δ hδ φ hφ
    change volume {z | ε ≤ dist (Φ z) (f z)} ≤ _
    rw [← hcell]
    change volume (project ⁻¹' {z | ε ≤ dist (Φ z) (f z)} ∩ unitCell) ≤ _
    rw [heq, ← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal hbound
  · have := wcost.trans tv
    rw [ENNReal.ofReal_le_ofReal_iff hc] at this
    exact hXcost.trans this

/-- The cost of a valid move is nonnegative. -/
theorem MovesR_cost_nonneg {m : Move} (hm : m.Valid) : 0 ≤ m.cost := by
  cases m with
  | shift α β s => simp only [Move.cost]; positivity
  | half x y w h => simp only [Move.cost]; positivity
  | slide x y W h a cw =>
    obtain ⟨hW, -, ha, -, -⟩ := hm
    have h1 := mul_pos ha hW
    have h2 := sq_nonneg h
    simp only [Move.cost]
    linarith

/-- **Every valid shift is realizable**, with constant `16` (in fact `1`: `|Dv| ≤ 2|s| = cost`). -/
theorem shift_realizable (α β s : ℝ) (hv : (Move.shift α β s).Valid) :
    MoveRealizable 16 (Move.shift α β s) := by
  intro ε hε
  have hv' := hv
  obtain ⟨h₁, h₂⟩ := hv'
  have hc : 0 ≤ 16 * (Move.shift α β s).cost := by simp only [Move.cost]; positivity
  refine MovesR_of_field (MovesM_mp hv).measurable (Superexponential.measurable_shiftField α β (-s))
    ⟨|-s|, Superexponential.norm_shiftField_le α β (-s)⟩
    (Superexponential.divergenceFree_shiftField α β (-s)) hc
    ((Superexponential.totalVariation_shiftField_le (-s) h₁ h₂).trans
      (ENNReal.ofReal_le_ofReal ?_)) (shift_stability α β s hv) hε
  simp only [Move.cost, abs_neg]
  nlinarith [abs_nonneg s]

/-- **Every valid half turn is realizable**, with constant `16`: `|Dv| ≤ 16 max(w, h)² = 16 cost`. -/
theorem half_realizable (x y w h : ℝ) (hv : (Move.half x y w h).Valid) :
    MoveRealizable 16 (Move.half x y w h) := by
  intro ε hε
  have hv' := hv
  obtain ⟨hw, hw1, hh, hh1⟩ := hv'
  have hc : 0 ≤ 16 * (Move.half x y w h).cost := by simp only [Move.cost]; positivity
  have htv : Superexponential.totalVariation (halfField x y w h) ≤
      ENNReal.ofReal (16 * (Move.half x y w h).cost) :=
    halfField_tv x y w h hw hw1 hh hh1
  exact MovesR_of_field (MovesM_mp hv).measurable (halfField_measurable x y w h)
    ⟨_, halfField_bounded x y w h hw hh⟩ (halfField_divFree x y w h hw hw1 hh hh1) hc htv
    (half_stability x y w h hv) hε

/-- **`ApproxCompose` from the slides**: if every valid slide is realizable with some constant `C`,
then `ApproxCompose` holds, with the constant `max C 16` for all three moves. -/
theorem approxCompose_of_slide
    (hslide : ∃ C > (0 : ℝ), ∀ (x y W h a : ℝ) (cw : Bool), (Move.slide x y W h a cw).Valid →
      MoveRealizable C (Move.slide x y W h a cw)) :
    ApproxCompose := by
  obtain ⟨C, hC, hs⟩ := hslide
  refine MovesM_approxCompose ⟨max C 16, lt_of_lt_of_le hC (le_max_left _ _), fun m hm ε hε => ?_⟩
  have hcost := MovesR_cost_nonneg hm
  cases m with
  | shift α β s =>
    exact (shift_realizable α β s hm ε hε).mono le_rfl le_rfl
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hcost)
  | half x y w h =>
    exact (half_realizable x y w h hm ε hε).mono le_rfl le_rfl
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hcost)
  | slide x y W h a cw =>
    exact (hs x y W h a cw hm ε hε).mono le_rfl le_rfl
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hcost)

end TwoThirds
