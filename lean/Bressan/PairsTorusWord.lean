import Bressan.PairsLetters
import Bressan.PairsFinite

/-! The guarded reversal as a composable chronological list of area-preserving
unit-torus letters. A single summed error budget suffices for smoothing both words. -/
noncomputable section
namespace Bressan.Pairs
open Set MeasureTheory Bressan.Schedule Bressan.Repair Bressan.Parameters
open scoped symmDiff
variable (P : ℝ) [Fact (0 < P)]

theorem execute_quotientTickets {B : ℤ} (hB : 64 ≤ B) (bp : 0 < B) (d : AddCircle P) (top : ℕ)
    (fit : P=(period B top:ℝ)) (w : List Ticket) (pop : ∀ t ∈ w, t ∈ Ticket.population B top) (q : Torus) :
    torusRaw P (torusRun (w.map (quotientTicket P hB bp d top fit)) q) =
      Ticket.execute bp (actualRotations P bp) d top ∅ w (torusRaw P q) := by
  induction w generalizing q with
  | nil => rfl
  | cons t w ih =>
    change torusRaw P (torusRun _ (quotientTicket P hB bp d top fit t q)) = _
    rw [ih (fun u hu => pop u (List.mem_cons_of_mem _ hu)),torusRaw_quotientTicket P hB bp d top fit t (pop t (by simp))]
    exact (Ticket.execute_append bp (actualRotations P bp) d top ∅ [t] w (torusRaw P q)).symm

theorem torusRun_append (a b : List (Torus ≃ᵐ Torus)) (q : Torus) :
    torusRun (a++b) q = torusRun b (torusRun a q) := by
  induction a generalizing q with
  | nil => rfl
  | cons a l ih => exact ih (a q)

theorem torusRun_reverse (w : List (Torus ≃ᵐ Torus)) :
    torusRun (w.reverse.map MeasurableEquiv.symm) = (torusRun w).symm := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    ext1; funext q
    simp only [List.reverse_cons,List.map_append,List.map_cons,List.map_nil,torusRun_append,ih]
    rfl

def reverseTickets {B : ℤ} (hB : 64 ≤ B) (bp : 0 < B) (top : ℕ) (fit : P=(period B top:ℝ)) :=
  ((Ticket.diary B top).map (quotientTicket P hB bp ((2*(B:ℝ):ℝ):AddCircle P) top fit)).reverse.map
    MeasurableEquiv.symm

theorem reverseTickets_run {B : ℤ} (hB : 64 ≤ B) (ev : 2 ∣ B) (bp : 0 < B) (top : ℕ)
    (fit : P=(period B top:ℝ)) :
    torusRun (reverseTickets P hB bp top fit) = (guardedEquiv P hB ev bp top fit).symm := by
  unfold reverseTickets
  rw [torusRun_reverse]
  congr 1
  ext1; funext q
  let t := torusRun ((Ticket.diary B top).map (quotientTicket P hB bp ((2*(B:ℝ):ℝ):AddCircle P) top fit)) q
  have raw : torusRaw P t = guardedEndpoint P bp top (torusRaw P q) :=
    execute_quotientTickets P hB bp _ top fit _ (fun u hu => (Ticket.mem_diary ..).mp hu) q
  exact (rawTorus_torusRaw P t).symm.trans (congrArg (rawTorus P) raw)

def parameterTickets (k : ℕ) : List (Torus ≃ᵐ Torus) :=
  reverseTickets (rawPeriod k) (base_ge k) (base_pos k) (topIndex k) (rawPeriod_calendar k)

theorem parameterTickets_image (k : ℕ) :
    torusRun (parameterTickets k) '' quotientHalfBand = reversedParameterColor k := by
  unfold parameterTickets
  rw [reverseTickets_run _ _ (base_even k)]
  rfl

/-- The two exact physical lists, with area tolerance on the sum of both
stagewise approximations. The conclusion concerns every lifted disk. -/
theorem approximate_guarded_repair (k : ℕ) :
    ∃ (W : List Repair.Stroke) (hw : staysIn W unitRoot.region),
      price W ≤ (2496/Real.log 2)*((stages k:ℝ)/base k)*Real.log (1/Parameters.radius k) ∧
      ∀ (gs ss : List (ApproxStage (volume : Measure Torus))),
        gs.map ApproxStage.ideal = parameterTickets k →
        ss.map ApproxStage.ideal = quotientWord W hw →
        2*ApproxStage.budget gs + 2*ApproxStage.budget ss ≤
          ENNReal.ofReal ((Parameters.radius k)^2/128) →
        mixed (project ⁻¹' (ApproxStage.actualMap ss '' (ApproxStage.actualMap gs '' quotientHalfBand)))
          fraction (Parameters.radius k) := by
  obtain ⟨W,hw,hc,mix⟩ := parameter_repair k
  refine ⟨W,hw,hc,?_⟩
  intro gs ss guarded repair err
  apply mix ss repair _ ((ApproxStage.actualMap gs).measurableSet_image.mpr quotientHalfBand_measurable)
  have approx := ApproxStage.final_color_error gs quotientHalfBand
  rw [ApproxStage.idealMap_eq_torusRun,guarded,parameterTickets_image] at approx
  exact (add_le_add approx (le_refl _)).trans err

end Bressan.Pairs
