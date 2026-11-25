import Bressan.RepairApproximation

/-! # The repair theorem for a coloring specified on the fundamental square -/
noncomputable section
namespace Bressan.Repair
open MeasureTheory Set
open scoped ENNReal symmDiff

/-- A dyadic density only uses the color inside its root. -/
theorem fractions_congr_on {E F : Set ProductPlane} (n : ℕ) (s : SquareCell)
    (agree : ∀ p ∈ s.region, p ∈ E ↔ p ∈ F) :
    fractions E n s = fractions F n s := by
  induction n generalizing s with
  | zero =>
    have eq : E ∩ s.region = F ∩ s.region := by
      ext p
      constructor
      · exact fun h => ⟨(agree p h.2).mp h.1,h.2⟩
      · exact fun h => ⟨(agree p h.2).mpr h.1,h.2⟩
    simp [fractions,eq]
  | succ n ih =>
    simp only [fractions]
    congr 1
    funext i
    exact ih _ (fun p hp => agree p (s.child_subset i hp))

def fundamentalColor (E : Set ProductPlane) : Set Torus := representative ⁻¹' E

theorem fundamentalColor_fractions (E : Set ProductPlane) (n : ℕ) :
    fractions (wrap ⁻¹' fundamentalColor E) n unitRoot = fractions E n unitRoot := by
  apply fractions_congr_on
  intro p hp
  change representative (wrap p) ∈ E ↔ p ∈ E
  rw [representative_wrap hp]

theorem fundamentalColor_error (E F : Set ProductPlane) (hE : MeasurableSet E)
    (hF : MeasurableSet F) :
    volume (fundamentalColor E ∆ fundamentalColor F) = volume ((E ∆ F) ∩ unitRoot.region) := by
  change volume ((representative ⁻¹' E) ∆ (representative ⁻¹' F)) = _
  rw [← preimage_symmDiff, representative_preserving.measure_preimage (hE.symmDiff hF).nullMeasurableSet,
    Measure.restrict_apply (hE.symmDiff hF)]

/-- A physical-square bound for the ideal color followed by arbitrary
stagewise approximations of the repair word, with the accumulated input
error also expressed on the physical square. -/
theorem fundamental_sparse_word (E : Set ProductPlane) (hE : MeasurableSet E) (n : ℕ)
    (hn : 2*(1/(2:ℝ)^n) ≤ 1/2) (hb : bad (fractions E n unitRoot) ≤ 1/2) :
    ∃ (W : List Stroke) (hw : staysIn W unitRoot.region),
      price W ≤ 24*n*bad (fractions E n unitRoot) ∧
      ∀ (ss : List (ApproxStage (volume : Measure Torus))), ss.map ApproxStage.ideal = quotientWord W hw →
      ∀ F : Set ProductPlane, MeasurableSet F →
        volume ((E ∆ F) ∩ unitRoot.region) + 2*ApproxStage.budget ss ≤
          ENNReal.ofReal ((1/(2:ℝ)^n)^2/32) →
        mixed (project ⁻¹' (ApproxStage.actualMap ss '' fundamentalColor F)) fraction (2*(1/(2:ℝ)^n)) := by
  have q := fundamentalColor_fractions E n
  obtain ⟨W,hw,priceW,terminal⟩ := torus_approximate_sparse_word (fundamentalColor E)
    (representative_preserving.measurable hE) n hn (by rwa [q])
  refine ⟨W,hw,by simpa only [q] using priceW,?_⟩
  intro ss ideal F hF err
  apply terminal ss ideal (fundamentalColor F) (representative_preserving.measurable hF)
  rwa [fundamentalColor_error E F hE hF]

end Bressan.Repair
