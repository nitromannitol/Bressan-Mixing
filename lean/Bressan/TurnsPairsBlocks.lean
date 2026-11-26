import Bressan.TurnsPairsDefs

/-! # Step 2 of the proof of Lemma 4 of the paper *Mixing by turns and shears*

Between two consecutive elements `a₁ < a₂` of `{0} ∪ Λ(z) ∪ Λ(w) ∪ {N + 1}`, every map is a vertical
shear or a turn that fixes both points, so the horizontal coordinates `x₁` of `z_{a₁}` and `x₂` of
`w_{a₁}` do not change and the truncated distance grows by at most
`|∑ (g_k(x₁) - g_k(x₂))| ≤ ω(a₁, a₂; Γ)`, for an arc `Γ` of `𝒟` that contains lifts of `x₁` and `x₂`
and has length at most `4 d_ε(z_{a₁}, w_{a₁})`. Hence the increase over this interval is at most
`log (1 + 4 ω*(a₁, a₃; x₁))`, where `a₃` is the least element of `Λ(z) ∪ {N + 1}` larger than `a₁`
when `a₁ ∈ {0} ∪ Λ(z)` (and symmetrically for `w`), and the sum of the increases at the shear steps
is at most `Ω(z) + Ω(w)`. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace Bressan.Turns

/-- Step 2 of the proof of Lemma 4: the sum of the increases of `log d_ε` at the steps at which a
vertical shear acts is at most `Ω(z) + Ω(w)`. -/
theorem shear_steps_le {ε : ℝ} (hε : 0 < ε) {ms : List Move} (hv : ∀ m ∈ ms, m.Valid)
    (z w : TwoTorus) :
    ∑ k ∈ (Finset.Icc 1 ms.length).filter (fun k => (stepMove ms k).isTurn = false),
      stepIncrease ε ms k z w ≤ bigOmega ε ms z + bigOmega ε ms w := by
  sorry

end Bressan.Turns
