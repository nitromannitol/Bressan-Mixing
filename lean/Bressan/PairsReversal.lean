import Bressan.PairsPeriod
import Bressan.RepairFundamental
import Bressan.RepairFlowColor

/-! Transport of the prescribed half-band under the inverse physical calendar. -/
noncomputable section
namespace Bressan.Pairs
open Set MeasureTheory Bressan.Schedule Bressan.Repair

private theorem quotientHalfBand_iff (q : Torus) :
    q ∈ quotientHalfBand ↔ Int.fract (representative q).2 ∈ Ioo 0 (1/2:ℝ) := by
  let p := representative q
  have eq : q = wrap p := (wrap_representative q).symm
  change q ∈ quotientHalfBand ↔ Int.fract p.2 ∈ Ioo 0 (1/2:ℝ)
  conv_lhs => rw [eq]
  change (AddCircle.equivIco 1 0 (QuotientAddGroup.mk p.2) : ℝ) ∈ Ioo 0 (1/2:ℝ) ↔ _
  rw [AddCircle.coe_equivIco_mk_apply]
  simp

variable (P : ℝ) [hP : Fact (0 < P)]

theorem rawTorus_halfBand (a : ℝ × AddCircle P) (ha : a.1 ∈ Ioc 0 P) :
    rawTorus P a ∈ quotientHalfBand ↔ phaseOf P P a ∈ Ioo 0 (1/2:ℝ) := by
  let q := rawTorus P a
  have eq : sample P (representative q) = a := (torusRaw_eq_sample P q).symm.trans (torusRaw_rawTorus P a ha)
  have phase := phaseOf_lift P hP.out 1 (by simp : P=(1:ℕ)*P) (congrArg Prod.snd eq)
  change phaseOf P P a = Int.fract ((representative q).2*P/P) at phase
  rw [mul_div_cancel_right₀ _ hP.out.ne'] at phase
  rw [quotientHalfBand_iff,phase]

def quotientForward {B : ℤ} (bp : 0 < B) (top : ℕ) (q : Torus) : Torus :=
  rawTorus P (guardedEndpoint P bp top (torusRaw P q))

def guardedReverse {B : ℤ} (bp : 0 < B) (top : ℕ) :=
  reverseWord P bp ((2*(B:ℝ):ℝ):AddCircle P) top ∅ (Ticket.diary B top)

def quotientReverse {B : ℤ} (bp : 0 < B) (top : ℕ) (q : Torus) : Torus :=
  rawTorus P (guardedReverse P bp top (torusRaw P q))

theorem quotient_inverse {B : ℤ} (hB : 64 ≤ B) (ev : 2 ∣ B) (bp : 0 < B)
    (top : ℕ) (fit : P=(period B top:ℝ)) :
    Function.LeftInverse (quotientReverse P bp top) (quotientForward P bp top) ∧
    Function.RightInverse (quotientReverse P bp top) (quotientForward P bp top) := by
  have ⟨left,right⟩ := inverse_word P bp ((2*(B:ℝ):ℝ):AddCircle P) top ∅ (Ticket.diary B top)
  change Function.LeftInverse (guardedReverse P bp top) (guardedEndpoint P bp top) at left
  change Function.RightInverse (guardedReverse P bp top) (guardedEndpoint P bp top) at right
  have box := guardedEndpoint_box P hB ev bp top fit
  constructor
  · intro q
    have step := (box _).mpr (torusRaw_box P q)
    unfold quotientForward quotientReverse
    rw [torusRaw_rawTorus P _ step,left,rawTorus_torusRaw]
  · intro q
    have endGood := torusRaw_box P q
    have step : (guardedReverse P bp top (torusRaw P q)).1 ∈ Ioc 0 P := (box _).mp (by rwa [right])
    unfold quotientForward quotientReverse
    rw [torusRaw_rawTorus P _ step,right,rawTorus_torusRaw]

/-- The actual reversed ticket word sends the original half-band to the exact
measurable quotient coloring supplied to the sparse repair theorem. -/
theorem reversed_halfBand_image {B : ℤ} (hB : 64 ≤ B) (ev : 2 ∣ B) (bp : 0 < B)
    (top : ℕ) (fit : P=(period B top:ℝ)) :
    quotientReverse P bp top '' quotientHalfBand = representative ⁻¹' unitGuardedBlue P bp top := by
  have inv := quotient_inverse P hB ev bp top fit
  have col (q : Torus) : quotientForward P bp top q ∈ quotientHalfBand ↔
      q ∈ representative ⁻¹' unitGuardedBlue P bp top := by
    have hi := (guardedEndpoint_box P hB ev bp top fit _).mpr (torusRaw_box P q)
    unfold quotientForward
    rw [rawTorus_halfBand P _ hi,torusRaw_eq_sample]
    rfl
  ext q
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact (col _).mp (by rwa [inv.2 p])
  · intro h
    exact ⟨_,(col q).mpr h,inv.1 q⟩

end Bressan.Pairs
