import TwoThirds.ChargeSplit

/-! ## Gap weights on a list of subsegments with specified endpoints -/

noncomputable section
namespace TwoThirds

/-- Truncation at zero lets us split paths without needing order hypotheses
on intermediate lists. On a valid input all gaps are positive. -/
def ChargeDistance (k t : ℕ) (a b : ℝ) : ℝ := ChargeCap (Par.H k) k t (max 0 (b - a))

theorem ChargeDistance.self (k t : ℕ) (a : ℝ) : ChargeDistance k t a a = 0 := by
  simp [ChargeDistance, ChargeCap.zero _ _ (Sec4_H_pos k)]

theorem ChargeDistance.triangle (k t : ℕ) (a b c : ℝ) :
    ChargeDistance k t a c ≤ ChargeDistance k t a b + ChargeDistance k t b c := by
  have h : max 0 (c - a) ≤ max 0 (b - a) + max 0 (c - b) := by
    apply max_le
    · exact add_nonneg (le_max_left _ _) (le_max_left _ _)
    · linarith [le_max_right (0 : ℝ) (b - a), le_max_right (0 : ℝ) (c - b)]
  refine le_trans ?_ (ChargeCap.subadd (Sec4_H_pos k) (le_max_left 0 (b - a))
    (le_max_left 0 (c - b)) k t)
  unfold ChargeDistance ChargeCap
  exact Finset.sum_le_sum fun _ _ => min_le_min h le_rfl

def ChargePath (k t : ℕ) (b : ℝ) : ℝ → Input → ℝ
  | a, [] => ChargeDistance k t a b
  | a, D :: S => ChargeDistance k t a D.left + ChargePath k t b (D.right k t) S

theorem ChargePath.append (k t : ℕ) (a b c : ℝ) (S T : Input) :
    ChargePath k t c a (S ++ T) ≤ ChargePath k t b a S + ChargePath k t c b T := by
  induction S generalizing a with
  | nil =>
    cases T with
    | nil => exact ChargeDistance.triangle k t a b c
    | cons D T =>
      simp only [List.nil_append, ChargePath]
      linarith only [ChargeDistance.triangle k t a b D.left]
  | cons D S ih =>
    simp only [List.cons_append, ChargePath]
    linarith only [ih (D.right k t)]

theorem ChargePath.nonneg (k t : ℕ) (a b : ℝ) (S : Input) :
    0 ≤ ChargePath k t b a S := by
  have h : ∀ x y, 0 ≤ ChargeDistance k t x y :=
    fun x y => ChargeCap.nonneg (Sec4_H_pos k) (le_max_left _ _)
  induction S generalizing a with
  | nil => exact h _ _
  | cons D S ih => exact add_nonneg (h _ _) (ih _)

theorem ChargePath.covers (k t : ℕ) (a b : ℝ) (S : Input) :
    ChargeGaps k t S ≤ ChargePath k t b a S := by
  have h : ∀ x y, 0 ≤ ChargeDistance k t x y :=
    fun x y => ChargeCap.nonneg (Sec4_H_pos k) (le_max_left _ _)
  have aux : ∀ D : Segment, ∀ T : Input, ChargeGaps k t (D :: T) ≤
      ChargePath k t b (D.right k t) T := by
    intro D T
    induction T generalizing D with
    | nil => simpa [ChargeGaps] using ChargePath.nonneg k t (D.right k t) b []
    | cons E T ih =>
      rw [ChargeGaps.cons, ChargePath]
      exact add_le_add (Finset.sum_le_sum fun _ _ => min_le_min (le_max_right _ _) le_rfl) (ih E)
  cases S with
  | nil => simpa [ChargeGaps] using ChargePath.nonneg k t a b []
  | cons D S => exact (aux D S).trans (le_add_of_nonneg_left (h _ _))

theorem ChargePath.exact {k t : ℕ} (D : Segment) (T : Input)
    (h : (D :: T).IsChain fun D E => D.right k t < E.left) :
    ∃ b, ChargePath k t b (D.right k t) T = ChargeGaps k t (D :: T) := by
  induction T generalizing D with
  | nil => exact ⟨D.right k t, by simp [ChargePath, ChargeDistance.self, ChargeGaps]⟩
  | cons E T ih =>
    obtain ⟨h₁,h₂⟩ := List.isChain_cons_cons.mp h
    obtain ⟨b,hb⟩ := ih E h₂
    refine ⟨b, ?_⟩
    rw [ChargePath, ChargeGaps.cons, hb, ChargeDistance, max_eq_right (sub_nonneg.mpr h₁.le)]

theorem ChargePath.of_input {k t : ℕ} {S : Input} (h : IsInput k t S) :
    ∃ a b, ChargePath k t b a S = ChargeGaps k t S := by
  cases S with
  | nil => exact (h.1 rfl).elim
  | cons D S =>
    obtain ⟨b,hb⟩ := ChargePath.exact D S h.2.2.isChain
    exact ⟨D.left, b, by rw [ChargePath, ChargeDistance.self, zero_add, hb]⟩

end TwoThirds
