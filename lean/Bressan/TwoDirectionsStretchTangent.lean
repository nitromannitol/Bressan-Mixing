import Bressan.TwoDirectionsStretchRatio

/-! # Telescoping the positive log stretch over successive portions -/

noncomputable section
open Set MeasureTheory
open scoped Classical
namespace Bressan.TwoDirections.Stretch

private theorem log_tangent {K q : ℝ} (hK : 0 < K) (hq : 0 ≤ q) :
    Real.log (4+8*q) ≤ Real.log K + 4/K - 1 + 8/K*q := by
  have hy : 0 < 4+8*q := by positivity
  have h := Real.log_le_sub_one_of_pos (div_pos hy hK)
  rw [Real.log_div hy.ne' hK.ne'] at h
  linarith [show (4+8*q)/K = 4/K + 8/K*q by ring]

/-- Nonnegativity of the constant term in the tangent bound for each portion. -/
theorem log_coefficient_nonneg {K : ℝ} (hK : 4 ≤ K) : 0 ≤ Real.log K + 4/K - 1 := by
  have h := Real.log_le_log (by norm_num : (0:ℝ) < 4) hK
  rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow] at h
  norm_num at h
  have h' : 0 < K := by linarith
  linarith [Real.log_two_gt_d9, show 0 ≤ 4/K by positivity]

private theorem portionSum_add (ε : ℝ) (w : List StepMove) (z : Turns.TwoTorus)
    {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    portionSum ε w z a b + portionSum ε w z b c = portionSum ε w z a c :=
  Finset.sum_Ico_consecutive _ hab hbc

/-- Summing the log-radius increments at resets and at the terminal slot bounds the positive stretch. -/
theorem tangent_stretch {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1)
    (w : List StepMove) (hslot : ∀ m ∈ w, m.variation ≤ ε) (p : Pair) :
    let K : ℝ := 4 + scaleCount ε
    positiveStretch ε (compose (w.map StepMove.toMove)) p ≤ turnStretch ε w p +
      portionCount ε w p * (Real.log K + 4/K - 1) + 8/K * portionSum ε w p.1 0 w.length := by
  let K : ℝ := 4+scaleCount ε
  have hK : 4 ≤ K := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hpK : 0 < K := by linarith
  let C := Real.log K + 4/K - 1
  let cQ := 8/K
  have hC : 0 ≤ C := log_coefficient_nonneg hK
  have hcQ : 0 ≤ cQ := by dsimp [cQ]; positivity
  let S := portionStart ε w p
  let R := startRadius ε w p
  let Q := portionSum ε w p.1
  let L (i : ℕ) := Real.log (R i)
  let T (i : ℕ) : ℝ := if hit w p i then
    positiveStretch ε (w.getD i .idle).toMove.map (trajectory w i p.1, trajectory w i p.2) else 0
  let H (i : ℕ) : ℝ := if hit w p i then 1 else 0
  let G (i : ℕ) : ℝ := if completed ε w p i then 1 else 0
  have hR (i : ℕ) : 0 < R i := lt_max_of_lt_right hε
  have hlog (a b : ℕ) : Real.log (R b/R a) = L b-L a := Real.log_div (hR _).ne' (hR _).ne'
  have hsegment (i : ℕ) (hi : i ≤ w.length) :
      let b := if i=w.length ∨ hit w p i then i else i+1
      L b - L (S i) ≤ C + cQ*(Q 0 b-Q 0 (S i)) := by
    let b := if i=w.length ∨ hit w p i then i else i+1
    have hr := portion_ratio_bound hε hε₁ w hslot p hi
    change R b / R (S i) ≤ 4+8*Q (S i) b at hr
    have hh := (Real.log_le_log (div_pos (hR b) (hR _)) hr).trans
      (log_tangent hpK (portionSum_nonneg ε w p.1 (S i) b))
    rw [hlog] at hh
    have hb : i ≤ b := by dsimp [b]; split_ifs <;> omega
    have hadd := portionSum_add ε w p.1 (Nat.zero_le (S i)) ((portionStart_le ..).trans hb)
    change Q 0 (S i) + Q (S i) b = Q 0 b at hadd
    change L b - L (S i) ≤ C + cQ*(Q 0 b-Q 0 (S i))
    rw [← hadd, add_sub_cancel_left]; exact hh
  have hs (i : ℕ) (hi : i ≤ w.length) :
      L (S i) - L 0 - cQ*Q 0 (S i) ≤
        ∑ j ∈ Finset.range i, (T j + (H j + G j)*C) := by
    induction i with
    | zero =>
      have e : S 0 = 0 := rfl
      rw [e]; simp [Q,portionSum]
    | succ i ih =>
      have hil : i < w.length := hi
      have ih := ih hil.le
      have hh := hsegment i hil.le
      rw [Finset.sum_range_succ]
      by_cases hit' : hit w p i
      · have e : S (i+1)=i+1 := if_pos (Or.inl hit')
        have eG : ¬ completed ε w p i := fun h => h.1 hit'
        have hT : L (i+1)-L i ≤ T i := by
          dsimp only [T]; rw [if_pos hit']
          apply le_trans (le_of_eq ?_) (le_max_right _ _)
          rw [← hlog]; congr 1
          dsimp [R,startRadius]
          rw [trajectory_succ,trajectory_succ]
        have hQstep := portionSum_add ε w p.1 (Nat.zero_le i) (Nat.le_succ i)
        have hQle : Q 0 i ≤ Q 0 (i+1) := by
          change Q 0 i + Q i (i+1) = Q 0 (i+1) at hQstep
          linarith [show 0 ≤ Q i (i+1) from portionSum_nonneg ..]
        simp only [if_pos (Or.inr hit' : i=w.length ∨ hit w p i)] at hh
        rw [e]; simp only [H,G,if_pos hit',if_neg eG,add_zero,one_mul]
        linarith [mul_le_mul_of_nonneg_left hQle hcQ]
      · by_cases hcomp : completed ε w p i
        · have e : S (i+1)=i+1 := completion_reset hcomp
          simp only [if_neg (not_or_intro hil.ne hit')] at hh
          rw [e]; simp only [T,H,G,if_neg hit',if_pos hcomp,zero_add,one_mul]
          linarith
        · have noR : ¬reached ε w p (S i) (i+1) := fun h => hcomp ⟨hit',h⟩
          have e : S (i+1) = S i := if_neg (not_or_intro hit' noR)
          simpa only [e,T,H,G,if_neg hit',if_neg hcomp,zero_add,zero_mul,add_zero] using ih
  let n := w.length
  have hh := hsegment n (le_refl _)
  simp only [if_pos (Or.inl rfl : n=w.length ∨ hit w p n)] at hh
  have bound := hs n (le_refl _)
  have tsum : ∑ j ∈ Finset.range n, (T j + (H j + G j)*C) =
      turnStretch ε w p + (hitCount w p + (completions ε w p).card)*C := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_add_distrib]
    have eH : ∑ j ∈ Finset.range n, H j = hitCount w p := by
      unfold hitCount
      rw [Finset.card_filter, Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro i _; by_cases h : hit w p i <;> simp [H,h]
    have eG : ∑ j ∈ Finset.range n, G j = ((completions ε w p).card:ℝ) := by
      unfold completions
      rw [Finset.card_filter, Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro i _; by_cases h : completed ε w p i <;> simp [G,h]
    rw [eH,eG]; rfl
  rw [tsum] at bound
  have hL : L n - L 0 ≤ turnStretch ε w p + portionCount ε w p*C + cQ*Q 0 n := by
    dsimp only [portionCount]; linarith
  have hT : 0 ≤ turnStretch ε w p := Finset.sum_nonneg fun _ _ => by split_ifs <;> first | exact le_rfl | exact stretch_nonneg ..
  have hN : 0 ≤ portionCount ε w p := by unfold portionCount hitCount; positivity
  have hQ : 0 ≤ Q 0 n := portionSum_nonneg ..
  have e : positiveStretch ε (compose (w.map StepMove.toMove)) p = max 0 (L n-L 0) := by
    rw [← hlog]; simp [positiveStretch,R,startRadius,n,trajectory,compose]
  rw [e]; exact max_le (by positivity) hL

end Bressan.TwoDirections.Stretch
