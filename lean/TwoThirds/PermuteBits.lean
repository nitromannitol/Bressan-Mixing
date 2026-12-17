import TwoThirds.Permute

/-!
# Lemma 2.2(a): the bit lemmas for the layers `Perm_Hl` (tex 181)

`x ^^^ 2^i` is `x - 2^i` or `x + 2^i` according to bit `i` (`Perm_xor_two_pow`). The exchange
`Perm_tq B` of the bits `B` and `B - 1` is an involution, carries `flipBit (B - 1)` to `flipBit B`
and `low (B - 1)` to `low B`; hence `Perm_Hl B c = τ ∘ Perm_Hl (B - 1) (c ∘ τ) ∘ τ` with `τ` the
exchange on the first coordinate (`Perm_hl_conj`).
-/

namespace TwoThirds

open Benes (flipBit low testBit_flipBit flipBit_val testBit_flipBit_ne)

theorem Perm_bit_pred {m : ℕ} (hm : m % 2 = 1) (k : ℕ) :
    (m - 1).testBit k = (m.testBit k ^^ decide (k = 0)) := by
  cases k with
  | zero =>
    have : (m - 1) % 2 = 0 := by omega
    simp [Nat.testBit_zero, hm, this]
  | succ k =>
    rw [Nat.testBit_succ, Nat.testBit_succ, show (m - 1) / 2 = m / 2 by omega]
    simp

theorem Perm_bit_succ {m : ℕ} (hm : m % 2 = 0) (k : ℕ) :
    (m + 1).testBit k = (m.testBit k ^^ decide (k = 0)) := by
  cases k with
  | zero =>
    have : (m + 1) % 2 = 1 := by omega
    simp [Nat.testBit_zero, hm, this]
  | succ k =>
    rw [Nat.testBit_succ, Nat.testBit_succ, show (m + 1) / 2 = m / 2 by omega]
    simp

/-- Bit `i` is the parity of `x / 2^i`. -/
theorem Perm_testBit_div (x i : ℕ) : x.testBit i = decide (x / 2 ^ i % 2 = 1) := by
  rw [← Nat.testBit_zero, Nat.testBit_div_two_pow, zero_add]

/-- The key bit lemma: `x ^^^ 2^i` subtracts or adds `2^i` according to bit `i`. -/
theorem Perm_xor_two_pow (x i : ℕ) :
    x ^^^ 2 ^ i = if x.testBit i then x - 2 ^ i else x + 2 ^ i := by
  have hx : 2 ^ i * (x / 2 ^ i) + x % 2 ^ i = x := Nat.div_add_mod x (2 ^ i)
  have hr : x % 2 ^ i < 2 ^ i := Nat.mod_lt _ (by positivity)
  have hb := Perm_testBit_div x i
  generalize hmd : x / 2 ^ i = m at hx hb
  generalize hrd : x % 2 ^ i = r at hx hr
  have key : ∀ M : ℕ, (∀ k, M.testBit k = (m.testBit k ^^ decide (k = 0))) →
      x ^^^ 2 ^ i = 2 ^ i * M + r := by
    intro M hM
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_xor, Nat.testBit_two_pow, ← hx, Nat.testBit_two_pow_mul_add _ hr,
      Nat.testBit_two_pow_mul_add _ hr]
    by_cases hj : j < i
    · simp [hj, show i ≠ j by omega]
    · have e : (j - i = 0) ↔ (i = j) := by omega
      simp only [hj, if_false, hM, e]
  split_ifs with h
  · have hm : m % 2 = 1 := by rw [hb] at h; simpa using h
    have h1 : 1 ≤ m := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hm
    have e : 2 ^ i * m = 2 ^ i * (m - 1) + 2 ^ i := by
      rw [← Nat.mul_add_one, Nat.sub_add_cancel h1]
    rw [key (m - 1) (Perm_bit_pred hm)]
    omega
  · have hm : m % 2 = 0 := by rw [hb] at h; simp at h; omega
    have e : 2 ^ i * (m + 1) = 2 ^ i * m + 2 ^ i := Nat.mul_add_one _ _
    rw [key (m + 1) (Perm_bit_succ hm)]
    omega

variable {d : ℕ}

theorem Perm_flipBit_val {i : ℕ} (h : i < d) (x : Fin (2 ^ d)) :
    (flipBit i x).val = if x.val.testBit i then x.val - 2 ^ i else x.val + 2 ^ i := by
  rw [flipBit_val h, Perm_xor_two_pow]

theorem Perm_low_val {i : ℕ} (h : i < d) (x : Fin (2 ^ d)) :
    (low i x).val = if x.val.testBit i then x.val - 2 ^ i else x.val := by
  unfold low
  split_ifs with hb
  · rw [Perm_flipBit_val h, if_pos hb]
  · rfl

theorem Perm_testBit_low {i : ℕ} (h : i < d) (x : Fin (2 ^ d)) (j : ℕ) :
    (low i x).val.testBit j = (x.val.testBit j && !decide (i = j)) := by
  unfold low
  split_ifs with hb
  · rw [testBit_flipBit h]
    by_cases hij : i = j
    · subst hij; simp [hb]
    · simp [hij]
  · by_cases hij : i = j
    · subst hij; simp [hb]
    · simp [hij]

/-- The exchange of the bits `B` and `B - 1`. -/
def Perm_tq (B : ℕ) (x : Fin (2 ^ d)) : Fin (2 ^ d) :=
  if x.val.testBit B = x.val.testBit (B - 1) then x else flipBit B (flipBit (B - 1) x)

/-- The transposition of the positions `B` and `B - 1`. -/
def Perm_tj (B j : ℕ) : ℕ := if j = B then B - 1 else if j = B - 1 then B else j

section
variable {B : ℕ} (hB : 1 ≤ B) (hBd : B < d)
include hB hBd

theorem Perm_testBit_tq (x : Fin (2 ^ d)) (j : ℕ) :
    (Perm_tq B x).val.testBit j = x.val.testBit (Perm_tj B j) := by
  have h1 : B - 1 < d := by omega
  unfold Perm_tq Perm_tj
  by_cases he : x.val.testBit B = x.val.testBit (B - 1)
  · rw [if_pos he]
    by_cases hjB : j = B
    · subst hjB; rw [if_pos rfl]; exact he
    · rw [if_neg hjB]
      by_cases hj1 : j = B - 1
      · subst hj1; rw [if_pos rfl]; exact he.symm
      · rw [if_neg hj1]
  · rw [if_neg he, testBit_flipBit hBd, testBit_flipBit h1]
    by_cases hjB : j = B
    · subst hjB
      rw [if_pos rfl]
      revert he
      cases x.val.testBit j <;> cases x.val.testBit (j - 1) <;> simp [show j - 1 ≠ j by omega]
    · rw [if_neg hjB]
      by_cases hj1 : j = B - 1
      · subst hj1
        rw [if_pos rfl]
        revert he
        cases x.val.testBit B <;> cases x.val.testBit (B - 1) <;> simp [show B ≠ B - 1 by omega]
      · rw [if_neg hj1]
        simp [Ne.symm hjB, Ne.symm hj1]

theorem Perm_tj_tj (j : ℕ) : Perm_tj B (Perm_tj B j) = j := by
  unfold Perm_tj; split_ifs <;> omega

theorem Perm_tq_tq (x : Fin (2 ^ d)) : Perm_tq B (Perm_tq B x) = x :=
  Fin.ext (Nat.eq_of_testBit_eq fun j => by
    rw [Perm_testBit_tq hB hBd, Perm_testBit_tq hB hBd, Perm_tj_tj hB hBd])

theorem Perm_tj_dec (j : ℕ) : decide (B - 1 = Perm_tj B j) = decide (B = j) := by
  have : (B - 1 = Perm_tj B j) ↔ (B = j) := by unfold Perm_tj; split_ifs <;> omega
  simp only [this]

theorem Perm_tq_flip (x : Fin (2 ^ d)) :
    Perm_tq B (flipBit (B - 1) x) = flipBit B (Perm_tq B x) :=
  Fin.ext (Nat.eq_of_testBit_eq fun j => by
    rw [Perm_testBit_tq hB hBd, testBit_flipBit (by omega), testBit_flipBit hBd,
      Perm_testBit_tq hB hBd, Perm_tj_dec hB hBd])

theorem Perm_low_conj (x : Fin (2 ^ d)) :
    low B x = Perm_tq B (low (B - 1) (Perm_tq B x)) :=
  Fin.ext (Nat.eq_of_testBit_eq fun j => by
    rw [Perm_testBit_low hBd, Perm_testBit_tq hB hBd, Perm_testBit_low (by omega),
      Perm_testBit_tq hB hBd, Perm_tj_tj hB hBd, Perm_tj_dec hB hBd])

end

/-- The exchange of the bits `B` and `B - 1` of the first coordinate. -/
def Perm_tqI {n : ℕ} (B : ℕ) (ι : Perm_Idx n) : Perm_Idx n := (Perm_tq B ι.1, ι.2)

theorem Perm_hl_conj {n B : ℕ} (hB : 1 ≤ B) (hBn : B < n) (c : Perm_Idx n → Bool) :
    Perm_Hl B c = Perm_tqI B ∘ Perm_Hl (B - 1) (c ∘ Perm_tqI B) ∘ Perm_tqI B := by
  funext ι
  obtain ⟨u, v⟩ := ι
  simp only [Function.comp_apply, Perm_Hl, Perm_tqI]
  rw [← Perm_low_conj hB hBn u]
  by_cases hc : c (low B u, v) = true
  · simp only [hc, if_true, Perm_tq_flip hB hBn, Perm_tq_tq hB hBn]
  · simp only [if_neg hc, Perm_tq_tq hB hBn]

end TwoThirds
