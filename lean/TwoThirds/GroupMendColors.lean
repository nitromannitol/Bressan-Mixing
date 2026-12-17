import TwoThirds.GroupMendMaps

/-!
The first and third quarters are the positive stripes after recutting vertically. On ℒ the
original horizontal stripes already have those colors, and on ℛ they have the opposite colors.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Classical

namespace TwoThirds

open Superexponential (TwoTorus)

theorem GroupMend_floor_quarters (v : ℝ) {m : ℕ} (_hm : 0 < m) :
    ⌊(m : ℝ) * v⌋ = ⌊(m : ℝ) * Int.fract v⌋ + (m : ℤ) * ⌊v⌋ := by
  have he : (m : ℝ) * v = (m : ℝ) * Int.fract v + (((m : ℤ) * ⌊v⌋ : ℤ) : ℝ) := by
    rw [Int.fract, Int.cast_mul, Int.cast_natCast]
    ring
  rw [he, Int.floor_add_intCast]

theorem GroupMend_base_frac (H : ℝ) (z : TwoTorus) :
    z ∈ GroupMend_base H ↔ Int.fract (rep z.2 / H) < 1 / 2 := by
  let v := rep z.2 / H
  let f := Int.fract v
  have h0 : 0 ≤ f := Int.fract_nonneg _
  have h1 : f < 1 := Int.fract_lt_one _
  have e := GroupMend_floor_quarters v (m := 2) (by norm_num)
  push_cast at e
  have hF : ⌊2 * f⌋ = if f < 1 / 2 then 0 else 1 := by
    split_ifs with h
    · exact Int.floor_eq_iff.2 ⟨by norm_num; linarith, by norm_num; linarith⟩
    · exact Int.floor_eq_iff.2 ⟨by norm_num; linarith, by norm_num; linarith⟩
  change Even ⌊2 * rep z.2 / H⌋ ↔ f < 1 / 2
  have hv : 2 * rep z.2 / H = 2 * v := by dsimp [v]; ring
  rw [hv, e]
  change Even (⌊2 * f⌋ + 2 * ⌊v⌋) ↔ f < 1 / 2
  rw [hF, Int.even_add, iff_true_intro (even_two_mul ⌊v⌋)]
  split_ifs <;> simp_all only [show Even (0 : ℤ) by decide, Int.not_even_one, iff_self, iff_true]

theorem GroupMend_recut_base {H : ℝ} (hH : 0 < H) (z : TwoTorus) :
    z ∈ GroupMend_base (H / 2) ↔ (z ∈ GroupMend_base H ↔ z ∉ rowsR H) := by
  let v := rep z.2 / H
  let f := Int.fract v
  have h0 : 0 ≤ f := Int.fract_nonneg _
  have h1 : f < 1 := Int.fract_lt_one _
  have e := GroupMend_floor_quarters v (m := 4) (by norm_num)
  push_cast at e
  have hv : 2 * rep z.2 / (H / 2) = 4 * v := by dsimp [v]; field_simp; ring
  change Even ⌊2 * rep z.2 / (H / 2)⌋ ↔ _
  rw [hv, e, GroupMend_base_frac, rowsR, mem_setOf_eq]
  change Even (⌊4 * f⌋ + 4 * ⌊v⌋) ↔ (f < 1 / 2 ↔ ¬ (1 / 4 ≤ f ∧ f < 3 / 4))
  have heven : Even (4 * ⌊v⌋) := by exact ⟨2 * ⌊v⌋, by ring⟩
  rw [Int.even_add, iff_true_intro heven]
  have hcases : f < 1 / 4 ∨ (1 / 4 ≤ f ∧ f < 1 / 2) ∨
      (1 / 2 ≤ f ∧ f < 3 / 4) ∨ 3 / 4 ≤ f := by
    by_cases h0 : f < 1 / 4
    · exact Or.inl h0
    by_cases h1 : f < 1 / 2
    · exact Or.inr (Or.inl ⟨le_of_not_gt h0, h1⟩)
    by_cases h2 : f < 3 / 4
    · exact Or.inr (Or.inr (Or.inl ⟨le_of_not_gt h1, h2⟩))
    · exact Or.inr (Or.inr (Or.inr (le_of_not_gt h2)))
  rcases hcases with hf | ⟨hf0, hf1⟩ | ⟨hf0, hf1⟩ | hf
  · have e0 : ⌊4 * f⌋ = 0 := Int.floor_eq_iff.2 ⟨by norm_num; linarith, by norm_num; linarith⟩
    simp only [e0, show Even (0 : ℤ) by decide, show f < 1 / 2 by linarith, show ¬1 / 4 ≤ f by linarith,
      false_and, not_false_eq_true, iff_self]
  · have e1 : ⌊4 * f⌋ = 1 := Int.floor_eq_iff.2 ⟨by norm_num; linarith, by norm_num; linarith⟩
    simp only [e1, Int.not_even_one, hf0, hf1, show f < 3 / 4 by linarith, and_true,
      not_true_eq_false, iff_true, iff_false, iff_self]
  · have e2 : ⌊4 * f⌋ = 2 := Int.floor_eq_iff.2 ⟨by norm_num; linarith, by norm_num; linarith⟩
    simp only [e2, even_two, hf0.not_gt, show 1 / 4 ≤ f by linarith, hf1, and_true,
      not_true_eq_false, iff_self]
  · have e3 : ⌊4 * f⌋ = 3 := Int.floor_eq_iff.2 ⟨by norm_num; linarith, by norm_num; linarith⟩
    have he3 : ¬ Even (3 : ℤ) := by decide
    simp only [e3, he3, show ¬ f < 1 / 2 by linarith, hf.not_gt, and_false,
      not_false_eq_true, iff_true, iff_self]

theorem GroupMend_read_checker {H a α : ℝ} (hH : 0 < H) (ha : 0 < a)
    (flip : Bool) (z : TwoTorus)
    (hsrc : if z ∈ rowsR H then 0 ≤ rep z.1 - a ∧ rep z.1 - a < 1
      else 0 ≤ rep z.1 + a ∧ rep z.1 + a < 1) :
    z ∈ slideRead H a (Sec4_orient flip (middle H (2 * a) α)) ↔
      z ∈ Sec4_orient flip (checker (H / 2) (2 * a) α) := by
  let F := ⌊(rep z.1 - α) / (2 * a) + 1 / 2⌋
  let V := ⌊2 * rep z.2 / H⌋
  let V' := ⌊2 * rep z.2 / (H / 2)⌋
  have ha' := (mul_pos two_pos ha).ne'
  have eL : (rep z.1 + a - α) / (2 * a) = (rep z.1 - α) / (2 * a) + 1 / 2 := by
    field_simp; ring
  have eR : (rep z.1 - a - α) / (2 * a) = (rep z.1 - α) / (2 * a) + 1 / 2 - 1 := by
    rw [eL.symm]
    field_simp; ring
  have eh : Even V' ↔ (Even V ↔ z ∉ rowsR H) := GroupMend_recut_base hH z
  by_cases hR : z ∈ rowsR H
  · rw [if_pos hR] at hsrc
    have er : rep (z - pt a 0).1 = rep z.1 - a := GroupMend_rep_sub hsrc.1 hsrc.2
    have ey : (z - pt a 0).2 = z.2 := by simp [pt]
    have ehe : Even V' ↔ ¬ Even V := by simpa [hR] using eh
    have hf : (z - pt a 0) ∈ middle H (2 * a) α ↔ z ∈ checker (H / 2) (2 * a) α := by
      unfold middle checker
      rw [mem_setOf_eq, mem_setOf_eq, er, ey, eR, Int.floor_sub_one]
      change Even (V + (F - 1)) ↔ Even (V' + F)
      simp only [Int.even_add, Int.even_sub, Int.not_even_one, iff_false, ehe]
      tauto
    cases flip <;> simp [slideRead, hR, Sec4_orient, hf]
  · rw [if_neg hR] at hsrc
    have er : rep (z + pt a 0).1 = rep z.1 + a := GroupMend_rep_add hsrc.1 hsrc.2
    have ey : (z + pt a 0).2 = z.2 := by simp [pt]
    have ehe : Even V' ↔ Even V := by simpa [hR] using eh
    have hf : (z + pt a 0) ∈ middle H (2 * a) α ↔ z ∈ checker (H / 2) (2 * a) α := by
      unfold middle checker
      rw [mem_setOf_eq, mem_setOf_eq, er, ey, eL]
      change Even (V + F) ↔ Even (V' + F)
      simp only [Int.even_add, ehe]
    cases flip <;> simp [slideRead, hR, Sec4_orient, hf]

theorem GroupMend_checker_end {h a x : ℝ} {n : ℕ} (ha : 0 < a)
    (flip : Bool) {z : TwoTorus} (hz : z ∈ GroupMend_band x (x + a) ∨
      z ∈ GroupMend_band (x + (n : ℝ) * (4 * a) - a) (x + (n : ℝ) * (4 * a))) :
    z ∈ Sec4_orient flip (checker h (2 * a) x) ↔ z ∈ Sec4_orient flip (GroupMend_base h) := by
  have hf : ∃ j : ℕ, Even (j : ℤ) ∧ ⌊(rep z.1 - x) / (2 * a) + 1 / 2⌋ = j := by
    rcases hz with hz | hz
    · refine ⟨0, by simp, Int.floor_eq_iff.2 ?_⟩
      have h0 := hz.1
      have h1 := hz.2
      have ha' : 0 < 2 * a := by positivity
      constructor
      · have hh : 0 < (rep z.1 - x) / (2 * a) := div_pos (by linarith) ha'
        push_cast; linarith
      · have hh : (rep z.1 - x) / (2 * a) < 1 / 2 := (div_lt_iff₀ ha').2 (by linarith)
        push_cast; linarith
    · refine ⟨2 * n, by push_cast; exact even_two_mul _, Int.floor_eq_iff.2 ?_⟩
      have h0 := hz.1
      have h1 := hz.2
      have ha' : 0 < 2 * a := by positivity
      have hlo : 2 * (n : ℝ) - 1 / 2 ≤ (rep z.1 - x) / (2 * a) :=
        (le_div_iff₀ ha').2 (by nlinarith)
      have hhi : (rep z.1 - x) / (2 * a) < 2 * (n : ℝ) :=
        (div_lt_iff₀ ha').2 (by nlinarith)
      push_cast
      constructor <;> linarith
  obtain ⟨j, hje, hj⟩ := hf
  have he : z ∈ checker h (2 * a) x ↔ z ∈ GroupMend_base h := by
    unfold checker GroupMend_base
    rw [mem_setOf_eq, mem_setOf_eq, hj]
    simp [Int.even_add, hje]
  cases flip <;> simp [Sec4_orient, he]

end TwoThirds
