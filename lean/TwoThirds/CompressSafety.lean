import TwoThirds.CompressMain2

/-! ## The reserve columns lie outside the exchanged strips -/

noncomputable section
open Set MeasureTheory
namespace TwoThirds
open Superexponential (TwoTorus)

theorem Compress_swap_fix {E : Set TwoTorus} {z : TwoTorus} {a b d : ℝ}
    (ha : rep z.1 ≤ a ∨ a + d ≤ rep z.1) (hb : rep z.1 ≤ b ∨ b + d ≤ rep z.1) :
    swapColumns E a b d z = z := by
  unfold swapColumns
  rw [if_neg (by rintro ⟨_, h, h'⟩; rcases ha with h | h <;> linarith),
      if_neg (by rintro ⟨_, h, h'⟩; rcases hb with h | h <;> linarith)]

theorem Compress_sig_safe {l d r d' α g c : ℝ} {E : Set TwoTorus} {z : TwoTorus}
    (hd : 0 < d) (_hg : 0 ≤ g) (h₀ : l + d ≤ α - g - 2 * d)
    (h₁ : α ≤ l + r - 2 * d - d') (h₂ : l + r - 2 * d - d' + d ≤ l + r + d + d')
    (h₃ : l + r + d + d' + d ≤ α - g - 2 * d + c)
    (hz : rep z.1 ∈ Compress_reserves α c g) :
    Compress_sig E l d (α - g - 2 * d) (l + r - 2 * d - d') (l + r + d + d')
      (α - g - 2 * d + c) z = z := by
  unfold Compress_sig
  rcases hz with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
    rw [Compress_swap_fix (z := z), Compress_swap_fix (z := z), Compress_swap_fix (z := z)] <;>
      first | left; linarith | right; linarith

theorem Compress_chi_safe {α c g B a s H : ℝ} {κ σ : ℕ} (hg : 0 ≤ g) (ha : 0 < a)
    (hBs : B * 2 ^ σ = s) (haB : a ≤ B) (hα : 0 ≤ α - g - s)
    (hβ : α + c + s ≤ 1) (hsep : α + s ≤ α + c - g - s)
    {z : TwoTorus} (hz : rep z.1 ∈ Compress_reserves α c g) :
    exchange (Compress_G α g B a s κ σ ∩ rowsR H)
        {w | w - pt c 0 ∈ Compress_G α g B a s κ σ ∩ rowsR H} (pt c 0) z = z := by
  have hav : a * 2 ^ σ ≤ B * 2 ^ σ := mul_le_mul_of_nonneg_right haB (by positivity)
  have hv : 0 < a * 2 ^ σ := by positivity
  have sub : ∀ w ∈ Compress_G α g B a s κ σ, α - g - s < rep w.1 ∧ rep w.1 < α - g := by
    intro w hw
    rw [Compress_G_eq] at hw
    obtain ⟨b, hb, h⟩ := hw
    obtain ⟨m, _, rfl⟩ := List.mem_map.1 hb
    simp only [Nat.cast_zero, zero_mul, add_zero] at h
    obtain ⟨h1, h2⟩ := Compress_rows_x' (by linarith) (by linarith) h
    constructor <;> linarith
  apply ex_none
  · intro h
    obtain ⟨h1,h2⟩ := sub z h.1
    rcases hz with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> linarith
  · intro h
    obtain ⟨h1,h2⟩ := sub (z - pt c 0) h.1
    have e := Compress_rep_addv (z := z - pt c 0) (v := pt c 0) (X := c) rfl
      (by linarith) (by linarith)
    rw [sub_add_cancel] at e
    rcases hz with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> linarith

end TwoThirds
