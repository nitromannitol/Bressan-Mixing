import TwoThirds.PermuteBits2

/-!
# Lemma 2.2(a): the layers `Perm_Hl` at cost `10 n S²`, and Lemma 2.2(a) (tex 181)

`Perm_Hl 0 c` exchanges the tiles `(2p, q)` and `(2p + 1, q)` where `c (2p, q)`: it is
`Perm_mswap 1 1 1` over these corners (`Perm_hl0_eq`), of cost `≤ 10 S²`. By
`Perm_Hl B c = τ ∘ Perm_Hl (B - 1) (c ∘ τ) ∘ τ` with `τ = Perm_tqI B` of cost `≤ 5 S²`, the layer
on bit `B` costs `≤ 10 (B + 1) S² ≤ 10 n S²` (`Perm_real_hl`).
-/

noncomputable section

namespace TwoThirds

open Benes (flipBit low)

variable {n : ℕ}

/-- The control `c` on pairs of naturals (`false` outside the grid). -/
def Perm_cN (c : Perm_Idx n → Bool) (r : ℕ × ℕ) : Bool :=
  if h : r.1 < 2 ^ n ∧ r.2 < 2 ^ n then c (⟨r.1, h.1⟩, ⟨r.2, h.2⟩) else false

/-- The corners `(2p, q)` with `c (2p, q)`. -/
def Perm_c0C (n : ℕ) (c : Perm_Idx n → Bool) : Finset (ℕ × ℕ) :=
  (((Finset.range (2 ^ (n - 1))) ×ˢ (Finset.range (2 ^ n))).image fun r => (2 * r.1, r.2)).filter
    fun r => Perm_cN c r = true

theorem Perm_pow_pred (hn : 0 < n) : 2 ^ n = 2 * 2 ^ (n - 1) := by
  rw [← pow_succ']; congr 1; omega

theorem Perm_c0_span {c : Perm_Idx n → Bool} {p : ℕ × ℕ} (hp : p ∈ Perm_c0C n c) {ι : Perm_Idx n}
    (hι : Perm_inSpan 1 1 1 p ι) : p = ((ι.1 : ℕ) - (ι.1 : ℕ) % 2, (ι.2 : ℕ)) := by
  obtain ⟨⟨a, b⟩, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hp).1
  obtain ⟨h1, h2, h3, h4⟩ := hι
  dsimp only at h1 h2 h3 h4
  refine Prod.ext ?_ ?_ <;> dsimp only <;> omega

theorem Perm_c0_pair {c : Perm_Idx n → Bool} : (Perm_c0C n c).toList.Pairwise fun p q =>
    ∀ ι : Perm_Idx n, ¬ (Perm_inSpan 1 1 1 p ι ∧ Perm_inSpan 1 1 1 q ι) :=
  (Finset.nodup_toList _).pairwise_of_forall_ne fun p hp q hq hpq ι hι =>
    hpq ((Perm_c0_span (Finset.mem_toList.1 hp) hι.1).trans
      (Perm_c0_span (Finset.mem_toList.1 hq) hι.2).symm)

theorem Perm_cN_low (hn : 0 < n) (c : Perm_Idx n → Bool) (ι : Perm_Idx n) :
    Perm_cN c ((ι.1 : ℕ) - (ι.1 : ℕ) % 2, (ι.2 : ℕ)) = c (low 0 ι.1, ι.2) := by
  have hl := Perm_low_val hn ι.1
  rw [Perm_testBit_div] at hl
  simp only [pow_zero, Nat.div_one] at hl
  have hlt : (ι.1 : ℕ) - (ι.1 : ℕ) % 2 < 2 ^ n := lt_of_le_of_lt (Nat.sub_le _ _) ι.1.isLt
  unfold Perm_cN
  rw [dif_pos ⟨hlt, ι.2.isLt⟩]
  congr 1
  refine Prod.ext (Fin.ext ?_) rfl
  rw [hl]
  dsimp only
  split_ifs with h <;> (try simp at h) <;> omega

/-- `Perm_Hl 0 c` is the exchange of the blocks `1 × 1` at the corners `Perm_c0C n c`. -/
theorem Perm_hl0_eq (hn : 0 < n) (c : Perm_Idx n → Bool) :
    Perm_Hl 0 c = Perm_mswap 1 1 1 (Perm_c0C n c).toList := by
  funext ι
  have hP := Perm_pow_pred hn
  have hU := ι.1.isLt
  have hf := Perm_flipBit_val hn ι.1
  rw [Perm_testBit_div] at hf
  simp only [pow_zero, Nat.div_one] at hf
  by_cases hc : c (low 0 ι.1, ι.2) = true
  · have hmem : ((ι.1 : ℕ) - (ι.1 : ℕ) % 2, (ι.2 : ℕ)) ∈ Perm_c0C n c := by
      refine Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨((ι.1 : ℕ) / 2, (ι.2 : ℕ)),
        Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 ι.2.isLt⟩, ?_⟩,
        by rw [Perm_cN_low hn]; exact hc⟩
      dsimp only; congr 1; omega
    have hspan : Perm_inSpan 1 1 1 ((ι.1 : ℕ) - (ι.1 : ℕ) % 2, (ι.2 : ℕ)) ι := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only <;> omega
    rw [Perm_mswap_in Perm_c0_pair (Finset.mem_toList.2 hmem) hspan]
    unfold Perm_Hl Perm_bswap
    rw [if_pos hc]
    dsimp only
    by_cases h2 : (ι.1 : ℕ) % 2 = 1
    · rw [dif_neg (by omega), if_pos ⟨by omega, by omega, by omega, by omega⟩]
      exact Prod.ext (Fin.ext (by rw [hf, if_pos (by simpa using h2)])) rfl
    · rw [dif_pos ⟨by omega, by omega, by omega, by omega, by omega⟩]
      exact Prod.ext (Fin.ext (by rw [hf, if_neg (by simpa using h2)])) rfl
  · rw [Perm_mswap_out fun p hp hs => hc (by
      have hp' := Finset.mem_toList.1 hp
      have e := Perm_c0_span hp' hs
      have := (Finset.mem_filter.1 hp').2
      rw [e, Perm_cN_low hn] at this
      exact this)]
    unfold Perm_Hl
    rw [if_neg hc]

/-- The layer on bit `0` costs at most `10 S²`. -/
theorem Perm_real_hl0 {x y S : ℝ} (hS : 0 < S) (hS1 : S ≤ 1) (hn : 0 < n)
    (c : Perm_Idx n → Bool) : Perm_Realizes x y S n (Perm_Hl 0 c) (10 * S ^ 2) := by
  rw [Perm_hl0_eq hn c]
  have hP := Perm_pow_pred hn
  refine (Perm_real_mswap hS hS1 le_rfl le_rfl le_rfl _ ?_).mono ?_
  · intro p hp
    obtain ⟨⟨a, b⟩, hab, rfl⟩ :=
      Finset.mem_image.1 (Finset.mem_filter.1 (Finset.mem_toList.1 hp)).1
    simp only [Finset.mem_product, Finset.mem_range] at hab
    dsimp only
    constructor <;> omega
  · have hlen : (Perm_c0C n c).toList.length ≤ 2 ^ (n - 1) * 2 ^ n := by
      rw [Finset.length_toList]
      refine (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans (le_of_eq ?_))
      rw [Finset.card_product, Finset.card_range, Finset.card_range]
    have keyR : ((2 ^ (n - 1) * 2 ^ n : ℕ) : ℝ) * 2 = (2 : ℝ) ^ n * 2 ^ n := by
      have : 2 ^ (n - 1) * 2 ^ n * 2 = 2 ^ n * 2 ^ n := by rw [hP]; ring
      exact_mod_cast this
    have hlenR : ((Perm_c0C n c).toList.length : ℝ) ≤ ((2 ^ (n - 1) * 2 ^ n : ℕ) : ℝ) := by
      exact_mod_cast hlen
    have hs : 0 ≤ S / 2 ^ n := div_nonneg hS.le (by positivity)
    simp only [Nat.cast_one, one_mul]
    calc _ ≤ ((2 ^ (n - 1) * 2 ^ n : ℕ) : ℝ) * (20 * (S / 2 ^ n) * (S / 2 ^ n)) :=
          mul_le_mul_of_nonneg_right hlenR (mul_nonneg (mul_nonneg (by norm_num) hs) hs)
      _ = 10 * (((2 ^ (n - 1) * 2 ^ n : ℕ) : ℝ) * 2) * (S ^ 2 / ((2 : ℝ) ^ n * 2 ^ n)) := by ring
      _ = 10 * S ^ 2 := by rw [keyR]; field_simp

/-- The layer on bit `B` costs at most `10 (B + 1) S²`. -/
theorem Perm_real_hl {x y S : ℝ} (hS : 0 < S) (hS1 : S ≤ 1) :
    ∀ B, B < n → ∀ c : Perm_Idx n → Bool,
      Perm_Realizes x y S n (Perm_Hl B c) (10 * ((B : ℝ) + 1) * S ^ 2)
  | 0, h, c => (Perm_real_hl0 hS hS1 h c).mono (le_of_eq (by simp))
  | B + 1, h, c => by
    rw [Perm_hl_conj (by omega) h c, Nat.add_sub_cancel]
    have hT := Perm_real_tq (x := x) (y := y) hS hS1 (B := B + 1) (by omega) h
    have hH := Perm_real_hl (x := x) (y := y) hS hS1 B (by omega) (c ∘ Perm_tqI (B + 1))
    refine ((hT.comp hS hS1 hH).comp hS hS1 hT).mono (le_of_eq ?_)
    push_cast; ring

theorem Perm_layersRealized_ten : Perm_LayersRealized 10 := fun n x y S b c hS hS1 hb =>
  (Perm_real_hl (n := n) (x := x) (y := y) hS hS1 b hb c).mono
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by exact_mod_cast Nat.succ_le_of_lt hb) (by norm_num)) (sq_nonneg S))

/-- **Lemma 2.2(a)** (`l.permute`). -/
theorem lemma_2_2_a : lemma_2_2_a_statement := lemma_2_2_a_of (by norm_num) Perm_layersRealized_ten

end TwoThirds
