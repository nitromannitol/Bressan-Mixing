import TwoThirds.PermuteLayer
import TwoThirds.Benes

/-!
# Lemma 2.2(a) (`l.permute`): assembly over the Beneš network

The tiles are indexed by `2n` bits through `Perm_enc ι = ι₁ + 2^n ι₂`: bit `b < n` is bit `b` of the
first coordinate, bit `n + b` is bit `b` of the second. A layer of `Benes.rearrangeable` on bit `b`
is then the layer `Perm_Hl b` of the first coordinate, or `Perm_Vl (b - n)` of the second, which is
`Perm_Hl` with the coordinates exchanged (`Perm_Realizes.flip`). So every permutation of the tiles
is realized at cost `4n` times the cost of one layer `Perm_Hl` (`lemma_2_2_a_of`).
-/

noncomputable section

open Set MeasureTheory

namespace TwoThirds

open Benes (flipBit low layer benesBits testBit_flipBit)

variable {n : ℕ}

/-- The layer on bit `b` of the first coordinate with control `c`. -/
def Perm_Hl (b : ℕ) (c : Perm_Idx n → Bool) (ι : Perm_Idx n) : Perm_Idx n :=
  if c (low b ι.1, ι.2) then (flipBit b ι.1, ι.2) else ι

/-- The layer on bit `b` of the second coordinate with control `c`. -/
def Perm_Vl (b : ℕ) (c : Perm_Idx n → Bool) : Perm_Idx n → Perm_Idx n :=
  Prod.swap ∘ Perm_Hl b (c ∘ Prod.swap) ∘ Prod.swap

/-- The index `ι₁ + 2^n ι₂` of a tile. -/
def Perm_enc (n : ℕ) : Perm_Idx n ≃ Fin (2 ^ (2 * n)) where
  toFun ι := ⟨ι.1 + 2 ^ n * ι.2, by
    have h1 := Nat.mul_le_mul_left (2 ^ n) (Nat.succ_le_of_lt ι.2.isLt)
    have h2 : 2 ^ (2 * n) = 2 ^ n * 2 ^ n := by rw [two_mul, pow_add]
    rw [Nat.mul_succ] at h1
    have := ι.1.isLt
    omega⟩
  invFun k := (⟨k % 2 ^ n, Nat.mod_lt _ (by positivity)⟩, ⟨k / 2 ^ n, by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, ← two_mul]; exact k.isLt⟩)
  left_inv ι := by
    ext
    · simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ι.1.isLt]
    · simp [Nat.add_mul_div_left _ _ (by positivity : 0 < 2 ^ n), Nat.div_eq_of_lt ι.1.isLt]
  right_inv k := by
    ext
    simp [Nat.mod_add_div]

theorem Perm_testBit_enc (ι : Perm_Idx n) (j : ℕ) : (Perm_enc n ι).val.testBit j =
    if j < n then (ι.1 : ℕ).testBit j else (ι.2 : ℕ).testBit (j - n) := by
  show (ι.1 + 2 ^ n * ι.2 : ℕ).testBit j = _
  rw [add_comm, Nat.testBit_two_pow_mul_add _ ι.1.isLt]

theorem Perm_flip_enc₁ {b : ℕ} (hb : b < n) (ι : Perm_Idx n) :
    flipBit b (Perm_enc n ι) = Perm_enc n (flipBit b ι.1, ι.2) := by
  refine Fin.ext (Nat.eq_of_testBit_eq fun j => ?_)
  rw [testBit_flipBit (show b < 2 * n by omega), Perm_testBit_enc, Perm_testBit_enc]
  by_cases hj : j < n
  · simp [hj, testBit_flipBit hb]
  · simp [hj, show b ≠ j by omega]

theorem Perm_flip_enc₂ {b : ℕ} (hn : n ≤ b) (hb : b < 2 * n) (ι : Perm_Idx n) :
    flipBit b (Perm_enc n ι) = Perm_enc n (ι.1, flipBit (b - n) ι.2) := by
  refine Fin.ext (Nat.eq_of_testBit_eq fun j => ?_)
  rw [testBit_flipBit hb, Perm_testBit_enc, Perm_testBit_enc]
  by_cases hj : j < n
  · simp [hj, show b ≠ j by omega]
  · by_cases hbj : b = j
    · subst hbj; simp [hj, testBit_flipBit (show b - n < n by omega)]
    · simp [hj, hbj, testBit_flipBit (show b - n < n by omega), show b - n ≠ j - n by omega]

theorem Perm_layer_enc₁ {b : ℕ} (hb : b < n) (c : Fin (2 ^ (2 * n)) → Bool) (ι : Perm_Idx n) :
    (Perm_enc n).symm (layer (2 * n) b c (Perm_enc n ι)) = Perm_Hl b (c ∘ Perm_enc n) ι := by
  have hl : low b (Perm_enc n ι) = Perm_enc n (low b ι.1, ι.2) := by
    unfold low
    rw [Perm_testBit_enc, if_pos hb]
    split_ifs
    · exact Perm_flip_enc₁ hb ι
    · rfl
  rw [Benes.layer_apply]
  unfold Benes.layerFun Perm_Hl
  rw [hl, Perm_flip_enc₁ hb]
  simp only [Function.comp_apply]
  split_ifs <;> simp

theorem Perm_layer_enc₂ {b : ℕ} (hn : n ≤ b) (hb : b < 2 * n) (c : Fin (2 ^ (2 * n)) → Bool)
    (ι : Perm_Idx n) :
    (Perm_enc n).symm (layer (2 * n) b c (Perm_enc n ι)) = Perm_Vl (b - n) (c ∘ Perm_enc n) ι := by
  have hl : low b (Perm_enc n ι) = Perm_enc n (ι.1, low (b - n) ι.2) := by
    unfold low
    rw [Perm_testBit_enc, if_neg (show ¬ b < n by omega)]
    split_ifs
    · exact Perm_flip_enc₂ hn hb ι
    · rfl
  rw [Benes.layer_apply]
  unfold Benes.layerFun Perm_Vl Perm_Hl
  rw [hl, Perm_flip_enc₂ hn hb]
  simp only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap, Prod.swap_prod_mk]
  split_ifs <;> simp

/-- The layers `Perm_Hl` can be realized at cost `K n S²`. -/
def Perm_LayersRealized (K : ℝ) : Prop :=
  ∀ (n : ℕ) (x y S : ℝ) (b : ℕ) (c : Perm_Idx n → Bool), 0 < S → S ≤ 1 → b < n →
    Perm_Realizes x y S n (Perm_Hl b c) (K * n * S ^ 2)

theorem Perm_real_layer {K : ℝ} (hK : Perm_LayersRealized K) {x y S : ℝ} (hS : 0 < S)
    (hS1 : S ≤ 1) {b : ℕ} (hb : b < 2 * n) (c : Fin (2 ^ (2 * n)) → Bool) :
    Perm_Realizes x y S n ((Perm_enc n).symm ∘ layer (2 * n) b c ∘ Perm_enc n) (K * n * S ^ 2) := by
  by_cases h : b < n
  · rw [show (Perm_enc n).symm ∘ layer (2 * n) b c ∘ Perm_enc n = Perm_Hl b (c ∘ Perm_enc n) from
      funext (Perm_layer_enc₁ h c)]
    exact hK n x y S b _ hS hS1 h
  · rw [show (Perm_enc n).symm ∘ layer (2 * n) b c ∘ Perm_enc n =
        Perm_Vl (b - n) (c ∘ Perm_enc n) from funext (Perm_layer_enc₂ (by omega) hb c)]
    exact (hK n y x S (b - n) _ hS hS1 (by omega)).flip hS hS1

theorem Perm_real_net {K : ℝ} (hK : Perm_LayersRealized K) {x y S : ℝ} (hS : 0 < S)
    (hS1 : S ≤ 1) :
    ∀ l : List (ℕ × (Fin (2 ^ (2 * n)) → Bool)), (∀ p ∈ l, p.1 < 2 * n) →
      Perm_Realizes x y S n ((Perm_enc n).symm ∘
        ⇑(l.foldr (fun p τ => τ * layer (2 * n) p.1 p.2) 1) ∘ Perm_enc n)
        (l.length * (K * n * S ^ 2))
  | [], _ => by
    rw [show (Perm_enc n).symm ∘ ⇑(([] : List (ℕ × (Fin (2 ^ (2 * n)) → Bool))).foldr
        (fun p τ => τ * layer (2 * n) p.1 p.2) 1) ∘ Perm_enc n = id from funext fun ι => by simp]
    exact (Perm_Realizes.id hS hS1).mono (by simp)
  | p :: l, hl => by
    rw [show (Perm_enc n).symm ∘ ⇑((p :: l).foldr (fun p τ => τ * layer (2 * n) p.1 p.2) 1) ∘
        Perm_enc n =
        ((Perm_enc n).symm ∘ ⇑(l.foldr (fun p τ => τ * layer (2 * n) p.1 p.2) 1) ∘ Perm_enc n) ∘
          ((Perm_enc n).symm ∘ layer (2 * n) p.1 p.2 ∘ Perm_enc n) from funext fun ι => by simp]
    refine ((Perm_real_layer hK hS hS1 (hl p List.mem_cons_self) p.2).comp hS hS1
      (Perm_real_net hK hS hS1 l fun q hq => hl q (List.mem_cons_of_mem _ hq))).mono
      (le_of_eq ?_)
    simp only [List.length_cons]; push_cast; ring

theorem Perm_lt_of_mem_benesBits : ∀ d, ∀ i ∈ benesBits d, i < d
  | 0 => by simp [benesBits]
  | 1 => by simp [benesBits]
  | d + 2 => by
    intro i hi
    have hi' : i ∈ (d + 1) :: (benesBits (d + 1) ++ [d + 1]) := hi
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hi'
    rcases hi' with rfl | h | rfl
    · omega
    · have := Perm_lt_of_mem_benesBits (d + 1) i h; omega
    · omega

/-- Lemma 2.2(a), from the realization of the layers `Perm_Hl`. -/
theorem lemma_2_2_a_of {K : ℝ} (hK0 : 0 < K) (hK : Perm_LayersRealized K) :
    lemma_2_2_a_statement := by
  refine ⟨4 * K, by positivity, fun n x y S σ hn hS hS1 => ?_⟩
  obtain ⟨cs, hl, he⟩ := Benes.rearrangeable (2 * n) (by omega) ((Perm_enc n).permCongr σ)
  have hr := Perm_real_net (n := n) (x := x) (y := y) hK hS hS1 ((benesBits (2 * n)).zip cs)
    fun p hp => Perm_lt_of_mem_benesBits _ _ (List.of_mem_zip (a := p.1) (b := p.2) hp).1
  rw [he, show (Perm_enc n).symm ∘ ⇑((Perm_enc n).permCongr σ) ∘ Perm_enc n = σ from
    funext fun ι => by simp [Equiv.permCongr_apply]] at hr
  obtain ⟨ms, hv, hc, hf, ha⟩ := hr
  refine ⟨ms, hv, hc.trans ?_, hf, by rw [Perm_permuteTiles_eq]; exact ha⟩
  have hlen : ((benesBits (2 * n)).zip cs).length ≤ 4 * n := by
    rw [List.length_zip, hl, min_self]
    obtain ⟨m, hm⟩ : ∃ m, 2 * n = m + 1 := ⟨2 * n - 1, by omega⟩
    rw [hm, Benes.length_benesBits]; omega
  have h4 : (((benesBits (2 * n)).zip cs).length : ℝ) ≤ 4 * n := by exact_mod_cast hlen
  have h0 : 0 ≤ K * n * S ^ 2 := by positivity
  calc _ ≤ (4 * n : ℝ) * (K * n * S ^ 2) := mul_le_mul_of_nonneg_right h4 h0
    _ = 4 * K * n ^ 2 * S ^ 2 := by ring

end TwoThirds
