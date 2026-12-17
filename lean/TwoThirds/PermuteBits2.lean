import TwoThirds.PermuteBits

/-!
# Lemma 2.2(a): the exchange of the bits `B` and `B - 1` as exchanges of blocks (tex 181)

With `h = 2^(B-1)` and `m = ⌊x / h⌋`, the exchange `Perm_tq B` adds `h` when `m ≡ 1 (mod 4)`,
subtracts `h` when `m ≡ 2`, and fixes `x` otherwise (`Perm_tq_val`). So `Perm_tqI B` exchanges the
blocks `[h(4p+1), h(4p+2)) × [hq, hq+h)` and `[h(4p+2), h(4p+3)) × [hq, hq+h)`: it is
`Perm_mswap h h h` over the corners `(h(4p+1), hq)` (`Perm_tqI_eq`), of cost `≤ 5 S²`.
-/

noncomputable section

namespace TwoThirds

open Benes (flipBit low)

theorem Perm_bits01 {M m : ℕ} (h4 : M / 4 = m / 4) (h0 : M % 2 = 1 ↔ m / 2 % 2 = 1)
    (h1 : M / 2 % 2 = 1 ↔ m % 2 = 1) (k : ℕ) : M.testBit k = m.testBit (Perm_tj 1 k) := by
  match k with
  | 0 =>
    rw [show Perm_tj 1 0 = 1 by simp [Perm_tj], Perm_testBit_div, Perm_testBit_div]
    simp only [pow_zero, pow_one, Nat.div_one]
    exact decide_eq_decide.2 h0
  | 1 =>
    rw [show Perm_tj 1 1 = 0 by simp [Perm_tj], Perm_testBit_div, Perm_testBit_div]
    simp only [pow_zero, pow_one, Nat.div_one]
    exact decide_eq_decide.2 h1
  | k + 2 =>
    rw [show Perm_tj 1 (k + 2) = k + 2 by simp [Perm_tj],
      ← Nat.testBit_div_two_pow, ← Nat.testBit_div_two_pow (x := m),
      show (2 : ℕ) ^ 2 = 4 by norm_num, h4]

theorem Perm_mul_pred (a k : ℕ) (hk : 1 ≤ k) : a * (k - 1) + a = a * k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_sub_cancel_left]; ring

variable {d : ℕ}

theorem Perm_tq_val {B : ℕ} (hB : 1 ≤ B) (hBd : B < d) (x : Fin (2 ^ d)) :
    (Perm_tq B x).val = if (x : ℕ) / 2 ^ (B - 1) % 4 = 1 then (x : ℕ) + 2 ^ (B - 1)
      else if (x : ℕ) / 2 ^ (B - 1) % 4 = 2 then (x : ℕ) - 2 ^ (B - 1) else (x : ℕ) := by
  have hx : 2 ^ (B - 1) * ((x : ℕ) / 2 ^ (B - 1)) + (x : ℕ) % 2 ^ (B - 1) = x :=
    Nat.div_add_mod _ _
  have hr : (x : ℕ) % 2 ^ (B - 1) < 2 ^ (B - 1) := Nat.mod_lt _ (by positivity)
  generalize hmd : (x : ℕ) / 2 ^ (B - 1) = m at hx ⊢
  generalize hrd : (x : ℕ) % 2 ^ (B - 1) = r at hx hr
  have key : ∀ M : ℕ, M / 4 = m / 4 → (M % 2 = 1 ↔ m / 2 % 2 = 1) →
      (M / 2 % 2 = 1 ↔ m % 2 = 1) → (Perm_tq B x).val = 2 ^ (B - 1) * M + r := by
    intro M h4 h0 h1
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Perm_testBit_tq hB hBd, ← hx, Nat.testBit_two_pow_mul_add _ hr,
      Nat.testBit_two_pow_mul_add _ hr]
    by_cases hj : j < B - 1
    · have e : Perm_tj B j = j := by unfold Perm_tj; split_ifs <;> omega
      rw [e, if_pos hj, if_pos hj]
    · have e1 : ¬ Perm_tj B j < B - 1 := by unfold Perm_tj; split_ifs <;> omega
      have e2 : Perm_tj B j - (B - 1) = Perm_tj 1 (j - (B - 1)) := by
        unfold Perm_tj; split_ifs <;> omega
      rw [if_neg e1, if_neg hj, e2, Perm_bits01 h4 h0 h1]
  by_cases h1 : m % 4 = 1
  · rw [if_pos h1, key (m + 1) (by omega) (by omega) (by omega), mul_add, mul_one]
    omega
  · by_cases h2 : m % 4 = 2
    · rw [if_neg h1, if_pos h2, key (m - 1) (by omega) (by omega) (by omega)]
      have := Perm_mul_pred (2 ^ (B - 1)) m (by omega)
      omega
    · rw [if_neg h1, if_neg h2, key m (by omega) (by omega) (by omega)]
      omega

variable {n : ℕ}

/-- The corners `(h(4p+1), hq)` of the blocks exchanged by `Perm_tqI B`, `h = 2^(B-1)`. -/
def Perm_tqC (n B : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (2 ^ (n - B - 1))) ×ˢ (Finset.range (2 ^ (n - B + 1)))).image
    fun r => ((4 * r.1 + 1) * 2 ^ (B - 1), r.2 * 2 ^ (B - 1))

theorem Perm_powA {B : ℕ} (hB : 1 ≤ B) (hBn : B < n) :
    2 ^ (n - B - 1) * 4 * 2 ^ (B - 1) = 2 ^ n := by
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, ← pow_add]; congr 1; omega

theorem Perm_powQ {B : ℕ} (hB : 1 ≤ B) (hBn : B < n) :
    2 ^ (n - B + 1) * 2 ^ (B - 1) = 2 ^ n := by
  rw [← pow_add]; congr 1; omega

/-- A corner whose span holds `ι` is `(h(4⌊m/4⌋+1), h⌊v/h⌋)`, and `m ≡ 1, 2 (mod 4)`. -/
theorem Perm_tq_span {B : ℕ} {p : ℕ × ℕ} (hp : p ∈ Perm_tqC n B) {ι : Perm_Idx n}
    (hι : Perm_inSpan (2 ^ (B - 1)) (2 ^ (B - 1)) (2 ^ (B - 1)) p ι) :
    p = ((4 * ((ι.1 : ℕ) / 2 ^ (B - 1) / 4) + 1) * 2 ^ (B - 1),
      (ι.2 : ℕ) / 2 ^ (B - 1) * 2 ^ (B - 1)) ∧
      ((ι.1 : ℕ) / 2 ^ (B - 1) % 4 = 1 ∨ (ι.1 : ℕ) / 2 ^ (B - 1) % 4 = 2) := by
  obtain ⟨⟨a, b⟩, -, rfl⟩ := Finset.mem_image.1 hp
  obtain ⟨h1, h2, h3, h4⟩ := hι
  dsimp only at h1 h2 h3 h4
  have hh : 0 < 2 ^ (B - 1) := by positivity
  have e2' : (4 * a + 1) * 2 ^ (B - 1) + 2 ^ (B - 1) + 2 ^ (B - 1) = (4 * a + 3) * 2 ^ (B - 1) := by
    ring
  have e4' : b * 2 ^ (B - 1) + 2 ^ (B - 1) = (b + 1) * 2 ^ (B - 1) := by ring
  have e1 : 4 * a + 1 ≤ (ι.1 : ℕ) / 2 ^ (B - 1) := (Nat.le_div_iff_mul_le hh).2 h1
  have e2 : (ι.1 : ℕ) / 2 ^ (B - 1) < 4 * a + 3 := (Nat.div_lt_iff_lt_mul hh).2 (by omega)
  have e3 : b ≤ (ι.2 : ℕ) / 2 ^ (B - 1) := (Nat.le_div_iff_mul_le hh).2 h3
  have e4 : (ι.2 : ℕ) / 2 ^ (B - 1) < b + 1 := (Nat.div_lt_iff_lt_mul hh).2 (by omega)
  refine ⟨Prod.ext ?_ ?_, by omega⟩
  · dsimp only; congr 1; omega
  · dsimp only; congr 1; omega

theorem Perm_m_lt {B : ℕ} (hB : 1 ≤ B) (hBn : B < n) (ι : Perm_Idx n) :
    (ι.1 : ℕ) / 2 ^ (B - 1) < 2 ^ (n - B - 1) * 4 := by
  refine (Nat.div_lt_iff_lt_mul (by positivity)).2 ?_
  rw [Perm_powA hB hBn]; exact ι.1.isLt

/-- The corner `(h(4⌊m/4⌋+1), h⌊v/h⌋)` when `m ≡ 1, 2 (mod 4)`: it holds `ι` in its span, and
its exchange of blocks is `Perm_tqI B` at `ι`. -/
theorem Perm_bswap_tq {B : ℕ} (hB : 1 ≤ B) (hBn : B < n) (ι : Perm_Idx n) {m : ℕ}
    (hm : (ι.1 : ℕ) / 2 ^ (B - 1) = m) (hc : m % 4 = 1 ∨ m % 4 = 2) :
    ((4 * (m / 4) + 1) * 2 ^ (B - 1), (ι.2 : ℕ) / 2 ^ (B - 1) * 2 ^ (B - 1)) ∈ Perm_tqC n B ∧
    Perm_inSpan (2 ^ (B - 1)) (2 ^ (B - 1)) (2 ^ (B - 1))
      ((4 * (m / 4) + 1) * 2 ^ (B - 1), (ι.2 : ℕ) / 2 ^ (B - 1) * 2 ^ (B - 1)) ι ∧
    Perm_bswap ((4 * (m / 4) + 1) * 2 ^ (B - 1)) ((ι.2 : ℕ) / 2 ^ (B - 1) * 2 ^ (B - 1))
      (2 ^ (B - 1)) (2 ^ (B - 1)) (2 ^ (B - 1)) ι = Perm_tqI B ι := by
  have hh : 0 < 2 ^ (B - 1) := by positivity
  have hU := Nat.div_add_mod' (ι.1 : ℕ) (2 ^ (B - 1))
  have hrU := Nat.mod_lt (ι.1 : ℕ) hh
  have hV := Nat.div_add_mod' (ι.2 : ℕ) (2 ^ (B - 1))
  have hrV := Nat.mod_lt (ι.2 : ℕ) hh
  have hlt := Perm_m_lt hB hBn ι
  rw [hm] at hU hlt
  have hle : (m + 2) * 2 ^ (B - 1) ≤ 2 ^ n := by
    rw [← Perm_powA hB hBn]; exact Nat.mul_le_mul_right _ (by omega)
  have e2 : (m + 2) * 2 ^ (B - 1) = m * 2 ^ (B - 1) + 2 ^ (B - 1) + 2 ^ (B - 1) := by ring
  have r1 : (4 * (m / 4) + 3) * 2 ^ (B - 1) =
      (4 * (m / 4) + 1) * 2 ^ (B - 1) + 2 ^ (B - 1) + 2 ^ (B - 1) := by ring
  have r2 := Nat.mul_le_mul_right (2 ^ (B - 1)) (show m + 1 ≤ 4 * (m / 4) + 3 by omega)
  have r3 : (m + 1) * 2 ^ (B - 1) = m * 2 ^ (B - 1) + 2 ^ (B - 1) := by ring
  have r4 := Nat.mul_le_mul_right (2 ^ (B - 1)) (show 4 * (m / 4) + 1 ≤ m by omega)
  have hv := Perm_tq_val hB hBn ι.1
  rw [hm] at hv
  refine ⟨Finset.mem_image.2 ⟨(m / 4, (ι.2 : ℕ) / 2 ^ (B - 1)),
    Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 ?_⟩, rfl⟩,
    ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · refine (Nat.div_lt_iff_lt_mul hh).2 ?_
    rw [Perm_powQ hB hBn]; exact ι.2.isLt
  all_goals try (dsimp only; omega)
  unfold Perm_bswap Perm_tqI
  rcases hc with h1 | h1
  · have ei : (4 * (m / 4) + 1) * 2 ^ (B - 1) = m * 2 ^ (B - 1) := by congr 1; omega
    rw [ei, dif_pos ⟨by omega, by omega, by omega, by omega, by omega⟩]
    rw [if_pos h1] at hv
    exact Prod.ext (Fin.ext hv.symm) rfl
  · have ei : (4 * (m / 4) + 2) * 2 ^ (B - 1) = m * 2 ^ (B - 1) := by congr 1; omega
    have ei' : (4 * (m / 4) + 2) * 2 ^ (B - 1) = (4 * (m / 4) + 1) * 2 ^ (B - 1) + 2 ^ (B - 1) := by
      ring
    rw [dif_neg (by omega), if_pos ⟨by omega, by omega, by omega, by omega⟩]
    rw [if_neg (by omega), if_pos h1] at hv
    exact Prod.ext (Fin.ext hv.symm) rfl

theorem Perm_tqC_pair {B : ℕ} : (Perm_tqC n B).toList.Pairwise fun p q => ∀ ι : Perm_Idx n,
    ¬ (Perm_inSpan (2 ^ (B - 1)) (2 ^ (B - 1)) (2 ^ (B - 1)) p ι ∧
      Perm_inSpan (2 ^ (B - 1)) (2 ^ (B - 1)) (2 ^ (B - 1)) q ι) :=
  (Finset.nodup_toList _).pairwise_of_forall_ne fun p hp q hq hpq ι hι =>
    hpq ((Perm_tq_span (Finset.mem_toList.1 hp) hι.1).1.trans
      (Perm_tq_span (Finset.mem_toList.1 hq) hι.2).1.symm)

/-- `Perm_tqI B` is the exchange of the blocks at the corners `Perm_tqC n B`. -/
theorem Perm_tqI_eq {B : ℕ} (hB : 1 ≤ B) (hBn : B < n) :
    (Perm_tqI B : Perm_Idx n → Perm_Idx n) =
      Perm_mswap (2 ^ (B - 1)) (2 ^ (B - 1)) (2 ^ (B - 1)) (Perm_tqC n B).toList := by
  funext ι
  obtain ⟨m, hm⟩ : ∃ m, (ι.1 : ℕ) / 2 ^ (B - 1) = m := ⟨_, rfl⟩
  by_cases hc : m % 4 = 1 ∨ m % 4 = 2
  · obtain ⟨hmem, hspan, he⟩ := Perm_bswap_tq hB hBn ι hm hc
    rw [Perm_mswap_in Perm_tqC_pair (Finset.mem_toList.2 hmem) hspan, he]
  · rw [Perm_mswap_out fun p hp hs => hc (by
      rw [← hm]; exact (Perm_tq_span (Finset.mem_toList.1 hp) hs).2)]
    have hv := Perm_tq_val hB hBn ι.1
    rw [hm, if_neg (fun h => hc (Or.inl h)), if_neg (fun h => hc (Or.inr h))] at hv
    exact Prod.ext (Fin.ext hv) rfl

/-- The exchange of the bits `B` and `B - 1` costs at most `5 S²`. -/
theorem Perm_real_tq {x y S : ℝ} (hS : 0 < S) (hS1 : S ≤ 1) {B : ℕ} (hB : 1 ≤ B) (hBn : B < n) :
    Perm_Realizes x y S n (Perm_tqI B) (5 * S ^ 2) := by
  rw [Perm_tqI_eq hB hBn]
  have hh : 1 ≤ 2 ^ (B - 1) := Nat.one_le_two_pow
  refine (Perm_real_mswap hS hS1 hh le_rfl le_rfl _ ?_).mono ?_
  · intro p hp
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.1 (Finset.mem_toList.1 hp)
    simp only [Finset.mem_product, Finset.mem_range] at hab
    dsimp only
    constructor
    · have r := Nat.mul_le_mul_right (2 ^ (B - 1)) (show 4 * a + 3 ≤ 2 ^ (n - B - 1) * 4 by omega)
      have r2 : (4 * a + 3) * 2 ^ (B - 1) = (4 * a + 1) * 2 ^ (B - 1) + 2 ^ (B - 1) + 2 ^ (B - 1) := by
        ring
      rw [Perm_powA hB hBn] at r; omega
    · have r := Nat.mul_le_mul_right (2 ^ (B - 1)) (show b + 1 ≤ 2 ^ (n - B + 1) by omega)
      have r2 : (b + 1) * 2 ^ (B - 1) = b * 2 ^ (B - 1) + 2 ^ (B - 1) := by ring
      rw [Perm_powQ hB hBn] at r; omega
  · have hlen : (Perm_tqC n B).toList.length ≤ 2 ^ (n - B - 1) * 2 ^ (n - B + 1) := by
      rw [Finset.length_toList]
      refine Finset.card_image_le.trans (le_of_eq ?_)
      rw [Finset.card_product, Finset.card_range, Finset.card_range]
    have key : (2 ^ (n - B - 1) * 2 ^ (n - B + 1)) * 2 ^ (B - 1) * 2 ^ (B - 1) * 4 = 2 ^ n * 2 ^ n := by
      calc _ = (2 ^ (n - B - 1) * 4 * 2 ^ (B - 1)) * (2 ^ (n - B + 1) * 2 ^ (B - 1)) := by ring
        _ = _ := by rw [Perm_powA hB hBn, Perm_powQ hB hBn]
    have keyR : ((2 ^ (n - B - 1) * 2 ^ (n - B + 1) : ℕ) : ℝ) * ((2 ^ (B - 1) : ℕ) : ℝ) *
        ((2 ^ (B - 1) : ℕ) : ℝ) * 4 = (2 : ℝ) ^ n * 2 ^ n := by exact_mod_cast key
    have hlenR : ((Perm_tqC n B).toList.length : ℝ) ≤ ((2 ^ (n - B - 1) * 2 ^ (n - B + 1) : ℕ) : ℝ) := by
      exact_mod_cast hlen
    have hs : 0 ≤ S / 2 ^ n := div_nonneg hS.le (by positivity)
    have h0 : 0 ≤ 20 * (((2 ^ (B - 1) : ℕ) : ℝ) * (S / 2 ^ n)) * (((2 ^ (B - 1) : ℕ) : ℝ) * (S / 2 ^ n)) :=
      mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) hs))
        (mul_nonneg (Nat.cast_nonneg _) hs)
    calc _ ≤ ((2 ^ (n - B - 1) * 2 ^ (n - B + 1) : ℕ) : ℝ) *
          (20 * (((2 ^ (B - 1) : ℕ) : ℝ) * (S / 2 ^ n)) * (((2 ^ (B - 1) : ℕ) : ℝ) * (S / 2 ^ n))) :=
          mul_le_mul_of_nonneg_right hlenR h0
      _ = 5 * (((2 ^ (n - B - 1) * 2 ^ (n - B + 1) : ℕ) : ℝ) * ((2 ^ (B - 1) : ℕ) : ℝ) *
          ((2 ^ (B - 1) : ℕ) : ℝ) * 4) * (S ^ 2 / ((2 : ℝ) ^ n * 2 ^ n)) := by ring
      _ = 5 * S ^ 2 := by rw [keyR]; field_simp

end TwoThirds
