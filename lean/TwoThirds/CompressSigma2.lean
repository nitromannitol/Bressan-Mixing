import TwoThirds.CompressSigma

/-!
# Lemma 3.2: the first moves σ on the torus (`.tex` lines 366, 368)

On a set `E` of whole horizontal lines (such as `ℛ`), the first moves (`Compress_sig`) act on the
first coordinate by `Compress_sigR`, so the identity of the line gives the conjugation identity on
the torus (`Compress_sigma`), off the vertical lines at the ends of the intervals. Each exchange
of columns is made by Lemma 2.1 at cost at most `40 (a - b)` (`Compress_swapcol_k`).
-/

noncomputable section

open Set MeasureTheory

namespace TwoThirds

open Superexponential (TwoTorus column)

/-- On a set `E` of whole horizontal lines, an exchange of columns acts on the first coordinate by
an exchange of intervals. -/
theorem Compress_swapP {E : Set TwoTorus} {v : UnitAddCircle}
    (hv : ∀ y : ℝ, ((y : UnitAddCircle), v) ∈ E) {a b d x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    swapColumns E a b d ((x : UnitAddCircle), v) =
      (((Compress_swapR a b d x : ℝ) : UnitAddCircle), v) := by
  have hx : rep (x : UnitAddCircle) = x := rep_coe_of_mem ⟨h0, h1⟩
  have hc : ∀ p q : ℝ, (p < rep (x : UnitAddCircle) ∧ rep (x : UnitAddCircle) < q) ↔
      (p < x ∧ x < q) := fun p q => by rw [hx]
  unfold swapColumns Compress_swapR
  try simp only []
  by_cases c₁ : a < x ∧ x < a + d
  · rw [if_pos ⟨hv x, (hc _ _).2 c₁⟩, if_pos c₁, AddCircle.coe_add]
  · rw [if_neg (fun h => c₁ ((hc _ _).1 h.2)), if_neg c₁]
    by_cases c₂ : b < x ∧ x < b + d
    · rw [if_pos ⟨hv x, (hc _ _).2 c₂⟩, if_pos c₂]
      simp only [AddCircle.coe_sub]
    · rw [if_neg (fun h => c₂ ((hc _ _).1 h.2)), if_neg c₂]

theorem Compress_swapColumns_out {E : Set TwoTorus} {a b d : ℝ} {z : TwoTorus} (hz : z ∉ E) :
    swapColumns E a b d z = z := by
  unfold swapColumns
  rw [if_neg (fun h => hz h.1), if_neg (fun h => hz h.1)]

/-- The first moves: `(A, A + d)` with `(p₁ + d, p₁ + 2d)`, then `(A', A' + d)` with `(p₁, p₁ + d)`,
then `(l - d, l + d)` with `(p₀, p₀ + 2d)`, on `E`. -/
def Compress_sig (E : Set TwoTorus) (l d p₀ A A' p₁ : ℝ) (z : TwoTorus) : TwoTorus :=
  swapColumns E (l - d) p₀ (2 * d) (swapColumns E A' p₁ d (swapColumns E A (p₁ + d) d z))

theorem Compress_sigma_pair {E : Set TwoTorus} {v : UnitAddCircle}
    (hv : ∀ y : ℝ, ((y : UnitAddCircle), v) ∈ E) {l d p₀ A A' p₁ x : ℝ} (hd : 0 < d)
    (hl : 0 ≤ l - d) (o1 : l + d ≤ p₀) (o2 : p₀ + 2 * d ≤ A) (o3 : A + d ≤ A')
    (o4 : A' + d ≤ p₁) (o5 : p₁ + 2 * d ≤ 1) (h0 : 0 ≤ x) (h1 : x < 1)
    (n1 : x ≠ l - d) (n2 : x ≠ l) (n3 : x ≠ l + d) (n4 : x ≠ p₀) (n5 : x ≠ p₀ + d)
    (n6 : x ≠ p₀ + 2 * d) (n7 : x ≠ A) (n8 : x ≠ A + d) (n9 : x ≠ A') (n10 : x ≠ A' + d)
    (n11 : x ≠ p₁) (n12 : x ≠ p₁ + d) (n13 : x ≠ p₁ + 2 * d) :
    Compress_sig E l d p₀ A A' p₁
        (swapColumns E p₀ p₁ (2 * d) (Compress_sig E l d p₀ A A' p₁ ((x : UnitAddCircle), v))) =
      swapColumns E A l d (swapColumns E A' (l - d) d ((x : UnitAddCircle), v)) := by
  unfold Compress_sig
  have S : ∀ a b w y : ℝ, 0 ≤ a → 0 ≤ b → a + w ≤ 1 → b + w ≤ 1 → 0 ≤ y → y < 1 →
      swapColumns E a b w ((y : UnitAddCircle), v) =
          (((Compress_swapR a b w y : ℝ) : UnitAddCircle), v) ∧
        0 ≤ Compress_swapR a b w y ∧ Compress_swapR a b w y < 1 :=
    fun a b w y ha hb haw hbw h0 h1 =>
      ⟨Compress_swapP hv h0 h1, Compress_swapR_mem ha hb haw hbw h0 h1⟩
  obtain ⟨e1, a1, b1⟩ := S A (p₁ + d) d x (by linarith) (by linarith) (by linarith)
    (by linarith) h0 h1
  rw [e1]
  obtain ⟨e2, a2, b2⟩ := S A' p₁ d _ (by linarith) (by linarith) (by linarith) (by linarith) a1 b1
  rw [e2]
  obtain ⟨e3, a3, b3⟩ := S (l - d) p₀ (2 * d) _ hl (by linarith) (by linarith) (by linarith) a2 b2
  rw [e3]
  obtain ⟨e4, a4, b4⟩ := S p₀ p₁ (2 * d) _ (by linarith) (by linarith) (by linarith)
    (by linarith) a3 b3
  rw [e4]
  obtain ⟨e5, a5, b5⟩ := S A (p₁ + d) d _ (by linarith) (by linarith) (by linarith)
    (by linarith) a4 b4
  rw [e5]
  obtain ⟨e6, a6, b6⟩ := S A' p₁ d _ (by linarith) (by linarith) (by linarith) (by linarith) a5 b5
  rw [e6]
  obtain ⟨e7, -, -⟩ := S (l - d) p₀ (2 * d) _ hl (by linarith) (by linarith) (by linarith) a6 b6
  rw [e7]
  obtain ⟨f1, c1, d1⟩ := S A' (l - d) d x (by linarith) hl (by linarith) (by linarith) h0 h1
  rw [f1]
  obtain ⟨f2, -, -⟩ := S A l d _ (by linarith) (by linarith) (by linarith) (by linarith) c1 d1
  have key := Compress_sigma_real hd o1 o2 o3 o4 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13
  unfold Compress_sigR at key
  rw [f2, key]

/-- Conjugated by the first moves, the exchange of the slots `(p₀, p₀ + 2d)` and `(p₁, p₁ + 2d)`
on `E` is the exchange of `compressTarget`, off the vertical lines at the ends of the
intervals. -/
theorem Compress_sigma {E : Set TwoTorus} (hE : ∀ z z' : TwoTorus, z.2 = z'.2 → (z ∈ E ↔ z' ∈ E))
    {l d p₀ A A' p₁ : ℝ} (hd : 0 < d) (hl : 0 ≤ l - d) (o1 : l + d ≤ p₀)
    (o2 : p₀ + 2 * d ≤ A) (o3 : A + d ≤ A') (o4 : A' + d ≤ p₁) (o5 : p₁ + 2 * d ≤ 1)
    {z : TwoTorus} (hx : ∀ b ∈ [l - d, l, l + d, p₀, p₀ + d, p₀ + 2 * d, A, A + d, A', A' + d, p₁,
      p₁ + d, p₁ + 2 * d], rep z.1 ≠ b) :
    Compress_sig E l d p₀ A A' p₁ (swapColumns E p₀ p₁ (2 * d) (Compress_sig E l d p₀ A A' p₁ z)) =
      swapColumns E A l d (swapColumns E A' (l - d) d z) := by
  by_cases hz : z ∈ E
  · have hv : ∀ y : ℝ, ((y : UnitAddCircle), z.2) ∈ E := fun y =>
      (hE ((y : UnitAddCircle), z.2) z rfl).2 hz
    have ez : z = ((rep z.1 : UnitAddCircle), z.2) := Prod.ext (coe_rep _).symm rfl
    have hm := rep_mem z.1
    have key := Compress_sigma_pair hv hd hl o1 o2 o3 o4 o5 hm.1 hm.2 (hx _ (by simp))
      (hx _ (by simp)) (hx _ (by simp)) (hx _ (by simp)) (hx _ (by simp)) (hx _ (by simp))
      (hx _ (by simp)) (hx _ (by simp)) (hx _ (by simp)) (hx _ (by simp)) (hx _ (by simp))
      (hx _ (by simp)) (hx _ (by simp))
    rwa [← ez] at key
  · simp only [Compress_sig, Compress_swapColumns_out hz]

/-! ## The moves of an exchange of columns -/

/-- Two columns of width `d = n w'` at distance `a - b ≥ d` are exchanged on `ℛ` by Lemma 2.1 at
cost at most `40 (a - b)`. -/
theorem Compress_swapcol_k (k t : ℕ) {d : ℝ} {n : ℕ} (hn : 0 < n)
    (hd : d = n * (Par.w k t / 2)) (hnk : n ≤ 2 ^ (2 * k + 24)) {b a : ℝ} (hdX : d ≤ a - b)
    (hb : 0 ≤ b) (ha : a + d ≤ 1) :
    ∃ ms : List Move, (∀ μ ∈ ms, μ.IsHalf ∧ μ.Valid) ∧ totalCost ms ≤ 40 * (a - b) ∧
      Compress_Local b (a + d) ms ∧
      ∀ᵐ z, compose ms z = swapColumns (rowsR (Par.H k t)) b a d z := by
  have hw := Compress_w_pos k t
  have hHw := Compress_H k t
  have hN := Compress_N k t
  have hn1 : n ≠ 0 := by omega
  have hL₁ : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn1
  have hL₂ : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hLk : Nat.log 2 n ≤ 2 * k + 24 :=
    (Nat.log_mono_right hnk).trans (Nat.log_pow (by norm_num) _).le
  obtain ⟨e, he_def⟩ : ∃ e : ℝ, e = 2 ^ Nat.log 2 n * (Par.w k t / 2) := ⟨_, rfl⟩
  have he : 0 < e := by rw [he_def]; positivity
  have hed : e ≤ d := by
    rw [he_def, hd]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hL₁) hw.le
  have hde : d < 2 * e := by
    have : (n : ℝ) < 2 ^ Nat.log 2 n * 2 := by rw [← pow_succ]; exact_mod_cast hL₂
    rw [he_def, hd]
    have h2 := mul_lt_mul_of_pos_right this hw
    linarith
  obtain ⟨M, hM_def⟩ : ∃ M : ℕ, M = 2 ^ (2 * k + 24 - Nat.log 2 n) := ⟨_, rfl⟩
  have hM : 1 ≤ M := by rw [hM_def]; exact Nat.one_le_two_pow
  have hHe : Par.H k t = 2 * M * e := by
    rw [hHw, he_def, hM_def]
    push_cast
    rw [show (2 : ℝ) ^ (2 * k + 25) = 2 * (2 ^ (2 * k + 24 - Nat.log 2 n) * 2 ^ Nat.log 2 n) by
      rw [← pow_add, Nat.sub_add_cancel hLk]; ring]
    ring
  obtain ⟨ms, v, c, hf, hae⟩ := Compress_swapcol he hed hdX hb ha hM hHe hN
  refine ⟨ms, v, ?_, hf, hae⟩
  have hNN0 : (0 : ℝ) ≤ ((2 ^ t * 2 ^ k : ℕ) : ℝ) := Nat.cast_nonneg _
  generalize ((2 ^ t * 2 ^ k : ℕ) : ℝ) = NN at c hN hNN0
  have hP : 2 * (M : ℝ) * NN * e = 1 := by rw [hHe] at hN; linear_combination hN
  have hP0 : (0 : ℝ) ≤ 2 * M * NN :=
    mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg M)) hNN0
  have hPd : 2 * (M : ℝ) * NN * d ≤ 2 :=
    calc 2 * (M : ℝ) * NN * d ≤ 2 * M * NN * (2 * e) := mul_le_mul_of_nonneg_left hde.le hP0
      _ = 2 := by linear_combination 2 * hP
  have hX : 0 ≤ a - b := by linarith
  calc totalCost ms ≤ 2 * M * NN * (20 * d * (a - b)) := c
    _ = (20 * (a - b)) * (2 * M * NN * d) := by ring
    _ ≤ (20 * (a - b)) * 2 := mul_le_mul_of_nonneg_left hPd (by linarith)
    _ = 40 * (a - b) := by ring

end TwoThirds
