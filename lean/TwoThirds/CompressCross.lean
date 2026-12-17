import TwoThirds.CompressMaterial

/-!
# Lemma 3.2: the cross exchange χ (`.tex` line 368)

The gathered parts `G` are rectangles of height `s` at heights `k s`; when `H = 4 M s`, each lies in
one quarter of a period, so `G ∩ ℛ` is the rows of the indices `k` with `⌊k/M⌋ ≡ 1, 2` modulo `4`
(`Compress_rect_quarter`, `Compress_cols_R`). The cross exchange of `G ∩ ℛ` with its translate by
`c = edge 1 - edge 0` is made by Lemma 2.1 on pieces of height `t ≤ v` (`Compress_chi`).
-/

noncomputable section

open Set MeasureTheory

namespace TwoThirds

open Superexponential (TwoTorus column)

/-- A rectangle of height `s` at height `k s`, with `H = 4 M s`, is in `ℛ` or outside it according
to the quarter `⌊k/M⌋` modulo `4`. -/
theorem Compress_rect_quarter {b w s H : ℝ} {Mq k : ℕ} (hs : 0 < s) (hMq : 0 < Mq)
    (hH : H = 4 * Mq * s) (hb : 0 ≤ b) (hbw : b + w ≤ 1) (htop : (k : ℝ) * s + s ≤ 1)
    {z : TwoTorus} (hz : z ∈ rect b (0 + k * s) w s) :
    z ∈ rowsR H ↔ (k / Mq % 4 = 1 ∨ k / Mq % 4 = 2) := by
  have hk0 : (0 : ℝ) ≤ 0 + k * s := by have := mul_nonneg (Nat.cast_nonneg k) hs.le; linarith
  obtain ⟨-, y₁, y₂⟩ := (Compress_mem_rect hb hbw hk0 (by linarith)).1 hz
  have hH0 : 0 < H := by rw [hH]; positivity
  have c₁ : ((k / Mq : ℕ) : ℝ) * Mq ≤ k := by exact_mod_cast Nat.div_mul_le_self k Mq
  have c₂ : (k : ℝ) + 1 ≤ (((k / Mq : ℕ) : ℝ) + 1) * Mq := by
    have h := Nat.lt_mul_div_succ k hMq
    rw [Nat.mul_comm] at h
    exact_mod_cast Nat.succ_le_of_lt h
  have l₁ := mul_le_mul_of_nonneg_right c₁ hs.le
  have l₂ := mul_le_mul_of_nonneg_right c₂ hs.le
  have e := Compress_quarter hH0 (a := ((k / Mq : ℕ) : ℤ)) (y := rep z.2)
    (by rw [Int.cast_natCast, hH]; nlinarith) (by rw [Int.cast_natCast, hH]; nlinarith)
  show (1 / 4 ≤ Int.fract (rep z.2 / H) ∧ Int.fract (rep z.2 / H) < 3 / 4) ↔ _
  rw [e]
  constructor <;> intro h <;> omega

/-- The indices of the rectangles in `ℛ`. -/
def Compress_ksR (Mq : ℕ) (ks : List ℕ) : List ℕ :=
  ks.filter fun k => k / Mq % 4 = 1 ∨ k / Mq % 4 = 2

theorem Compress_cols_R {bs : List ℝ} {w s H : ℝ} {Mq : ℕ} {ks : List ℕ} (hs : 0 < s)
    (hMq : 0 < Mq) (hH : H = 4 * Mq * s) (hbs : ∀ b ∈ bs, 0 ≤ b ∧ b + w ≤ 1)
    (htop : ∀ k ∈ ks, (k : ℝ) * s + s ≤ 1) (z : TwoTorus) :
    z ∈ Compress_cols bs w 0 s (Compress_ksR Mq ks) ↔ z ∈ Compress_cols bs w 0 s ks ∩ rowsR H := by
  constructor
  · rintro ⟨b, hb, k, hk, h⟩
    rw [Compress_ksR, List.mem_filter] at hk
    refine ⟨⟨b, hb, k, hk.1, h⟩, (Compress_rect_quarter hs hMq hH (hbs b hb).1 (hbs b hb).2
      (htop k hk.1) h).2 (by simpa using hk.2)⟩
  · rintro ⟨⟨b, hb, k, hk, h⟩, hR⟩
    refine ⟨b, hb, k, ?_, h⟩
    rw [Compress_ksR, List.mem_filter]
    exact ⟨hk, by simpa using (Compress_rect_quarter hs hMq hH (hbs b hb).1 (hbs b hb).2
      (htop k hk) h).1 hR⟩

/-- The exchange of the rows `ks` of the column `(p, p + v)` with their translate by `c`, by
Lemma 2.1 on pieces of height `t ≤ v`, `s = N_t t`. -/
theorem Compress_cross_moves {p c v s t : ℝ} {Nt K κt : ℕ} {ks : List ℕ} (hv : 0 < v)
    (hp : 0 ≤ p) (hpc : p + c + v ≤ 1) (hvc : v ≤ c) (ht : 0 < t) (htv : t ≤ v) (hNt : 0 < Nt)
    (hst : s = Nt * t) (hK : (K : ℝ) * s = 1) (hlt : ∀ k ∈ ks, k < K)
    (hκt : (2 : ℝ) ^ κt * t = 1) :
    ∃ ms : List Move, (∀ μ ∈ ms, μ.IsHalf ∧ μ.Valid) ∧
      totalCost ms ≤ ((ks.length * Nt : ℕ) : ℝ) * (20 * v * c) ∧
      Compress_Local p (p + c + v) ms ∧
      ∀ᵐ z, compose ms z =
        exchange (Compress_cols [p] v 0 s ks) (Compress_cols [p + c] v 0 s ks) (pt c 0) z := by
  obtain ⟨ms, hv', hc, hloc, ha⟩ := Compress_cols_ex (X := c) (w := v) (t := t) (y₀ := 0)
    (Compress_fine_nodup Nt K ks) ht htv hvc le_rfl
    (Compress_fine_top ht (by rw [← hst]; exact hK)) [p]
    (fun b hb => by
      rw [List.mem_singleton] at hb
      subst hb
      exact ⟨hp, hpc⟩)
    (List.pairwise_singleton _ _)
  refine ⟨ms, hv', ?_, hloc _ _ (by simp), ?_⟩
  · rw [List.length_singleton, Nat.cast_one, one_mul] at hc
    refine hc.trans ?_
    have hl : ((Compress_fine Nt K ks).length : ℝ) ≤ ((ks.length * Nt : ℕ) : ℝ) := by
      exact_mod_cast Compress_fine_length hNt K ks
    exact mul_le_mul_of_nonneg_right hl (by nlinarith)
  · filter_upwards [ha, Compress_offB_ae hκt] with z hz hzo
    rw [hz]
    have h1 : ∀ b ∈ [p], 0 ≤ b ∧ b + v ≤ 1 := fun b hb => by
      rw [List.mem_singleton] at hb
      subst hb
      exact ⟨hp, by linarith⟩
    have h2 : ∀ b ∈ [p + c], 0 ≤ b ∧ b + v ≤ 1 := fun b hb => by
      rw [List.mem_singleton] at hb
      subst hb
      exact ⟨by linarith, by linarith⟩
    exact Compress_ex_congr (Compress_cols_fine ht hNt hst h1 hK hlt hzo)
      (Compress_cols_fine ht hNt hst h2 hK hlt hzo)

/-- The cross exchange χ: the gathered parts in `ℛ` with their translate by `c`. -/
theorem Compress_chi {p c v s t H : ℝ} {Nt K κt Mq : ℕ} {ks : List ℕ} (hv : 0 < v)
    (hp : 0 ≤ p) (hpc : p + c + v ≤ 1) (hvc : v ≤ c) (ht : 0 < t) (htv : t ≤ v) (hNt : 0 < Nt)
    (hst : s = Nt * t) (hK : (K : ℝ) * s = 1) (hlt : ∀ k ∈ ks, k < K)
    (hκt : (2 : ℝ) ^ κt * t = 1) (hMq : 0 < Mq) (hH : H = 4 * Mq * s)
    (htop : ∀ k ∈ ks, (k : ℝ) * s + s ≤ 1) :
    ∃ ms : List Move, (∀ μ ∈ ms, μ.IsHalf ∧ μ.Valid) ∧
      totalCost ms ≤ ((ks.length * Nt : ℕ) : ℝ) * (20 * v * c) ∧
      Compress_Local p (p + c + v) ms ∧
      ∀ᵐ z, compose ms z = exchange (Compress_cols [p] v 0 s ks ∩ rowsR H)
        (Compress_cols [p + c] v 0 s ks ∩ rowsR H) (pt c 0) z := by
  have hs0 : 0 < s := by rw [hst]; exact mul_pos (by exact_mod_cast hNt) ht
  obtain ⟨ms, hv', hc, hloc, ha⟩ := Compress_cross_moves (ks := Compress_ksR Mq ks) hv hp hpc hvc ht
    htv hNt hst hK (fun k hk => hlt k (List.mem_filter.1 hk).1) hκt
  refine ⟨ms, hv', hc.trans ?_, hloc, ?_⟩
  · have hl : (((Compress_ksR Mq ks).length * Nt : ℕ) : ℝ) ≤ ((ks.length * Nt : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_le_mul_right Nt (List.length_filter_le _ _)
    exact mul_le_mul_of_nonneg_right hl (by nlinarith)
  · filter_upwards [ha] with z hz
    rw [hz]
    have h1 : ∀ b ∈ [p], 0 ≤ b ∧ b + v ≤ 1 := fun b hb => by
      rw [List.mem_singleton] at hb
      subst hb
      exact ⟨hp, by linarith⟩
    have h2 : ∀ b ∈ [p + c], 0 ≤ b ∧ b + v ≤ 1 := fun b hb => by
      rw [List.mem_singleton] at hb
      subst hb
      exact ⟨by linarith, by linarith⟩
    exact Compress_ex_congr (Compress_cols_R hs0 hMq hH h1 htop z)
      (Compress_cols_R hs0 hMq hH h2 htop z)

end TwoThirds
