import TwoThirds.CompressGatherAll

/-!
# Lemma 3.2: the moves of a gathering round (`.tex` line 368)

A round `Compress_gΓ` is made almost everywhere by Lemma 2.1 exchanges of the pieces of height
`t ≤ v` of its parts (`Compress_cols_ex`), at cost `N |ks| (s/t) · 20 v (U - v)`
(`Compress_gΓ_moves`).
-/

noncomputable section

open Set MeasureTheory

namespace TwoThirds

open Superexponential (TwoTorus column)

theorem Compress_fine_length {N : ℕ} (hN : 0 < N) (K : ℕ) (ks : List ℕ) :
    (Compress_fine N K ks).length ≤ ks.length * N := by
  have hl : ∀ l : List ℕ,
      (l.flatMap fun k' => (List.range N).map (k' * N + ·)).length = l.length * N := by
    intro l
    induction l with
    | nil => simp
    | cons x l ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.length_map, List.length_range,
        List.length_cons]
      ring
  have hs : Compress_fine N K ks ⊆ ks.flatMap fun k' => (List.range N).map (k' * N + ·) := by
    intro k hk
    obtain ⟨-, hk2⟩ := Compress_mem_fine.1 hk
    rw [List.mem_flatMap]
    refine ⟨k / N, hk2, List.mem_map.2 ⟨k % N, List.mem_range.2 (Nat.mod_lt _ hN), ?_⟩⟩
    show k / N * N + k % N = k
    rw [Nat.mul_comm]
    exact Nat.div_add_mod k N
  exact ((Compress_fine_nodup N K ks).subperm hs).length_le.trans (hl ks).le

/-- The moves of a gathering round, on pieces of height `t ≤ v`, `s = N_t t`. -/
theorem Compress_gΓ_moves {x₀ U v s t : ℝ} {N Nt K κt : ℕ} {ks : List ℕ} (hv : 0 < v)
    (h2v : 2 * v ≤ U) (hx₀ : 0 ≤ x₀) (hx₁ : x₀ + 2 * N * U ≤ 1) (ht : 0 < t) (htv : t ≤ v)
    (hNt : 0 < Nt) (hst : s = Nt * t) (hK : (K : ℝ) * s = 1) (hlt : ∀ k ∈ ks, k < K)
    (hκt : (2 : ℝ) ^ κt * t = 1) :
    ∃ ms : List Move, (∀ μ ∈ ms, μ.IsHalf ∧ μ.Valid) ∧
      totalCost ms ≤ N * ((ks.length * Nt : ℕ) * (20 * v * (U - v))) ∧
      Compress_Local x₀ (x₀ + 2 * N * U) ms ∧
      ∀ᵐ z, compose ms z = Compress_gΓ x₀ U v s N ks z := by
  have hU : 0 < U := by linarith
  have hNU : ∀ m < N, (m : ℝ) * U + U ≤ N * U := fun m hm => by
    have : ((m + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hm
    push_cast at this
    nlinarith
  have hm0 : ∀ m : ℕ, (0 : ℝ) ≤ m * U := fun m => mul_nonneg (Nat.cast_nonneg m) hU.le
  set f : ℕ → ℝ := fun m => x₀ + 2 * m * U + (U - v) with hf
  have hbs : ∀ b ∈ (List.range N).map f, 0 ≤ b ∧ b + (U - v) + v ≤ 1 := by
    intro b hb
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hb
    rw [List.mem_range] at hm
    simp only [hf]
    constructor <;> nlinarith [hNU m hm, hm0 m]
  have hsep : ((List.range N).map f).Pairwise
      (fun b b' => b + (U - v) + v ≤ b' ∨ b' + (U - v) + v ≤ b) := by
    refine List.pairwise_map.2 ((List.pairwise_lt_range (n := N)).imp ?_)
    intro m m' hmm'
    left
    have : ((m + 1 : ℕ) : ℝ) ≤ m' := by exact_mod_cast hmm'
    push_cast at this
    simp only [hf]
    nlinarith
  obtain ⟨ms, hv', hc, hloc, ha⟩ := Compress_cols_ex (X := U - v) (w := v) (t := t) (y₀ := 0)
    (Compress_fine_nodup Nt K ks) ht htv (by linarith) le_rfl
    (Compress_fine_top ht (by rw [← hst]; exact hK)) ((List.range N).map f) hbs hsep
  refine ⟨ms, hv', ?_, hloc _ _ ?_, ?_⟩
  · rw [List.length_map, List.length_range] at hc
    refine hc.trans ?_
    have hl : ((Compress_fine Nt K ks).length : ℝ) ≤ ((ks.length * Nt : ℕ) : ℝ) := by
      exact_mod_cast Compress_fine_length hNt K ks
    have hX : 0 ≤ 20 * v * (U - v) := by nlinarith
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hl hX) (Nat.cast_nonneg N)
  · intro b hb
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hb
    rw [List.mem_range] at hm
    simp only [hf]
    constructor <;> nlinarith [hNU m hm, hm0 m]
  · filter_upwards [ha, Compress_offB_ae hκt] with z hz hzo
    rw [hz]
    have hbs' : ∀ b ∈ (List.range N).map f, 0 ≤ b ∧ b + v ≤ 1 := fun b hb =>
      ⟨(hbs b hb).1, by linarith [(hbs b hb).2, (hbs b hb).1]⟩
    have hbs'' : ∀ b ∈ ((List.range N).map f).map (· + (U - v)), 0 ≤ b ∧ b + v ≤ 1 := by
      intro b hb
      obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hb
      exact ⟨by linarith [(hbs b' hb').1], by linarith [(hbs b' hb').2]⟩
    have e' : ((List.range N).map f).map (· + (U - v)) =
        (List.range N).map fun m : ℕ => x₀ + 2 * m * U + (U - v) + (U - v) := by
      rw [List.map_map]
      rfl
    unfold Compress_gΓ Compress_gA Compress_gA'
    rw [← e']
    exact Compress_ex_congr (Compress_cols_fine ht hNt hst hbs' hK hlt hzo)
      (Compress_cols_fine ht hNt hst hbs'' hK hlt hzo)

end TwoThirds
