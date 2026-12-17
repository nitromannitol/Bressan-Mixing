import TwoThirds.EdgeCoverBands
import TwoThirds.EdgeCoverCounts
import TwoThirds.EdgeTileTransport

/-! # Centered grid windows and their mirror pairs -/

noncomputable section

open Set

namespace TwoThirds

open Superexponential (TwoTorus column)

/-- Use identical horizontal windows for all bands of a given dyadic
side length. Their reflection index is (2c-1) in tile coordinates. -/
def Edge_coverStart (center n : ℕ) : ℕ := center - 2 ^ (n - 1)

theorem Edge_center_window {e ρ : ℝ} {N center n : ℕ}
    (he : 0 < e) (hN : (N : ℝ) * (e / 2) = 1) (hn : 1 ≤ n)
    (h₀ : 0 ≤ (center : ℝ) * (e / 2) - ρ / 4)
    (h₁ : (center : ℝ) * (e / 2) + ρ / 4 ≤ 1)
    (hS : (2 : ℝ) ^ n * (e / 2) ≤ ρ / 2) :
    Edge_coverStart center n + 2 ^ n ≤ N ∧
    (Edge_coverStart center n : ℝ) * (e / 2) =
      (center : ℝ) * (e / 2) - (2 : ℝ) ^ n * (e / 2) / 2 := by
  have hpow : (2 : ℝ) ^ n = 2 * 2 ^ (n - 1) := by
    nth_rw 1 [show n = (n - 1) + 1 by omega]
    rw [pow_succ']
  have h₂ : ((2 ^ (n - 1) : ℕ) : ℝ) * (e / 2) ≤ (center : ℝ) * (e / 2) := by
    push_cast
    linarith [hS, h₀, congrArg (fun x : ℝ => x * (e / 2)) hpow]
  have hsub : 2 ^ (n - 1) ≤ center := by
    exact_mod_cast (le_of_mul_le_mul_right h₂ (half_pos he))
  have heq : (Edge_coverStart center n : ℝ) * (e / 2) =
      (center : ℝ) * (e / 2) - (2 : ℝ) ^ n * (e / 2) / 2 := by
    unfold Edge_coverStart
    rw [Nat.cast_sub hsub]
    push_cast
    rw [hpow]
    ring
  refine ⟨?_, heq⟩
  suffices h : (((Edge_coverStart center n + 2 ^ n : ℕ) : ℝ) * (e / 2)) ≤ (N : ℝ) * (e / 2) by
    exact_mod_cast (le_of_mul_le_mul_right h (half_pos he))
  push_cast
  rw [add_mul, heq, hN]
  linarith

theorem Edge_center_mirror {e : ℝ} {N center n i : ℕ}
    (he : 0 < e) (hn : 1 ≤ n) (hwindow : Edge_coverStart center n + 2 ^ n ≤ N)
    (hi : Edge_coverStart center n ≤ i ∧ i < Edge_coverStart center n + 2 ^ n)
    (hleft : 2 ^ (n - 1) ≤ center) :
    i ≤ 2 * center - 1 ∧
      (Edge_coverStart center n ≤ 2 * center - 1 - i ∧
        2 * center - 1 - i < Edge_coverStart center n + 2 ^ n) := by
  have hpow : 2 ^ n = 2 * (2 ^ (n - 1) : ℕ) := by
    nth_rw 1 [show n = (n - 1) + 1 by omega]
    rw [pow_succ']
  unfold Edge_coverStart at hi ⊢
  omega

/-- An observed point in the horizontal window supplies both paired
column indices. This uses open tiles, so the statement also holds for
points on the boundary of a closed band. -/
theorem Edge_cover_columns {e : ℝ} {N center n i j : ℕ} (he : 0 < e)
    (hN : (N : ℝ) * (e / 2) = 1) (hn : 1 ≤ n) (hwindow : Edge_coverStart center n + 2 ^ n ≤ N)
    (hstart : (Edge_coverStart center n : ℝ) * (e / 2) =
      (center : ℝ) * (e / 2) - (2 : ℝ) ^ n * (e / 2) / 2)
    (hi : i < N) {z : TwoTorus} (hz : z ∈ Edge_tile e i j)
    (hl : (center : ℝ) * (e / 2) - (2 : ℝ) ^ n * (e / 2) / 2 ≤ rep z.1)
    (hr : rep z.1 ≤ (center : ℝ) * (e / 2) + (2 : ℝ) ^ n * (e / 2) / 2) :
    (Edge_coverStart center n ≤ i ∧ i < Edge_coverStart center n + 2 ^ n) ∧
      (Edge_coverStart center n ≤ 2 * center - 1 - i ∧
        2 * center - 1 - i < Edge_coverStart center n + 2 ^ n) := by
  have hNpos : 0 < N := by omega
  have ix := Edge_intTile_x he hNpos hN (by rwa [Edge_intTile_nat] : z ∈ Edge_intTile e i j)
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hi)] at ix
  push_cast at ix
  have hEnd : (((Edge_coverStart center n + 2 ^ n : ℕ) : ℝ) * (e / 2)) =
      (center : ℝ) * (e / 2) + (2 : ℝ) ^ n * (e / 2) / 2 := by
    push_cast
    rw [add_mul, hstart]
    ring
  have hhor : Edge_coverStart center n ≤ i ∧ i < Edge_coverStart center n + 2 ^ n := by
    let u := Edge_coverStart center n
    have hb : rep z.1 ≤ (((Edge_coverStart center n + 2 ^ n : ℕ) : ℝ) * (e / 2)) := hEnd.symm ▸ hr
    have hs : (u : ℝ) * (e / 2) ≤ rep z.1 := hstart.trans_le hl
    obtain ⟨h1, h2⟩ := Edge_grid_interval (i := i) (a := u) (b := (u + 2 ^ n : ℕ))
      (half_pos he) (by exact_mod_cast ix) (by exact_mod_cast (And.intro hs hb))
    exact ⟨by exact_mod_cast h1, by omega⟩
  have hhalf : 2 ^ (n - 1) ≤ center := by
    have hp : (2 : ℝ) ^ n = 2 * 2 ^ (n - 1) := by
      nth_rw 1 [show n = (n - 1) + 1 by omega]
      rw [pow_succ']
    have hl' : (0 : ℝ) ≤ (Edge_coverStart center n : ℝ) * (e / 2) := by positivity
    rw [hstart, hp] at hl'
    have hm : ((2 ^ (n - 1) : ℕ) : ℝ) * (e / 2) ≤ (center : ℝ) * (e / 2) := by
      push_cast
      linarith
    exact_mod_cast (le_of_mul_le_mul_right hm (half_pos he))
  exact ⟨hhor, (Edge_center_mirror he hn hwindow hhor hhalf).2⟩

end TwoThirds
