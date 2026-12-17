import TwoThirds.EdgeStep4Cost
import TwoThirds.EdgeWholeTiles

/-! # Covering toroidal bands with grid squares in Step 4 -/

noncomputable section

open Set

namespace TwoThirds

open Superexponential (TwoTorus)

/-- An open rectangle aligned with the vertical grid and meeting row j
contains an integer lift of that entire row. -/
theorem Edge_rect_row_lift {e x w : ℝ} {N i j h : ℕ} {y : ℤ} {z : TwoTorus}
    (he : 0 < e) (hN : (N : ℝ) * (e / 2) = 1) (hj : j < N)
    (ht : z ∈ Edge_tile e i j) (hr : z ∈ rect x ((y : ℝ) * (e / 2)) w (h * (e / 2))) :
    ∃ a : ℕ, a < h ∧ ((y + (a : ℤ)) % (N : ℤ)) = j := by
  obtain ⟨_, v, -, hv, hzt⟩ := exists_of_mem_rect ht
  obtain ⟨_, v', -, hv', hzr⟩ := exists_of_mem_rect hr
  have hc : (v : UnitAddCircle) = (v' : UnitAddCircle) := congrArg Prod.snd (hzt.symm.trans hzr)
  obtain ⟨m, hm⟩ := coe_eq_coe_iff.1 hc
  let l : ℤ := (j : ℤ) - m * (N : ℤ)
  have hEq : (l : ℝ) * (e / 2) = (j : ℝ) * (e / 2) - m := by
    dsimp [l]
    push_cast
    linear_combination -(m : ℝ) * hN
  have hlo : (l : ℝ) * (e / 2) < v' ∧ v' < (l : ℝ) * (e / 2) + e / 2 := by
    rw [hEq]
    exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have hhi : (y : ℝ) * (e / 2) ≤ v' ∧ v' ≤ ((y + (h : ℤ) : ℤ) : ℝ) * (e / 2) := by
    push_cast
    exact ⟨hv'.1.le, by linarith [hv'.2]⟩
  obtain ⟨hl, hh⟩ := Edge_grid_interval (half_pos he) hlo hhi
  let a := (l - y).toNat
  have ha : (a : ℤ) = l - y := Int.toNat_of_nonneg (sub_nonneg.2 hl)
  have hn0 : (0 : ℤ) ≤ j := Int.natCast_nonneg _
  have hnj : (j : ℤ) < N := by exact_mod_cast hj
  refine ⟨a, by omega, ?_⟩
  rw [ha, show y + (l - y) = l by omega]
  dsimp [l]
  rw [Int.sub_emod, Int.mul_emod, Int.emod_self, mul_zero, Int.zero_emod, sub_zero, Int.emod_emod,
    Int.emod_eq_of_lt hn0 hnj]

/-- Reduce a signed starting row to the fundamental interval before
constructing the cyclic cover. -/
def Edge_signedBandSquares (x : ℕ) (y : ℤ) (n blocks h : ℕ) : List (ℕ × ℕ × ℕ) :=
  Edge_bandSquares x (y % (2 ^ n * (blocks : ℤ))).toNat n blocks h

theorem Edge_signedBandSquares_count (x : ℕ) (y : ℤ) (n blocks h : ℕ) :
    (Edge_signedBandSquares x y n blocks h).length = h / 2 ^ n + 2 := by
  simp [Edge_signedBandSquares, Edge_bandSquares_length]

theorem Edge_cover_rect_observed {e x w : ℝ} {N i i' j h start n blocks : ℕ} {y : ℤ}
    (he : 0 < e) (hN : (N : ℝ) * (e / 2) = 1) (hblocks : N = 2 ^ n * blocks) (hj : j < N)
    (hi : start ≤ i ∧ i < start + 2 ^ n) (hi' : start ≤ i' ∧ i' < start + 2 ^ n)
    {z : TwoTorus} (ht : z ∈ Edge_tile e i j) (hr : z ∈ rect x ((y : ℝ) * (e / 2)) w (h * (e / 2))) :
    ∃ q ∈ Edge_signedBandSquares start y n blocks h,
      Edge_inSq q.1 q.2.1 q.2.2 i j ∧ Edge_inSq q.1 q.2.1 q.2.2 i' j := by
  obtain ⟨a, ha, hm⟩ := Edge_rect_row_lift he hN hj ht hr
  have hN0 : (N : ℤ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have heq : (2 ^ n * (blocks : ℤ)) = (N : ℤ) := by exact_mod_cast hblocks.symm
  let u := (y % (N : ℤ)).toNat
  have hu : (u : ℤ) = y % (N : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hN0)
  have hj' : (u + a) % N = j := by
    have hm' : (((u + a) % N : ℕ) : ℤ) = (j : ℤ) := by
      push_cast
      rw [hu, Int.add_emod (y % (N : ℤ)), Int.emod_emod]
      rwa [Int.add_emod] at hm
    exact_mod_cast hm'
  obtain ⟨q, hq, hqi, hqi'⟩ := Edge_mem_bandSquares (y := u) (blocks := blocks) ha hi hi'
  rw [← hblocks, hj'] at hqi hqi'
  exact ⟨q, by simpa only [Edge_signedBandSquares, heq] using hq, hqi, hqi'⟩

/-- The cover for a periodic phase is the concatenation of the covers of
its bands, starting at a possibly negative grid row. -/
def Edge_phaseSquares (x : ℕ) (y₀ : ℤ) (d n blocks h nr : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range nr).flatMap fun (j : ℕ) => Edge_signedBandSquares x (y₀ + (j : ℤ) * (d : ℤ)) n blocks h

theorem Edge_phaseSquares_length (x : ℕ) (y₀ : ℤ) (d n blocks h nr : ℕ) :
    (Edge_phaseSquares x y₀ d n blocks h nr).length = nr * (h / 2 ^ n + 2) := by
  unfold Edge_phaseSquares
  have drop (l : List ℕ) :
      (l.flatMap fun (j : ℕ) => Edge_signedBandSquares x (y₀ + (j : ℤ) * (d : ℤ)) n blocks h).length =
        l.length * (h / 2 ^ n + 2) := by
    induction l with
    | nil => simp
    | cons j l ih =>
      simp only [List.flatMap_cons, List.length_append, Edge_signedBandSquares_count, ih, List.length_cons]
      rw [Nat.add_mul, one_mul, Nat.add_comm]
  rw [drop, List.length_range]

theorem Edge_phaseSquares_observed {e x w : ℝ} {N i i' j h start n blocks d nr : ℕ} {y₀ : ℤ}
    (he : 0 < e) (hN : (N : ℝ) * (e / 2) = 1) (hblocks : N = 2 ^ n * blocks) (hj : j < N)
    (hi : start ≤ i ∧ i < start + 2 ^ n) (hi' : start ≤ i' ∧ i' < start + 2 ^ n)
    {z : TwoTorus} (ht : z ∈ Edge_tile e i j)
    (hz : z ∈ Edge_bands x w ((y₀ : ℝ) * (e / 2)) (h * (e / 2)) (d * (e / 2)) nr) :
    ∃ q ∈ Edge_phaseSquares start y₀ d n blocks h nr,
      Edge_inSq q.1 q.2.1 q.2.2 i j ∧ Edge_inSq q.1 q.2.1 q.2.2 i' j := by
  obtain ⟨l, hl, hz⟩ := mem_iUnion₂.1 hz
  have hy : (y₀ : ℝ) * (e / 2) + (l : ℝ) * ((d : ℝ) * (e / 2)) =
      (((y₀ + (l : ℤ) * (d : ℤ) : ℤ) : ℝ)) * (e / 2) := by push_cast; ring
  rw [hy] at hz
  obtain ⟨q, hq, h1, h2⟩ := Edge_cover_rect_observed he hN hblocks hj hi hi' ht hz
  exact ⟨q, List.mem_flatMap.2 ⟨l, List.mem_range.2 hl, hq⟩, h1, h2⟩

end TwoThirds
