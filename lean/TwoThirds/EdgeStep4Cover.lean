import TwoThirds.EdgeStep3Ex

/-! # Grid squares covering a band of affected tiles in Step 4 -/

noncomputable section

namespace TwoThirds

/-- Cover a vertical band starting at row `y` by aligned blocks of height
`2^n`. Row positions are taken cyclically in `2^n * blocks` rows. -/
def Edge_bandSquares (x y n blocks height : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range (height / (2 ^ n) + 2)).map fun j =>
    (x, ((y / (2 ^ n) + j) % blocks) * 2 ^ n, n)

theorem Edge_bandSquares_length (x y n blocks height : ℕ) :
    (Edge_bandSquares x y n blocks height).length = height / (2 ^ n) + 2 := by
  simp [Edge_bandSquares]

theorem Edge_bandSquares_bounds {x y n blocks height : ℕ} (hn : 1 ≤ n) (hb : 0 < blocks)
    (hx : x + 2 ^ n ≤ 2 ^ n * blocks) :
    ∀ q ∈ Edge_bandSquares x y n blocks height,
      1 ≤ q.2.2 ∧ q.1 + 2 ^ q.2.2 ≤ 2 ^ n * blocks ∧ q.2.1 + 2 ^ q.2.2 ≤ 2 ^ n * blocks := by
  intro q hq
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hq
  refine ⟨hn, hx, ?_⟩
  have hlast : (y / 2 ^ n + j) % blocks + 1 ≤ blocks := Nat.mod_lt _ hb
  change (y / 2 ^ n + j) % blocks * 2 ^ n + 2 ^ n ≤ 2 ^ n * blocks
  calc
    (y / 2 ^ n + j) % blocks * 2 ^ n + 2 ^ n =
        ((y / 2 ^ n + j) % blocks + 1) * 2 ^ n := by rw [Nat.add_mul, one_mul]
    _ ≤ blocks * 2 ^ n := Nat.mul_le_mul_right _ hlast
    _ = 2 ^ n * blocks := Nat.mul_comm _ _

/-- The same square covers a tile and its horizontal mate whenever both are in
the horizontal window. The bound also covers bands that straddle the torus seam. -/
theorem Edge_mem_bandSquares {x y n blocks height i i' a : ℕ} (ha : a < height)
    (hi : x ≤ i ∧ i < x + 2 ^ n) (hi' : x ≤ i' ∧ i' < x + 2 ^ n) :
    ∃ q ∈ Edge_bandSquares x y n blocks height,
      Edge_inSq q.1 q.2.1 q.2.2 i ((y + a) % (2 ^ n * blocks)) ∧
      Edge_inSq q.1 q.2.1 q.2.2 i' ((y + a) % (2 ^ n * blocks)) := by
  let side : ℕ := 2 ^ n
  have hs : 0 < side := by dsimp [side]; positivity
  let row : ℕ := (y + a) % (side * blocks)
  let q : ℕ := (y + a) / side - y / side
  have hsum : y / side + q = (y + a) / side :=
    Nat.add_sub_of_le (Nat.div_le_div_right (Nat.le_add_right y a))
  have hupper : (y + a) / side ≤ y / side + height / side + 1 := by
    rw [Nat.add_div hs]
    have hdiv : a / side ≤ height / side := Nat.div_le_div_right ha.le
    split <;> omega
  have hq : q < height / side + 2 := by omega
  have hbase : ((y / side + q) % blocks) * side = row / side * side := by
    dsimp [row]
    rw [hsum, Nat.mod_mul_right_div_self]
  have hrow := Nat.div_add_mod' row side
  have hrem := Nat.mod_lt row hs
  have hlow : row / side * side ≤ row := by omega
  have hhigh : row < row / side * side + side := by omega
  refine ⟨(x, ((y / side + q) % blocks) * side, n),
    List.mem_map.2 ⟨q, List.mem_range.2 hq, rfl⟩, ?_, ?_⟩
  · exact ⟨hi.1, hi.2, by rw [hbase]; exact hlow, by rw [hbase]; exact hhigh⟩
  · exact ⟨hi'.1, hi'.2, by rw [hbase]; exact hlow, by rw [hbase]; exact hhigh⟩

end TwoThirds
