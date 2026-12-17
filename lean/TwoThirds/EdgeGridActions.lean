import TwoThirds.EdgeTraceGrid

/-! # Grid-aligned square exchanges and prepared-column finishes -/

noncomputable section

open Set

namespace TwoThirds

open Superexponential (TwoTorus column)

theorem Edge_grid_column_mono {a b c d : ℝ} (ha : c ≤ a) (hb : b ≤ d) :
    column a b ⊆ column c d := by
  rintro z ⟨x, ⟨h₁, h₂⟩, hx⟩
  exact ⟨x, ⟨ha.trans h₁, h₂.trans hb⟩, hx⟩

theorem Edge_whole_rect_of_grid {e x y w h : ℝ} {N : ℕ} (he : 0 < e)
    (hN : (N : ℝ) * (e / 2) = 1)
    (hx : Edge_onGrid (e / 2) x) (hy : Edge_onGrid (e / 2) y)
    (hw : Edge_onGrid (e / 2) w) (hh : Edge_onGrid (e / 2) h) :
    Edge_wholeTiles e (rect x y w h) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨c, rfl⟩ := hy
  obtain ⟨b, rfl⟩ := hw
  obtain ⟨d, rfl⟩ := hh
  simpa only [Int.cast_add, add_sub_cancel_left] using Edge_whole_rect he hN a (a + b) c (c + d)

theorem Edge_onGrid_nat_mul {u x : ℝ} (n : ℕ) (hx : Edge_onGrid u x) :
    Edge_onGrid u (n * x) := by
  obtain ⟨i, rfl⟩ := hx
  exact ⟨n * i, by push_cast; ring⟩

theorem Edge_exchange_mapsTo_of_sub {A B E : Set TwoTorus} {d : TwoTorus}
    (hA : A ⊆ E) (hB : B ⊆ E)
    (hAB : ∀ z ∈ A, z + d ∈ B) (hBA : ∀ z ∈ B, z - d ∈ A) :
    MapsTo (exchange A B d) E E := by
  intro z hz
  by_cases ha : z ∈ A
  · rw [Edge_ex_pos ha]
    exact hB (hAB z ha)
  · by_cases hb : z ∈ B
    · rw [Edge_ex_mid ha hb]
      exact hA (hBA z hb)
    · rwa [Edge_ex_out ha hb]

/-- The two sides of a square exchange are unions of fine tiles and both
lie in the horizontal window of the exchange. -/
theorem Edge_square_gridSafe {k t N : ℕ} {E : Set TwoTorus} {x X u : ℝ} {ys : List ℝ}
    (hN : (N : ℝ) * (Par.e k t / 2) = 1) (hX0 : 0 ≤ X)
    (hx : Edge_onGrid (Par.e k t / 2) x)
    (hX : Edge_onGrid (Par.e k t / 2) X)
    (hu : Edge_onGrid (Par.e k t / 2) u) (hy : ∀ y ∈ ys, Edge_onGrid (Par.e k t / 2) y)
    (hE : column x (x + X + u) ⊆ E) :
    (Edge_square_action x X u ys).GridSafe k t E := by
  have he : 0 < Par.e k t := by
    simp only [Par.e, Par.w, Par.rho, Par.H, Par.K, Par.m]
    positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Edge_wholeTiles_iUnion
    intro y
    apply Edge_wholeTiles_iUnion
    intro h
    exact Edge_whole_rect_of_grid he hN hx (hy y h) hu hu
  · apply Edge_wholeTiles_iUnion
    intro y
    apply Edge_wholeTiles_iUnion
    intro h
    exact Edge_whole_rect_of_grid he hN (Edge_onGrid_add hx hX) (hy y h) hu hu
  · apply Edge_exchange_mapsTo_of_sub
    · intro z hz
      obtain ⟨y, -, hz⟩ := mem_iUnion₂.1 hz
      obtain ⟨r, s, hr, -, rfl⟩ := exists_of_mem_rect hz
      exact hE ⟨r, ⟨hr.1.le, by linarith [hr.2]⟩, rfl⟩
    · intro z hz
      obtain ⟨y, -, hz⟩ := mem_iUnion₂.1 hz
      obtain ⟨r, s, hr, -, rfl⟩ := exists_of_mem_rect hz
      exact hE ⟨r, ⟨by linarith [hr.1], hr.2.le⟩, rfl⟩
    · intro z hz
      obtain ⟨y, hy, hr⟩ := mem_iUnion₂.1 hz
      exact mem_iUnion₂.2 ⟨y, hy, Edge_tr_right hr⟩
    · intro z hz
      obtain ⟨y, hy, hr⟩ := mem_iUnion₂.1 hz
      exact mem_iUnion₂.2 ⟨y, hy, Edge_tr_left hr⟩
  · obtain ⟨a, ha⟩ := hX
    exact ⟨a, 0, by rw [ha]; simp⟩

/-- Flights of a prepared-column finish are integer multiples of the tile
height. Its left edge is the remaining grid-alignment requirement. -/
theorem Edge_finish_gridSafe {k t n : ℕ} {x : ℝ} {E : Set TwoTorus}
    (hx0 : 0 ≤ x) (hx1 : x + Par.e k t * n < 1) (hx : Edge_onGrid (Par.e k t / 2) x) :
    (EdgeAction.finish x n).GridSafe k t E := by
  refine ⟨hx0, hx1, hx, 2 ^ (24 + 2 * k) * (n : ℤ), ?_⟩
  rw [Edge_V_eq, Edge_m_eq]
  push_cast
  rw [show 24 + 2 * k = 24 + (k + k) by omega, pow_add, pow_add]
  ring

/-- Both exchanges and the finish in a halving preserve the fine tile grid
in any region containing the full horizontal window. -/
theorem Edge_halving_trace_gridSafe {k t n N ng M m : ℕ} {E : Set TwoTorus} {a b x u : ℝ}
    (hNG : (ng : ℝ) * (Par.e k t / 2) = 1)
    (hu : 0 < u) (hua : u ≤ a) (hax : a ≤ x) (hxb : x + Par.e k t * n ≤ b)
    (hb : b + u / 2 ≤ 1)
    (hA : Edge_onGrid (Par.e k t / 2) a) (hB : Edge_onGrid (Par.e k t / 2) b)
    (hx : Edge_onGrid (Par.e k t / 2) x) (hU : Edge_onGrid (Par.e k t / 2) (u / 2))
    (hE : column (a - u) (b + u / 2) ⊆ E) :
    ∀ op ∈ Edge_halving_trace a b x u n
      (Edge_grid N (fun q => decide (q % (2 * M) < m)) (u / 2))
      (Edge_grid N (fun q => decide (M ≤ q % (2 * M) ∧ q % (2 * M) < M + m)) (u / 2)),
      op.GridSafe k t E := by
  have hfull : Edge_onGrid (Par.e k t / 2) u := by
    convert Edge_onGrid_nat_mul 2 hU using 1 <;> push_cast <;> ring
  have h₁ := Edge_onGrid_sub hA hfull
  have h₂ := Edge_onGrid_sub hA hU
  have hy (P : ℕ → Bool) : ∀ y ∈ Edge_grid N P (u / 2), Edge_onGrid (Par.e k t / 2) y := by
    intro y hy
    obtain ⟨q, -, -, rfl⟩ := Edge_mem_grid.1 hy
    exact Edge_onGrid_nat_mul q hU
  have he : 0 ≤ Par.e k t * n := by
    simp only [Par.e, Par.w, Par.rho, Par.H, Par.K, Par.m]
    positivity
  intro op hop
  simp only [Edge_halving_trace, List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl
  · exact Edge_square_gridSafe hNG (by linarith) h₁ (Edge_onGrid_sub hB h₁) hU (hy _)
      (by simpa only [show a - u + (b - (a - u)) + u / 2 = b + u / 2 by ring] using hE)
  · exact Edge_finish_gridSafe (by linarith) (by linarith) hx
  · refine Edge_square_gridSafe hNG (by linarith) h₂ (Edge_onGrid_sub hB h₂) hU (hy _) ?_
    have eq : a - u / 2 + (b - (a - u / 2)) + u / 2 = b + u / 2 := by ring
    rw [eq]
    exact (Edge_grid_column_mono (by linarith) le_rfl).trans hE


end TwoThirds
