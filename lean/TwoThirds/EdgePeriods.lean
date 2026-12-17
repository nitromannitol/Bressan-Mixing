import TwoThirds.EdgeErr

/-! # Vertical periodicity of the exchange bands in Step 2 -/

noncomputable section

open Set

namespace TwoThirds

open Superexponential (TwoTorus)

theorem Edge_rect_add_nat (x y w h : ℝ) (j : ℕ) : rect x (y + j) w h = rect x y w h := by
  ext z
  constructor
  · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, e⟩
    refine ⟨⟨a, b - j⟩, ⟨ha, by constructor <;> linarith [hb.1, hb.2]⟩, ?_⟩
    rw [← e]
    show pt a (b - j) = pt a b
    rw [pt_eq_iff]
    exact ⟨⟨0, by simp⟩, ⟨-j, by push_cast; ring⟩⟩
  · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, e⟩
    refine ⟨⟨a, b + j⟩, ⟨ha, by constructor <;> linarith [hb.1, hb.2]⟩, ?_⟩
    rw [← e]
    show pt a (b + j) = pt a b
    rw [pt_eq_iff]
    exact ⟨⟨0, by simp⟩, ⟨j, by push_cast; ring⟩⟩

/-- Reducing the row of an open rectangle modulo the number of rows preserves
the rectangle on the torus. -/
theorem Edge_rect_rows_mod {x w u : ℝ} {N j : ℕ} (hN : (N : ℝ) * u = 1) :
    rect x (j * u) w u = rect x ((j % N : ℕ) * u) w u := by
  have hsum : (j : ℝ) = ((j / N : ℕ) : ℝ) * N + ((j % N : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod' j N).symm
  have hy : j * u = (j % N : ℕ) * u + ((j / N : ℕ) : ℝ) := by
    calc
      (j : ℝ) * u =
          ((j % N : ℕ) : ℝ) * u + ((j / N : ℕ) : ℝ) * ((N : ℝ) * u) := by
        rw [hsum]
        ring
      _ = _ := by rw [hN, mul_one]
  rw [hy, Edge_rect_add_nat]

/-- A forward-invariant set for a vertical translation of finite order is
invariant in both directions. -/
theorem Edge_up_invariant_of_order {s : ℝ} {A : Set TwoTorus} {N : ℕ}
    (hN : 0 < N) (hzero : ∀ z : TwoTorus, up ((N : ℝ) * s) z = z)
    (h : ∀ z ∈ A, up s z ∈ A) (z : TwoTorus) : up s z ∈ A ↔ z ∈ A := by
  refine ⟨fun hz => ?_, h z⟩
  have iter : ∀ n : ℕ, ∀ w ∈ A, up (n * s) w ∈ A := by
    intro n
    induction n with
    | zero =>
      intro w hw
      simpa [up] using hw
    | succ n ih =>
      intro w hw
      have step := h _ (ih w hw)
      rw [Edge_up_add] at step
      simpa only [Nat.cast_succ, add_mul, one_mul] using step
  have hn : ((N - 1 : ℕ) : ℝ) * s + s = (N : ℝ) * s := by
    rw [Nat.cast_sub (by omega : 1 ≤ N)]
    push_cast
    ring
  have key := iter (N - 1) (up s z) hz
  rw [Edge_up_add, add_comm s, hn, hzero] at key
  exact key

/-- If a list of selected rows repeats under cyclic addition of `M`, the
corresponding exchange rectangles repeat under vertical translation by `M u`. -/
theorem Edge_grid_band_periodic {x w u : ℝ} {N M : ℕ} (hN : (N : ℝ) * u = 1) (P : ℕ → Bool)
    (hP : ∀ q < N, P ((q + M) % N) = P q) (z : TwoTorus) :
    up ((M : ℝ) * u) z ∈ (⋃ y ∈ Edge_grid N P u, rect x y w u) ↔
      z ∈ (⋃ y ∈ Edge_grid N P u, rect x y w u) := by
  have hNpos : 0 < N := by
    by_contra h
    have hz : N = 0 := by omega
    simp [hz] at hN
  apply Edge_up_invariant_of_order hNpos
  · intro z
    have he : (N : ℝ) * ((M : ℝ) * u) = M := by
      rw [mul_left_comm, hN, mul_one]
    have hp : pt 0 (M : ℝ) = pt 0 0 :=
      pt_eq_iff.2 ⟨⟨0, by simp⟩, ⟨(M : ℤ), by push_cast; ring⟩⟩
    rw [he, Edge_up_pt, hp]
    simp [pt]
  · intro z hz
    obtain ⟨y, hy, hz⟩ := mem_iUnion₂.1 hz
    obtain ⟨q, hq, hqP, rfl⟩ := Edge_mem_grid.1 hy
    have hgrid : ((q + M) % N : ℕ) * u ∈ Edge_grid N P u :=
      Edge_mem_grid.2 ⟨(q + M) % N, Nat.mod_lt _ hNpos, by rwa [hP q hq], rfl⟩
    have hloc := Edge_translate_mem_rect 0 ((M : ℝ) * u) hz
    rw [← Edge_up_pt, add_zero, ← add_mul, ← Nat.cast_add, Edge_rect_rows_mod hN] at hloc
    exact mem_iUnion₂.2 ⟨_, hgrid, hloc⟩

end TwoThirds
