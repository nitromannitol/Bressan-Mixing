import TwoThirds.EdgeCoverErrors

/-! # The finite correction cover and its cost -/

noncomputable section

open Set

namespace TwoThirds

open Superexponential (TwoTorus)

namespace EdgeCover

abbrev Box := ℕ × ℕ × ℕ

def area (e : ℝ) (q : Box) : ℝ := ((2 : ℝ) ^ q.2.2 * (e / 2)) ^ 2

def full (x n blocks : ℕ) : List Box :=
  (List.range blocks).map fun j => (x, j * 2 ^ n, n)

def window (k t center n : ℕ) (y : ℤ) (d height count : ℕ) : List Box :=
  Edge_phaseSquares (Edge_coverStart center n) y d n (N k t / 2 ^ n) height count

def stripBoxes (k t center : ℕ) : List Box :=
  full (Edge_coverStart center (W k + 3)) (W k + 3) (N k t / 2 ^ (W k + 3))

def fixedBoxes (k t center i : ℕ) : List Box :=
  window k t center (P k i + 3) 0 (2 ^ (11 + k + P k i))
    (2 * 2 ^ (P k i)) (periods k t i)

def halfBoxes (k t center i j : ℕ) (y : ℤ) : List Box :=
  window k t center (halfExp k i j) y (2 ^ (11 + k + P k i - j))
    (2 ^ (P k i)) (periods k t i * 2 ^ j)

def roundBoxes (k t center i : ℕ) (starts : ℕ → ℕ → Fin 4 → ℤ) : List Box :=
  fixedBoxes k t center i ++ (List.range (11 + k)).flatMap fun j =>
    (List.ofFn fun f : Fin 4 => halfBoxes k t center i j (starts i j f)).flatten

def boxes (k t center : ℕ) (starts : ℕ → ℕ → Fin 4 → ℤ) : List Box :=
  stripBoxes k t center ++ (List.range (k - 2)).flatMap fun i =>
    roundBoxes k t center i starts

theorem full_mem {x n blocks : ℕ} {q : Box} (hq : q ∈ full x n blocks) :
    q.1 = x ∧ q.2.2 = n ∧ q.2.1 + 2 ^ n ≤ 2 ^ n * blocks := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hq
  refine ⟨rfl, rfl, ?_⟩
  change j * 2 ^ n + 2 ^ n ≤ 2 ^ n * blocks
  rw [← Nat.succ_mul, Nat.mul_comm (2 ^ n)]
  exact Nat.mul_le_mul_right _ (List.mem_range.1 hj)

theorem window_mem {k t center n d height count : ℕ} {y : ℤ} {q : Box}
    (hn : 1 ≤ n) (hb : 0 < N k t / 2 ^ n)
    (hx : Edge_coverStart center n + 2 ^ n ≤ 2 ^ n * (N k t / 2 ^ n))
    (hq : q ∈ window k t center n y d height count) :
    q.1 = Edge_coverStart center n ∧ q.2.2 = n ∧ q.2.1 + 2 ^ n ≤ 2 ^ n * (N k t / 2 ^ n) := by
  obtain ⟨l, hl, hq⟩ := List.mem_flatMap.1 hq
  have h := Edge_bandSquares_bounds hn hb hx q hq
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hq
  exact ⟨rfl, rfl, h.2.2⟩

theorem full_covers {x n blocks i i' j : ℕ}
    (hi : x ≤ i ∧ i < x + 2 ^ n) (hi' : x ≤ i' ∧ i' < x + 2 ^ n)
    (hj : j < 2 ^ n * blocks) :
    ∃ q ∈ full x n blocks, Edge_inSq q.1 q.2.1 q.2.2 i j ∧ Edge_inSq q.1 q.2.1 q.2.2 i' j := by
  have h₂ : 0 < 2 ^ n := by positivity
  have hl : j / 2 ^ n < blocks := (Nat.div_lt_iff_lt_mul h₂).2 (by simpa [Nat.mul_comm] using hj)
  have hlt := Nat.mod_lt j h₂
  have hrow := Nat.div_add_mod' j (2 ^ n)
  exact ⟨(x, j / 2 ^ n * 2 ^ n, n), List.mem_map.2 ⟨j / 2 ^ n, List.mem_range.2 hl, rfl⟩,
    ⟨hi.1, hi.2, by dsimp; omega, by dsimp; omega⟩,
    ⟨hi'.1, hi'.2, by dsimp; omega, by dsimp; omega⟩⟩

theorem sum_areas_constant (k t n : ℕ) (l : List Box) (h : ∀ q ∈ l, q.2.2 = n) :
    (l.map (area (Par.e k t))).sum = box k t l.length n := by
  induction l with
  | nil => simp [box]
  | cons q l ih =>
    have hq := h q List.mem_cons_self
    have hl : ∀ q ∈ l, q.2.2 = n := fun q hq => h q (List.mem_cons_of_mem _ hq)
    simp only [List.map_cons, List.sum_cons, List.length_cons, area, box, hq, Nat.cast_add, Nat.cast_one]
    rw [ih hl]
    unfold box
    ring

theorem areas_strip (k t center : ℕ) :
    ((stripBoxes k t center).map (area (Par.e k t))).sum = strip k t := by
  unfold stripBoxes
  rw [sum_areas_constant k t (W k + 3) _ (fun _ hq => (full_mem hq).2.1)]
  simp [full, strip]

theorem areas_window (k t center n : ℕ) (y : ℤ) (d height count : ℕ) :
    ((window k t center n y d height count).map (area (Par.e k t))).sum =
      box k t (count * (height / 2 ^ n + 2)) n := by
  rw [sum_areas_constant k t n _]
  · rw [window, Edge_phaseSquares_length]
  · intro q hq
    obtain ⟨l, hl, hq⟩ := List.mem_flatMap.1 hq
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hq
    rfl

theorem sum_flat_boxes {α : Type} (l : List α) (f : α → List Box) (g : Box → ℝ) :
    ((l.flatMap f).map g).sum = (l.map fun x => ((f x).map g).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

theorem sum_map_range (f : ℕ → ℝ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
                 simp

theorem areas_round (k t center i : ℕ) (starts : ℕ → ℕ → Fin 4 → ℤ) :
    ((roundBoxes k t center i starts).map (area (Par.e k t))).sum =
      fixed k t i + 4 * ∑ j ∈ Finset.range (11 + k), half k t i j := by
  have one (j : ℕ) :
      (((List.ofFn fun f : Fin 4 => halfBoxes k t center i j (starts i j f)).flatten).map
        (area (Par.e k t))).sum = 4 * half k t i j := by
    rw [List.flatten_eq_flatMap, sum_flat_boxes]
    have hh (f : Fin 4) :
        ((halfBoxes k t center i j (starts i j f)).map (area (Par.e k t))).sum = half k t i j := by
      rw [halfBoxes, areas_window]
      rfl
    simp [List.map_ofFn, hh]
    ring
  simp only [roundBoxes, List.map_append, List.sum_append, sum_flat_boxes, one]
  rw [fixedBoxes, areas_window]
  change fixed k t i + _ = _
  congr 1
  rw [Finset.mul_sum, sum_map_range]

theorem areas_boxes {k : ℕ} (t center : ℕ) (hk : 3 ≤ k) (starts : ℕ → ℕ → Fin 4 → ℤ) :
    ((boxes k t center starts).map (area (Par.e k t))).sum ≤
      3080 * Par.w k t * (Par.Lambda k : ℝ) := by
  simp only [boxes, List.map_append, List.sum_append, sum_flat_boxes, areas_strip, areas_round]
  rw [sum_map_range]
  exact bound t hk

end EdgeCover

end TwoThirds
