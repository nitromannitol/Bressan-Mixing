import TwoThirds.Basic

/-!
# Lemma 2.1 (`l.path`)

Two congruent rectangles `A = [x, x + s] × [y, y + h]` and `B = [x + X, x + X + s] × [y, y + h]`
are exchanged by half turns, as in the proof of the paper: `A` is exchanged with its right
neighbour `C` of width `s` by `swap`, `C` is exchanged with `B` (recursively), and the first
exchange is undone. When `X < 2s`, the gap between `A` and `B` has width `X - s < s`, and the
exchange with the gap, the exchange of the two adjacent rectangles and its undoing are made
together by the four half turns of `direct`: the half turn of the span, then the half turns of
`A`, `B` and of the gap. For `X = s` there is no gap, and `direct` is `swap`, of cost `6 s²`.
-/

noncomputable section

open Set MeasureTheory

namespace TwoThirds

open Superexponential (TwoTorus)

/-! ## The exchange map -/

theorem ex_left {R R' : Set TwoTorus} {d z : TwoTorus} (h : z ∈ R) :
    exchange R R' d z = z + d := by
  rw [exchange, if_pos h]

theorem ex_right {R R' : Set TwoTorus} {d z : TwoTorus} (h : z ∉ R) (h' : z ∈ R') :
    exchange R R' d z = z - d := by
  rw [exchange, if_neg h, if_pos h']

theorem ex_none {R R' : Set TwoTorus} {d z : TwoTorus} (h : z ∉ R) (h' : z ∉ R') :
    exchange R R' d z = z := by
  rw [exchange, if_neg h, if_neg h']

/-- `A ↔ C`, then `C ↔ B`, then `A ↔ C` again, is `A ↔ B`. -/
theorem exchange_chain {x y s h X : ℝ} (hs : 0 < s) (h2 : 2 * s ≤ X) (h1 : X + s ≤ 1)
    (z : TwoTorus) :
    exchange (rect x y s h) (rect (x + s) y s h) (pt s 0)
      (exchange (rect (x + s) y s h) (rect (x + X) y s h) (pt (X - s) 0)
        (exchange (rect x y s h) (rect (x + s) y s h) (pt s 0) z)) =
    exchange (rect x y s h) (rect (x + X) y s h) (pt X 0) z := by
  have dAC : Disjoint (rect x y s h) (rect (x + s) y s h) := rect_disjoint le_rfl (by linarith)
  have dAB : Disjoint (rect x y s h) (rect (x + X) y s h) :=
    rect_disjoint (by linarith) (by linarith)
  have dCB : Disjoint (rect (x + s) y s h) (rect (x + X) y s h) :=
    rect_disjoint (by linarith) (by linarith)
  have hp : pt s 0 + pt (X - s) 0 = pt X 0 := by rw [← pt_add]; congr 1 <;> ring
  by_cases hA : z ∈ rect x y s h
  · have hC : z + pt s 0 ∈ rect (x + s) y s h := add_mem_rect s hA
    have hB : z + pt s 0 + pt (X - s) 0 ∈ rect (x + X) y s h := by
      have := add_mem_rect (X - s) hC
      rwa [show x + s + (X - s) = x + X by ring] at this
    simp only [ex_left hA, ex_left hC,
      ex_none (disjoint_right.1 dAB hB) (disjoint_right.1 dCB hB)]
    rw [add_assoc, hp]
  by_cases hB : z ∈ rect (x + X) y s h
  · have nC := disjoint_right.1 dCB hB
    have hC : z - pt (X - s) 0 ∈ rect (x + s) y s h := by
      have := sub_mem_rect (X - s) hB
      rwa [show x + X - (X - s) = x + s by ring] at this
    simp only [ex_none hA nC, ex_right nC hB, ex_right (disjoint_right.1 dAC hC) hC,
      ex_right hA hB]
    rw [sub_sub, add_comm, hp]
  by_cases hC : z ∈ rect (x + s) y s h
  · have hA' : z - pt s 0 ∈ rect x y s h := by
      have := sub_mem_rect s hC
      rwa [show x + s - s = x by ring] at this
    simp only [ex_right hA hC, ex_none (disjoint_left.1 dAC hA') (disjoint_left.1 dAB hA'),
      ex_left hA', sub_add_cancel, ex_none hA hB]
  · simp only [ex_none hA hC, ex_none hC hB, ex_none hA hB]

/-! ## The direct exchange -/

/-- The half turn of the gap `[x + s, x + X]`, if it is not empty. -/
def midHalf (x y s h X : ℝ) : List Move :=
  if s < X then [Move.half (x + s) y (X - s) h] else []

/-- The half turns of the span, of `A`, of `B` and of the gap. -/
def direct (x y s h X : ℝ) : List Move :=
  [Move.half x y (X + s) h, Move.half x y s h, Move.half (x + X) y s h] ++ midHalf x y s h X

theorem compose_midHalf (x y s h X : ℝ) (z : TwoTorus) :
    compose (midHalf x y s h X) z = (Move.half (x + s) y (X - s) h).map z := by
  unfold midHalf
  split_ifs with hlt
  · rfl
  · refine (half_apply_of_not_mem ?_).symm
    intro hz
    obtain ⟨a, b, ⟨h₁, h₂⟩, -, -⟩ := exists_of_mem_rect hz
    linarith [not_lt.1 hlt]

theorem compose_direct (x y s h X : ℝ) (z : TwoTorus) :
    compose (direct x y s h X) z = (Move.half (x + s) y (X - s) h).map
      ((Move.half (x + X) y s h).map ((Move.half x y s h).map
        ((Move.half x y (X + s) h).map z))) := by
  rw [direct, compose_append, compose_midHalf]
  rfl

theorem direct_valid {x y s h X : ℝ} (hs : 0 < s) (hh : 0 < h) (hhs : h ≤ s) (hX : s ≤ X)
    (h1 : X + s ≤ 1) : ∀ μ ∈ direct x y s h X, μ.IsHalf ∧ μ.Valid := by
  have key : ∀ x' w', 0 < w' → w' ≤ 1 →
      (Move.half x' y w' h).IsHalf ∧ (Move.half x' y w' h).Valid :=
    fun _ _ a b => ⟨trivial, a, b, hh, by linarith⟩
  intro μ hμ
  rw [direct, List.mem_append] at hμ
  rcases hμ with hμ | hμ
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hμ
    rcases hμ with rfl | rfl | rfl
    exacts [key _ _ (by linarith) h1, key _ _ hs (by linarith), key _ _ hs (by linarith)]
  · unfold midHalf at hμ
    split_ifs at hμ with hlt
    · rw [List.mem_singleton] at hμ
      subst hμ
      exact key _ _ (by linarith) (by linarith)
    · simp at hμ

theorem sq_max_le {a b c : ℝ} (hb : 0 ≤ b) (ha : a ≤ c) (hbc : b ≤ c) : max a b ^ 2 ≤ c ^ 2 :=
  pow_le_pow_left₀ (le_max_of_le_right hb) (max_le ha hbc) 2

theorem direct_cost {x y s h X : ℝ} (hh : 0 < h) (hhs : h ≤ s) (hX : s ≤ X) (h2 : X ≤ 2 * s) :
    totalCost (direct x y s h X) ≤ (X + s) ^ 2 + 3 * s ^ 2 := by
  have hm : totalCost (midHalf x y s h X) ≤ s ^ 2 := by
    unfold midHalf
    split_ifs
    · simp only [totalCost_cons, totalCost_nil, Move.cost, add_zero]
      exact sq_max_le hh.le (by linarith) hhs
    · simp only [totalCost_nil]
      positivity
  have e₁ := sq_max_le (a := X + s) hh.le le_rfl (by linarith)
  have e₂ := sq_max_le (a := s) hh.le le_rfl hhs
  simp only [direct, totalCost_append, totalCost_cons, totalCost_nil, Move.cost] at hm ⊢
  linarith

theorem direct_fix {x y s h X : ℝ} (hs : 0 < s) (hX : s ≤ X) (z : TwoTorus)
    (hz : z ∉ closedRect x y (X + s) h) : compose (direct x y s h X) z = z := by
  have nS : z ∉ rect x y (X + s) h := fun hm => hz (rect_subset_closedRect le_rfl le_rfl hm)
  have nA : z ∉ rect x y s h := fun hm => hz (rect_subset_closedRect le_rfl (by linarith) hm)
  have nB : z ∉ rect (x + X) y s h :=
    fun hm => hz (rect_subset_closedRect (by linarith) (by linarith) hm)
  have nM : z ∉ rect (x + s) y (X - s) h :=
    fun hm => hz (rect_subset_closedRect (by linarith) (by linarith) hm)
  rw [compose_direct, half_apply_of_not_mem nS, half_apply_of_not_mem nA,
    half_apply_of_not_mem nB, half_apply_of_not_mem nM]

/-- Off the lines `x₁ ∈ {x, x + s, x + X, x + X + s}` and `x₂ ∈ {y, y + h}`, `direct` exchanges
`A` and `B` by translations and fixes the gap. -/
theorem direct_ae {x y s h X : ℝ} (hs : 0 < s) (hX : s ≤ X) (h1 : X + s ≤ 1) :
    ∀ᵐ z, compose (direct x y s h X) z =
      exchange (rect x y s h) (rect (x + X) y s h) (pt X 0) z := by
  have dAB : Disjoint (rect x y s h) (rect (x + X) y s h) :=
    rect_disjoint (by linarith) (by linarith)
  have dAM : Disjoint (rect x y s h) (rect (x + s) y (X - s) h) :=
    rect_disjoint le_rfl (by linarith)
  have dMB : Disjoint (rect (x + s) y (X - s) h) (rect (x + X) y s h) :=
    rect_disjoint (by linarith) (by linarith)
  refine ae_iff.2 (measure_mono_null ?_ (volume_lines
    (F := {(x : UnitAddCircle), ((x + s : ℝ) : UnitAddCircle), ((x + X : ℝ) : UnitAddCircle),
      ((x + (X + s) : ℝ) : UnitAddCircle)})
    (G := {(y : UnitAddCircle), ((y + h : ℝ) : UnitAddCircle)}) (by simp) (by simp)))
  intro z hz
  simp only [mem_setOf_eq] at hz
  by_contra hN
  simp only [mem_union, mem_setOf_eq, mem_insert_iff, mem_singleton_iff, not_or] at hN
  apply hz
  by_cases hc : z ∈ closedRect x y (X + s) h
  swap
  · have nA : z ∉ rect x y s h := fun hm => hc (rect_subset_closedRect le_rfl (by linarith) hm)
    have nB : z ∉ rect (x + X) y s h :=
      fun hm => hc (rect_subset_closedRect (by linarith) (by linarith) hm)
    rw [direct_fix hs hX z hc, ex_none nA nB]
  obtain ⟨a, b, ⟨ha₁, ha₂⟩, ⟨hb₁, hb₂⟩, rfl⟩ := exists_of_mem_closedRect hc
  obtain ⟨⟨n₁, n₂, n₃, n₄⟩, m₁, m₂⟩ := hN
  have hb₁' : y < b := lt_of_le_of_ne hb₁ (fun e => m₁ (by subst e; rfl))
  have hb₂' : b < y + h := lt_of_le_of_ne hb₂ (fun e => m₂ (by subst e; rfl))
  have ha₁' : x < a := lt_of_le_of_ne ha₁ (fun e => n₁ (by subst e; rfl))
  have ha₂' : a < x + (X + s) := lt_of_le_of_ne ha₂ (fun e => n₄ (by subst e; rfl))
  have hb' : y < 2 * y + h - b := by linarith
  have hb'' : 2 * y + h - b < y + h := by linarith
  rw [compose_direct, half_apply x y (X + s) h a b ha₁' ha₂' hb₁' hb₂']
  rcases lt_or_gt_of_ne (show a ≠ x + s from fun e => n₂ (by subst e; rfl)) with h₁ | h₁
  · -- `z ∈ A`
    have hB : pt (2 * x + (X + s) - a) (2 * y + h - b) ∈ rect (x + X) y s h :=
      pt_mem_rect (by linarith) (by linarith) hb' hb''
    have hB' : pt (2 * (x + X) + s - (2 * x + (X + s) - a)) (2 * y + h - (2 * y + h - b)) ∈
        rect (x + X) y s h :=
      pt_mem_rect (by linarith) (by linarith) (by linarith) (by linarith)
    rw [half_apply_of_not_mem (disjoint_right.1 dAB hB),
      half_apply (x + X) y s h (2 * x + (X + s) - a) (2 * y + h - b) (by linarith)
        (by linarith) hb' hb'',
      half_apply_of_not_mem (disjoint_right.1 dMB hB'),
      ex_left (pt_mem_rect ha₁' h₁ hb₁' hb₂'), ← pt_add]
    congr 1 <;> ring
  rcases lt_or_gt_of_ne (show a ≠ x + X from fun e => n₃ (by subst e; rfl)) with h₂ | h₂
  · -- `z` in the gap
    have hz : pt a b ∈ rect (x + s) y (X - s) h := pt_mem_rect h₁ (by linarith) hb₁' hb₂'
    have hM : pt (2 * x + (X + s) - a) (2 * y + h - b) ∈ rect (x + s) y (X - s) h :=
      pt_mem_rect (by linarith) (by linarith) hb' hb''
    rw [half_apply_of_not_mem (disjoint_right.1 dAM hM),
      half_apply_of_not_mem (disjoint_left.1 dMB hM),
      half_apply (x + s) y (X - s) h (2 * x + (X + s) - a) (2 * y + h - b) (by linarith)
        (by linarith) hb' hb'',
      ex_none (disjoint_right.1 dAM hz) (disjoint_left.1 dMB hz)]
    congr 1 <;> ring
  · -- `z ∈ B`
    have hB : pt a b ∈ rect (x + X) y s h := pt_mem_rect h₂ (by linarith) hb₁' hb₂'
    have hA' : pt (2 * x + s - (2 * x + (X + s) - a)) (2 * y + h - (2 * y + h - b)) ∈
        rect x y s h :=
      pt_mem_rect (by linarith) (by linarith) (by linarith) (by linarith)
    rw [half_apply x y s h (2 * x + (X + s) - a) (2 * y + h - b) (by linarith) (by linarith)
        hb' hb'',
      half_apply_of_not_mem (disjoint_left.1 dAB hA'),
      half_apply_of_not_mem (disjoint_left.1 dAM hA'),
      ex_right (disjoint_right.1 dAB hB) hB, ← pt_sub]
    congr 1 <;> ring

/-- Lemma 2.1 in the horizontal direction, for `X < (n + 2) s`, by induction on `n`. -/
theorem path_h {y s h : ℝ} (hs : 0 < s) (hh : 0 < h) (hhs : h ≤ s) (n : ℕ) :
    ∀ x X : ℝ, s ≤ X → X < ((n : ℝ) + 2) * s → X + s ≤ 1 →
    ∃ ms : List Move, (∀ μ ∈ ms, μ.IsHalf ∧ μ.Valid) ∧ totalCost ms ≤ 20 * s * X ∧
      (∀ z, z ∉ closedRect x y (X + s) h → compose ms z = z) ∧
      ∀ᵐ z, compose ms z = exchange (rect x y s h) (rect (x + X) y s h) (pt X 0) z := by
  induction n with
  | zero =>
    intro x X hX hX2 h1
    simp only [Nat.cast_zero, zero_add] at hX2
    refine ⟨direct x y s h X, direct_valid hs hh hhs hX h1, ?_, direct_fix hs hX,
      direct_ae hs hX h1⟩
    have := direct_cost (x := x) (y := y) hh hhs hX hX2.le
    nlinarith
  | succ n ih =>
    intro x X hX hX2 h1
    by_cases hlt : X < ((n : ℝ) + 2) * s
    · exact ih x X hX hlt h1
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    have h2 : 2 * s ≤ X := by push_neg at hlt; nlinarith
    push_cast at hX2
    obtain ⟨ms, hv, hc, hf, hae⟩ :=
      ih (x + s) (X - s) (by linarith) (by linarith) (by linarith)
    rw [show X - s + s = X by ring] at hf
    rw [show x + s + (X - s) = x + X by ring] at hae
    have hD := direct_valid (x := x) (y := y) hs hh hhs le_rfl (by linarith)
    refine ⟨direct x y s h s ++ ms ++ direct x y s h s, ?_, ?_, ?_, ?_⟩
    · intro μ hμ
      simp only [List.mem_append] at hμ
      rcases hμ with (hμ | hμ) | hμ
      exacts [hD μ hμ, hv μ hμ, hD μ hμ]
    · have := direct_cost (x := x) (y := y) hh hhs le_rfl (by linarith)
      rw [totalCost_append, totalCost_append]
      nlinarith
    · intro z hz
      have h₁ : z ∉ closedRect x y (s + s) h :=
        fun hm => hz (closedRect_mono le_rfl (by linarith) hm)
      have h₂ : z ∉ closedRect (x + s) y X h :=
        fun hm => hz (closedRect_mono (by linarith) (by linarith) hm)
      rw [compose_append, compose_append, direct_fix hs le_rfl z h₁, hf z h₂,
        direct_fix hs le_rfl z h₁]
    · have e : compose (direct x y s h s ++ ms ++ direct x y s h s) =
          compose (direct x y s h s) ∘ compose ms ∘ compose (direct x y s h s) := by
        funext z
        simp only [compose_append, Function.comp_apply]
      have hE := direct_ae (x := x) (y := y) (h := h) hs le_rfl (by linarith)
      have key := ae_comp3 (measurePreserving_compose fun μ hμ => (hD μ hμ).1)
        (measurePreserving_compose fun μ hμ => (hv μ hμ).1) hE hae hE
      rw [e]
      filter_upwards [key] with z hz
      rw [hz]
      exact exchange_chain hs h2 h1 z

/-- The exchange in the vertical direction is the horizontal one with the coordinates
exchanged. -/
theorem exchange_swap {x y s h X : ℝ} (z : TwoTorus) :
    (exchange (rect y x s h) (rect (y + X) x s h) (pt X 0) z.swap).swap =
      exchange (rect x y h s) (rect x (y + X) h s) (pt 0 X) z := by
  have e₁ : z ∈ rect x y h s ↔ z.swap ∈ rect y x s h := mem_rect_swap
  have e₂ : z ∈ rect x (y + X) h s ↔ z.swap ∈ rect (y + X) x s h := mem_rect_swap
  by_cases a : z ∈ rect x y h s
  · rw [ex_left (e₁.1 a), ex_left a]
    rfl
  by_cases b : z ∈ rect x (y + X) h s
  · rw [ex_right (mt e₁.2 a) (e₂.1 b), ex_right a b]
    rfl
  · rw [ex_none (mt e₁.2 a) (mt e₂.2 b), ex_none a b, Prod.swap_swap]

/-- Lemma 2.1 (`l.path`). -/
theorem lemma_2_1 : lemma_2_1_statement := by
  intro x y s h X hs hh hhs hX h1
  obtain ⟨n, hn⟩ := exists_nat_gt (X / s)
  have hn' : X < ((n : ℝ) + 2) * s := by
    rw [div_lt_iff₀ hs] at hn
    nlinarith
  refine ⟨path_h hs hh hhs n x X hX hn' h1, ?_⟩
  obtain ⟨ms, hv, hc, hf, hae⟩ := path_h (y := x) hs hh hhs n y X hX hn' h1
  have hH : ∀ μ ∈ ms, μ.IsHalf := fun μ hμ => (hv μ hμ).1
  refine ⟨ms.map Move.flip, ?_, ?_, ?_, ?_⟩
  · intro μ hμ
    obtain ⟨ν, hν, rfl⟩ := List.mem_map.1 hμ
    exact flip_valid (hv ν hν)
  · rwa [totalCost_flip]
  · intro z hz
    rw [compose_flip hH, hf z.swap (fun h' => hz (mem_closedRect_swap.2 h')), Prod.swap_swap]
  · have hsw := (Measure.measurePreserving_swap :
      MeasurePreserving Prod.swap (volume : Measure TwoTorus) volume).quasiMeasurePreserving.ae_eq_comp
      hae
    filter_upwards [hsw] with z hz
    have hz' : compose ms z.swap =
        exchange (rect y x s h) (rect (y + X) x s h) (pt X 0) z.swap := hz
    rw [compose_flip hH, hz']
    exact exchange_swap z
