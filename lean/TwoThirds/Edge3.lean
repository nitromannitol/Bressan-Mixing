import TwoThirds.Edge2

/-!
# Lemma 3.1: `cells(P)` (tex 257-259)

`cells(P)` permutes the `4 × 4` subsquares of each square of side `2ρ'` in the column
`P = [x, x + 2ρ' n_c]` so that `A_{2ρ'}` becomes the checkerboard `C_{H',ρ'}` translated to `x`,
with `H'/2 = 2ρ' q` (tex 259: "This is possible since 2ρ' divides e and H'/2"). The square `(i, j)`
uses the permutation `Edge_cellSigma q j`. The sequences of Lemma 2.2(a) are a.e. equal to the maps
`permuteTiles`; their composition `cellsMap` has the pointwise inverse `cellsInv`, so the image of a
set is a preimage, which we compute tile by tile.
-/

noncomputable section

open Set MeasureTheory
open scoped symmDiff

namespace TwoThirds

open Superexponential (TwoTorus stripes column)

/-! ## Composition of maps -/

/-- The composition `g_N ∘ ⋯ ∘ g_1` of a list of maps. -/
def Edge_funComp (L : List (TwoTorus → TwoTorus)) (z : TwoTorus) : TwoTorus :=
  L.foldl (fun z g => g z) z

theorem Edge_ae_compose_flatMap {ι : Type*} (ms : ι → List Move) (g : ι → TwoTorus → TwoTorus) :
    ∀ L : List ι, (∀ i ∈ L, ∀ μ ∈ ms i, μ.IsHalf) → (∀ i ∈ L, compose (ms i) =ᵐ[volume] g i) →
      compose (L.flatMap ms) =ᵐ[volume] Edge_funComp (L.map g)
  | [], _, _ => Filter.EventuallyEq.rfl
  | i :: L, hh, hg => by
    have e1 : compose ((i :: L).flatMap ms) = compose (L.flatMap ms) ∘ compose (ms i) := by
      funext z; rw [List.flatMap_cons, compose_append]; rfl
    have e2 : Edge_funComp ((i :: L).map g) = Edge_funComp (L.map g) ∘ g i := rfl
    rw [e1, e2]
    have ih := Edge_ae_compose_flatMap ms g L (fun j hj => hh j (List.mem_cons_of_mem _ hj))
      (fun j hj => hg j (List.mem_cons_of_mem _ hj))
    have hm := measurePreserving_compose (hh i List.mem_cons_self)
    exact (hm.quasiMeasurePreserving.ae_eq_comp ih).trans ((hg i List.mem_cons_self).fun_comp _)

theorem Edge_funComp_disjoint {ι : Type*} (E : ι → Set TwoTorus) (g : ι → TwoTorus → TwoTorus) :
    ∀ L : List ι, L.Pairwise (fun i j => Disjoint (E i) (E j)) →
      (∀ i ∈ L, ∀ z ∉ E i, g i z = z) → (∀ i ∈ L, ∀ z ∈ E i, g i z ∈ E i) →
      (∀ z, (∀ i ∈ L, z ∉ E i) → Edge_funComp (L.map g) z = z) ∧
        (∀ i ∈ L, ∀ z ∈ E i, Edge_funComp (L.map g) z = g i z)
  | [], _, _, _ => ⟨fun _ _ => rfl, fun _ hi => absurd hi List.not_mem_nil⟩
  | i :: L, hp, hfix, hin => by
    rw [List.pairwise_cons] at hp
    have ih := Edge_funComp_disjoint E g L hp.2 (fun j hj => hfix j (List.mem_cons_of_mem _ hj))
      (fun j hj => hin j (List.mem_cons_of_mem _ hj))
    have e : ∀ z, Edge_funComp ((i :: L).map g) z = Edge_funComp (L.map g) (g i z) := fun _ => rfl
    refine ⟨fun z hz => ?_, fun j hj z hzj => ?_⟩
    · rw [e, hfix i List.mem_cons_self z (hz i List.mem_cons_self)]
      exact ih.1 z fun l hl => hz l (List.mem_cons_of_mem _ hl)
    · rw [e]
      rcases List.mem_cons.1 hj with rfl | hj
      · exact ih.1 _ fun l hl hl' =>
          Set.disjoint_left.1 (hp.1 l hl) (hin j List.mem_cons_self z hzj) hl'
      · rw [hfix i List.mem_cons_self z (fun hzi => Set.disjoint_left.1 (hp.1 j hj) hzi hzj)]
        exact ih.2 j hj z hzj

theorem Edge_compose_flatMap_fix {ι : Type*} (ms : ι → List Move) (z : TwoTorus) :
    ∀ L : List ι, (∀ i ∈ L, compose (ms i) z = z) → compose (L.flatMap ms) z = z
  | [], _ => rfl
  | i :: L, h => by
    rw [List.flatMap_cons, compose_append, h i List.mem_cons_self]
    exact Edge_compose_flatMap_fix ms z L fun j hj => h j (List.mem_cons_of_mem _ hj)

/-! ## Null sets -/

theorem Edge_volume_preimage_add_null (c : TwoTorus) {N : Set TwoTorus} (hN : volume N = 0) :
    volume ((fun z : TwoTorus => z + c) ⁻¹' N) = 0 := by
  have h : MeasurePreserving (fun z : TwoTorus => z + c) volume volume :=
    (measurePreserving_add_right volume c.1).prod (measurePreserving_add_right volume c.2)
  exact h.quasiMeasurePreserving.preimage_null hN

/-- A map that moves each point by one of countably many offsets sends null sets to null sets. -/
theorem Edge_image_null_of_offsets {G : TwoTorus → TwoTorus} (c : ℤ × ℤ → TwoTorus)
    (hG : ∀ w, ∃ p, G w = w + c p) {N : Set TwoTorus} (hN : volume N = 0) :
    volume (G '' N) = 0 := by
  refine measure_mono_null (fun w hw => ?_)
    (measure_iUnion_null fun p => Edge_volume_preimage_add_null (-c p) hN)
  obtain ⟨z, hz, rfl⟩ := hw
  obtain ⟨p, hp⟩ := hG z
  exact mem_iUnion.2 ⟨p, show G z + -c p ∈ N by rw [hp, add_neg_cancel_right]; exact hz⟩

/-- Two maps that agree a.e. and send null sets to null sets give images that agree. -/
theorem Edge_agree_of_ae_eq {f G : TwoTorus → TwoTorus} (hfG : f =ᵐ[volume] G)
    (hf : ∀ N : Set TwoTorus, volume N = 0 → volume (f '' N) = 0)
    (hG : ∀ N : Set TwoTorus, volume N = 0 → volume (G '' N) = 0) (A E : Set TwoTorus) :
    AgreeOn (f '' A) (G '' A) E := by
  have hBad : volume {z | ¬ f z = G z} = 0 := ae_iff.1 hfG
  refine measure_mono_null (inter_subset_left.trans ?_)
    (measure_union_null (hf _ hBad) (hG _ hBad))
  intro w hw
  rw [mem_symmDiff] at hw
  rcases hw with ⟨⟨z, hz, rfl⟩, hn⟩ | ⟨⟨z, hz, rfl⟩, hn⟩
  · exact Or.inl ⟨z, fun h => hn ⟨z, hz, h.symm⟩, rfl⟩
  · exact Or.inr ⟨z, fun h => hn ⟨z, hz, h⟩, rfl⟩

/-! ## The permutations of the squares -/

/-- The permutation of the square of row `j`: `Edge_rowPermEven` if `⌊j/q⌋` is even, else `Edge_rowPermOdd`. -/
def Edge_cellSigma (q j : ℕ) : Equiv.Perm (Fin (2 ^ 2) × Fin (2 ^ 2)) :=
  Edge_cellPerm (if j / q % 2 = 0 then Edge_rowPermEven else Edge_rowPermOdd)

theorem Edge_cellSigma_spec (q j : ℕ) (ι : Fin (2 ^ 2) × Fin (2 ^ 2)) :
    ((ι.2 : ℕ) < 2 ↔ (j / q + (((Edge_cellSigma q j ι).1 : ℕ) + 1) / 2) % 2 = 0) := by
  unfold Edge_cellSigma
  split_ifs with h
  · have := Edge_rowPermEven_spec ι.2
    rw [Edge_cellPerm_fst]
    generalize j / q = J at h ⊢
    omega
  · have := Edge_rowPermOdd_spec ι.2
    rw [Edge_cellPerm_fst]
    generalize j / q = J at h ⊢
    omega

/-! ## The colours on a tile -/

theorem Edge_checker_tile (r x : ℝ) (q i j a b : ℕ) (hr : 0 < r) (hq : 0 < q) (ha : a < 4)
    (hb : b < 4) (w : TwoTorus)
    (h1 : x + (4 * i + a) * (r / 2) < rep w.1) (h2 : rep w.1 < x + (4 * i + a) * (r / 2) + r / 2)
    (h3 : (4 * j + b) * (r / 2) < rep w.2) (h4 : rep w.2 < (4 * j + b) * (r / 2) + r / 2) :
    w ∈ checker (4 * r * q) r x ↔ (j / q + (a + 1) / 2) % 2 = 0 := by
  have hb3 : (b : ℝ) ≤ 3 := by exact_mod_cast Nat.lt_succ_iff.1 hb
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have k1 := mul_le_mul_of_nonneg_right hb3 hr.le
  have k2 := mul_nonneg hb0 hr.le
  have hc := Edge_floor_col_tile i a ha ((rep w.1 - x) / r)
    (by rw [lt_div_iff₀ hr]; linarith) (by rw [div_lt_iff₀ hr]; linarith)
  have hrw := Edge_floor_row_tile j q hq (rep w.2 / (2 * r))
    (by rw [lt_div_iff₀ (by positivity)]; linarith) (by rw [div_lt_iff₀ (by positivity)]; linarith)
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have e : 2 * rep w.2 / (4 * r * q) = rep w.2 / (2 * r) / q := by
    field_simp; ring
  show Even (⌊2 * rep w.2 / (4 * r * q)⌋ + ⌊(rep w.1 - x) / r + 1 / 2⌋) ↔ _
  rw [e, hrw, hc, Int.even_iff]
  generalize j / q = J
  omega

theorem Edge_stripes_tile (r : ℝ) (j c : ℕ) (hr : 0 < r) (hc : c < 4) (w : TwoTorus)
    (h3 : (4 * j + c) * (r / 2) < rep w.2) (h4 : rep w.2 < (4 * j + c) * (r / 2) + r / 2) :
    w ∈ stripes (2 * r) ↔ c < 2 := by
  show Int.fract (rep w.2 / (2 * r)) < 1 / 2 ↔ _
  exact Edge_fract_tile j c hc _ (by rw [lt_div_iff₀ (by positivity)]; linarith)
    (by rw [div_lt_iff₀ (by positivity)]; linarith)

/-! ## The squares of `cells(P)` -/

/-- The square `p = (i, j)` of side `2r` of `cells(P)`, for `P = [x, x + 2r n_c]`. -/
def Edge_cellSq (x r : ℝ) (p : ℕ × ℕ) : Set TwoTorus :=
  rect (x + 2 * r * p.1) (2 * r * p.2) (2 * r) (2 * r)

/-- The permutation of the tiles of the square `p` by `s j`, `j = p.2`. -/
def Edge_cellMap (x r : ℝ) (s : ℕ → Equiv.Perm (Fin (2 ^ 2) × Fin (2 ^ 2))) (p : ℕ × ℕ) :
    TwoTorus → TwoTorus :=
  permuteTiles (x + 2 * r * p.1) (2 * r * p.2) (2 * r) 2 (s p.2)

theorem Edge_cell_box {x r : ℝ} {nc nr : ℕ} (hr : 0 < r) (hx : 0 ≤ x) (hxP : x + 2 * r * nc ≤ 1)
    (hnr : 2 * r * nr ≤ 1) {p : ℕ × ℕ} (hp : p.1 < nc ∧ p.2 < nr) :
    Edge_SqBox (x + 2 * r * p.1) (2 * r * p.2) (2 * r) := by
  have h1 : (p.1 : ℝ) + 1 ≤ nc := by exact_mod_cast hp.1
  have h2 : (p.2 : ℝ) + 1 ≤ nr := by exact_mod_cast hp.2
  have r2 : (0 : ℝ) ≤ 2 * r := by linarith
  have k1 := mul_le_mul_of_nonneg_left h1 r2
  have k2 := mul_le_mul_of_nonneg_left h2 r2
  have a1 := mul_nonneg r2 (Nat.cast_nonneg (α := ℝ) p.1)
  have a2 := mul_nonneg r2 (Nat.cast_nonneg (α := ℝ) p.2)
  exact ⟨by linarith, by linarith, by linarith, a2, by linarith⟩

theorem Edge_cellSq_uniq {x r : ℝ} {nc nr : ℕ} (hr : 0 < r) (hx : 0 ≤ x) (hxP : x + 2 * r * nc ≤ 1)
    (hnr : 2 * r * nr ≤ 1) {p p' : ℕ × ℕ} (hp : p.1 < nc ∧ p.2 < nr)
    (hp' : p'.1 < nc ∧ p'.2 < nr) {z : TwoTorus} (h : z ∈ Edge_cellSq x r p)
    (h' : z ∈ Edge_cellSq x r p') : p = p' := by
  have b := Edge_cell_box hr hx hxP hnr hp
  have b' := Edge_cell_box hr hx hxP hnr hp'
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := (Edge_mem_rect_box b.x0 b.x1 b.y0 b.y1 z).1 h
  obtain ⟨⟨c1, c2⟩, c3, c4⟩ := (Edge_mem_rect_box b'.x0 b'.x1 b'.y0 b'.y1 z).1 h'
  have r2 : 0 < 2 * r := by linarith
  exact Prod.ext (Edge_nat_eq_of_box (u := rep z.1 - x) r2 (by linarith) (by linarith) (by linarith)
    (by linarith)) (Edge_nat_eq_of_box (u := rep z.2) r2 (by linarith) (by linarith) (by linarith)
    (by linarith))

/-- A point of `[0, Ms]` off the multiples of `s` lies inside one of the first `M` cells. -/
theorem Edge_exists_cell (s u : ℝ) (hs : 0 < s) (M : ℕ) (h0 : 0 ≤ u) (h1 : u ≤ M * s)
    (hne : ∀ k : ℕ, k ≤ M → u ≠ k * s) : ∃ c : ℕ, c < M ∧ c * s < u ∧ u < c * s + s := by
  have k1 : (⌊u / s⌋₊ : ℝ) * s ≤ u := (le_div_iff₀ hs).1 (Nat.floor_le (div_nonneg h0 hs.le))
  have k2 : u < (⌊u / s⌋₊ : ℝ) * s + s := by
    have := (div_lt_iff₀ hs).1 (Nat.lt_floor_add_one (u / s)); linarith
  have k3 : ⌊u / s⌋₊ ≤ M := by exact_mod_cast le_of_mul_le_mul_right (k1.trans h1) hs
  refine ⟨⌊u / s⌋₊, lt_of_le_of_ne k3 fun h => hne M le_rfl (le_antisymm h1 ?_),
    lt_of_le_of_ne k1 fun h => hne _ k3 h.symm, k2⟩
  rw [← h]; exact k1

/-- On the tile `κ` of the square `p`, the point that `σ_j⁻¹` sends there lies in `A_{2r}` if and
only if the point lies in the checkerboard `C_{4rq, r}` translated to `x`. -/
theorem Edge_cells_key {x r : ℝ} {q : ℕ} (hr : 0 < r) (hq : 0 < q) {p : ℕ × ℕ}
    (hb : Edge_SqBox (x + 2 * r * p.1) (2 * r * p.2) (2 * r)) {κ : Fin (2 ^ 2) × Fin (2 ^ 2)}
    {w : TwoTorus} (hw : w ∈ tile (x + 2 * r * p.1) (2 * r * p.2) (2 * r) 2 κ) :
    permuteTiles (x + 2 * r * p.1) (2 * r * p.2) (2 * r) 2 (Edge_cellSigma q p.2)⁻¹ w ∈
      stripes (2 * r) ↔ w ∈ checker (4 * r * q) r x := by
  have hs : 2 * r / 2 ^ 2 = r / 2 := by ring
  have h4 : (2 : ℕ) ^ 2 = 4 := by norm_num
  have hz := Edge_tile_translate (κ := (Edge_cellSigma q p.2)⁻¹ κ) hw
  obtain ⟨-, hz1, hz2⟩ := Edge_tile_rep hb hz
  obtain ⟨⟨hw1, hw2⟩, hw3, hw4⟩ := Edge_tile_rep hb hw
  rw [hs] at hz1 hz2 hw1 hw2 hw3 hw4
  have hσ : Edge_cellSigma q p.2 ((Edge_cellSigma q p.2)⁻¹ κ) = κ := (Edge_cellSigma q p.2).apply_symm_apply κ
  rw [Edge_permute_tile hb _ hw, Edge_stripes_tile r p.2 _ hr
      (lt_of_lt_of_eq ((Edge_cellSigma q p.2)⁻¹ κ).2.isLt h4)
      (w + Edge_tileOff (2 * r) 2 κ ((Edge_cellSigma q p.2)⁻¹ κ)) (by linarith) (by linarith),
    Edge_cellSigma_spec q p.2 ((Edge_cellSigma q p.2)⁻¹ κ), hσ,
    Edge_checker_tile r x q p.1 p.2 (κ.1 : ℕ) (κ.2 : ℕ) hr hq (lt_of_lt_of_eq κ.1.isLt h4)
      (lt_of_lt_of_eq κ.2.isLt h4) w (by linarith) (by linarith) (by linarith) (by linarith)]

/-! ## `cells(P)` (tex 257-259) -/

/-- `cells(P)`: for `P = [x, x + 2r n_c]` with `2r n_r = 1` and `H'/2 = 2rq`, the permutations
`σ_j` of the `4 × 4` tiles of the squares `(i, j)` of side `2r` (Lemma 2.2(a)) carry a set that
agrees with `A_{2r}` on `P` to one that agrees with `C_{H', r}` translated to `x`, by half turns that
fix every point outside `P`, at cost `O(n_c n_r r²)`. -/
theorem cells_spec (h22a : lemma_2_2_a_statement) : ∃ C > (0 : ℝ), ∀ (x r : ℝ) (q nc nr : ℕ),
    0 < r → 0 < q → 0 ≤ x → x + 2 * r * nc ≤ 1 → 2 * r * nr = 1 → ∀ Y : Set TwoTorus,
    AgreeOn Y (stripes (2 * r)) (column x (x + 2 * r * nc)) →
    ∃ ms : List Move, (∀ μ ∈ ms, μ.IsHalf ∧ μ.Valid) ∧ totalCost ms ≤ C * (nc * nr * r ^ 2) ∧
      (∀ z, z ∉ column x (x + 2 * r * nc) → compose ms z = z) ∧
      AgreeOn (compose ms '' Y) (checker (4 * r * q) r x) (column x (x + 2 * r * nc)) := by
  obtain ⟨C0, hC0, hP⟩ := h22a
  refine ⟨16 * C0, by linarith, fun x r q nc nr hr hq hx hxP hnr Y hY => ?_⟩
  have hnr1 : (1 : ℝ) ≤ nr := by
    rcases Nat.eq_zero_or_pos nr with h | h
    · rw [h, Nat.cast_zero, mul_zero] at hnr; exact absurd hnr zero_ne_one
    · exact_mod_cast h
  have hS1 : 2 * r ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hnr1 (by linarith : (0 : ℝ) ≤ 2 * r); linarith
  choose ms hms using fun p : ℕ × ℕ => hP 2 (x + 2 * r * p.1) (2 * r * p.2) (2 * r)
    (Edge_cellSigma q p.2) (by norm_num) (by linarith) hS1
  obtain ⟨L, hL⟩ : ∃ L, L = List.range nc ×ˢ List.range nr := ⟨_, rfl⟩
  have hmem : ∀ p ∈ L, p.1 < nc ∧ p.2 < nr := fun ⟨a, b⟩ hp => by
    rw [hL, List.mem_product, List.mem_range, List.mem_range] at hp; exact hp
  have hbox : ∀ p ∈ L, Edge_SqBox (x + 2 * r * p.1) (2 * r * p.2) (2 * r) := fun p hp =>
    Edge_cell_box hr hx hxP hnr.le (hmem p hp)
  have hpw : L.Pairwise fun p p' => Disjoint (Edge_cellSq x r p) (Edge_cellSq x r p') := by
    have hnd : L.Nodup := by rw [hL]; exact List.nodup_range.product List.nodup_range
    exact hnd.imp_of_mem fun hp hp' hne => Set.disjoint_left.2 fun z h h' =>
      hne (Edge_cellSq_uniq hr hx hxP hnr.le (hmem _ hp) (hmem _ hp') h h')
  have hcol : ∀ p ∈ L, closedRect (x + 2 * r * p.1) (2 * r * p.2) (2 * r) (2 * r) ⊆
      column x (x + 2 * r * nc) := by
    intro p hp z hz
    have h1 : (p.1 : ℝ) + 1 ≤ nc := by exact_mod_cast (hmem p hp).1
    have k1 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 2 * r)
    have a1 := mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * r) (Nat.cast_nonneg (α := ℝ) p.1)
    obtain ⟨a, b, ha, -, rfl⟩ := exists_of_mem_closedRect hz
    exact ⟨a, ⟨by linarith [ha.1], by linarith [ha.2]⟩, rfl⟩
  have hval : ∀ μ ∈ L.flatMap ms, μ.IsHalf ∧ μ.Valid := fun μ hμ => by
    obtain ⟨p, -, hp⟩ := List.mem_flatMap.1 hμ; exact (hms p).1 μ hp
  have hfix : ∀ z, z ∉ column x (x + 2 * r * nc) → compose (L.flatMap ms) z = z := fun z hz =>
    Edge_compose_flatMap_fix ms z L fun p hp => (hms p).2.2.1 z fun h => hz (hcol p hp h)
  have hcost : totalCost (L.flatMap ms) ≤ 16 * C0 * (nc * nr * r ^ 2) := by
    rw [totalCost_flatMap]
    have hlen : (L.map fun p => totalCost (ms p)).length = nc * nr := by
      rw [List.length_map, hL, List.length_product, List.length_range, List.length_range]
    refine (List.sum_le_card_nsmul _ (C0 * ((2 : ℕ) : ℝ) ^ 2 * (2 * r) ^ 2) fun c hc => ?_).trans
      (le_of_eq ?_)
    · obtain ⟨p, -, rfl⟩ := List.mem_map.1 hc; exact (hms p).2.1
    · rw [hlen, nsmul_eq_mul]; push_cast; ring
  set G := Edge_funComp (L.map (Edge_cellMap x r (Edge_cellSigma q))) with hG
  set G' := Edge_funComp (L.map (Edge_cellMap x r fun j => (Edge_cellSigma q j)⁻¹)) with hG'
  have hd := Edge_funComp_disjoint (Edge_cellSq x r) (Edge_cellMap x r (Edge_cellSigma q)) L hpw
    (fun p hp z hz => (Edge_permute_maps (hbox p hp) _ z).2 hz)
    (fun p hp z hz => (Edge_permute_maps (hbox p hp) _ z).1 hz)
  have hd' := Edge_funComp_disjoint (Edge_cellSq x r) (Edge_cellMap x r fun j => (Edge_cellSigma q j)⁻¹) L hpw
    (fun p hp z hz => (Edge_permute_maps (hbox p hp) _ z).2 hz)
    (fun p hp z hz => (Edge_permute_maps (hbox p hp) _ z).1 hz)
  rw [← hG] at hd
  rw [← hG'] at hd'
  have inv1 : ∀ z, G' (G z) = z := by
    intro z
    by_cases hz : ∃ p ∈ L, z ∈ Edge_cellSq x r p
    · obtain ⟨p, hp, hzp⟩ := hz
      rw [hd.2 p hp z hzp, hd'.2 p hp (Edge_cellMap x r (Edge_cellSigma q) p z)
        ((Edge_permute_maps (hbox p hp) _ z).1 hzp)]
      exact Edge_permute_inv (hbox p hp) _ z
    · simp only [not_exists, not_and] at hz
      rw [hd.1 z hz, hd'.1 z hz]
  have inv2 : ∀ z, G (G' z) = z := by
    intro z
    by_cases hz : ∃ p ∈ L, z ∈ Edge_cellSq x r p
    · obtain ⟨p, hp, hzp⟩ := hz
      rw [hd'.2 p hp z hzp, hd.2 p hp (Edge_cellMap x r (fun j => (Edge_cellSigma q j)⁻¹) p z)
        ((Edge_permute_maps (hbox p hp) _ z).1 hzp)]
      have := Edge_permute_inv (hbox p hp) (Edge_cellSigma q p.2)⁻¹ z
      rw [inv_inv] at this
      exact this
    · simp only [not_exists, not_and] at hz
      rw [hd'.1 z hz, hd.1 z hz]
  have hoff : ∀ w, ∃ c : ℤ × ℤ, G w = w + pt (c.1 * (2 * r / 2 ^ 2)) (c.2 * (2 * r / 2 ^ 2)) := by
    intro w
    by_cases hw : ∃ p ∈ L, w ∈ Edge_cellSq x r p
    · obtain ⟨p, hp, hwp⟩ := hw
      obtain ⟨a, b, e⟩ := Edge_permute_offset (hbox p hp) (Edge_cellSigma q p.2) w
      exact ⟨(a, b), by rw [hd.2 p hp w hwp]; exact e⟩
    · simp only [not_exists, not_and] at hw
      exact ⟨(0, 0), by rw [hd.1 w hw]; simp [pt]⟩
  have hae : compose (L.flatMap ms) =ᵐ[volume] G :=
    Edge_ae_compose_flatMap ms _ L (fun p _ μ hμ => ((hms p).1 μ hμ).1) fun p _ => (hms p).2.2.2
  have hf := Edge_compose_aeBij_half (L.flatMap ms) fun μ hμ => (hval μ hμ).1
  have hA := Edge_agree_image hf hfix hY
  have hB := Edge_agree_of_ae_eq hae hf.2 (fun N hN => Edge_image_null_of_offsets
    (fun c : ℤ × ℤ => pt (c.1 * (2 * r / 2 ^ 2)) (c.2 * (2 * r / 2 ^ 2))) hoff hN)
    (stripes (2 * r)) univ
  refine ⟨L.flatMap ms, hval, by linarith, hfix,
    Edge_agree_trans hA (Edge_agree_trans (Edge_agree_mono hB (subset_univ _)) ?_)⟩
  rw [Set.image_eq_preimage_of_inverse inv1 inv2]
  -- the tile boundaries are a null set; on each open tile, `Edge_cells_key`
  have hs : 2 * r / 2 ^ 2 = r / 2 := by ring
  have hr2 : 0 < r / 2 := by linarith
  refine measure_mono_null (fun w hw => ?_) (volume_lines
    (F := (fun k : ℕ => ((x + k * (r / 2) : ℝ) : UnitAddCircle)) '' Iic (4 * nc))
    (G := (fun k : ℕ => ((k * (r / 2) : ℝ) : UnitAddCircle)) '' Iic (4 * nr))
    ((finite_Iic _).image _) ((finite_Iic _).image _))
  by_contra hl
  simp only [mem_union, mem_setOf_eq, not_or] at hl
  obtain ⟨hw, ⟨t, ht, e⟩⟩ := hw
  obtain ⟨c1, hc1, hc1a, hc1b⟩ := Edge_exists_cell (r / 2) (t - x) hr2 (4 * nc) (by linarith [ht.1])
    (by push_cast; linarith [ht.2]) fun k hk he => hl.1 ⟨k, hk, by
      show ((x + (k : ℝ) * (r / 2) : ℝ) : UnitAddCircle) = w.1
      rw [← e, show x + (k : ℝ) * (r / 2) = t by linarith]⟩
  obtain ⟨c2, hc2, hc2a, hc2b⟩ := Edge_exists_cell (r / 2) (rep w.2) hr2 (4 * nr) (rep_mem _).1
    (by push_cast; linarith [(rep_mem w.2).2]) fun k hk he => hl.2 ⟨k, hk, by
      show (((k : ℝ) * (r / 2) : ℝ) : UnitAddCircle) = w.2
      rw [← he, coe_rep]⟩
  obtain ⟨p, hp1, hp2⟩ : ∃ p : ℕ × ℕ, p.1 = c1 / 4 ∧ p.2 = c2 / 4 := ⟨(c1 / 4, c2 / 4), rfl, rfl⟩
  obtain ⟨κ, hκ1, hκ2⟩ : ∃ κ : Fin (2 ^ 2) × Fin (2 ^ 2), (κ.1 : ℕ) = c1 % 4 ∧
      (κ.2 : ℕ) = c2 % 4 :=
    ⟨(⟨c1 % 4, lt_of_lt_of_le (Nat.mod_lt c1 (by norm_num)) (by norm_num)⟩,
      ⟨c2 % 4, lt_of_lt_of_le (Nat.mod_lt c2 (by norm_num)) (by norm_num)⟩), rfl, rfl⟩
  have hpL : p ∈ L := by
    rw [hL, show p = (c1 / 4, c2 / 4) from Prod.ext hp1 hp2]
    exact List.mem_product.2 ⟨List.mem_range.2 (by omega), List.mem_range.2 (by omega)⟩
  have e1 : (c1 : ℝ) = 4 * (p.1 : ℝ) + ((κ.1 : ℕ) : ℝ) := by
    rw [hp1, hκ1]; exact_mod_cast (Nat.div_add_mod c1 4).symm
  have e2 : (c2 : ℝ) = 4 * (p.2 : ℝ) + ((κ.2 : ℕ) : ℝ) := by
    rw [hp2, hκ2]; exact_mod_cast (Nat.div_add_mod c2 4).symm
  rw [e1] at hc1a hc1b
  rw [e2] at hc2a hc2b
  have hb := hbox p hpL
  have hwt : w ∈ tile (x + 2 * r * p.1) (2 * r * p.2) (2 * r) 2 κ := by
    rw [show w = pt t (rep w.2) from Prod.ext e.symm (coe_rep _).symm]
    unfold tile
    rw [hs]
    exact pt_mem_rect (by linarith) (by linarith) (by linarith) (by linarith)
  have key : w ∈ G' ⁻¹' stripes (2 * r) ↔ w ∈ checker (4 * r * q) r x := by
    rw [mem_preimage, hd'.2 p hpL w (Edge_tile_sub_square hb.pos κ hwt)]
    exact Edge_cells_key hr hq hb hwt
  rw [mem_symmDiff] at hw
  rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
  exacts [h2 (key.1 h1), h2 (key.2 h1)]

/-- `rows(P) cells(P)` (tex 257-259): on `P = [x, x + 2r n_c]`, a set that agrees with `A_{1/N}`
(`A_e`) goes to one that agrees with the checkerboard `C_{4rq, r}` translated to `x`, where
`2r = 1/(N 2^k)`, by half turns that fix every point outside `P`. -/
theorem prep_spec (h23 : lemma_2_3_statement) (h22a : lemma_2_2_a_statement) :
    ∃ C > (0 : ℝ), ∀ (x r : ℝ) (q nc N k : ℕ), 0 < r → 0 < q → 0 ≤ x → x + 2 * r * nc ≤ 1 →
    1 ≤ N → 1 ≤ k → 0 < nc → 2 * r * (N * 2 ^ k) = 1 → ∀ Y : Set TwoTorus,
    AgreeOn Y (stripes (1 / (N : ℝ))) (column x (x + 2 * r * nc)) →
    ∃ ms : List Move, (∀ μ ∈ ms, μ.IsHalf ∧ μ.Valid) ∧
      totalCost ms ≤ 12 * (k * (2 * r * nc) + 1 / (N : ℝ)) +
        C * (nc * ((N * 2 ^ k : ℕ) : ℝ) * r ^ 2) ∧
      (∀ z, z ∉ column x (x + 2 * r * nc) → compose ms z = z) ∧
      AgreeOn (compose ms '' Y) (checker (4 * r * q) r x) (column x (x + 2 * r * nc)) := by
  obtain ⟨C, hC, hc⟩ := cells_spec h22a
  refine ⟨C, hC, fun x r q nc N k hr hq hx hxP hN hk hnc hrN Y hY => ?_⟩
  have hB : 0 < 2 * r * nc := mul_pos (by linarith) (Nat.cast_pos.2 hnc)
  obtain ⟨m1, hv1, hc1, hf1, ha1⟩ := rows_spec h23 x (2 * r * nc) N k hx hB hxP hN hk Y hY
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have e : 1 / (N : ℝ) / 2 ^ k = 2 * r := by
    rw [div_div, div_eq_iff (mul_pos hN0 (by positivity)).ne']; exact hrN.symm
  rw [e] at ha1
  obtain ⟨m2, hv2, hc2, hf2, ha2⟩ := hc x r q nc (N * 2 ^ k) hr hq hx hxP
    (by push_cast; exact hrN) _ ha1
  have hcomp : compose (m1 ++ m2) = compose m2 ∘ compose m1 := funext (compose_append m1 m2)
  refine ⟨m1 ++ m2, fun μ hμ => (List.mem_append.1 hμ).elim (hv1 μ) (hv2 μ), ?_,
    fun z hz => by rw [compose_append, hf1 z hz, hf2 z hz], ?_⟩
  · rw [totalCost_append]; linarith
  · rw [hcomp, Set.image_comp]; exact ha2

end TwoThirds
