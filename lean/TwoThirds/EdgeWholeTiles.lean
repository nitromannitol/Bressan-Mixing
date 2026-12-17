import TwoThirds.Edge10

/-! # Whole grid tiles under translations and cuts -/

noncomputable section

open Set MeasureTheory

namespace TwoThirds

open Superexponential (TwoTorus column)

/-- Grid tiles indexed by all integers, so translations can use negative
offsets without choosing coordinates on the seam. -/
def Edge_intTile (e : ℝ) (i j : ℤ) : Set TwoTorus :=
  rect ((i : ℝ) * (e / 2)) ((j : ℝ) * (e / 2)) (e / 2) (e / 2)

theorem Edge_add_intTile {e : ℝ} {i j : ℤ} (a b : ℤ) {z : TwoTorus}
    (hz : z ∈ Edge_intTile e i j) :
    z + pt ((a : ℝ) * (e / 2)) ((b : ℝ) * (e / 2)) ∈ Edge_intTile e (i + a) (j + b) := by
  have h := Edge_translate_mem_rect ((a : ℝ) * (e / 2)) ((b : ℝ) * (e / 2)) hz
  simpa only [Edge_intTile, Int.cast_add, add_mul] using h

/-- A union of whole grid tiles, up to their boundaries. -/
def Edge_wholeTiles (e : ℝ) (A : Set TwoTorus) : Prop :=
  ∀ i j : ℤ, Edge_intTile e i j ⊆ A ∨ Disjoint (Edge_intTile e i j) A

theorem Edge_wholeTiles_iUnion {ι : Sort*} {e : ℝ} {A : ι → Set TwoTorus}
    (h : ∀ i, Edge_wholeTiles e (A i)) : Edge_wholeTiles e (⋃ i, A i) := by
  intro i j
  by_cases hsome : ∃ k, Edge_intTile e i j ⊆ A k
  · obtain ⟨k, hk⟩ := hsome
    exact Or.inl (hk.trans (subset_iUnion _ k))
  · exact Or.inr (disjoint_iUnion_right.2 fun k => (h k i j).resolve_left fun hk => hsome ⟨k, hk⟩)

/-- An open grid interval that meets a closed grid interval is contained
in the open interval between the latter's distinct endpoints. -/
theorem Edge_grid_interval {s x : ℝ} {a b i : ℤ} (hs : 0 < s)
    (hx : (i : ℝ) * s < x ∧ x < i * s + s) (hy : (a : ℝ) * s ≤ x ∧ x ≤ b * s) :
    a ≤ i ∧ i + 1 ≤ b := by
  have ha : (a : ℝ) < (i : ℝ) + 1 := by
    apply lt_of_mul_lt_mul_right _ hs.le
    rw [add_mul, one_mul]
    linarith [hx.2, hy.1]
  have hb : (i : ℝ) < b :=
    lt_of_mul_lt_mul_right (lt_of_lt_of_le hx.1 hy.2) hs.le
  have ha' : a < i + 1 := by exact_mod_cast ha
  have hb' : i < b := by exact_mod_cast hb
  omega

/-- Lifting the grid by an integer number of turns preserves containment in
a grid-aligned interval. The same lift works for every point of the tile. -/
theorem Edge_grid_lift_point {s x y : ℝ} {N : ℕ} {i a b : ℤ} (hs : 0 < s)
    (hN : (N : ℝ) * s = 1) (hx : (i : ℝ) * s < x ∧ x < i * s + s)
    (hy : (a : ℝ) * s ≤ y ∧ y ≤ b * s) (hxy : (x : UnitAddCircle) = (y : UnitAddCircle)) :
    ∃ m : ℤ, ∀ r, (i : ℝ) * s < r → r < i * s + s →
      (a : ℝ) * s < r - m ∧ r - m < b * s := by
  obtain ⟨m, hm⟩ := coe_eq_coe_iff.1 hxy
  have he : ((i - m * (N : ℤ) : ℤ) : ℝ) * s = i * s - m := by
    push_cast
    linear_combination -(m : ℝ) * hN
  have hx' : ((i - m * (N : ℤ) : ℤ) : ℝ) * s < y ∧ y < ((i - m * (N : ℤ) : ℤ) : ℝ) * s + s := by
    rw [he]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨ha, hb⟩ := Edge_grid_interval hs hx' hy
  have haR : (a : ℝ) * s ≤ ((i - m * (N : ℤ) : ℤ) : ℝ) * s :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast ha) hs.le
  have hbR : ((i - m * (N : ℤ) : ℤ) : ℝ) * s + s ≤ (b : ℝ) * s := by
    have hbr : ((i - m * (N : ℤ) : ℤ) : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hb
    have hh := mul_le_mul_of_nonneg_right hbr hs.le
    simpa only [add_mul, one_mul] using hh
  rw [he] at haR hbR
  exact ⟨m, fun r hr₁ hr₂ => ⟨by linarith, by linarith⟩⟩

/-- Open grid rectangles do not cut any tile, even when their coordinates
wrap around the torus. -/
theorem Edge_whole_rect {e : ℝ} {N : ℕ} (he : 0 < e) (hN : (N : ℝ) * (e / 2) = 1)
    (a b c d : ℤ) :
    Edge_wholeTiles e (rect ((a : ℝ) * (e / 2)) ((c : ℝ) * (e / 2))
      (((b : ℝ) - a) * (e / 2)) (((d : ℝ) - c) * (e / 2))) := by
  intro i j
  let E := rect ((a : ℝ) * (e / 2)) ((c : ℝ) * (e / 2))
      (((b : ℝ) - a) * (e / 2)) (((d : ℝ) - c) * (e / 2))
  change Edge_intTile e i j ⊆ E ∨ Disjoint (Edge_intTile e i j) E
  by_cases hd : Disjoint (Edge_intTile e i j) E
  · exact Or.inr hd
  · have hex : ∃ z ∈ Edge_intTile e i j, z ∈ E := by simpa [Set.disjoint_left] using hd
    obtain ⟨z, hz, hzE⟩ := hex
    obtain ⟨x, y, hxi, hyj, e₁⟩ := exists_of_mem_rect hz
    obtain ⟨x', y', hxab, hycd, e₂⟩ := exists_of_mem_rect hzE
    have hEq := e₁.symm.trans e₂
    have hxa : (a : ℝ) * (e / 2) ≤ x' ∧ x' ≤ b * (e / 2) := by
      exact ⟨hxab.1.le, by linarith [hxab.2]⟩
    have hyc : (c : ℝ) * (e / 2) ≤ y' ∧ y' ≤ d * (e / 2) := by
      exact ⟨hycd.1.le, by linarith [hycd.2]⟩
    obtain ⟨m, hm⟩ := Edge_grid_lift_point (half_pos he) hN hxi hxa (congrArg Prod.fst hEq)
    obtain ⟨n, hn⟩ := Edge_grid_lift_point (half_pos he) hN hyj hyc (congrArg Prod.snd hEq)
    refine Or.inl fun q hq => ?_
    obtain ⟨u, v, hu, hv, rfl⟩ := exists_of_mem_rect hq
    have hu' := hm u hu.1 hu.2
    have hv' := hn v hv.1 hv.2
    have heq : pt u v = pt (u - m) (v - n) :=
      pt_eq_iff.2 ⟨⟨m, by ring⟩, ⟨n, by ring⟩⟩
    rw [heq]
    exact pt_mem_rect hu'.1 (by linarith [hu'.2]) hv'.1 (by linarith [hv'.2])

/-- Translation by grid units matches the destination tile exactly. -/
theorem Edge_intTile_translate_iff {e : ℝ} {i j a b : ℤ} {z : TwoTorus} :
    z + pt ((a : ℝ) * (e / 2)) ((b : ℝ) * (e / 2)) ∈ Edge_intTile e (i + a) (j + b) ↔
      z ∈ Edge_intTile e i j := by
  refine ⟨fun h => ?_, Edge_add_intTile a b⟩
  have hb := Edge_add_intTile (-a) (-b) h
  simp only [add_assoc, ← pt_add] at hb
  have hzero : ((0, 0) : TwoTorus) = 0 := rfl
  simpa [pt, hzero] using hb

/-- The representative of a point in an integer interval of the grid lies
between the corresponding endpoints in the fundamental interval. -/
theorem Edge_grid_rep {e : ℝ} {N : ℕ} {i : ℤ} {u : ℝ} (he : 0 < e) (hNpos : 0 < N)
    (hN : (N : ℝ) * (e / 2) = 1)
    (hu : (i : ℝ) * (e / 2) < u ∧ u < (i : ℝ) * (e / 2) + e / 2) :
    ((i % (N : ℤ) : ℤ) : ℝ) * (e / 2) < rep (u : UnitAddCircle) ∧
      rep (u : UnitAddCircle) < ((i % (N : ℤ) : ℤ) : ℝ) * (e / 2) + e / 2 := by
  have hn : (0 : ℤ) < N := by exact_mod_cast hNpos
  have hi := Int.emod_add_mul_ediv i (N : ℤ)
  have hir : ((i % (N : ℤ) : ℤ) : ℝ) + (N : ℝ) * ((i / (N : ℤ) : ℤ) : ℝ) = i := by
    exact_mod_cast hi
  have heq : (i : ℝ) * (e / 2) - ((i / (N : ℤ) : ℤ) : ℝ) =
      ((i % (N : ℤ) : ℤ) : ℝ) * (e / 2) := by
    linear_combination -(e / 2) * hir + (((i / (N : ℤ) : ℤ) : ℝ)) * hN
  let v : ℝ := u - ((i / (N : ℤ) : ℤ) : ℝ)
  have hl : ((i % (N : ℤ) : ℤ) : ℝ) * (e / 2) < v := by dsimp [v]; linarith [hu.1]
  have hh : v < ((i % (N : ℤ) : ℤ) : ℝ) * (e / 2) + e / 2 := by dsimp [v]; linarith [hu.2]
  have h₀ : 0 ≤ ((i % (N : ℤ) : ℤ) : ℝ) := by
    exact_mod_cast Int.emod_nonneg i hn.ne'
  have h₁ : ((i % (N : ℤ) : ℤ) : ℝ) + 1 ≤ N := by
    exact_mod_cast (Int.add_one_le_of_lt (Int.emod_lt_of_pos _ hn))
  have hv0 : 0 ≤ v := (mul_nonneg h₀ (half_pos he).le).trans hl.le
  have hv1 : v < 1 := by
    have hmul := mul_le_mul_of_nonneg_right h₁ (half_pos he).le
    linarith
  have hcoe : (u : UnitAddCircle) = (v : UnitAddCircle) :=
    coe_eq_coe_iff.2 ⟨i / (N : ℤ), by dsimp [v]; ring⟩
  rw [hcoe, rep_coe_of_mem ⟨hv0, hv1⟩]
  exact ⟨hl, hh⟩

theorem Edge_intTile_x {e : ℝ} {N : ℕ} {i j : ℤ} {z : TwoTorus} (he : 0 < e)
    (hNpos : 0 < N) (hN : (N : ℝ) * (e / 2) = 1) (hz : z ∈ Edge_intTile e i j) :
    ((i % (N : ℤ) : ℤ) : ℝ) * (e / 2) < rep z.1 ∧
      rep z.1 < ((i % (N : ℤ) : ℤ) : ℝ) * (e / 2) + e / 2 := by
  obtain ⟨u, v, hu, -, rfl⟩ := exists_of_mem_rect hz
  exact Edge_grid_rep he hNpos hN hu


theorem Edge_intTile_y {e : ℝ} {N : ℕ} {i j : ℤ} {z : TwoTorus} (he : 0 < e)
    (hNpos : 0 < N) (hN : (N : ℝ) * (e / 2) = 1) (hz : z ∈ Edge_intTile e i j) :
    ((j % (N : ℤ) : ℤ) : ℝ) * (e / 2) < rep z.2 ∧
      rep z.2 < ((j % (N : ℤ) : ℤ) : ℝ) * (e / 2) + e / 2 := by
  obtain ⟨u, v, -, hv, rfl⟩ := exists_of_mem_rect hz
  exact Edge_grid_rep he hNpos hN hv

/-- A column whose endpoints are aligned with the grid contains every
interior point of each tile it meets. -/
theorem Edge_whole_column_grid {e : ℝ} {N : ℕ} (he : 0 < e)
    (hN : (N : ℝ) * (e / 2) = 1) (a b : ℤ) :
    Edge_wholeTiles e (column ((a : ℝ) * (e / 2)) ((b : ℝ) * (e / 2))) := by
  intro i j
  by_cases hd : Disjoint (Edge_intTile e i j) (column ((a : ℝ) * (e / 2)) ((b : ℝ) * (e / 2)))
  · exact Or.inr hd
  · have hex : ∃ z ∈ Edge_intTile e i j, z ∈ column ((a : ℝ) * (e / 2)) ((b : ℝ) * (e / 2)) := by
      simpa [Set.disjoint_left] using hd
    obtain ⟨z, hz, x', hx', hxeq⟩ := hex
    obtain ⟨x, y, hx, hy, rfl⟩ := exists_of_mem_rect hz
    obtain ⟨m, hm⟩ := Edge_grid_lift_point (half_pos he) hN hx hx' hxeq.symm
    refine Or.inl fun z hz => ?_
    obtain ⟨u, v, hu, hv, rfl⟩ := exists_of_mem_rect hz
    have hr := hm u hu.1 hu.2
    exact ⟨u - m, ⟨hr.1.le, hr.2.le⟩, coe_eq_coe_iff.2 ⟨-m, by push_cast; ring⟩⟩

end TwoThirds
