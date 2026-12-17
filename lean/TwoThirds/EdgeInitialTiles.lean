import TwoThirds.EdgeOrdinaryTiles
import TwoThirds.EdgeGridActions
import TwoThirds.EdgeBandColors
import TwoThirds.EdgeInitialArea

/-! # The initial pattern is solid on whole fine tiles -/

noncomputable section

open Set

namespace TwoThirds

open Superexponential (TwoTorus stripes column)

theorem Edge_fine_grid_scale (k t : ℕ) :
    ((2 ^ (t + 9 * k + 169) : ℕ) : ℝ) * (Par.e k t / 2) = 1 := by
  simp only [Par.e, Par.w, Par.rho, Par.H, Par.K, Par.m, one_div, inv_pow]
  push_cast
  field_simp <;> ring

theorem Edge_fine_grid_H (k t : ℕ) :
    Par.H k t = 2 * ((2 ^ (168 + 8 * k) : ℕ) : ℝ) * (Par.e k t / 2) := by
  simp only [Par.e, Par.w, Par.rho, Par.H, Par.K, Par.m]
  push_cast
  field_simp <;> ring

theorem Edge_whole_column_of_grid {e x y : ℝ} {N : ℕ} (he : 0 < e)
    (hN : (N : ℝ) * (e / 2) = 1) (hx : Edge_onGrid (e / 2) x) (hy : Edge_onGrid (e / 2) y) :
    Edge_wholeTiles e (column x y) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact Edge_whole_column_grid he hN a b

theorem Edge_p_fineGrid (k t i : ℕ) :
    Edge_onGrid (Par.e k t / 2) (edgeP k t i) := by
  have hW : Edge_onGrid (Par.e k t / 2) (Par.w k t) := by
    rw [← Edge_arm_width_eq k t]
    exact Edge_onGrid_e _ _
  rw [Edge_P_eq, ← pow_add]
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using Edge_onGrid_nat_mul (2 ^ (i + 12)) hW

theorem Edge_supply_fineGrid (k t : ℕ) :
    Edge_onGrid (Par.e k t / 2) (edgeB k t 1) := by
  refine ⟨2 ^ (147 + 5 * k), ?_⟩
  rw [Edge_B_eq]
  simp only [Par.e, Par.w, Par.rho, Par.H, Par.K, Par.m]
  push_cast
  field_simp <;> ring

/-- Any translate by a whole number of periods is a re-indexing of the
squares that constitute a full periodic band on the torus. -/
theorem Edge_openBand_shift {x w h D s : ℝ} {N r : ℕ}
    (hN : (N : ℝ) * D = 1) (hs : s = (r : ℝ) * D) :
    (⋃ q < N, rect x ((q : ℝ) * D + s) w h) = Edge_openBand x w h D N := by
  ext z
  simp only [Edge_openBand, mem_iUnion₂]
  constructor
  · rintro ⟨q, hq, hz⟩
    have hp : down s z ∈ Edge_openBand x w h D N := by
      refine mem_iUnion₂.2 ⟨q, hq, ?_⟩
      have hh := Edge_translate_mem_rect 0 (-s) hz
      rw [add_zero, add_neg_cancel_right] at hh
      have heq : down s z = z + pt 0 (-s) := by
        rw [← Edge_up_pt]
        simp [up, down, sub_eq_add_neg]
      rwa [heq]
    have hp' := (Edge_openBand_periodic hN hs (down s z)).2 hp
    rw [up_down] at hp'
    exact mem_iUnion₂.1 hp'
  · rintro ⟨q, hq, hz⟩
    have h' : down s z ∈ Edge_openBand x w h D N := by
      apply (Edge_openBand_periodic hN hs (down s z)).1
      rw [up_down]
      exact mem_iUnion₂.2 ⟨q, hq, hz⟩
    obtain ⟨q', hq', hz'⟩ := mem_iUnion₂.1 h'
    have hev := Edge_up_rect (c := s) hz'
    exact ⟨q', hq', by simpa only [up_down] using hev⟩

/-- Each reserve is made of whole grid rectangles, and the preparation
replaces the coarse color on each reserve with the fine stripes. -/
theorem Edge_prepared_tile {k t : ℕ} {κ s : ℝ} {Y : Set TwoTorus}
    (hκ : Edge_onGrid (Par.e k t / 2) κ) (hs : s = 0 ∨ s = Par.H k t / 2)
    (hY : Edge_prep k t κ s Y) (i j : ℤ) :
    AgreeOn Y (stripes (Par.e k t)) (Edge_intTile (Par.e k t) i j) ∨
      Disjoint (Edge_intTile (Par.e k t) i j) (Edge_preparedRegion k t κ) := by
  have he : 0 < Par.e k t := by
    simp only [Par.e, Par.w, Par.rho, Par.H, Par.K, Par.m]
    positivity
  have hN := Edge_fine_grid_scale k t
  have hW : Edge_onGrid (Par.e k t / 2) (Par.w k t) := by
    rw [← Edge_arm_width_eq k t]
    exact Edge_onGrid_e _ _
  have hS : Edge_onGrid (Par.e k t / 2) s := by
    rcases hs with rfl | rfl
    · exact ⟨0, by simp⟩
    · rw [Edge_fine_grid_H]
      refine ⟨2 ^ (168 + 8 * k), ?_⟩
      push_cast
      ring
  let T := Edge_intTile (Par.e k t) i j
  have hy : Edge_onGrid (Par.e k t / 2) (κ + Par.w k t) := Edge_onGrid_add hκ hW
  rcases Edge_whole_column_of_grid he hN (Edge_onGrid_sub hy (Edge_supply_fineGrid k t)) hy i j with h | h
  · exact Or.inl (Edge_agree_mono hY.2 h)
  have step (a : ℕ) (ha : a < k - 2) :
      AgreeOn Y (stripes (Par.e k t)) T ∨
        Disjoint T (Edge_openBand (κ - Par.w k t - 2 * edgeP k t (a + 1) + edgeP k t 1)
          (edgeP k t (a + 1)) (edgeP k t (a + 1)) (edgeD k t (a + 1))
          (2 ^ (t + k + (k - a - 1) + 1))) := by
    let x := κ - Par.w k t - 2 * edgeP k t (a + 1) + edgeP k t 1
    let n := 2 ^ (t + k + (k - a - 1) + 1)
    let p := edgeP k t (a + 1)
    let D := edgeD k t (a + 1)
    have hg : Edge_onGrid (Par.e k t / 2) p := Edge_p_fineGrid k t _
    have hX : Edge_onGrid (Par.e k t / 2) x := Edge_onGrid_add
      (Edge_onGrid_sub (Edge_onGrid_sub hκ hW) (by exact_mod_cast Edge_onGrid_nat_mul 2 hg))
      (Edge_p_fineGrid k t 1)
    have hD : Edge_onGrid (Par.e k t / 2) D := by
      change Edge_onGrid _ (edgeD k t (a + 1))
      rw [(Edge_round_facts k t a (by omega)).2.2.2.1]
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using Edge_onGrid_nat_mul (2 ^ (11 + k)) hg
    have hshift : (⋃ q < n, rect x ((q : ℝ) * D + s) p p) = Edge_openBand x p p D n := by
      rcases hs with rfl | rfl
      · exact Edge_openBand_shift (r := 0) (Edge_round_scales k t a ha).1 (by simp)
      · obtain ⟨r, hr⟩ := Edge_D_dvd k t (a + 1) (by omega)
        exact Edge_openBand_shift (Edge_round_scales k t a ha).1 hr
    change _ ∨ Disjoint T (Edge_openBand x p p D n)
    rw [← hshift]
    by_cases hsome : ∃ q < n, T ⊆ rect x ((q : ℝ) * D + s) p p
    · obtain ⟨q, hq, hsub⟩ := hsome
      exact Or.inl (Edge_agree_mono (hY.1 a ha q hq) hsub)
    · refine Or.inr (disjoint_iUnion_right.2 fun q => disjoint_iUnion_right.2 fun hq => ?_)
      have hh := Edge_whole_rect_of_grid he hN hX (Edge_onGrid_add (Edge_onGrid_nat_mul q hD) hS) hg hg i j
      exact hh.resolve_left (fun hsub => hsome ⟨q, hq, hsub⟩)
  by_cases hh : AgreeOn Y (stripes (Par.e k t)) T
  · exact Or.inl hh
  · refine Or.inr (disjoint_union_right.2 ⟨h, disjoint_iUnion_right.2 fun a =>
      disjoint_iUnion_right.2 fun ha => ?_⟩)
    exact (step a (Finset.mem_range.1 ha)).resolve_left hh

/-- Before Step 2, each tile in the two columns is either part of the
prepared material or inherits a coarse stripe. -/
theorem Edge_initial_grid_patterns {k J t : ℕ} {κ κ' : ℝ} {N N' X0 Y : Set TwoTorus}
    (hκ : Edge_onGrid (Par.e k t / 2) κ) (hκ' : Edge_onGrid (Par.e k t / 2) κ')
    (hN : Edge_wholeTiles (Par.e k t) N) (hN' : Edge_wholeTiles (Par.e k t) N')
    (hX : X0 = stripes (Par.H k t) ∨ X0 = (stripes (Par.H k t))ᶜ)
    (hp : Edge_prep k t κ 0 Y) (hp' : Edge_prep k t κ' (Par.H k t / 2) Y)
    (hY : AgreeOn Y X0 (N \ (Edge_preparedRegion k t κ ∪ Edge_preparedRegion k t κ')))
    (hY' : AgreeOn Y X0ᶜ (N' \ (Edge_preparedRegion k t κ ∪ Edge_preparedRegion k t κ'))) :
    Edge_grid_patterns (Par.e k t) (Par.F k J) Y (N ∪ N') := by
  have he : 0 < Par.e k t := by
    simp only [Par.e, Par.w, Par.rho, Par.H, Par.K, Par.m]
    positivity
  have hgrid := Edge_fine_grid_scale k t
  have hgridPos : 0 < (2 ^ (t + 9 * k + 169) : ℕ) := by positivity
  intro i j hT
  let T := Edge_intTile (Par.e k t) i j
  have done (X : Set TwoTorus) (hY : AgreeOn Y X T)
      (hX : AgreeOn X univ T ∨ AgreeOn X ∅ T) :
      AgreeOn Y univ T ∨ AgreeOn Y ∅ T ∨ AgreeOn Y (Par.F k J) T :=
    hX.elim (fun h => Or.inl (Edge_agree_trans hY h))
      (fun h => Or.inr (Or.inl (Edge_agree_trans hY h)))
  have hFine : AgreeOn (stripes (Par.e k t)) univ T ∨ AgreeOn (stripes (Par.e k t)) ∅ T :=
    Edge_large_stripe_on_intTile he (by decide : 0 < (1 : ℕ)) (by push_cast; ring) hgrid hgridPos
      (Or.inl rfl) i j
  rcases Edge_prepared_tile hκ (Or.inl rfl) hp i j with h | h
  · exact done _ h hFine
  rcases Edge_prepared_tile hκ' (Or.inr rfl) hp' i j with h' | h'
  · exact done _ h' hFine
  have hP : Disjoint T (Edge_preparedRegion k t κ ∪ Edge_preparedRegion k t κ') :=
    disjoint_union_right.2 ⟨h, h'⟩
  have coarse {X : Set TwoTorus} (h : X = stripes (Par.H k t) ∨ X = (stripes (Par.H k t))ᶜ) :=
    Edge_large_stripe_on_intTile he (by positivity : 0 < (2 ^ (168 + 8 * k) : ℕ))
      (Edge_fine_grid_H k t) hgrid hgridPos h i j
  rcases hN i j with hL | hL
  · exact done _ (Edge_agree_mono hY fun z hz => ⟨hL hz, fun hm => Set.disjoint_left.1 hP hz hm⟩)
      (coarse hX)
  · refine done _ (Edge_agree_mono hY' fun z hz => ⟨?_, fun hm => Set.disjoint_left.1 hP hz hm⟩)
      (coarse ?_)
    · exact (hT hz).resolve_left fun h => Set.disjoint_left.1 hL hz h
    · rcases hX with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl (compl_compl _)

end TwoThirds
