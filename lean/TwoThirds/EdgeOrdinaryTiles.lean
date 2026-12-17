import TwoThirds.EdgeTileTransport
import TwoThirds.EdgeStep3Transfer

/-! # From complementarity to ordinary grid tiles -/

noncomputable section

open Set MeasureTheory

namespace TwoThirds

open Superexponential (TwoTorus stripes)

/-- On a tile with no same-color pairs, the final pattern cannot occur if
the corresponding tile is solid or carries that same periodic pattern. -/
theorem Edge_exclude_fine_tile {e s : ℝ} {M i j : ℕ} {Y F P : Set TwoTorus}
    (hM : (M : ℝ) * (e / 2) = s)
    (hT : volume (Edge_sameColor s Y ∩ Edge_tile e i j) = 0)
    (hpos : 0 < volume (Edge_tile e i j ∩ F)) (hneg : 0 < volume (Edge_tile e i j ∩ Fᶜ))
    (hF : ∀ z, up s z ∈ F ↔ z ∈ F)
    (hs : P = univ ∨ P = ∅ ∨ P = F)
    (hY : AgreeOn Y F (Edge_tile e i j)) (hP : AgreeOn Y P (Edge_tile e i (j + M))) : False := by
  have hnull : ∀ᵐ z, z ∉ Edge_sameColor s Y ∩ Edge_tile e i j := by
    rw [ae_iff]
    simpa only [not_not, setOf_mem_eq] using hT
  have bad (A : Set TwoTorus) (hA : 0 < volume A) (hsub : A ⊆ Edge_tile e i j)
      (heq : ∀ z ∈ A, z ∈ F ↔ up s z ∈ P) : False := by
    have he : ∀ᵐ z, z ∉ A := by
      filter_upwards [hnull, Edge_ae_of_agree hY, Edge_ae_up s (Edge_ae_of_agree hP)]
        with z hn hy hp hz
      have hzTile := hsub hz
      apply hn
      refine ⟨?_, hzTile⟩
      change z ∈ Y ↔ up s z ∈ Y
      rw [hy hzTile, hp (Edge_up_tile hM i j hzTile)]
      exact heq z hz
    apply hA.ne'
    simpa using ae_iff.1 he
  rcases hs with rfl | rfl | rfl
  · exact bad _ hpos inter_subset_left fun _ hz => iff_of_true hz.2 (mem_univ _)
  · exact bad _ hneg inter_subset_left fun _ hz => iff_of_false hz.2 (notMem_empty _)
  · exact bad _ hpos inter_subset_left fun z _ => (hF z).symm

/-- The two coarse striped reference colors are solid on every fine tile. -/
theorem Edge_large_stripe_on_tile {e H : ℝ} {M N : ℕ} {X0 : Set TwoTorus}
    (he : 0 < e) (hM : 0 < M) (hH : H = 2 * M * (e / 2))
    (hN : (N : ℝ) * (e / 2) = 1) (hNpos : 0 < N)
    (hX : X0 = stripes H ∨ X0 = (stripes H)ᶜ)
    (i j : ℕ) :
    AgreeOn X0 univ (Edge_tile e i j) ∨ AgreeOn X0 ∅ (Edge_tile e i j) := by
  obtain ⟨f, hf, hstripe⟩ := Edge_band_const hX (half_pos he) hM hH
  rw [Edge_tile_row_mod hN i j]
  have hj := Nat.mod_lt j hNpos
  have hgt : ((j % N : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast (Nat.succ_le_of_lt hj)
  have hy₁ : ((j % N : ℕ) : ℝ) * (e / 2) + e / 2 ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hgt (half_pos he).le
    linarith
  have hval : ∀ z ∈ Edge_tile e i (j % N), z ∈ X0 ↔ f (j % N) = 1 := by
    intro z hz
    have ⟨hl, hr⟩ := Edge_rect_y (by positivity) hy₁ hz
    exact hstripe _ _ hl hr
  by_cases h : f (j % N) = 1
  · exact Or.inl (Edge_agree_of_eq_on fun z hz => by simp [hval z hz, h])
  · exact Or.inr (Edge_agree_of_eq_on fun z hz => by simp [hval z hz, h])

theorem Edge_large_stripe_on_intTile {e H : ℝ} {M N : ℕ} {X0 : Set TwoTorus}
    (he : 0 < e) (hM : 0 < M) (hH : H = 2 * M * (e / 2))
    (hN : (N : ℝ) * (e / 2) = 1) (hNpos : 0 < N)
    (hX : X0 = stripes H ∨ X0 = (stripes H)ᶜ)
    (i j : ℤ) :
    AgreeOn X0 univ (Edge_intTile e i j) ∨ AgreeOn X0 ∅ (Edge_intTile e i j) := by
  obtain ⟨f, hf, hstripe⟩ := Edge_band_const hX (half_pos he) hM hH
  let l := (j % (N : ℤ)).toNat
  have hmod : (l : ℤ) = j % (N : ℤ) := Int.toNat_of_nonneg
    (Int.emod_nonneg j (by exact_mod_cast hNpos.ne'))
  have hmod' : (l : ℝ) = ((j % (N : ℤ) : ℤ) : ℝ) := by exact_mod_cast hmod
  have hval : ∀ z ∈ Edge_intTile e i j, z ∈ X0 ↔ f l = 1 := by
    intro z hz
    have h := Edge_intTile_y he hNpos hN hz
    rw [← hmod'] at h
    exact hstripe l z h.1 h.2
  by_cases h : f l = 1
  · exact Or.inl (Edge_agree_of_eq_on fun z hz => by simp [hval z hz, h])
  · exact Or.inr (Edge_agree_of_eq_on fun z hz => by simp [hval z hz, h])

/-- Both final colors have positive area on each fine tile. -/
theorem Edge_F_colors_positive (k J t : ℕ) (ht : t < J) (i j : ℕ) :
    0 < volume (Edge_tile (Par.e k t) i j ∩ Par.F k J) ∧
      0 < volume (Edge_tile (Par.e k t) i j ∩ (Par.F k J)ᶜ) := by
  let s := Par.e k t / 2
  let τ := Par.tau k J
  have hτ : 0 < τ := by
    simp only [τ, Par.tau, Par.w, Par.rho, Par.H, Par.K, Par.m]
    positivity
  obtain ⟨M, hM, hrel⟩ := Edge_F_tile_scale k J t ht
  have hle : τ ≤ s := by
    change s = (M : ℝ) * τ at hrel
    have hc : (1 : ℝ) ≤ M := by exact_mod_cast hM
    rw [hrel]
    exact le_mul_of_one_le_left hτ.le hc
  have hτ₁ : τ ≤ 1 := by
    obtain ⟨N, hn, hN⟩ := Edge_F_unit_scale k J
    have hn' : (1 : ℝ) ≤ N := by exact_mod_cast hn
    change τ * (N : ℝ) = 1 at hN
    exact (le_mul_of_one_le_right hτ.le hn').trans_eq hN
  have hshift (x y : ℝ) :
      pt ((i : ℝ) * s + x) ((j : ℝ) * s + y) ∈ Par.F k J ↔ pt x y ∈ Par.F k J := by
    have h := Edge_F_tile_period k J t ht (i : ℤ) (j : ℤ) (pt x y)
    push_cast at h
    rw [← pt_add, add_comm x, add_comm y] at h
    exact h
  have hstripe (x y : ℝ) (h : 0 ≤ y) (h' : y < τ) :
      pt x y ∈ Par.F k J ↔ y < τ / 2 := by
    change Int.fract (rep (y : UnitAddCircle) / τ) < 1 / 2 ↔ _
    rw [rep_coe_of_mem ⟨h, h'.trans_le hτ₁⟩, Int.fract_eq_self.2
      ⟨div_nonneg h hτ.le, (div_lt_one hτ).2 h'⟩, div_lt_iff₀ hτ]
    rw [show (1 : ℝ) / 2 * τ = τ / 2 by ring]
  have area (a : ℝ) (h0 : 0 ≤ a) (h1 : a + τ / 2 ≤ τ)
      (P : Set TwoTorus) (hP : ∀ x y, a < y → y < a + τ / 2 →
        pt ((i : ℝ) * s + x) ((j : ℝ) * s + y) ∈ P) :
      0 < volume (Edge_tile (Par.e k t) i j ∩ P) := by
    let T := rect ((i : ℝ) * s) ((j : ℝ) * s + a) s (τ / 2)
    have hs : 0 < s := hτ.trans_le hle
    have hT : 0 < volume T := (isOpen_rect _ _ _ _).measure_pos volume
      ⟨pt ((i : ℝ) * s + s / 2) ((j : ℝ) * s + a + τ / 4),
        pt_mem_rect (by linarith) (by linarith) (by linarith) (by linarith)⟩
    refine hT.trans_le (measure_mono fun z hz => ?_)
    obtain ⟨x, y, hx, hy, rfl⟩ := exists_of_mem_rect hz
    refine ⟨?_, ?_⟩
    · change pt x y ∈ rect ((i : ℝ) * s) ((j : ℝ) * s) s s
      exact pt_mem_rect hx.1 hx.2 (by linarith [hy.1]) (by linarith [hy.2])
    have key := hP (x - (i : ℝ) * s) (y - (j : ℝ) * s) (by linarith [hy.1]) (by linarith [hy.2])
    simpa using key
  refine ⟨area 0 le_rfl (by linarith) _ ?_, area (τ / 2) (by linarith) (by linarith) _ ?_⟩
  · intro x y hy hy'
    rw [hshift, hstripe x y hy.le (by linarith)]
    linarith
  · intro x y hy hy'
    rw [mem_compl_iff, hshift, hstripe x y (by linarith) (by linarith)]
    linarith

/-- Once the fine pattern has been excluded, both solids coincide with one
of the two ordinary-color bits on that tile. -/
theorem Edge_solid_tile_bit {e : ℝ} {i j : ℕ} {X0 Z : Set TwoTorus}
    (ha : AgreeOn X0 univ (Edge_tile e i j) ∨ AgreeOn X0 ∅ (Edge_tile e i j))
    (hz : AgreeOn Z univ (Edge_tile e i j) ∨ AgreeOn Z ∅ (Edge_tile e i j)) :
    ∃ bit : Bool, AgreeOn Z (if bit then X0 else X0ᶜ) (Edge_tile e i j) := by
  rcases ha with h0 | h1 <;> rcases hz with g0 | g1
  · exact ⟨true, by simpa using Edge_agree_trans g0 (Edge_agree_symm h0)⟩
  · have hh := Edge_agree_compl h0
    exact ⟨false, by simpa using Edge_agree_trans g1 (Edge_agree_symm (by simpa using hh))⟩
  · have hh := Edge_agree_compl h1
    exact ⟨false, by simpa using Edge_agree_trans g0 (Edge_agree_symm (by simpa using hh))⟩
  · exact ⟨true, by simpa using Edge_agree_trans g1 (Edge_agree_symm h1)⟩

end TwoThirds
