import TwoThirds.EdgeWholeTiles
import TwoThirds.EdgeTraceColors
import TwoThirds.EdgeCallGrid

/-! # Tile patterns along the Step 2 core trace -/

noncomputable section

open Set MeasureTheory

namespace TwoThirds

open Superexponential (TwoTorus stripes column)

/-- Before a finish, each tile is either a solid color or carries the final
pattern supplied by an earlier finish. -/
def Edge_grid_patterns (e : ℝ) (F Y E : Set TwoTorus) : Prop :=
  ∀ i j : ℤ, Edge_intTile e i j ⊆ E →
    AgreeOn Y univ (Edge_intTile e i j) ∨ AgreeOn Y ∅ (Edge_intTile e i j) ∨
      AgreeOn Y F (Edge_intTile e i j)

theorem Edge_agree_intTile_add {e : ℝ} {Y Z P : Set TwoTorus} {i j a b : ℤ}
    (hZ : AgreeOn Z {z | z + pt ((a : ℝ) * (e / 2)) ((b : ℝ) * (e / 2)) ∈ Y}
      (Edge_intTile e i j))
    (hY : AgreeOn Y P (Edge_intTile e (i + a) (j + b)))
    (hP : ∀ z, z + pt ((a : ℝ) * (e / 2)) ((b : ℝ) * (e / 2)) ∈ P ↔ z ∈ P) :
    AgreeOn Z P (Edge_intTile e i j) := by
  refine Edge_agree_of_ae ?_
  filter_upwards [Edge_ae_of_agree hZ,
    Edge_ae_add (pt ((a : ℝ) * (e / 2)) ((b : ℝ) * (e / 2))) (Edge_ae_of_agree hY)]
    with z h₁ h₂ hz
  rw [h₁ hz, h₂ (Edge_add_intTile a b hz), hP]

/-- A block that translates whole tiles and overwrites only finished tiles
preserves the three possible tile patterns. -/
theorem Edge_grid_patterns_transport {e : ℝ} {F X Y E : Set TwoTorus}
    (hX : Edge_grid_patterns e F X E)
    (hp : ∀ a b : ℤ, ∀ z, z + pt ((a : ℝ) * (e / 2)) ((b : ℝ) * (e / 2)) ∈ F ↔ z ∈ F)
    (h : ∀ i j : ℤ, Edge_intTile e i j ⊆ E → AgreeOn Y F (Edge_intTile e i j) ∨
      ∃ a b : ℤ, Edge_intTile e (i + a) (j + b) ⊆ E ∧
        AgreeOn Y {z | z + pt ((a : ℝ) * (e / 2)) ((b : ℝ) * (e / 2)) ∈ X}
          (Edge_intTile e i j)) :
    Edge_grid_patterns e F Y E := by
  intro i j hij
  rcases h i j hij with hF | ⟨a, b, hsub, heq⟩
  · exact Or.inr (Or.inr hF)
  · rcases hX (i + a) (j + b) hsub with h1 | h0 | hF
    · exact Or.inl (Edge_agree_intTile_add heq h1 (fun _ => Iff.rfl))
    · exact Or.inr (Or.inl (Edge_agree_intTile_add heq h0 (fun _ => Iff.rfl)))
    · exact Or.inr (Or.inr (Edge_agree_intTile_add heq hF (hp a b)))

/-- A core action maps complete fine tiles within the chosen region. The
finishing action may replace the color on its column by the final stripes. -/
def EdgeAction.GridSafe (k t : ℕ) (E : Set TwoTorus) : EdgeAction → Prop
  | .swap A B d =>
    Edge_wholeTiles (Par.e k t) A ∧ Edge_wholeTiles (Par.e k t) B ∧
      MapsTo (exchange A B d) E E ∧
      ∃ a b : ℤ, d = pt ((a : ℝ) * (Par.e k t / 2)) ((b : ℝ) * (Par.e k t / 2))
  | .finish x n =>
    0 ≤ x ∧ x + Par.e k t * n < 1 ∧ Edge_onGrid (Par.e k t / 2) x ∧
      Edge_onGrid (Par.e k t / 2) (Par.V k * (Par.e k t * n) / 2)

theorem EdgeAction.grid_patterns {k J t N : ℕ} {E X : Set TwoTorus} {op : EdgeAction}
    (hN : (N : ℝ) * (Par.e k t / 2) = 1) (hNpos : 0 < N)
    (hE : ∀ d z, up d z ∈ E ↔ z ∈ E)
    (hp : ∀ a b : ℤ, ∀ z, z + pt ((a : ℝ) * (Par.e k t / 2)) ((b : ℝ) * (Par.e k t / 2)) ∈
      Par.F k J ↔ z ∈ Par.F k J)
    (hX : Edge_grid_patterns (Par.e k t) (Par.F k J) X E)
    (hsafe : op.GridSafe k t E) :
    Edge_grid_patterns (Par.e k t) (Par.F k J) (op.image k J t X) E := by
  have he : 0 < Par.e k t := by
    simp only [Par.e, Par.w, Par.rho, Par.H, Par.K, Par.m]
    positivity
  apply Edge_grid_patterns_transport hX hp
  intro i j hij
  cases op with
  | swap A B d =>
    right
    rcases hsafe with ⟨hA, hB, hmap, a, b, rfl⟩
    let δ := pt ((a : ℝ) * (Par.e k t / 2)) ((b : ℝ) * (Par.e k t / 2))
    rcases hA i j with ha | ha
    · refine ⟨a, b, ?_, Edge_agree_of_eq_on fun z hz => ?_⟩
      · intro z hz
        let w := z - δ
        have e : w + δ = z := sub_add_cancel z δ
        have hw : w ∈ Edge_intTile (Par.e k t) i j := Edge_intTile_translate_iff.1 (by rwa [e])
        have hf := hmap (hij hw)
        rwa [Edge_ex_pos (ha hw), e] at hf
      · change exchange A B δ z ∈ X ↔ z + δ ∈ X
        rw [Edge_ex_pos (ha hz)]
    · have ha' : ∀ z ∈ Edge_intTile (Par.e k t) i j, z ∉ A := fun _ hz h => Set.disjoint_left.1 ha hz h
      rcases hB i j with hb | hb
      · have hneg : pt (((-a : ℤ) : ℝ) * (Par.e k t / 2)) (((-b : ℤ) : ℝ) * (Par.e k t / 2)) = -δ := by
          simp [pt, δ, neg_mul]
        refine ⟨-a, -b, ?_, Edge_agree_of_eq_on fun z hz => ?_⟩
        · intro z hz
          let w := z + δ
          have e : w + (-δ) = z := by simp [w]
          have hw : w ∈ Edge_intTile (Par.e k t) i j := Edge_intTile_translate_iff.1 (by rwa [hneg, e])
          have hf := hmap (hij hw)
          rwa [Edge_ex_mid (ha' w hw) (hb hw), show w - δ = z from add_sub_cancel_right z δ] at hf
        · change exchange A B δ z ∈ X ↔ z + _ ∈ X
          rw [Edge_ex_mid (ha' z hz) (hb hz), hneg, sub_eq_add_neg]
      · refine ⟨0, 0, by simpa using hij, Edge_agree_of_eq_on fun z hz => ?_⟩
        change exchange A B δ z ∈ X ↔ z + _ ∈ X
        rw [Edge_ex_out (ha' z hz) (fun h => Set.disjoint_left.1 hb hz h)]
        have hzero : ((0, 0) : TwoTorus) = 0 := rfl
        simp [pt, hzero]
  | finish x n =>
    rcases hsafe with ⟨hx0, hx1, ⟨a, ha⟩, ⟨b, hb⟩⟩
    let f := Edge_finTarget k J t n x X
    let s := Par.e k t / 2
    let j₀ := i % (N : ℤ)
    let y := x + Par.e k t * n
    let a' := a + 2 * (n : ℤ)
    have ha' : y = (a' : ℝ) * s := by
      dsimp [y, a', s]
      rw [ha]
      push_cast
      ring
    have hj₀ : (0 : ℝ) ≤ (j₀ : ℝ) := by
      exact_mod_cast Int.emod_nonneg i (show (N : ℤ) ≠ 0 by exact_mod_cast hNpos.ne')
    by_cases hl : j₀ < a
    · right
      have hle : (j₀ : ℝ) + 1 ≤ a := by exact_mod_cast Int.add_one_le_of_lt hl
      refine ⟨0, 0, by simpa using hij, Edge_agree_of_eq_on fun z hz => ?_⟩
      have hzR := Edge_intTile_x he hNpos hN hz
      have hmul := mul_le_mul_of_nonneg_right hle (half_pos he).le
      have h0 : 0 < rep z.1 := (mul_nonneg hj₀ (half_pos he).le).trans_lt hzR.1
      have hlx : rep z.1 < x := by rw [ha]; dsimp [j₀, s] at hmul; linarith [hzR.2]
      change z ∈ f ↔ z + _ ∈ X
      simp only [Int.cast_zero, zero_mul, show pt 0 0 = 0 by simp [pt], add_zero]
      exact Edge_finTarget_left hx0 hx1 h0 hlx
    · by_cases hr : a' ≤ j₀
      · right
        have hre : (a' : ℝ) ≤ j₀ := by exact_mod_cast hr
        refine ⟨0, b, ?_, Edge_agree_of_eq_on fun z hz => ?_⟩
        · intro z hz
          have hz' : up (-((b : ℝ) * s)) z ∈ Edge_intTile (Par.e k t) i j := by
            have key := Edge_add_intTile 0 (-b) hz
            simp only [add_zero, add_neg_cancel_right, Int.cast_zero, zero_mul, Int.cast_neg,
              neg_mul, s, ← Edge_up_pt] at key
            exact key
          exact (hE _ z).1 (hij hz')
        · have hzR := Edge_intTile_x he hNpos hN hz
          have hmul := mul_le_mul_of_nonneg_right hre (half_pos he).le
          have hyz : y < rep z.1 := by rw [ha']; exact lt_of_le_of_lt hmul hzR.1
          change z ∈ f ↔ z + _ ∈ X
          simpa only [hb, Edge_up_pt, Int.cast_zero, zero_mul] using Edge_finTarget_right hx0 hx1 hyz
      · left
        exact Edge_agree_mono (Edge_finTarget_agree_center hx0 hx1) fun z hz => by
          have hzR := Edge_intTile_x he hNpos hN hz
          have hle : (a : ℝ) ≤ j₀ := by exact_mod_cast le_of_not_gt hl
          have hun : (j₀ : ℝ) + 1 ≤ a' := by exact_mod_cast Int.add_one_le_of_lt (lt_of_not_ge hr)
          have hlm := mul_le_mul_of_nonneg_right hle (half_pos he).le
          have hhm := mul_le_mul_of_nonneg_right hun (half_pos he).le
          refine ⟨rep z.1, ⟨?_, ?_⟩, coe_rep _⟩
          · rw [ha]
            exact hlm.trans hzR.1.le
          · change rep z.1 ≤ y
            rw [ha']
            exact hzR.2.le.trans (by simpa only [j₀, s, add_mul, one_mul] using hhm)

theorem Edge_grid_patterns_congr {e : ℝ} {F X Y E : Set TwoTorus}
    (hX : Edge_grid_patterns e F X E) (hY : AgreeOn Y X univ) :
    Edge_grid_patterns e F Y E := by
  intro i j hij
  have h := Edge_agree_mono hY (subset_univ (Edge_intTile e i j))
  rcases hX i j hij with hu | he | hf
  · exact Or.inl (Edge_agree_trans h hu)
  · exact Or.inr (Or.inl (Edge_agree_trans h he))
  · exact Or.inr (Or.inr (Edge_agree_trans h hf))

/-- Replay the actual trace at the level of complete tiles. -/
theorem Edge_trace_grid_patterns {k J t N : ℕ} {E X : Set TwoTorus} {ops : List EdgeAction}
    (hN : (N : ℝ) * (Par.e k t / 2) = 1) (hNpos : 0 < N)
    (hE : ∀ d z, up d z ∈ E ↔ z ∈ E)
    (hp : ∀ a b : ℤ, ∀ z, z + pt ((a : ℝ) * (Par.e k t / 2)) ((b : ℝ) * (Par.e k t / 2)) ∈
      Par.F k J ↔ z ∈ Par.F k J)
    (hX : Edge_grid_patterns (Par.e k t) (Par.F k J) X E)
    (hsafe : ∀ op ∈ ops, op.GridSafe k t E) :
    Edge_grid_patterns (Par.e k t) (Par.F k J) (Edge_trace k J t ops X) E := by
  induction ops generalizing X with
  | nil => exact hX
  | cons op ops ih =>
    exact ih (op.grid_patterns hN hNpos hE hp hX (hsafe op (List.mem_cons_self ..)))
      (fun op hop => hsafe op (List.mem_cons_of_mem _ hop))

end TwoThirds
