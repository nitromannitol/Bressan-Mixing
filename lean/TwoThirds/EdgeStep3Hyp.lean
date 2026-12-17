import TwoThirds.EdgeStep1

/-! # Lemma 3.1: the content of the left and right parts at the end of Step 2 (tex 296).

This file defines the tiles and the two parts used in Step 3. The proof of Lemma 3.1
uses `Edge_step2_complementarity` in `EdgeStep2Complement.lean` to obtain the tile colors
and their periodicity for the actual trace. The auxiliary proposition `Edge_Step2Content`
below records an earlier formulation with different hypotheses.

Tex 296 claims that at each point `x` of the left and right parts the set contains exactly one of `x`
and `x + (0, H/2)`, "after Step 1, and every later move maps it to itself". That claim is false as
written. After Step 1 the reserved squares of tex 280 lie in the left parts and agree with `A_e`.
Since `H/2` is a multiple of `e`, `A_e` is `H/2`-periodic, so on these squares the set contains both
or neither of the two points.

The repaired property holds **at the end of Step 2**, when all
prepared material has left the left and right parts. It is stated about the image of the Step 2
moves, in the form of `step_2_spec` with these added clauses:
* up to a null set, every tile of side `e/2` on the grid of multiples of `e/2` in the left and right
  parts of `N` and `N'` agrees with `X0` or with `X0ᶜ`;
* the choice does not depend on the family `R` of the calls, and it is the same for the tiles at
  heights `y` and `y + H/2` (`M (e/2) = H/2`, `M = 2^(168+8k)`). These two tiles carry the same
  vertical translate of `X0`, which gives "exactly one of `x` and `x + (0, H/2)`"
  (`Edge_content_anti`);
* a tile that differs from what Lemma 3.1 asks for (`X0` on the left parts, `X0ᶜ` on the right parts)
  lies among the wrong tiles of tex 300 (`Edge_okL`, `Edge_okR`);
* the arms are untouched by Step 2, apart from the shift of the right arm by the core finish: on each
  of them the set agrees with `X0` on the left arm and with `X0ᶜ` on the right arm.

The proof in `EdgeMain.lean` passes the actual trace and tile colors to the correction at
each center. It requires no assumption of `Edge_Step2Content`. -/

noncomputable section

open Set MeasureTheory
open scoped symmDiff

namespace TwoThirds

open Superexponential (TwoTorus stripes column)

/-- The tile `(i, j)` of side `e/2` of the grid of multiples of `e/2`. -/
def Edge_tile (e : ℝ) (i j : ℕ) : Set TwoTorus := rect (i * (e / 2)) (j * (e / 2)) (e / 2) (e / 2)

/-- `[x, x + e/2]` lies in the left part of the column `N` of width `ρ/2` centered at `κ + w/2`: left
of the left arm `[κ - w, κ]`. -/
def Edge_partL (k t : ℕ) (κ x : ℝ) : Prop :=
  κ + Par.w k t / 2 - Par.rho k t / 4 ≤ x ∧ x + Par.e k t / 2 ≤ κ - Par.w k t

/-- `[x, x + e/2]` lies in the right part of `N`: right of the right arm `[κ + w, κ + 2w]`. -/
def Edge_partR (k t : ℕ) (κ x : ℝ) : Prop :=
  κ + 2 * Par.w k t ≤ x ∧ x + Par.e k t / 2 ≤ κ + Par.w k t / 2 + Par.rho k t / 4

/-- The shift inside `Edge_okR` (as in `step_2_spec`). -/
def Edge_okRs (k t : ℕ) : ℝ := Par.V k * (edgeB k t 1 / 2) / 2 + Par.V k * (Par.w k t / 2) / 2

/-- The content of the tiles of the left and right parts of the two centers: `b i j` means that the
set agrees with `X0` on the tile `(i, j)`, and otherwise it agrees with `X0ᶜ`. A tile that is wrong
for Lemma 3.1 (not `X0` on a left part, not `X0ᶜ` on a right part) lies among the wrong tiles of
tex 300. -/
def Edge_tileContent (k t : ℕ) (κ κ' : ℝ) (X0 Z : Set TwoTorus) (b : ℕ → ℕ → Prop) : Prop :=
  ∀ i j : ℕ,
    ((Edge_partL k t κ (i * (Par.e k t / 2)) ∨ Edge_partR k t κ (i * (Par.e k t / 2)) ∨
        Edge_partL k t κ' (i * (Par.e k t / 2)) ∨ Edge_partR k t κ' (i * (Par.e k t / 2))) →
      (b i j → AgreeOn Z X0 (Edge_tile (Par.e k t) i j)) ∧
      (¬ b i j → AgreeOn Z X0ᶜ (Edge_tile (Par.e k t) i j))) ∧
    (Edge_partL k t κ (i * (Par.e k t / 2)) → ¬ b i j →
      Edge_tile (Par.e k t) i j ⊆ {z | ¬ Edge_okL k t κ z}) ∧
    (Edge_partL k t κ' (i * (Par.e k t / 2)) → ¬ b i j →
      Edge_tile (Par.e k t) i j ⊆ {z | ¬ Edge_okL k t κ' z}) ∧
    (Edge_partR k t κ (i * (Par.e k t / 2)) → b i j →
      Edge_tile (Par.e k t) i j ⊆ {z | ¬ Edge_okR k t κ (k - 2) (up (Edge_okRs k t) z)}) ∧
    (Edge_partR k t κ' (i * (Par.e k t / 2)) → b i j →
      Edge_tile (Par.e k t) i j ⊆ {z | ¬ Edge_okR k t κ' (k - 2) (up (Edge_okRs k t) z)})

/-- Alternative formulation of the end of Step 2 in tex 296. Step 2 at the cores `[κ, κ + w]` and
`[κ', κ' + w]`, `κ' = κ + ρ`, as in `step_2_spec`, for a set `Y` as left by Step 1 (`step_1_spec`).
At the end of Step 2, the tiles of the left and right parts agree with `X0` or `X0ᶜ`, with the same
choice at heights `y` and `y + H/2` and independently of `R`, and the arms agree with `X0` (left)
and `X0ᶜ` (right). -/
def Edge_Step2Content : Prop :=
  ∃ C > (0 : ℝ), ∀ (k J t : ℕ), t ≤ J + Par.Q k → 3 ≤ k → ∀ κ : ℝ,
    (∃ i : ℤ, κ = i * (Par.w k t / 2)) →
    0 ≤ κ + Par.w k t / 2 - Par.rho k t / 4 →
    κ + Par.w k t / 2 + Par.rho k t + Par.rho k t / 4 ≤ 1 →
    ∀ X0 Y : Set TwoTorus, (X0 = stripes (Par.H k t) ∨ X0 = (stripes (Par.H k t))ᶜ) →
    Edge_prep k t κ 0 Y → Edge_prep k t (κ + Par.rho k t) (Par.H k t / 2) Y →
    AgreeOn Y X0 {z | z ∈ column (κ + Par.w k t / 2 - Par.rho k t / 4)
        (κ + Par.w k t / 2 + Par.rho k t / 4) ∧
      Edge_sqOff k t κ (κ + Par.rho k t) (k - 2) z ∧
      z ∉ column (κ + Par.w k t - edgeB k t 1) (κ + Par.w k t)} →
    AgreeOn Y X0ᶜ {z | z ∈ column (κ + Par.rho k t + Par.w k t / 2 - Par.rho k t / 4)
        (κ + Par.rho k t + Par.w k t / 2 + Par.rho k t / 4) ∧
      Edge_sqOff k t κ (κ + Par.rho k t) (k - 2) z ∧
      z ∉ column (κ + Par.rho k t + Par.w k t - edgeB k t 1) (κ + Par.rho k t + Par.w k t)} →
    ∃ ss : List Step, (∀ μ, Step.move μ ∈ ss → μ.Valid) ∧
      (∀ S, Step.call S ∈ ss → IsInput k (t + Par.Q k) S) ∧
      (ss.map Step.cost).sum ≤ C * Par.w k t * (Par.Lambda k : ℝ) ^ 3 ∧
      (ss.map (Step.width k (t + Par.Q k))).sum = 2 * Par.w k t ∧
      ∃ b : ℕ → ℕ → Prop, (∀ i j, b i (j + 2 ^ (168 + 8 * k)) ↔ b i j) ∧
      ∀ R : Input → Set TwoTorus → List Move, IsRefine k J (t + Par.Q k) R →
        (∀ μ ∈ run R ss Y, μ.Valid) ∧
        AgreeOn (compose (run R ss Y) '' Y) (Par.F k J) (column κ (κ + Par.w k t)) ∧
        AgreeOn (compose (run R ss Y) '' Y) (Par.F k J)
          (column (κ + Par.rho k t) (κ + Par.rho k t + Par.w k t)) ∧
        (∀ z : TwoTorus, 0 < rep z.1 →
          rep z.1 < κ - Par.w k t - 2 * edgeP k t (k - 2) + edgeP k t 1 →
          compose (run R ss Y) z = z) ∧
        (∀ z : TwoTorus, κ + Par.rho k t + 2 * Par.w k t + edgeP k t (k - 2) < rep z.1 →
          compose (run R ss Y) z = down (Par.H k t) z) ∧
        AgreeOn (compose (run R ss Y) '' Y) X0 (column (κ - Par.w k t) κ) ∧
        AgreeOn (compose (run R ss Y) '' Y) X0ᶜ (column (κ + Par.w k t) (κ + 2 * Par.w k t)) ∧
        AgreeOn (compose (run R ss Y) '' Y) X0
          (column (κ + Par.rho k t - Par.w k t) (κ + Par.rho k t)) ∧
        AgreeOn (compose (run R ss Y) '' Y) X0ᶜ
          (column (κ + Par.rho k t + Par.w k t) (κ + Par.rho k t + 2 * Par.w k t)) ∧
        Edge_tileContent k t κ (κ + Par.rho k t) X0 (compose (run R ss Y) '' Y) b

/-! ## The property of tex 296 follows -/

/-- The move up by `H/2 = M (e/2)` maps the tile `(i, j)` into the tile `(i, j + M)`. -/
theorem Edge_up_tile {e s : ℝ} {M : ℕ} (hM : (M : ℝ) * (e / 2) = s) (i j : ℕ) {z : TwoTorus}
    (hz : z ∈ Edge_tile e i j) : up s z ∈ Edge_tile e i (j + M) := by
  have h := Edge_up_rect (c := s) hz
  have e1 : (j : ℝ) * (e / 2) + s = ((j + M : ℕ) : ℝ) * (e / 2) := by rw [← hM]; push_cast; ring
  rw [e1] at h
  exact h

/-- **Tex 296, at the end of Step 2.** If the set agrees with `X0` or with `X0ᶜ` on each tile, with
the same choice at heights `y` and `y + H/2`, then a.e. on the tile it contains exactly one of `x`
and `x + (0, H/2)`. -/
theorem Edge_content_anti {Z X0 : Set TwoTorus} {H e : ℝ} {M N : ℕ}
    (hX0 : X0 = stripes H ∨ X0 = (stripes H)ᶜ) (hN : H * N = 1) (hM : (M : ℝ) * (e / 2) = H / 2)
    {b : ℕ → ℕ → Prop} (hb : ∀ i j, b i (j + M) ↔ b i j) (i j : ℕ)
    (hc : ∀ j', (b i j' → AgreeOn Z X0 (Edge_tile e i j')) ∧
      (¬ b i j' → AgreeOn Z X0ᶜ (Edge_tile e i j'))) :
    ∀ᵐ z : TwoTorus, z ∈ Edge_tile e i j → (z ∈ Z ↔ up (H / 2) z ∉ Z) := by
  have hX : ∀ w, up (H / 2) w ∈ X0 ↔ w ∉ X0 := fun w => by
    rcases hX0 with rfl | rfl
    · exact up_mem_stripes hN w
    · rw [mem_compl_iff, mem_compl_iff, up_mem_stripes hN w]
  by_cases hbj : b i j
  · have h1 := Edge_ae_of_agree ((hc j).1 hbj)
    have h2 := Edge_ae_up (H / 2) (Edge_ae_of_agree ((hc (j + M)).1 ((hb i j).2 hbj)))
    filter_upwards [h1, h2] with z a1 a2 hz
    rw [a1 hz, a2 (Edge_up_tile hM i j hz), hX, not_not]
  · have h1 := Edge_ae_of_agree ((hc j).2 hbj)
    have h2 := Edge_ae_up (H / 2) (Edge_ae_of_agree ((hc (j + M)).2 fun h => hbj ((hb i j).1 h)))
    filter_upwards [h1, h2] with z a1 a2 hz
    rw [a1 hz, a2 (Edge_up_tile hM i j hz), mem_compl_iff, mem_compl_iff, hX, not_not]

end TwoThirds
