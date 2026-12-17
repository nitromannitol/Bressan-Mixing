import TwoThirds.EdgeStep3Tiles

/-! # Lemma 3.1, Step 3: the exchanges of paired tiles by Lemma 2.2(a) (tex 298, 300).

Tex 298 pairs "each tile of the left part with the tile of the right part at the same height and at
the same distance from the arms". In the tile coordinates `(a, c)` of a square that contains both,
this is the mirror `a ↦ C − a` for one integer `C`. `Edge_mirrorSwap n C sel` is the involution that
exchanges each selected tile with its mirror tile and fixes the others. The selection `sel a c` must
be closed under the mirror.

`Edge_mirror_image` applies Lemma 2.2(a) with these permutations in the squares
`[x₀, x₀ + 2^n u] × [jD, jD + 2^n u]`, `j < n_r`, which is the cost form of tex 300. The image of every
set is the set itself off the squares, and on each tile it is the set translated from the image of
that tile under the involution. -/

noncomputable section

open Set MeasureTheory
open scoped symmDiff

namespace TwoThirds

open Superexponential (TwoTorus stripes column)

open scoped Classical in
/-- The mirror `(a, c) ↦ (C − a, c)` on the selected tiles, the identity on the others. -/
def Edge_mirrorFun (n Cm : ℕ) (sel : ℕ → ℕ → Prop)
    (hsym : ∀ a c, sel a c → a ≤ Cm ∧ Cm - a < 2 ^ n ∧ sel (Cm - a) c)
    (κ : Fin (2 ^ n) × Fin (2 ^ n)) : Fin (2 ^ n) × Fin (2 ^ n) :=
  if h : sel κ.1 κ.2 then (⟨Cm - κ.1, (hsym _ _ h).2.1⟩, κ.2) else κ

theorem Edge_mirrorFun_inv (n Cm : ℕ) (sel : ℕ → ℕ → Prop)
    (hsym : ∀ a c, sel a c → a ≤ Cm ∧ Cm - a < 2 ^ n ∧ sel (Cm - a) c) :
    Function.Involutive (Edge_mirrorFun n Cm sel hsym) := by
  intro κ
  by_cases h : sel κ.1 κ.2
  · have h' := (hsym _ _ h).2.2
    have e1 : Edge_mirrorFun n Cm sel hsym κ = (⟨Cm - κ.1, (hsym _ _ h).2.1⟩, κ.2) := by
      unfold Edge_mirrorFun; rw [dif_pos h]
    rw [e1]
    unfold Edge_mirrorFun
    rw [dif_pos h']
    refine Prod.ext (Fin.ext ?_) rfl
    show Cm - (Cm - (κ.1 : ℕ)) = κ.1
    exact Nat.sub_sub_self (hsym _ _ h).1
  · have e1 : Edge_mirrorFun n Cm sel hsym κ = κ := by unfold Edge_mirrorFun; rw [dif_neg h]
    rw [e1, e1]

/-- The involution `Edge_mirrorFun` as a permutation of the tiles. -/
def Edge_mirrorSwap (n Cm : ℕ) (sel : ℕ → ℕ → Prop)
    (hsym : ∀ a c, sel a c → a ≤ Cm ∧ Cm - a < 2 ^ n ∧ sel (Cm - a) c) :
    Equiv.Perm (Fin (2 ^ n) × Fin (2 ^ n)) :=
  Function.Involutive.toPerm _ (Edge_mirrorFun_inv n Cm sel hsym)

theorem Edge_mirrorSwap_symm (n Cm : ℕ) (sel : ℕ → ℕ → Prop)
    (hsym : ∀ a c, sel a c → a ≤ Cm ∧ Cm - a < 2 ^ n ∧ sel (Cm - a) c) :
    (Edge_mirrorSwap n Cm sel hsym)⁻¹ = Edge_mirrorSwap n Cm sel hsym := by
  ext κ : 1
  show (Edge_mirrorSwap n Cm sel hsym).symm κ = Edge_mirrorSwap n Cm sel hsym κ
  rw [Equiv.symm_apply_eq]
  exact (Edge_mirrorFun_inv n Cm sel hsym κ).symm

theorem Edge_mirrorSwap_sel {n Cm : ℕ} {sel : ℕ → ℕ → Prop}
    {hsym : ∀ a c, sel a c → a ≤ Cm ∧ Cm - a < 2 ^ n ∧ sel (Cm - a) c}
    {κ : Fin (2 ^ n) × Fin (2 ^ n)} (h : sel κ.1 κ.2) :
    ((Edge_mirrorSwap n Cm sel hsym κ).1 : ℕ) = Cm - κ.1 ∧
      (Edge_mirrorSwap n Cm sel hsym κ).2 = κ.2 := by
  have e1 : Edge_mirrorSwap n Cm sel hsym κ = (⟨Cm - κ.1, (hsym _ _ h).2.1⟩, κ.2) := by
    show Edge_mirrorFun n Cm sel hsym κ = _
    unfold Edge_mirrorFun; rw [dif_pos h]
  rw [e1]
  exact ⟨rfl, rfl⟩

theorem Edge_mirrorSwap_nsel {n Cm : ℕ} {sel : ℕ → ℕ → Prop}
    {hsym : ∀ a c, sel a c → a ≤ Cm ∧ Cm - a < 2 ^ n ∧ sel (Cm - a) c}
    {κ : Fin (2 ^ n) × Fin (2 ^ n)} (h : ¬ sel κ.1 κ.2) :
    Edge_mirrorSwap n Cm sel hsym κ = κ := by
  show Edge_mirrorFun n Cm sel hsym κ = κ
  unfold Edge_mirrorFun; rw [dif_neg h]

/-- Lemma 2.2(a) with the mirror permutations `σ_j = Edge_mirrorSwap n C (sel j)` in the squares
`[x₀, x₀ + 2^n u] × [jD, jD + 2^n u]`, `j < n_r`, at cost `n_r C n² (2^n u)²`. Every point outside
`[x₀, x₀ + 2^n u]` is fixed. A.e., the image of every set `Y` is `Y` off the squares, and on the tile `κ`
of the square `j` it is `Y` translated from `σ_j κ`. -/
theorem Edge_mirror_image (h22a : lemma_2_2_a_statement) : ∃ C > (0 : ℝ), ∀ (n Cm nr : ℕ)
    (u x0 D : ℝ) (sel : ℕ → ℕ → ℕ → Prop)
    (hsym : ∀ j a c, sel j a c → a ≤ Cm ∧ Cm - a < 2 ^ n ∧ sel j (Cm - a) c),
    1 ≤ n → 0 < u → 0 ≤ x0 → x0 + 2 ^ n * u ≤ 1 → 2 ^ n * u ≤ D → nr * D ≤ 1 →
    ∃ ms : List Move, (∀ μ ∈ ms, μ.IsHalf ∧ μ.Valid) ∧
      totalCost ms ≤ nr * (C * n ^ 2 * (2 ^ n * u) ^ 2) ∧
      (∀ z, z ∉ column x0 (x0 + 2 ^ n * u) → compose ms z = z) ∧
      ∀ Y : Set TwoTorus, ∀ᵐ w,
        ((∀ j < nr, w ∉ rect x0 ((j : ℝ) * D) (2 ^ n * u) (2 ^ n * u)) →
          (w ∈ compose ms '' Y ↔ w ∈ Y)) ∧
        ∀ j < nr, ∀ κ, w ∈ tile x0 ((j : ℝ) * D) (2 ^ n * u) n κ →
          (w ∈ compose ms '' Y ↔
            w + Edge_tileOff (2 ^ n * u) n κ (Edge_mirrorSwap n Cm (sel j) (hsym j) κ) ∈ Y) := by
  obtain ⟨C, hC, hP⟩ := h22a
  refine ⟨C, hC, fun n Cm nr u x0 D sel hsym hn hu hx0 hx1 hSD hnr => ?_⟩
  have hS0 : 0 < (2 : ℝ) ^ n * u := mul_pos (by positivity) hu
  have hD0 : 0 < D := by linarith
  have hS1 : 2 ^ n * u ≤ (1 : ℝ) := by linarith
  choose ms hms using fun j : ℕ =>
    hP n x0 ((j : ℝ) * D) (2 ^ n * u) (Edge_mirrorSwap n Cm (sel j) (hsym j)) hn hS0 hS1
  have hjD : ∀ j : ℕ, j < nr → (j : ℝ) * D + 2 ^ n * u ≤ 1 := fun j hj => by
    have h1 : (j : ℝ) + 1 ≤ nr := by exact_mod_cast hj
    have k1 := mul_le_mul_of_nonneg_right h1 hD0.le
    linarith
  have hbox : ∀ j ∈ List.range nr, Edge_SqBox x0 ((j : ℝ) * D) (2 ^ n * u) := fun j hj =>
    ⟨hS0, hx0, hx1, mul_nonneg (Nat.cast_nonneg _) hD0.le, hjD j (List.mem_range.1 hj)⟩
  have hpw : (List.range nr).Pairwise fun (i j : ℕ) =>
      Disjoint (rect x0 ((i : ℝ) * D) (2 ^ n * u) (2 ^ n * u))
        (rect x0 ((j : ℝ) * D) (2 ^ n * u) (2 ^ n * u)) :=
    List.nodup_range.imp_of_mem fun hi hj hne => Set.disjoint_left.2 fun z h h' => hne
      (Edge_row_eq hD0 hSD hx0 hx1 hx0 hx1 (hjD _ (List.mem_range.1 hi))
        (hjD _ (List.mem_range.1 hj)) h h')
  have hval : ∀ μ ∈ (List.range nr).flatMap ms, μ.IsHalf ∧ μ.Valid := fun μ hμ => by
    obtain ⟨j, -, hj⟩ := List.mem_flatMap.1 hμ; exact (hms j).1 μ hj
  have hfix : ∀ z, z ∉ column x0 (x0 + 2 ^ n * u) → compose ((List.range nr).flatMap ms) z = z :=
    fun z hz => Edge_compose_flatMap_fix ms z _ fun j _ => (hms j).2.2.1 z fun hc => hz (by
      obtain ⟨a, b, ha, -, rfl⟩ := exists_of_mem_closedRect hc
      exact ⟨a, ha, rfl⟩)
  have hcost : totalCost ((List.range nr).flatMap ms) ≤ nr * (C * n ^ 2 * (2 ^ n * u) ^ 2) := by
    rw [totalCost_flatMap]
    refine (List.sum_le_card_nsmul _ (C * n ^ 2 * (2 ^ n * u) ^ 2) fun c hc => ?_).trans
      (le_of_eq ?_)
    · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hc; exact (hms j).2.1
    · rw [List.length_map, List.length_range, nsmul_eq_mul]
  refine ⟨_, hval, hcost, hfix, fun Y => ?_⟩
  have hPI := Edge_permute_image (List.range nr) (fun _ => x0) (fun j => (j : ℝ) * D)
    (2 ^ n * u) n (fun j => Edge_mirrorSwap n Cm (sel j) (hsym j)) ms hbox hpw
    (fun j _ μ hμ => ((hms j).1 μ hμ).1) (fun j _ => (hms j).2.2.2) Y
  filter_upwards [hPI] with w h1
  refine ⟨fun hout => h1.1 fun j hj => hout j (List.mem_range.1 hj), fun j hj κ hκ => ?_⟩
  have := h1.2 j (List.mem_range.2 hj) κ hκ
  simp only [Edge_mirrorSwap_symm] at this
  exact this

/-- The translation between two tiles of a square in the same row is horizontal. -/
theorem Edge_tileOff_row {S : ℝ} {n : ℕ} {κ κ' : Fin (2 ^ n) × Fin (2 ^ n)} (h2 : κ'.2 = κ.2) :
    Edge_tileOff S n κ κ' = pt ((((κ'.1 : ℕ) : ℝ) - ((κ.1 : ℕ) : ℝ)) * (S / 2 ^ n)) 0 := by
  unfold Edge_tileOff; rw [h2, sub_self, zero_mul]

theorem Edge_tile_off_mem {x y S : ℝ} {n : ℕ} (κ κ' : Fin (2 ^ n) × Fin (2 ^ n)) {w : TwoTorus}
    (hw : w ∈ tile x y S n κ) : w + Edge_tileOff S n κ κ' ∈ tile x y S n κ' := by
  unfold tile at hw ⊢
  unfold Edge_tileOff
  have h := Edge_translate_mem_rect ((((κ'.1 : ℕ) : ℝ) - ((κ.1 : ℕ) : ℝ)) * (S / 2 ^ n))
    ((((κ'.2 : ℕ) : ℝ) - ((κ.2 : ℕ) : ℝ)) * (S / 2 ^ n)) hw
  convert h using 2 <;> ring

/-- **An exchange on one tile (tex 298).** If, a.e. on the tile `κ`, the image `Z` is `Y` translated
from the tile `κ'` of the same row, and `Y` agrees with `A ∈ {X0, X0ᶜ}` on `κ'`, then `Z` agrees with `A`
on `κ`: the bit of `κ'` moves to `κ`, since `X0` is invariant under horizontal translations. With
`κ' = κ` the bit stays. -/
theorem Edge_ex_tile {Y Z X0 A : Set TwoTorus} {H : ℝ} (hX0 : X0 = stripes H ∨ X0 = (stripes H)ᶜ)
    (hA : A = X0 ∨ A = X0ᶜ) {x y S : ℝ} {n : ℕ} {κ κ' : Fin (2 ^ n) × Fin (2 ^ n)}
    (h2 : κ'.2 = κ.2)
    (himg : ∀ᵐ w, w ∈ tile x y S n κ → (w ∈ Z ↔ w + Edge_tileOff S n κ κ' ∈ Y))
    (hY : AgreeOn Y A (tile x y S n κ')) : AgreeOn Z A (tile x y S n κ) := by
  have hAinv : ∀ (a : ℝ) (z : TwoTorus), z + pt a 0 ∈ A ↔ z ∈ A := fun a z => by
    rcases hA with rfl | rfl
    · exact Edge_c1_X0 hX0 a z
    · exact (Edge_c1_X0 hX0 a z).not
  refine Edge_agree_of_ae ?_
  filter_upwards [himg, Edge_ae_add (Edge_tileOff S n κ κ') (Edge_ae_of_agree hY)]
    with w h1 h3 hw
  rw [h1 hw, h3 (Edge_tile_off_mem κ κ' hw), Edge_tileOff_row h2, hAinv]

end TwoThirds
