import TwoThirds.Edge3

/-! # Lemma 3.1, Step 1: the exchanges (tex 274-280). `Edge_permute_image`: the image of a set under
permutations of tiles in disjoint squares, tile by tile, a.e.; `exchange_rows` (tex 274). -/

noncomputable section

open Set MeasureTheory
open scoped symmDiff

namespace TwoThirds

open Superexponential (TwoTorus stripes column)

/-! ## Images under permutations of tiles in disjoint squares -/

/-- Half turns a.e. equal to permutations `σ i` of tiles of disjoint squares: a.e., the image of
`Y` is `Y` off the squares, and on the tile `κ` of `i` it is `Y` translated from `σ_i⁻¹ κ`. -/
theorem Edge_permute_image {ι : Type*} (L : List ι) (xs ys : ι → ℝ) (S : ℝ) (n : ℕ)
    (σ : ι → Equiv.Perm (Fin (2 ^ n) × Fin (2 ^ n))) (ms : ι → List Move)
    (hbox : ∀ i ∈ L, Edge_SqBox (xs i) (ys i) S)
    (hpw : L.Pairwise fun i j => Disjoint (rect (xs i) (ys i) S S) (rect (xs j) (ys j) S S))
    (hh : ∀ i ∈ L, ∀ μ ∈ ms i, μ.IsHalf)
    (hae : ∀ i ∈ L, ∀ᵐ z, compose (ms i) z = permuteTiles (xs i) (ys i) S n (σ i) z)
    (Y : Set TwoTorus) :
    ∀ᵐ w, ((∀ i ∈ L, w ∉ rect (xs i) (ys i) S S) →
        (w ∈ compose (L.flatMap ms) '' Y ↔ w ∈ Y)) ∧
      ∀ i ∈ L, ∀ κ, w ∈ tile (xs i) (ys i) S n κ →
        (w ∈ compose (L.flatMap ms) '' Y ↔ w + Edge_tileOff S n κ ((σ i)⁻¹ κ) ∈ Y) := by
  set G := Edge_funComp (L.map fun i => permuteTiles (xs i) (ys i) S n (σ i)) with hG
  set G' := Edge_funComp (L.map fun i => permuteTiles (xs i) (ys i) S n (σ i)⁻¹) with hG'
  have hd := Edge_funComp_disjoint (fun i => rect (xs i) (ys i) S S)
    (fun i => permuteTiles (xs i) (ys i) S n (σ i)) L hpw
    (fun i hi z hz => (Edge_permute_maps (hbox i hi) _ z).2 hz)
    (fun i hi z hz => (Edge_permute_maps (hbox i hi) _ z).1 hz)
  have hd' := Edge_funComp_disjoint (fun i => rect (xs i) (ys i) S S)
    (fun i => permuteTiles (xs i) (ys i) S n (σ i)⁻¹) L hpw
    (fun i hi z hz => (Edge_permute_maps (hbox i hi) _ z).2 hz)
    (fun i hi z hz => (Edge_permute_maps (hbox i hi) _ z).1 hz)
  rw [← hG] at hd
  rw [← hG'] at hd'
  have inv1 : ∀ z, G' (G z) = z := by
    intro z
    by_cases hz : ∃ i ∈ L, z ∈ rect (xs i) (ys i) S S
    · obtain ⟨i, hi, hzi⟩ := hz
      rw [hd.2 i hi z hzi, hd'.2 i hi (permuteTiles (xs i) (ys i) S n (σ i) z)
        ((Edge_permute_maps (hbox i hi) _ z).1 hzi)]
      exact Edge_permute_inv (hbox i hi) _ z
    · simp only [not_exists, not_and] at hz
      rw [hd.1 z hz, hd'.1 z hz]
  have inv2 : ∀ z, G (G' z) = z := by
    intro z
    by_cases hz : ∃ i ∈ L, z ∈ rect (xs i) (ys i) S S
    · obtain ⟨i, hi, hzi⟩ := hz
      rw [hd'.2 i hi z hzi, hd.2 i hi (permuteTiles (xs i) (ys i) S n (σ i)⁻¹ z)
        ((Edge_permute_maps (hbox i hi) _ z).1 hzi)]
      have := Edge_permute_inv (hbox i hi) (σ i)⁻¹ z; rwa [inv_inv] at this
    · simp only [not_exists, not_and] at hz
      rw [hd'.1 z hz, hd.1 z hz]
  have hoff : ∀ w, ∃ c : ℤ × ℤ, G w = w + pt (c.1 * (S / 2 ^ n)) (c.2 * (S / 2 ^ n)) := by
    intro w
    by_cases hw : ∃ i ∈ L, w ∈ rect (xs i) (ys i) S S
    · obtain ⟨i, hi, hwi⟩ := hw
      obtain ⟨a, b, e⟩ := Edge_permute_offset (hbox i hi) (σ i) w
      exact ⟨(a, b), by rw [hd.2 i hi w hwi]; exact e⟩
    · simp only [not_exists, not_and] at hw
      exact ⟨(0, 0), by rw [hd.1 w hw]; simp [pt]⟩
  have hhalf : ∀ μ ∈ L.flatMap ms, μ.IsHalf := fun μ hμ => by
    obtain ⟨i, hi, hμ⟩ := List.mem_flatMap.1 hμ; exact hh i hi μ hμ
  have hae' : compose (L.flatMap ms) =ᵐ[volume] G := Edge_ae_compose_flatMap ms _ L hh hae
  have hB := Edge_agree_of_ae_eq hae' (Edge_compose_aeBij_half _ hhalf).2 (fun N hN =>
    Edge_image_null_of_offsets (fun c : ℤ × ℤ => pt (c.1 * (S / 2 ^ n)) (c.2 * (S / 2 ^ n))) hoff hN)
    Y univ
  have hB' : ∀ᵐ w, (w ∈ compose (L.flatMap ms) '' Y ↔ w ∈ G '' Y) := by
    rw [ae_iff]
    refine measure_mono_null (t := ((compose (L.flatMap ms) '' Y) ∆ (G '' Y)) ∩ univ)
      (fun w hw => ⟨?_, mem_univ _⟩) hB
    simp only [mem_setOf_eq] at hw
    rw [mem_symmDiff]
    tauto
  filter_upwards [hB'] with w hw
  rw [Set.image_eq_preimage_of_inverse inv1 inv2, mem_preimage] at hw
  refine ⟨fun hout => by rw [hw, hd'.1 w hout], fun i hi κ hκ => ?_⟩
  rw [hw, hd'.2 i hi w (Edge_tile_sub_square (hbox i hi).pos κ hκ), Edge_permute_tile (hbox i hi) _ hκ]

theorem Edge_ae_of_agree {Y X E : Set TwoTorus} (h : AgreeOn Y X E) :
    ∀ᵐ z, z ∈ E → (z ∈ Y ↔ z ∈ X) := by
  rw [ae_iff]
  refine measure_mono_null (t := (Y ∆ X) ∩ E) (fun z hz => ?_) h
  simp only [mem_setOf_eq] at hz
  rw [mem_inter_iff, mem_symmDiff]
  tauto
theorem Edge_agree_of_ae {Y X E : Set TwoTorus} (h : ∀ᵐ z, z ∈ E → (z ∈ Y ↔ z ∈ X)) :
    AgreeOn Y X E := by
  refine measure_mono_null (fun z hz => ?_) (ae_iff.1 h)
  rw [mem_inter_iff, mem_symmDiff] at hz
  simp only [mem_setOf_eq]
  tauto
theorem Edge_ae_add (c : TwoTorus) {P : TwoTorus → Prop} (h : ∀ᵐ z, P z) : ∀ᵐ w, P (w + c) := by
  have hm : MeasurePreserving (fun z : TwoTorus => z + c) volume volume :=
    (measurePreserving_add_right volume c.1).prod (measurePreserving_add_right volume c.2)
  exact hm.quasiMeasurePreserving.ae h

theorem Edge_col_rep {α β : ℝ} (h0 : 0 ≤ α) (h1 : β ≤ 1) {w : TwoTorus} (hw : w ∈ column α β)
    (hα : w.1 ≠ (α : UnitAddCircle)) (hβ : w.1 ≠ (β : UnitAddCircle)) :
    α < rep w.1 ∧ rep w.1 < β := by
  obtain ⟨t, ⟨ht1, ht2⟩, e⟩ := hw
  have h1' : α < t := lt_of_le_of_ne ht1 fun h => hα (by rw [← e, h])
  have h2' : t < β := lt_of_le_of_ne ht2 fun h => hβ (by rw [← e, h])
  rw [← e, rep_coe_of_mem ⟨by linarith, by linarith⟩]
  exact ⟨h1', h2'⟩
theorem Edge_idx_of_col {x0 u t : ℝ} (hu : 0 < u) {a lo hi : ℕ} (ht1 : x0 + a * u < t)
    (ht2 : t < x0 + a * u + u) (h1 : x0 + lo * u < t) (h2 : t < x0 + hi * u) : lo ≤ a ∧ a < hi := by
  have k1 : (lo : ℝ) < a + 1 := lt_of_mul_lt_mul_right (by linarith : (lo : ℝ) * u < (a + 1) * u) hu.le
  have k2 : (a : ℝ) < hi := lt_of_mul_lt_mul_right (by linarith : (a : ℝ) * u < hi * u) hu.le
  have : lo < a + 1 := by exact_mod_cast k1
  exact ⟨by omega, by exact_mod_cast k2⟩
theorem Edge_col_of_idx {x0 u t : ℝ} (hu : 0 < u) {a lo hi : ℕ} (h1 : lo ≤ a) (h2 : a < hi)
    (ht1 : x0 + a * u < t) (ht2 : t < x0 + a * u + u) : x0 + lo * u ≤ t ∧ t ≤ x0 + hi * u := by
  have k1 : (lo : ℝ) * u ≤ a * u := mul_le_mul_of_nonneg_right (by exact_mod_cast h1) hu.le
  have k2 : ((a : ℝ) + 1) * u ≤ hi * u := mul_le_mul_of_nonneg_right (by exact_mod_cast h2) hu.le
  constructor <;> linarith

/-- `A_{2mu}` on the band `(ku, ku + u)`: in it if and only if `⌊k/m⌋` is even. -/
theorem Edge_stripes_band {u : ℝ} (hu : 0 < u) (k m : ℕ) (hm : 0 < m) (z : TwoTorus)
    (h1 : k * u < rep z.2) (h2 : rep z.2 < k * u + u) :
    z ∈ stripes (2 * m * u) ↔ k / m % 2 = 0 := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  rw [mem_stripes_iff, show 2 * rep z.2 / (2 * m * u) = rep z.2 / u / m by field_simp <;> ring,
    Edge_floor_row_tile k m hm _ (by rw [lt_div_iff₀ hu]; linarith) (by rw [div_lt_iff₀ hu]; linarith),
    Int.even_iff]
  generalize k / m = J
  omega

/-! ## The exchange of rows of tiles (tex 274) -/

/-- The column swap of the tile index `a`: if `bad`, the tiles `a < A` go to `a + M` and back. -/
def Edge_swapIdx (A M : ℕ) (bad : Prop) [Decidable bad] (a : ℕ) : ℕ :=
  if bad ∧ a < A then a + M else if bad ∧ M ≤ a ∧ a < M + A then a - M else a
theorem Edge_swapIdx_lt {A M N : ℕ} (h : M + A ≤ N) (bad : Prop) [Decidable bad] {a : ℕ}
    (ha : a < N) : Edge_swapIdx A M bad a < N := by
  by_cases hb : bad <;> simp only [Edge_swapIdx, hb, true_and, false_and, if_false] <;>
    (try split_ifs) <;> omega
theorem Edge_swapIdx_Edge_swapIdx {A M : ℕ} (hAM : A ≤ M) (bad : Prop) [Decidable bad] (a : ℕ) :
    Edge_swapIdx A M bad (Edge_swapIdx A M bad a) = a := by
  by_cases hb : bad <;> simp only [Edge_swapIdx, hb, true_and, false_and, if_false] <;>
    (try split_ifs) <;> omega
theorem Edge_swapIdx_eq {A M : ℕ} (bad : Prop) [Decidable bad] {a : ℕ}
    (h : ¬ (bad ∧ (a < A ∨ (M ≤ a ∧ a < M + A)))) : Edge_swapIdx A M bad a = a := by
  unfold Edge_swapIdx
  by_cases hb : bad
  · simp only [hb, true_and] at h ⊢; split_ifs <;> omega
  · simp only [hb, false_and, if_false]

open Classical in
/-- The involution exchanging the tiles `(a, b)`, `a < A`, with `(a + M, b)` if `bad b`. -/
def Edge_rowSwap (n A M : ℕ) (hAM : A ≤ M) (h : M + A ≤ 2 ^ n) (bad : ℕ → Prop) :
    Equiv.Perm (Fin (2 ^ n) × Fin (2 ^ n)) :=
  Function.Involutive.toPerm
    (fun ι => (⟨Edge_swapIdx A M (bad ι.2) ι.1, Edge_swapIdx_lt h _ ι.1.isLt⟩, ι.2))
    fun ι => Prod.ext (Fin.ext (Edge_swapIdx_Edge_swapIdx hAM _ _)) rfl

open Classical in
theorem Edge_rowSwap_moved {n A M : ℕ} {hAM : A ≤ M} {h : M + A ≤ 2 ^ n} {bad : ℕ → Prop}
    {ι : Fin (2 ^ n) × Fin (2 ^ n)} (hι : Edge_rowSwap n A M hAM h bad ι ≠ ι) :
    bad ι.2 ∧ ((ι.1 : ℕ) < A ∨ (M ≤ ι.1 ∧ (ι.1 : ℕ) < M + A)) := by
  by_contra hc
  exact hι (Prod.ext (Fin.ext (Edge_swapIdx_eq _ hc)) rfl)
open Classical in
theorem Edge_rowSwap_fst_of_not {n A M : ℕ} {hAM : A ≤ M} {h : M + A ≤ 2 ^ n} {bad : ℕ → Prop}
    {ι : Fin (2 ^ n) × Fin (2 ^ n)} (hb : ¬ bad ι.2) :
    ((Edge_rowSwap n A M hAM h bad ι).1 : ℕ) = ι.1 :=
  Edge_swapIdx_eq _ fun h => hb h.1
open Classical in
theorem Edge_rowSwap_fst_lt {n A M : ℕ} {hAM : A ≤ M} {h : M + A ≤ 2 ^ n} {bad : ℕ → Prop}
    {ι : Fin (2 ^ n) × Fin (2 ^ n)} (hb : bad ι.2) (ha : (ι.1 : ℕ) < A) :
    ((Edge_rowSwap n A M hAM h bad ι).1 : ℕ) = ι.1 + M := by
  show Edge_swapIdx A M (bad ι.2) ι.1 = _
  rw [Edge_swapIdx, if_pos ⟨hb, ha⟩]
open Classical in
theorem Edge_rowSwap_fst_ge {n A M : ℕ} {hAM : A ≤ M} {h : M + A ≤ 2 ^ n} {bad : ℕ → Prop}
    {ι : Fin (2 ^ n) × Fin (2 ^ n)} (hb : bad ι.2) (ha1 : M ≤ ι.1) (ha2 : (ι.1 : ℕ) < M + A) :
    ((Edge_rowSwap n A M hAM h bad ι).1 : ℕ) = ι.1 - M := by
  show Edge_swapIdx A M (bad ι.2) ι.1 = _
  rw [Edge_swapIdx, if_neg fun h' => absurd h'.2 (by omega), if_pos ⟨hb, ha1, ha2⟩]

/-- At most `2A` tiles in each of the `2^n` rows move. -/
theorem Edge_rowSwap_card (n A M : ℕ) (hAM : A ≤ M) (h : M + A ≤ 2 ^ n) (bad : ℕ → Prop) :
    (Finset.univ.filter fun ι => Edge_rowSwap n A M hAM h bad ι ≠ ι).card ≤ 2 * A * 2 ^ n := by
  refine le_trans (Finset.card_le_card_of_injOn (t := Finset.range (2 * A) ×ˢ Finset.range (2 ^ n))
    (fun ι : Fin (2 ^ n) × Fin (2 ^ n) =>
      (if (ι.1 : ℕ) < A then (ι.1 : ℕ) else ι.1 + A - M, (ι.2 : ℕ))) ?_ ?_) ?_
  · intro ι hι
    have hm := (Edge_rowSwap_moved (Finset.mem_filter.1 hι).2).2
    refine Finset.mem_product.2 ⟨Finset.mem_range.2 ?_, Finset.mem_range.2 ι.2.isLt⟩
    dsimp only
    split_ifs <;> omega
  · intro ι hι ι' hι' he
    have hm := (Edge_rowSwap_moved (Finset.mem_filter.1 hι).2).2
    have hm' := (Edge_rowSwap_moved (Finset.mem_filter.1 hι').2).2
    simp only [Prod.mk.injEq] at he
    obtain ⟨h1, h2⟩ := he
    refine Prod.ext (Fin.ext ?_) (Fin.ext h2)
    split_ifs at h1 <;> omega
  · rw [Finset.card_product, Finset.card_range, Finset.card_range]

/-- `exchange_rows` (tex 274), Lemma 2.2(b) in squares of side `2^n u`: the set is `X` on the
first column, `Xᶜ` on the second, `X` of colour `col k` on the band `k`; afterwards the first column
is `A_{2u}`, the second its complement, and the rest is unchanged. -/
theorem Edge_exchange_rows_uniform (h22b : lemma_2_2_b_statement) : ∃ C > (0 : ℝ), ∀ (n A M nr : ℕ)
    (u x0 : ℝ) (X : Set TwoTorus) (col : ℕ → Prop), 1 ≤ n → 0 < u → A ≤ M → M + A ≤ 2 ^ n →
    0 ≤ x0 → x0 + 2 ^ n * u ≤ 1 → 2 ^ n * u * nr = 1 →
    (∀ (k : ℕ) (z : TwoTorus), k * u < rep z.2 → rep z.2 < k * u + u → (z ∈ X ↔ col k)) →
    ∃ ms : List Move, (∀ μ ∈ ms, μ.IsHalf ∧ μ.Valid) ∧
      totalCost ms ≤ nr * (C * n ^ 3 * (2 ^ n * u) * Real.sqrt (2 * A * 2 ^ n * u ^ 2)) ∧
      (∀ z, z ∉ column x0 (x0 + 2 ^ n * u) → compose ms z = z) ∧
      ∀ Y : Set TwoTorus,
        AgreeOn Y X (column x0 (x0 + A * u)) →
        AgreeOn Y Xᶜ (column (x0 + M * u) (x0 + M * u + A * u)) →
        AgreeOn (compose ms '' Y) (stripes (2 * u)) (column x0 (x0 + A * u)) ∧
        AgreeOn (compose ms '' Y) (stripes (2 * u))ᶜ (column (x0 + M * u) (x0 + M * u + A * u)) ∧
        AgreeOn (compose ms '' Y) Y
          (column x0 (x0 + A * u) ∪ column (x0 + M * u) (x0 + M * u + A * u))ᶜ := by
  obtain ⟨C, hC, hP⟩ := h22b
  refine ⟨C, hC, fun n A M nr u x0 X col hn hu hAM hMA hx0 hx1 hnr hX => ?_⟩
  have hS0 : 0 < (2 : ℝ) ^ n * u := mul_pos (by positivity) hu
  have hSu : (2 : ℝ) ^ n * u / 2 ^ n = u := by field_simp
  have hnr1 : (1 : ℝ) ≤ nr := by
    rcases Nat.eq_zero_or_pos nr with h | h
    · rw [h, Nat.cast_zero, mul_zero] at hnr; exact absurd hnr zero_ne_one
    · exact_mod_cast h
  have hS1 : 2 ^ n * u ≤ (1 : ℝ) := by
    have := mul_le_mul_of_nonneg_left hnr1 hS0.le; linarith
  have hMAu : ((M : ℝ) + A) * u ≤ 2 ^ n * u :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hMA) hu.le
  have hMu : 0 ≤ (M : ℝ) * u := mul_nonneg (Nat.cast_nonneg _) hu.le
  obtain ⟨σ, hσ⟩ : ∃ σ : ℕ → Equiv.Perm (Fin (2 ^ n) × Fin (2 ^ n)), σ = fun j =>
      Edge_rowSwap n A M hAM hMA fun b => ¬ (col (2 ^ n * j + b) ↔ (2 ^ n * j + b) % 2 = 0) := ⟨_, rfl⟩
  have hinv : ∀ j, (σ j)⁻¹ = σ j := fun j => by rw [hσ]; rfl
  choose ms hms using fun j : ℕ => hP n x0 (2 ^ n * u * j) (2 ^ n * u) (σ j)
    (Finset.univ.filter fun ι => σ j ι ≠ ι) hn hS0 hS1 fun ι hι => by simpa using hι
  have hbox : ∀ j ∈ List.range nr, Edge_SqBox x0 (2 ^ n * u * j) (2 ^ n * u) := by
    intro j hj
    have h1 : (j : ℝ) + 1 ≤ nr := by exact_mod_cast List.mem_range.1 hj
    have k1 := mul_le_mul_of_nonneg_left h1 hS0.le
    exact ⟨hS0, hx0, hx1, mul_nonneg hS0.le (Nat.cast_nonneg _), by linarith⟩
  have hpw : (List.range nr).Pairwise fun (i j : ℕ) =>
      Disjoint (rect x0 (2 ^ n * u * i) (2 ^ n * u) (2 ^ n * u))
        (rect x0 (2 ^ n * u * j) (2 ^ n * u) (2 ^ n * u)) :=
    List.nodup_range.imp_of_mem fun hi hj hne => Set.disjoint_left.2 fun z h h' => hne (by
      have b := hbox _ hi
      have b' := hbox _ hj
      obtain ⟨-, a1, a2⟩ := (Edge_mem_rect_box b.x0 b.x1 b.y0 b.y1 z).1 h
      obtain ⟨-, c1, c2⟩ := (Edge_mem_rect_box b'.x0 b'.x1 b'.y0 b'.y1 z).1 h'
      exact Edge_nat_eq_of_box (u := rep z.2) hS0 (by linarith) (by linarith) (by linarith)
        (by linarith))
  have hval : ∀ μ ∈ (List.range nr).flatMap ms, μ.IsHalf ∧ μ.Valid := fun μ hμ => by
    obtain ⟨j, -, hj⟩ := List.mem_flatMap.1 hμ; exact (hms j).1 μ hj
  have hfix : ∀ z, z ∉ column x0 (x0 + 2 ^ n * u) → compose ((List.range nr).flatMap ms) z = z :=
    fun z hz => Edge_compose_flatMap_fix ms z _ fun j _ => (hms j).2.2.1 z fun hc => hz (by
      obtain ⟨a, b, ha, -, rfl⟩ := exists_of_mem_closedRect hc
      exact ⟨a, ha, rfl⟩)
  have hcost : totalCost ((List.range nr).flatMap ms) ≤
      nr * (C * n ^ 3 * (2 ^ n * u) * Real.sqrt (2 * A * 2 ^ n * u ^ 2)) := by
    rw [totalCost_flatMap]
    refine (List.sum_le_card_nsmul _ (C * n ^ 3 * (2 ^ n * u) * Real.sqrt (2 * A * 2 ^ n * u ^ 2))
      fun c hc => ?_).trans (le_of_eq ?_)
    · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hc
      have hcard : ((Finset.univ.filter fun ι => σ j ι ≠ ι).card : ℝ) ≤ 2 * A * 2 ^ n := by
        rw [hσ]; exact_mod_cast Edge_rowSwap_card n A M hAM hMA _
      refine (hms j).2.1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_)
        (mul_nonneg (mul_nonneg hC.le (by positivity)) hS0.le))
      rw [hSu]; exact mul_le_mul_of_nonneg_right hcard (sq_nonneg u)
    · rw [List.length_map, List.length_range, nsmul_eq_mul]
  have hlines : ∀ᵐ w : TwoTorus,
      w.1 ∉ (fun k : ℕ => ((x0 + k * u : ℝ) : UnitAddCircle)) '' Iic (2 ^ n) ∧
      w.2 ∉ (fun k : ℕ => ((k * u : ℝ) : UnitAddCircle)) '' Iic (2 ^ n * nr) := by
    rw [ae_iff]
    refine measure_mono_null (fun w hw => ?_) (volume_lines
      (F := (fun k : ℕ => ((x0 + k * u : ℝ) : UnitAddCircle)) '' Iic (2 ^ n))
      (G := (fun k : ℕ => ((k * u : ℝ) : UnitAddCircle)) '' Iic (2 ^ n * nr))
      ((finite_Iic _).image _) ((finite_Iic _).image _))
    simp only [mem_setOf_eq, not_and_or, not_not] at hw
    exact hw
  refine ⟨_, hval, hcost, hfix, fun Y hY1 hY2 => ?_⟩
  have hPI := Edge_permute_image (List.range nr) (fun _ => x0) (fun j => 2 ^ n * u * j) (2 ^ n * u) n
    σ ms hbox hpw (fun j _ μ hμ => ((hms j).1 μ hμ).1) (fun j _ => (hms j).2.2.2) Y
  have hE2 : ∀ᵐ w : TwoTorus, ∀ p : (Fin (2 ^ n) × Fin (2 ^ n)) × (Fin (2 ^ n) × Fin (2 ^ n)),
      (w + Edge_tileOff (2 ^ n * u) n p.1 p.2 ∈ column x0 (x0 + A * u) →
        (w + Edge_tileOff (2 ^ n * u) n p.1 p.2 ∈ Y ↔ w + Edge_tileOff (2 ^ n * u) n p.1 p.2 ∈ X)) ∧
      (w + Edge_tileOff (2 ^ n * u) n p.1 p.2 ∈ column (x0 + M * u) (x0 + M * u + A * u) →
        (w + Edge_tileOff (2 ^ n * u) n p.1 p.2 ∈ Y ↔ w + Edge_tileOff (2 ^ n * u) n p.1 p.2 ∈ Xᶜ)) :=
    ae_all_iff.2 fun p => (Edge_ae_add (Edge_tileOff (2 ^ n * u) n p.1 p.2)
      ((Edge_ae_of_agree hY1).and (Edge_ae_of_agree hY2))).mono fun w hw => hw
  have hmaster : ∀ᵐ w : TwoTorus,
      (w ∈ column x0 (x0 + A * u) →
        (w ∈ compose ((List.range nr).flatMap ms) '' Y ↔ w ∈ stripes (2 * u))) ∧
      (w ∈ column (x0 + M * u) (x0 + M * u + A * u) →
        (w ∈ compose ((List.range nr).flatMap ms) '' Y ↔ w ∈ (stripes (2 * u))ᶜ)) ∧
      (w ∈ (column x0 (x0 + A * u) ∪ column (x0 + M * u) (x0 + M * u + A * u))ᶜ →
        (w ∈ compose ((List.range nr).flatMap ms) '' Y ↔ w ∈ Y)) := by
    filter_upwards [hPI, hE2, hlines] with w h1 h2 h3
    have hF : ∀ k : ℕ, k ≤ 2 ^ n → w.1 ≠ ((x0 + k * u : ℝ) : UnitAddCircle) :=
      fun k hk h => h3.1 ⟨k, hk, h.symm⟩
    have f0 : w.1 ≠ (x0 : UnitAddCircle) := by simpa using hF 0 (Nat.zero_le _)
    have fA := hF A (by omega)
    have fM := hF M (by omega)
    have fMA : w.1 ≠ ((x0 + M * u + A * u : ℝ) : UnitAddCircle) := by
      have := hF (M + A) hMA; rwa [Nat.cast_add, add_mul, ← add_assoc] at this
    by_cases hin : x0 < rep w.1 ∧ rep w.1 < x0 + 2 ^ n * u
    swap
    · have hout : ∀ j ∈ List.range nr, w ∉ rect x0 (2 ^ n * u * j) (2 ^ n * u) (2 ^ n * u) :=
        fun j hj hw => hin ((Edge_mem_rect_box (hbox j hj).x0 (hbox j hj).x1 (hbox j hj).y0
          (hbox j hj).y1 w).1 hw).1
      refine ⟨fun hc => absurd ?_ hin, fun hc => absurd ?_ hin, fun _ => h1.1 hout⟩
      · have := Edge_col_rep hx0 (by linarith) hc f0 fA; constructor <;> linarith
      · have := Edge_col_rep (by linarith) (by linarith) hc fM fMA; constructor <;> linarith
    obtain ⟨a, ha, ha1, ha2⟩ := Edge_exists_cell u (rep w.1 - x0) hu (2 ^ n) (by linarith)
      (by push_cast; linarith) fun k hk he => hF k hk (by
        rw [show x0 + (k : ℝ) * u = rep w.1 by linarith, coe_rep])
    obtain ⟨c, hc, hc1, hc2⟩ := Edge_exists_cell u (rep w.2) hu (2 ^ n * nr) (rep_mem _).1
      (by push_cast; linarith [(rep_mem w.2).2]) fun k hk he => h3.2 ⟨k, hk, by
        show (((k : ℝ) * u : ℝ) : UnitAddCircle) = w.2; rw [← he, coe_rep]⟩
    have h2n : 0 < 2 ^ n := by positivity
    obtain ⟨κ, hκ1, hκ2⟩ : ∃ κ : Fin (2 ^ n) × Fin (2 ^ n), (κ.1 : ℕ) = a ∧
        (κ.2 : ℕ) = c % 2 ^ n := ⟨(⟨a, ha⟩, ⟨c % 2 ^ n, Nat.mod_lt _ h2n⟩), rfl, rfl⟩
    have hj : c / 2 ^ n < nr := (Nat.div_lt_iff_lt_mul h2n).2 (by rw [mul_comm]; exact hc)
    have hcj : 2 ^ n * (c / 2 ^ n) + (κ.2 : ℕ) = c := by rw [hκ2]; exact Nat.div_add_mod c (2 ^ n)
    set j := c / 2 ^ n with hjdef
    have e2 : (c : ℝ) = 2 ^ n * j + ((κ.2 : ℕ) : ℝ) := by rw [← hcj]; push_cast; ring
    rw [e2] at hc1 hc2
    rw [← hκ1] at ha1 ha2
    have hjL : j ∈ List.range nr := List.mem_range.2 hj
    have hwt : w ∈ tile x0 (2 ^ n * u * j) (2 ^ n * u) n κ := by
      rw [show w = pt (rep w.1) (rep w.2) by simp [pt, coe_rep]]
      unfold tile; rw [hSu]
      exact pt_mem_rect (by linarith) (by linarith) (by linarith) (by linarith)
    have himg := h1.2 j hjL κ hwt
    rw [hinv] at himg
    have hz := Edge_tile_translate (κ := σ j κ) hwt
    obtain ⟨⟨z1, z2⟩, z3, z4⟩ := Edge_tile_rep (hbox j hjL) hz
    have hv2 : (σ j κ).2 = κ.2 := by rw [hσ]; rfl
    rw [hSu, hv2] at z3 z4
    rw [hSu] at z1 z2
    have hXz := hX (2 ^ n * j + κ.2) _ (by push_cast; linarith) (by push_cast; linarith)
    have hst : w ∈ stripes (2 * u) ↔ (2 ^ n * j + (κ.2 : ℕ)) % 2 = 0 := by
      have := Edge_stripes_band hu (2 ^ n * j + κ.2) 1 one_pos w (by push_cast; linarith)
        (by push_cast; linarith)
      rwa [Nat.cast_one, mul_one, Nat.div_one] at this
    have hY := h2 (κ, σ j κ)
    refine ⟨fun hcol => ?_, fun hcol => ?_, fun hcol => ?_⟩
    · have cw := Edge_col_rep hx0 (by linarith) hcol f0 fA
      have ia := Edge_idx_of_col (t := rep w.1) (a := κ.1) (lo := 0) (hi := A) hu (by linarith)
        (by linarith) (by simp only [Nat.cast_zero, zero_mul, add_zero]; exact cw.1) cw.2
      rw [himg, hst]
      by_cases hb : col (2 ^ n * j + (κ.2 : ℕ)) ↔ (2 ^ n * j + (κ.2 : ℕ)) % 2 = 0
      · have hv : ((σ j κ).1 : ℕ) = κ.1 := by
          rw [hσ]; exact Edge_rowSwap_fst_of_not fun h => h hb
        rw [hv] at z1 z2
        have cz := Edge_col_of_idx (lo := 0) (hi := A) hu (Nat.zero_le _) ia.2 z1 z2
        rw [(hY.1 ⟨_, ⟨by simpa using cz.1, cz.2⟩, coe_rep _⟩), hXz]; exact hb
      · have hv : ((σ j κ).1 : ℕ) = κ.1 + M := by
          rw [hσ]; exact Edge_rowSwap_fst_lt hb ia.2
        rw [hv] at z1 z2
        have cz := Edge_col_of_idx (lo := M) (hi := M + A) hu (by omega) (by omega) z1 z2
        rw [(hY.2 ⟨_, ⟨cz.1, by push_cast at cz; linarith [cz.2]⟩, coe_rep _⟩), mem_compl_iff,
          hXz]
        exact not_iff.1 hb
    · have cw := Edge_col_rep (by linarith) (by linarith) hcol fM fMA
      have ia := Edge_idx_of_col (t := rep w.1) (a := κ.1) (lo := M) (hi := M + A) hu (by linarith)
        (by linarith) cw.1 (by push_cast; linarith [cw.2])
      rw [himg, mem_compl_iff, hst]
      by_cases hb : col (2 ^ n * j + (κ.2 : ℕ)) ↔ (2 ^ n * j + (κ.2 : ℕ)) % 2 = 0
      · have hv : ((σ j κ).1 : ℕ) = κ.1 := by
          rw [hσ]; exact Edge_rowSwap_fst_of_not fun h => h hb
        rw [hv] at z1 z2
        have cz := Edge_col_of_idx (lo := M) (hi := M + A) hu ia.1 ia.2 z1 z2
        rw [(hY.2 ⟨_, ⟨cz.1, by push_cast at cz; linarith [cz.2]⟩, coe_rep _⟩), mem_compl_iff,
          hXz]
        exact not_congr hb
      · have hv : ((σ j κ).1 : ℕ) = κ.1 - M := by
          rw [hσ]; exact Edge_rowSwap_fst_ge (hAM := hAM) hb ia.1 ia.2
        rw [hv] at z1 z2
        have cz := Edge_col_of_idx (lo := 0) (hi := A) hu (Nat.zero_le _) (by omega) z1 z2
        rw [(hY.1 ⟨_, ⟨by simpa using cz.1, cz.2⟩, coe_rep _⟩), hXz]
        exact (not_iff.1 fun h => hb h.symm).symm
    · have hn1 : ¬ ((κ.1 : ℕ) < A) := fun h => hcol (Or.inl ⟨_, by
        have := Edge_col_of_idx (x0 := x0) (t := rep w.1) (lo := 0) (hi := A) hu (Nat.zero_le _) h
          (by linarith) (by linarith)
        exact ⟨by simpa using this.1, this.2⟩, coe_rep _⟩)
      have hn2 : ¬ (M ≤ (κ.1 : ℕ) ∧ (κ.1 : ℕ) < M + A) := fun h => hcol (Or.inr ⟨_, by
        have := Edge_col_of_idx (x0 := x0) (t := rep w.1) (lo := M) (hi := M + A) hu h.1 h.2
          (by linarith) (by linarith)
        push_cast at this
        exact ⟨this.1, by linarith [this.2]⟩, coe_rep _⟩)
      have hκ : σ j κ = κ := by
        rw [hσ]; by_contra hne; exact (Edge_rowSwap_moved hne).2.elim hn1 hn2
      rw [himg, hκ, Edge_tileOff_self, add_zero]
  exact ⟨Edge_agree_of_ae (hmaster.mono fun w h => h.1),
    Edge_agree_of_ae (hmaster.mono fun w h => h.2.1), Edge_agree_of_ae (hmaster.mono fun w h => h.2.2)⟩

/-- Row exchange specialized to one input set. -/
theorem exchange_rows (h22b : lemma_2_2_b_statement) : ∃ C > (0 : ℝ), ∀ (n A M nr : ℕ)
    (u x0 : ℝ) (X Y : Set TwoTorus) (col : ℕ → Prop), 1 ≤ n → 0 < u → A ≤ M → M + A ≤ 2 ^ n →
    0 ≤ x0 → x0 + 2 ^ n * u ≤ 1 → 2 ^ n * u * nr = 1 →
    (∀ (k : ℕ) (z : TwoTorus), k * u < rep z.2 → rep z.2 < k * u + u → (z ∈ X ↔ col k)) →
    AgreeOn Y X (column x0 (x0 + A * u)) →
    AgreeOn Y Xᶜ (column (x0 + M * u) (x0 + M * u + A * u)) →
    ∃ ms : List Move, (∀ μ ∈ ms, μ.IsHalf ∧ μ.Valid) ∧
      totalCost ms ≤ nr * (C * n ^ 3 * (2 ^ n * u) * Real.sqrt (2 * A * 2 ^ n * u ^ 2)) ∧
      (∀ z, z ∉ column x0 (x0 + 2 ^ n * u) → compose ms z = z) ∧
      AgreeOn (compose ms '' Y) (stripes (2 * u)) (column x0 (x0 + A * u)) ∧
      AgreeOn (compose ms '' Y) (stripes (2 * u))ᶜ (column (x0 + M * u) (x0 + M * u + A * u)) ∧
      AgreeOn (compose ms '' Y) Y
        (column x0 (x0 + A * u) ∪ column (x0 + M * u) (x0 + M * u + A * u))ᶜ := by
  obtain ⟨C, hC, h⟩ := Edge_exchange_rows_uniform h22b
  refine ⟨C, hC, fun n A M nr u x0 X Y col hn hu hAM hMA hx0 hx1 hnr hX hY1 hY2 => ?_⟩
  obtain ⟨ms, hv, hc, hf, hY⟩ := h n A M nr u x0 X col hn hu hAM hMA hx0 hx1 hnr hX
  exact ⟨ms, hv, hc, hf, hY Y hY1 hY2⟩

end TwoThirds
