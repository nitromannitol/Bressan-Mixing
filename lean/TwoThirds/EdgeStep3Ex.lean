import TwoThirds.EdgeStep3Mirror

/-! # Lemma 3.1, Step 3: the exchanges of the pairs, square by square (tex 298, 300).

Tex 298 exchanges, for a set `P` of pairs, "each tile of the left part with the tile of the right
part at the same height and at the same distance from the arms". On the grid of tiles of side `e/2`
(`Edge_tile e i j`), this pairs the tile `(i, j)` with the tile `(C_g − i, j)`.

Tex 300 makes these exchanges by Lemma 2.2(a) in squares around the wrong pieces: "Lemma 2.2(a) in
squares of side `max(w, u)`". `Edge_ex_list` does this for any list of squares of the grid that
contains every pair of `P`. Each square is one call of Lemma 2.2(a) with the mirror permutation
(`Edge_ex_one`), on the pairs of `P` that lie in it and in no earlier square. The cost is the sum of
`C n² S²` over the squares. A.e. on every tile `(i, j)` the image is the set translated from the
paired tile if `P i j`, and the set itself otherwise (`Edge_mOff`). -/

noncomputable section

open Set MeasureTheory
open scoped symmDiff

namespace TwoThirds

open Superexponential (TwoTorus stripes column)

/-- The tile `(i, j)` lies in the square of the grid at `(i₀, j₀)` of `2^n × 2^n` tiles. -/
abbrev Edge_inSq (i0 j0 n i j : ℕ) : Prop := i0 ≤ i ∧ i < i0 + 2 ^ n ∧ j0 ≤ j ∧ j < j0 + 2 ^ n

/-- The pairs of `P` with both tiles in the square `(i₀, j₀, n)`. -/
abbrev Edge_pIn (P : ℕ → ℕ → Prop) (Cg i0 j0 n i j : ℕ) : Prop :=
  P i j ∧ Edge_inSq i0 j0 n i j ∧ Edge_inSq i0 j0 n (Cg - i) j

/-- The other pairs of `P`. -/
abbrev Edge_pOut (P : ℕ → ℕ → Prop) (Cg i0 j0 n i j : ℕ) : Prop :=
  P i j ∧ ¬ (Edge_inSq i0 j0 n i j ∧ Edge_inSq i0 j0 n (Cg - i) j)

open scoped Classical in
/-- The offset of the exchange of the pairs `P` about `C_g` on the tile `(i, j)`: to the paired
tile `(C_g − i, j)` if `P i j`, zero otherwise. -/
def Edge_mOff (e : ℝ) (Cg : ℕ) (P : ℕ → ℕ → Prop) (i j : ℕ) : TwoTorus :=
  if P i j then pt (((Cg : ℝ) - 2 * (i : ℝ)) * (e / 2)) 0 else 0

theorem Edge_mOff_pos {e : ℝ} {Cg : ℕ} {P : ℕ → ℕ → Prop} {i j : ℕ} (h : P i j) :
    Edge_mOff e Cg P i j = pt (((Cg : ℝ) - 2 * (i : ℝ)) * (e / 2)) 0 := by
  unfold Edge_mOff; rw [if_pos h]

theorem Edge_mOff_neg {e : ℝ} {Cg : ℕ} {P : ℕ → ℕ → Prop} {i j : ℕ} (h : ¬ P i j) :
    Edge_mOff e Cg P i j = 0 := by
  unfold Edge_mOff; rw [if_neg h]

theorem Edge_tileOff_refl (S : ℝ) (n : ℕ) (κ : Fin (2 ^ n) × Fin (2 ^ n)) :
    Edge_tileOff S n κ κ = 0 := by
  unfold Edge_tileOff; simp [pt]

theorem Edge_idx {u t : ℝ} (hu : 0 < u) {a lo hi : ℕ} (h1 : (a : ℝ) * u < t) (h2 : t < a * u + u)
    (h3 : (lo : ℝ) * u < t) (h4 : t < hi * u) : lo ≤ a ∧ a < hi :=
  Edge_idx_of_col (x0 := 0) hu (by linarith) (by linarith) (by linarith) (by linarith)

/-- The mirror translation maps the tile `(i, j)` onto the tile `(C_g − i, j)`. -/
theorem Edge_tile_mirror_mem {e : ℝ} {Cg i j : ℕ} (hi : i ≤ Cg) {w : TwoTorus}
    (hw : w ∈ Edge_tile e i j) :
    w + pt (((Cg : ℝ) - 2 * (i : ℝ)) * (e / 2)) 0 ∈ Edge_tile e (Cg - i) j := by
  have h := Edge_translate_mem_rect (((Cg : ℝ) - 2 * (i : ℝ)) * (e / 2)) 0 hw
  have ex : (i : ℝ) * (e / 2) + ((Cg : ℝ) - 2 * (i : ℝ)) * (e / 2) =
      ((Cg - i : ℕ) : ℝ) * (e / 2) := by
    rw [Nat.cast_sub hi]; ring
  unfold Edge_tile
  rw [← ex, ← add_zero ((j : ℝ) * (e / 2))]
  exact h

/-- **One square (Lemma 2.2(a) with the mirror permutation).** The pairs `P`, closed under the
mirror `i ↦ C_g − i`, lie in the square at `(i₀, j₀)` of `2^n × 2^n` tiles of side `e/2`. One call
of Lemma 2.2(a), at cost `C n² (2^n e/2)²`, exchanges them. Every point outside the column of the
square is fixed. -/
theorem Edge_ex_one (h22a : lemma_2_2_a_statement) : ∃ C > (0 : ℝ), ∀ (e : ℝ) (Cg N i0 j0 n : ℕ)
    (P : ℕ → ℕ → Prop), 0 < e → (N : ℝ) * (e / 2) = 1 → 1 ≤ n → i0 + 2 ^ n ≤ N →
    j0 + 2 ^ n ≤ N →
    (∀ i j, P i j → Edge_inSq i0 j0 n i j ∧ i ≤ Cg ∧ Edge_inSq i0 j0 n (Cg - i) j ∧
      P (Cg - i) j) →
    ∃ ms : List Move, (∀ μ ∈ ms, μ.IsHalf ∧ μ.Valid) ∧
      totalCost ms ≤ C * (n : ℝ) ^ 2 * ((2 : ℝ) ^ n * (e / 2)) ^ 2 ∧
      (∀ z, z ∉ column (i0 * (e / 2)) (i0 * (e / 2) + 2 ^ n * (e / 2)) → compose ms z = z) ∧
      ∀ Y : Set TwoTorus, ∀ᵐ w, ∀ i j, i < N → j < N → w ∈ Edge_tile e i j →
        (w ∈ compose ms '' Y ↔ w + Edge_mOff e Cg P i j ∈ Y) := by
  obtain ⟨C, hC, hPa⟩ := h22a
  refine ⟨C, hC, fun e Cg N i0 j0 n P he hN hn hi0 hj0 hP => ?_⟩
  have hs : 0 < e / 2 := half_pos he
  have hNr : ∀ a : ℕ, a ≤ N → (a : ℝ) * (e / 2) ≤ 1 := fun a ha => by
    rw [← hN]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast ha) hs.le
  have hS0 : 0 < (2 : ℝ) ^ n * (e / 2) := mul_pos (by positivity) hs
  have hx0 : 0 ≤ (i0 : ℝ) * (e / 2) := mul_nonneg (Nat.cast_nonneg _) hs.le
  have hy0 : 0 ≤ (j0 : ℝ) * (e / 2) := mul_nonneg (Nat.cast_nonneg _) hs.le
  have hx1 : (i0 : ℝ) * (e / 2) + 2 ^ n * (e / 2) ≤ 1 := by
    have := hNr _ hi0; push_cast at this; linarith
  have hy1 : (j0 : ℝ) * (e / 2) + 2 ^ n * (e / 2) ≤ 1 := by
    have := hNr _ hj0; push_cast at this; linarith
  have hS1 : (2 : ℝ) ^ n * (e / 2) ≤ 1 := by linarith
  have hSu : (2 : ℝ) ^ n * (e / 2) / 2 ^ n = e / 2 := by field_simp
  have hsym : ∀ a c, P (i0 + a) (j0 + c) → a ≤ Cg - 2 * i0 ∧ Cg - 2 * i0 - a < 2 ^ n ∧
      P (i0 + (Cg - 2 * i0 - a)) (j0 + c) := fun a c h => by
    obtain ⟨-, h2, ⟨h3, h4, -, -⟩, h5⟩ := hP _ _ h
    refine ⟨by omega, by omega, ?_⟩
    rw [show i0 + (Cg - 2 * i0 - a) = Cg - (i0 + a) by omega]; exact h5
  obtain ⟨ms, hms⟩ := hPa n (i0 * (e / 2)) (j0 * (e / 2)) (2 ^ n * (e / 2))
    (Edge_mirrorSwap n (Cg - 2 * i0) (fun a c => P (i0 + a) (j0 + c)) hsym) hn hS0 hS1
  refine ⟨ms, hms.1, hms.2.1, fun z hz => hms.2.2.1 z fun hc => hz (by
    obtain ⟨a, b, ha, -, rfl⟩ := exists_of_mem_closedRect hc
    exact ⟨a, ha, rfl⟩), fun Y => ?_⟩
  have hbox : ∀ q ∈ ([()] : List Unit),
      Edge_SqBox (i0 * (e / 2)) (j0 * (e / 2)) (2 ^ n * (e / 2)) :=
    fun _ _ => ⟨hS0, hx0, hx1, hy0, hy1⟩
  have hPI := Edge_permute_image [()] (fun _ => i0 * (e / 2)) (fun _ => j0 * (e / 2))
    (2 ^ n * (e / 2)) n
    (fun _ => Edge_mirrorSwap n (Cg - 2 * i0) (fun a c => P (i0 + a) (j0 + c)) hsym)
    (fun _ => ms) hbox (List.pairwise_singleton _ _) (fun _ _ μ hμ => (hms.1 μ hμ).1)
    (fun _ _ => hms.2.2.2) Y
  have eL : ([()] : List Unit).flatMap (fun _ => ms) = ms := by simp
  rw [eL] at hPI
  filter_upwards [hPI] with w h1
  intro i j hi hj hw
  have hti : (i : ℝ) * (e / 2) + e / 2 ≤ 1 := by
    have := hNr (i + 1) (Nat.succ_le_of_lt hi); push_cast at this; linarith
  have htj : (j : ℝ) * (e / 2) + e / 2 ≤ 1 := by
    have := hNr (j + 1) (Nat.succ_le_of_lt hj); push_cast at this; linarith
  obtain ⟨⟨a1, a2⟩, b1, b2⟩ := (Edge_mem_rect_box (mul_nonneg (Nat.cast_nonneg _) hs.le) hti
    (mul_nonneg (Nat.cast_nonneg _) hs.le) htj w).1 hw
  by_cases hsq : w ∈ rect (i0 * (e / 2)) (j0 * (e / 2)) (2 ^ n * (e / 2)) (2 ^ n * (e / 2))
  · obtain ⟨⟨c1, c2⟩, d1, d2⟩ := (Edge_mem_rect_box hx0 hx1 hy0 hy1 w).1 hsq
    obtain ⟨hi0', hi1'⟩ := Edge_idx (a := i) (lo := i0) (hi := i0 + 2 ^ n) hs a1 a2 c1 (by
      rw [show (((i0 + 2 ^ n : ℕ) : ℝ)) * (e / 2) = i0 * (e / 2) + 2 ^ n * (e / 2) by
        push_cast; ring]; exact c2)
    obtain ⟨hj0', hj1'⟩ := Edge_idx (a := j) (lo := j0) (hi := j0 + 2 ^ n) hs b1 b2 d1 (by
      rw [show (((j0 + 2 ^ n : ℕ) : ℝ)) * (e / 2) = j0 * (e / 2) + 2 ^ n * (e / 2) by
        push_cast; ring]; exact d2)
    have hκ1 : i - i0 < 2 ^ n := by omega
    have hκ2 : j - j0 < 2 ^ n := by omega
    have ex : (i0 : ℝ) * (e / 2) + ((i - i0 : ℕ) : ℝ) * (e / 2) = i * (e / 2) := by
      rw [Nat.cast_sub hi0']; ring
    have ey : (j0 : ℝ) * (e / 2) + ((j - j0 : ℕ) : ℝ) * (e / 2) = j * (e / 2) := by
      rw [Nat.cast_sub hj0']; ring
    have hwt : w ∈ tile (i0 * (e / 2)) (j0 * (e / 2)) (2 ^ n * (e / 2)) n
        ((⟨i - i0, hκ1⟩ : Fin (2 ^ n)), (⟨j - j0, hκ2⟩ : Fin (2 ^ n))) := by
      show w ∈ rect (i0 * (e / 2) + ((i - i0 : ℕ) : ℝ) * (2 ^ n * (e / 2) / 2 ^ n))
        (j0 * (e / 2) + ((j - j0 : ℕ) : ℝ) * (2 ^ n * (e / 2) / 2 ^ n))
        (2 ^ n * (e / 2) / 2 ^ n) (2 ^ n * (e / 2) / 2 ^ n)
      rw [hSu, ex, ey]; exact hw
    have h2 := h1.2 () (List.mem_singleton_self _) _ hwt
    simp only [Edge_mirrorSwap_symm] at h2
    rw [h2]
    by_cases hp : P i j
    · have hsel : P (i0 + (i - i0)) (j0 + (j - j0)) := by
        rw [show i0 + (i - i0) = i by omega, show j0 + (j - j0) = j by omega]; exact hp
      obtain ⟨-, hCi, ⟨hCi0, -, -, -⟩, -⟩ := hP i j hp
      have hc : ((Cg - 2 * i0 - (i - i0) : ℕ) : ℝ) = (Cg : ℝ) - i - i0 := by
        have k : Cg - 2 * i0 - (i - i0) + i + i0 = Cg := by omega
        have := congrArg (fun x : ℕ => (x : ℝ)) k
        push_cast at this; linarith
      obtain ⟨hv1, hv2⟩ := Edge_mirrorSwap_sel (hsym := hsym)
        (κ := ((⟨i - i0, hκ1⟩ : Fin (2 ^ n)), (⟨j - j0, hκ2⟩ : Fin (2 ^ n)))) hsel
      rw [Edge_tileOff_row hv2, hv1, Edge_mOff_pos hp, hSu]
      have e2 : (((Cg - 2 * i0 - (i - i0) : ℕ) : ℝ) - ((i - i0 : ℕ) : ℝ)) * (e / 2) =
          ((Cg : ℝ) - 2 * (i : ℝ)) * (e / 2) := by
        rw [hc, Nat.cast_sub hi0']; ring
      rw [show (((Cg - 2 * i0 - ((⟨i - i0, hκ1⟩ : Fin (2 ^ n)) : ℕ) : ℕ) : ℝ) -
          (((⟨i - i0, hκ1⟩ : Fin (2 ^ n)) : ℕ) : ℝ)) * (e / 2) =
          ((Cg : ℝ) - 2 * (i : ℝ)) * (e / 2) from e2]
    · have hnsel : ¬ P (i0 + (i - i0)) (j0 + (j - j0)) := by
        rw [show i0 + (i - i0) = i by omega, show j0 + (j - j0) = j by omega]; exact hp
      rw [Edge_mirrorSwap_nsel (hsym := hsym)
        (κ := ((⟨i - i0, hκ1⟩ : Fin (2 ^ n)), (⟨j - j0, hκ2⟩ : Fin (2 ^ n)))) hnsel,
        Edge_tileOff_refl, Edge_mOff_neg hp]
  · have hnp : ¬ P i j := fun hp => by
      obtain ⟨⟨k1, k2, k3, k4⟩, -⟩ := hP i j hp
      have k1' : (i0 : ℝ) * (e / 2) ≤ i * (e / 2) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast k1) hs.le
      have k3' : (j0 : ℝ) * (e / 2) ≤ j * (e / 2) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast k3) hs.le
      have k2' : ((i + 1 : ℕ) : ℝ) * (e / 2) ≤ ((i0 + 2 ^ n : ℕ) : ℝ) * (e / 2) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast k2) hs.le
      have k4' : ((j + 1 : ℕ) : ℝ) * (e / 2) ≤ ((j0 + 2 ^ n : ℕ) : ℝ) * (e / 2) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast k4) hs.le
      push_cast at k2' k4'
      apply hsq
      rw [show w = pt (rep w.1) (rep w.2) by simp [pt, coe_rep]]
      exact pt_mem_rect (by linarith) (by linarith) (by linarith) (by linarith)
    rw [h1.1 (fun _ _ => hsq), Edge_mOff_neg hnp, add_zero]

/-- **The exchanges of tex 298 in a list of squares (tex 300).** The pairs `P`, closed under the
mirror `i ↦ C_g − i`, each lie in some square of the list `Q` (square `(i₀, j₀, n)`: `2^n × 2^n`
tiles of side `e/2` from the tile `(i₀, j₀)`). Then one sequence of half turns, of cost at most the
sum of `C n² (2^n e/2)²` over `Q`, exchanges them. It fixes every point outside the columns of the
squares. A.e. on every tile `(i, j)` the image is the set translated by `Edge_mOff e C_g P i j`. -/
theorem Edge_ex_list (h22a : lemma_2_2_a_statement) : ∃ C > (0 : ℝ), ∀ (e : ℝ) (Cg N : ℕ),
    0 < e → (N : ℝ) * (e / 2) = 1 → ∀ (Q : List (ℕ × ℕ × ℕ)) (P : ℕ → ℕ → Prop),
    (∀ q ∈ Q, 1 ≤ q.2.2 ∧ q.1 + 2 ^ q.2.2 ≤ N ∧ q.2.1 + 2 ^ q.2.2 ≤ N) →
    (∀ i j, P i j → i ≤ Cg ∧ P (Cg - i) j) →
    (∀ i j, P i j → ∃ q ∈ Q, Edge_inSq q.1 q.2.1 q.2.2 i j ∧ Edge_inSq q.1 q.2.1 q.2.2 (Cg - i) j) →
    ∃ ms : List Move, (∀ μ ∈ ms, μ.IsHalf ∧ μ.Valid) ∧
      totalCost ms ≤ (Q.map fun q => C * (q.2.2 : ℝ) ^ 2 * ((2 : ℝ) ^ q.2.2 * (e / 2)) ^ 2).sum ∧
      (∀ z, (∀ q ∈ Q, z ∉ column (q.1 * (e / 2)) (q.1 * (e / 2) + 2 ^ q.2.2 * (e / 2))) →
        compose ms z = z) ∧
      ∀ Y : Set TwoTorus, ∀ᵐ w, ∀ i j, i < N → j < N → w ∈ Edge_tile e i j →
        (w ∈ compose ms '' Y ↔ w + Edge_mOff e Cg P i j ∈ Y) := by
  obtain ⟨C, hC, hone⟩ := Edge_ex_one h22a
  refine ⟨C, hC, fun e Cg N he hN Q => ?_⟩
  induction Q with
  | nil =>
    intro P _ _ hcov
    refine ⟨[], by simp, by simp [totalCost], fun z _ => rfl, fun Y => ?_⟩
    refine Filter.Eventually.of_forall fun w i j _ _ _ => ?_
    have hnp : ¬ P i j := fun hp => by
      obtain ⟨q, hq, -⟩ := hcov i j hp; simp at hq
    rw [Edge_mOff_neg hnp, add_zero]
    show w ∈ id '' Y ↔ w ∈ Y
    rw [Set.image_id]
  | cons q Q ih =>
    intro P hQ hsym hcov
    obtain ⟨i0, j0, n⟩ := q
    have hq : 1 ≤ n ∧ i0 + 2 ^ n ≤ N ∧ j0 + 2 ^ n ≤ N := hQ _ List.mem_cons_self
    obtain ⟨ms1, v1, c1, f1, a1⟩ := hone e Cg N i0 j0 n (Edge_pIn P Cg i0 j0 n) he hN hq.1
      hq.2.1 hq.2.2 (fun i j ⟨hp, hs1, hs2⟩ => by
        have hs := hsym i j hp
        refine ⟨hs1, hs.1, hs2, hs.2, hs2, ?_⟩
        rw [Nat.sub_sub_self hs.1]; exact hs1)
    obtain ⟨ms2, v2, c2, f2, a2⟩ := ih (Edge_pOut P Cg i0 j0 n)
      (fun q hq' => hQ q (List.mem_cons_of_mem _ hq'))
      (fun i j ⟨hp, hn'⟩ => by
        have hs := hsym i j hp
        refine ⟨hs.1, hs.2, fun ⟨k1, k2⟩ => hn' ⟨?_, k1⟩⟩
        rw [Nat.sub_sub_self hs.1] at k2; exact k2)
      (fun i j ⟨hp, hn'⟩ => by
        obtain ⟨q', hq', hin⟩ := hcov i j hp
        rcases List.mem_cons.1 hq' with rfl | hq''
        · exact absurd hin hn'
        · exact ⟨q', hq'', hin⟩)
    refine ⟨ms1 ++ ms2, fun μ hμ => ?_, ?_, fun z hz => ?_, fun Y => ?_⟩
    · rcases List.mem_append.1 hμ with h | h
      · exact v1 μ h
      · exact v2 μ h
    · have e1 : totalCost (ms1 ++ ms2) = totalCost ms1 + totalCost ms2 := by
        simp only [totalCost, List.map_append, List.sum_append]
      rw [e1, List.map_cons, List.sum_cons]
      exact add_le_add c1 c2
    · rw [compose_append, f1 z (hz _ List.mem_cons_self)]
      exact f2 z fun q hq' => hz q (List.mem_cons_of_mem _ hq')
    · have b1 := a1 Y
      have b2 := a2 (compose ms1 '' Y)
      have b3 := ae_all_iff.2 fun i : ℕ => ae_all_iff.2 fun j : ℕ =>
        Edge_ae_add (Edge_mOff e Cg (Edge_pOut P Cg i0 j0 n) i j) b1
      have eimg : compose (ms1 ++ ms2) '' Y = compose ms2 '' (compose ms1 '' Y) := by
        rw [← Set.image_comp]; congr 1; funext z; rw [compose_append]; rfl
      rw [eimg]
      filter_upwards [b1, b2, b3] with w k1 k2 k3
      intro i j hi hj hw
      rw [k2 i j hi hj hw]
      by_cases hr : Edge_pOut P Cg i0 j0 n i j
      · have hs := hsym i j hr.1
        have hr' : ¬ Edge_pIn P Cg i0 j0 n (Cg - i) j := fun ⟨_, k, k'⟩ =>
          hr.2 ⟨by rw [Nat.sub_sub_self hs.1] at k'; exact k', k⟩
        have hci : Cg - i < N := by
          obtain ⟨q', hq', -, -, k6, -, -⟩ := hcov i j hr.1
          have := (hQ q' hq').2.1
          omega
        have k4 := k3 i j
        rw [Edge_mOff_pos hr] at k4
        have k5 := k4 (Cg - i) j hci hj (Edge_tile_mirror_mem hs.1 hw)
        rw [Edge_mOff_neg hr', add_zero] at k5
        rw [Edge_mOff_pos hr, Edge_mOff_pos hr.1, k5]
      · rw [Edge_mOff_neg hr, add_zero, k1 i j hi hj hw]
        by_cases hq' : Edge_pIn P Cg i0 j0 n i j
        · rw [Edge_mOff_pos hq', Edge_mOff_pos hq'.1]
        · have hnp : ¬ P i j := fun hp => by
            by_cases hin : Edge_inSq i0 j0 n i j ∧ Edge_inSq i0 j0 n (Cg - i) j
            · exact hq' ⟨hp, hin⟩
            · exact hr ⟨hp, hin⟩
          rw [Edge_mOff_neg hq', Edge_mOff_neg hnp]

end TwoThirds
