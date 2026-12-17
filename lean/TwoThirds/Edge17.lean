import TwoThirds.Edge16
import TwoThirds.EdgeCallGrid

/-! # Lemma 3.1, Step 2: the round for `a = 2^(i+1)` in the layout of the core (tex 282-288).

The core is `[κ, κ + w]`, its arms `[κ - w, κ]` and `[κ + w, κ + 2w]`. For `a = 2^(i+1)`, with
`b = b_a = 2aδ`, `p = p_a`, `D = D_a`, the supply is `[κ + w - b, κ + w - b/2]` (width `aδ`), cut
into the halving parts `[κ + w - b/2 - b/2^(j+1), κ + w - b/2 - b/2^(j+2)]`, `j < L = 11 + k`, and
the rest `[κ + w - b/2 - b/2^(L+1), κ + w - b/2]`; the new column is `[κ + w - 2b, κ + w - b]`, the
supply of the next value of `a` (tex 282: "these columns fill the core from right to left"). -/

noncomputable section

open Set MeasureTheory
open scoped symmDiff

namespace TwoThirds

open Superexponential (TwoTorus stripes column)

/-! ## Helpers -/

theorem Edge_column_sub {α β α' β' : ℝ} (h1 : α' ≤ α) (h2 : β ≤ β') :
    column α β ⊆ column α' β' := by
  intro z hz
  obtain ⟨s, ⟨hs1, hs2⟩, e⟩ := hz
  exact ⟨s, ⟨by linarith, by linarith⟩, e⟩

theorem Edge_column_cat {X Z : Set TwoTorus} {α β γ : ℝ} (h1 : AgreeOn X Z (column α β))
    (h2 : AgreeOn X Z (column β γ)) : AgreeOn X Z (column α γ) := by
  refine measure_mono_null (fun z hz => ?_) (measure_union_null h1 h2)
  obtain ⟨hz, hzc⟩ := hz
  obtain ⟨s, ⟨hs1, hs2⟩, e⟩ := hzc
  rcases le_total s β with h | h
  · exact Or.inl ⟨hz, s, ⟨hs1, h⟩, e⟩
  · exact Or.inr ⟨hz, s, ⟨h, hs2⟩, e⟩

theorem Edge_column_chain {X Z : Set TwoTorus} (x : ℕ → ℝ) :
    ∀ n : ℕ, 1 ≤ n → (∀ j < n, AgreeOn X Z (column (x j) (x (j + 1)))) →
      AgreeOn X Z (column (x 0) (x n))
  | 0, h, _ => absurd h (by norm_num)
  | 1, _, h => h 0 (by norm_num)
  | n + 2, _, h => Edge_column_cat (Edge_column_chain x (n + 1) (by omega)
      fun j hj => h j (by omega)) (h (n + 1) (by omega))

theorem Edge_div_pow_mono {b : ℝ} (hb : 0 ≤ b) {n n' : ℕ} (h : n ≤ n') :
    b / 2 ^ n' ≤ b / 2 ^ n :=
  div_le_div_of_nonneg_left hb (by positivity) (pow_le_pow_right₀ (by norm_num) h)

/-- The widths of the parts of the supply add up to `b/2` (tex 288). -/
theorem Edge_geom_half (b : ℝ) : ∀ L : ℕ,
    ∑ j ∈ Finset.range L, b / 2 ^ (j + 1 + 1) + b / 2 ^ (L + 1) = b / 2
  | 0 => by simp
  | L + 1 => by
    rw [Finset.sum_range_succ, ← Edge_geom_half b L, pow_succ (2 : ℝ) (L + 1)]
    ring

/-- One term of the cost of the halvings (tex 288, 300). -/
theorem Edge_halv_term (W p b : ℝ) (L j : ℕ) (hj : j < L) (hW : 0 ≤ W) (hpb : p = 2 ^ L * b)
    (hbW : b ≤ W) : 20 * ((2 : ℝ) * 2 ^ j) * (3 * W + p / 2 ^ j) / 2 ^ L ≤ 160 * W := by
  have h2j : (2 : ℝ) ^ j ≤ 2 ^ L := pow_le_pow_right₀ (by norm_num) hj.le
  have e1 : (2 : ℝ) ^ j * (p / 2 ^ j) = p := by field_simp
  have e2 : 20 * ((2 : ℝ) * 2 ^ j) * (3 * W + p / 2 ^ j) =
      120 * (W * 2 ^ j) + 40 * (2 ^ j * (p / 2 ^ j)) := by ring
  have h3 : W * 2 ^ j ≤ W * 2 ^ L := mul_le_mul_of_nonneg_left h2j hW
  have h4 : p ≤ 2 ^ L * W := by rw [hpb]; exact mul_le_mul_of_nonneg_left hbW (by positivity)
  rw [div_le_iff₀ (by positivity), e2, e1]
  linarith

/-! ## The round -/

/-- The round for `a = 2^(i+1)` (tex 288) at the core `[κ, κ + w]`, `k = i + g + 1`. The scales
are given by their relations: `w 2^(t+3k+24) = 1`, `b 2^g = 2w` (`b = 2aδ`), `p = 2^(11+k) b`,
`p = 2^i p_2` (`r = p_2`), `D = 2^(11+k) p`, `e 2^(i+146+5k) = b`. It uses the reserved squares
`[κ - w - 2p + r, κ - w - p + r] × [qD, qD + p]` and the supply `[κ + w - b, κ + w - b/2]`; it makes
the column `[κ + w - 2b, κ + w - b]` prepared, finishes the supply, keeps every column right of the
supply in the core and the right arm, fixes every point left of the reserved column, and moves every
point right of `κ + 2w + p` down by `D`. Its cost is `O(Λ² w)`. -/
theorem Edge_round (hS : SlideAeBij) (h21 : lemma_2_1_statement) (h23 : lemma_2_3_statement)
    (h22a : lemma_2_2_a_statement) : ∃ C > (0 : ℝ), ∀ (k J t : ℕ), t ≤ J + Par.Q k →
    ∀ (i g : ℕ), k = i + g + 1 → 1 ≤ g → ∀ (W b p r D κ : ℝ), 0 < W →
    W * 2 ^ (t + 3 * k + 24) = 1 → b * 2 ^ g = 2 * W → p = 2 ^ (11 + k) * b → p = 2 ^ i * r →
    D = 2 ^ (11 + k) * p → Par.e k t * 2 ^ (i + 146 + 5 * k) = b →
    W + 2 * p ≤ κ → κ + 2 * W + p ≤ 1 →
    ∃ ss : List Step, (∀ μ, Step.move μ ∈ ss → μ.Valid) ∧
      (∀ S, Step.call S ∈ ss → IsInput k (t + Par.Q k) S) ∧
      (ss.map Step.cost).sum ≤ C * ((k : ℝ) + 12) ^ 2 * W ∧
      (ss.map (Step.width k (t + Par.Q k))).sum = b / 2 ∧
      (∀ S, Step.call S ∈ ss → Edge_onGrid (Par.e k t / 2) (κ + W) → Edge_alignedCall k t S) ∧
      ∃ ops : List EdgeAction,
      (∀ (s : ℝ) (r r' : ℕ), s = (r : ℝ) * D → s = (r' : ℝ) * (2 * W) →
        ∀ op ∈ ops, op.ColorSafe k t s univ) ∧
      (∀ (ng : ℕ) (E : Set TwoTorus), (ng : ℝ) * (Par.e k t / 2) = 1 →
        column (κ - W - 2 * p + r) (κ + 2 * W + p) ⊆ E →
        Edge_onGrid (Par.e k t / 2) (κ + W) → Edge_onGrid (Par.e k t / 2) W →
        Edge_onGrid (Par.e k t / 2) r → ∀ op ∈ ops, op.GridSafe k t E) ∧
      ((ops.map (EdgeAction.width k t)).sum = b / 2) ∧
      (b ≤ W / 2 → ∀ op ∈ ops, op.ArmSafe k t (κ - W) κ (κ + W) (κ + 2 * W)) ∧
      ∀ R : Input → Set TwoTorus → List Move, IsRefine k J (t + Par.Q k) R → ∀ Y : Set TwoTorus,
      (∀ q : ℕ, q < 2 ^ (t + k + g + 1) →
        AgreeOn Y (stripes (Par.e k t)) (rect (κ - W - 2 * p + r) (q * D) p p)) →
      AgreeOn Y (stripes (Par.e k t)) (column (κ + W - b) (κ + W - b / 2)) →
      (∀ μ ∈ run R ss Y, μ.Valid) ∧
      Edge_trace_matches k J t ops Y (compose (run R ss Y) '' Y) ∧
      AgreeOn (compose (run R ss Y) '' Y) (stripes (Par.e k t)) (column (κ + W - 2 * b) (κ + W - b)) ∧
      AgreeOn (compose (run R ss Y) '' Y) (Par.F k J) (column (κ + W - b) (κ + W - b / 2)) ∧
      (∀ (α β : ℝ) (Z : Set TwoTorus), κ + W - b / 2 ≤ α → β ≤ κ + 2 * W →
        (∀ (n : ℕ) (z : TwoTorus), up (Par.V k * (Par.e k t * n) / 2) z ∈ Z ↔ z ∈ Z) →
        AgreeOn Y Z (column α β) → AgreeOn (compose (run R ss Y) '' Y) Z (column α β)) ∧
      (∀ z : TwoTorus, 0 < rep z.1 → rep z.1 < κ - W - 2 * p + r → compose (run R ss Y) z = z) ∧
      (∀ z : TwoTorus, κ + 2 * W + p < rep z.1 → compose (run R ss Y) z = down D z) ∧
      AgreeOn (compose (run R ss Y) '' Y) Y {z | 0 < rep z.1 ∧ rep z.1 < κ - W ∧
        z ∉ Edge_band (κ - W - 2 * p + r) (2 * p) D (2 ^ (t + k + g + 1)) ∧
        (∀ j < 11 + k, z ∉ Edge_errL (κ - W) p p (2 ^ (11 + k)) (2 ^ (t + k + g + 1)) j) ∧
        z ∉ column (κ - W - b) (κ - W)} ∧
      AgreeOn (compose (run R ss Y) '' Y) {z | up D z ∈ Y}
        {z | κ + 2 * W < rep z.1 ∧ ∀ j < 11 + k,
          up p z ∉ Edge_errR (κ + 2 * W) p p (2 ^ (11 + k)) (2 ^ (t + k + g + 1)) j (11 + k)} := by
  obtain ⟨C0, hC0, hA⟩ := Edge_a_round hS h21 h23 h22a
  refine ⟨7 * C0 + 600, by linarith, fun k J t ht i g hk hg W b p r D κ hW0 hW1 hb hpb hr hD he
    hκ0 hκ1 => ?_⟩
  -- arithmetic
  have hk2 : 2 ≤ k := by omega
  have h2g : (2 : ℕ) ≤ 2 ^ g :=
    calc (2 : ℕ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) hg
  have h2gr : (2 : ℝ) ≤ 2 ^ g := by exact_mod_cast h2g
  have hb' : b = 2 * W / 2 ^ g := eq_div_of_mul_eq (by positivity) hb
  have hb0 : 0 < b := by rw [hb']; exact div_pos (by linarith) (by positivity)
  have hbW : b ≤ W := by have := mul_le_mul_of_nonneg_left h2gr hb0.le; linarith
  have hgb : (2 : ℝ) ^ g * b = 2 * W := by rw [mul_comm]; exact hb
  have hp0 : 0 < p := by rw [hpb]; exact mul_pos (by positivity) hb0
  have hpL : p / 2 ^ (11 + k) = b := by rw [hpb]; field_simp
  have hr' : r = p / 2 ^ i := eq_div_of_mul_eq (by positivity) (by rw [hr]; ring)
  have hr0 : 0 < r := by rw [hr']; exact div_pos hp0 (by positivity)
  have hrp : r ≤ p := by rw [hr]; exact le_mul_of_one_le_left hr0.le (one_le_pow₀ (by norm_num))
  have hV : Par.V k = 2 ^ (24 + 2 * k) := by rw [Edge_V_eq, Edge_m_eq]; ring
  have hq : ∀ n : ℕ, 0 ≤ b / 2 ^ n := fun n => div_nonneg hb0.le (by positivity)
  have hdouble : ∀ j : ℕ, b / 2 ^ (j + 1) = 2 * (b / 2 ^ (j + 1 + 1)) := fun j => by
    rw [pow_succ (2 : ℝ) (j + 1)]; ring
  have hhalf : ∀ j : ℕ, b / 2 ^ (j + 1) ≤ b / 2 := fun j => by
    have := Edge_div_pow_mono hb0.le (show 1 ≤ j + 1 by omega); rwa [pow_one] at this
  have hens : ∀ j < 11 + k,
      Par.e k t * ((2 ^ (i + 144 + 5 * k - j) : ℕ) : ℝ) = b / 2 ^ (j + 1 + 1) := by
    intro j hj
    have hX : (2 : ℝ) ^ (i + 144 + 5 * k - j) * 2 ^ j = 2 ^ (i + 144 + 5 * k) := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [eq_div_iff (by positivity)]
    push_cast
    linear_combination (4 * Par.e k t) * hX + he
  have henr' : Par.e k t * ((2 ^ (i + 134 + 4 * k) : ℕ) : ℝ) * 2 ^ (11 + k + 1) = b := by
    push_cast; linear_combination he
  have henr : Par.e k t * ((2 ^ (i + 134 + 4 * k) : ℕ) : ℝ) = b / 2 ^ (11 + k + 1) := by
    rw [eq_div_iff (by positivity)]; exact henr'
  have hrest : b / 2 ^ (11 + k + 1) ≤ b / 2 := by
    have := Edge_div_pow_mono hb0.le (show 1 ≤ 11 + k + 1 by omega); rwa [pow_one] at this
  have hmono : ∀ i' j, i' < j → j < 11 + k →
      κ + W - b / 2 - b / 2 ^ (i' + 1) + Par.e k t * ((2 ^ (i + 144 + 5 * k - i') : ℕ) : ℝ) ≤
        κ + W - b / 2 - b / 2 ^ (j + 1) := by
    intro i' j hij hj
    rw [hens i' (by omega)]
    have h1 := hdouble i'
    have h2 : b / 2 ^ (j + 1) ≤ b / 2 ^ (i' + 1 + 1) := Edge_div_pow_mono hb0.le (by omega)
    linarith
  have a6 : ((2 ^ (t + k + g + 1) : ℕ) : ℝ) * (2 ^ (11 + k) * p) = 1 := by
    rw [hpb]; push_cast; linear_combination (2 : ℝ) ^ (t + 3 * k + 23) * hb + hW1
  have a16 : Par.V k * (Par.e k t * ((2 ^ (i + 134 + 4 * k) : ℕ) : ℝ)) / 2 = p := by
    rw [hV, hpb]; linear_combination (2 : ℝ) ^ (11 + k) * henr'
  have a28 : ((2 ^ (t + 3 * k + 23) : ℕ) : ℝ) * (2 ^ g * b) = 1 := by
    push_cast; linear_combination (2 : ℝ) ^ (t + 3 * k + 23) * hb + hW1
  have hwsum : ∑ j ∈ Finset.range (11 + k), Par.e k t * ((2 ^ (i + 144 + 5 * k - j) : ℕ) : ℝ) +
      Par.e k t * ((2 ^ (i + 134 + 4 * k) : ℕ) : ℝ) = b / 2 := by
    rw [Finset.sum_congr rfl (fun j hj => hens j (Finset.mem_range.1 hj)), henr]
    exact Edge_geom_half b (11 + k)
  -- the round of `Edge_a_round`
  obtain ⟨ss, hv, hin, hcost, hwid, hCalls, ops, hSafe, hGrid, hWidthOps, hArm, hR⟩ := hA k J t hk2 ht (11 + k) (i + 1) (2 ^ i)
    (2 ^ (t + k + g + 1)) r p (κ - W) (κ + 2 * W)
    (fun j => κ + W - b / 2 - b / 2 ^ (j + 1)) (fun j => 2 ^ (i + 144 + 5 * k - j))
    (κ + W - b / 2 - b / 2 ^ (11 + k + 1)) (2 ^ (i + 134 + 4 * k)) g 1 (2 ^ g - 1)
    (2 ^ (t + 3 * k + 23)) b (κ + W - 2 * b) (κ + 2 * W + p)
    (by omega) (by omega) hr0 (by ring) (by push_cast; exact hr) a6
    (by linarith) (by linarith) (by linarith) (by linarith)
    (fun j hj => ⟨Nat.one_le_two_pow, by linarith [hhalf j], by
      rw [hens j hj]; linarith [hdouble j, hq (j + 1 + 1)], by rw [hens j hj, hV, hpb]; ring⟩)
    (fun i' hi' j hj hne => (lt_or_gt_of_ne hne).elim (fun h => Or.inl (hmono i' j h hj))
      (fun h => Or.inr (hmono j i' h hi')))
    Nat.one_le_two_pow (by linarith) (by rw [henr]; linarith) a16
    (fun j hj => Or.inr (by
      rw [hens j hj]
      have := Edge_div_pow_mono hb0.le (show j + 1 + 1 ≤ 11 + k + 1 by omega)
      linarith [hdouble j]))
    (by linarith) (by rw [hpL]; linarith) (fun j _ => Or.inl (by rw [hpL]; linarith [hhalf j]))
    hg hb0 (by omega) (by omega) (by rw [Nat.cast_one, one_mul, hpL])
    (by rw [Nat.cast_sub (by omega : 1 ≤ 2 ^ g), hpL]; push_cast; linear_combination hb)
    (by rw [hpL, hgb]; linarith) a28 (by linarith) (by rw [hpL, hgb]; linarith) (by linarith)
  refine ⟨ss, hv, hin, ?_, by rw [hwid, hwsum], ?_, ops, ?_, ?_, hWidthOps.trans hwsum, ?_, fun R hRf Y hYs hYsup => ?_⟩
  · -- the cost
    have hT1 : ((2 ^ (t + k + g + 1) : ℕ) : ℝ) * (((i + 1 : ℕ) : ℝ) ^ 2 * (2 * p) ^ 2) =
        4 * (((i + 1 : ℕ) : ℝ) ^ 2 * b) := by
      linear_combination (4 * ((i + 1 : ℕ) : ℝ) ^ 2 * ((2 ^ (t + k + g + 1) : ℕ) : ℝ) * p) * hpb +
        (4 * ((i + 1 : ℕ) : ℝ) ^ 2 * b) * a6
    have hT2 : ((2 ^ (t + 3 * k + 23) : ℕ) : ℝ) * ((g : ℝ) ^ 2 * (2 ^ g * b) ^ 2) =
        2 * ((g : ℝ) ^ 2 * W) := by
      linear_combination ((g : ℝ) ^ 2 * (2 ^ g * b)) * a28 + (g : ℝ) ^ 2 * hb
    have hT3 : ∑ j ∈ Finset.range (11 + k),
        20 * ((2 : ℝ) * 2 ^ j) * (κ + 2 * W - (κ - W) + p / 2 ^ j) / 2 ^ (11 + k) ≤
        ((11 + k : ℕ) : ℝ) * (160 * W) := by
      calc _ ≤ ∑ j ∈ Finset.range (11 + k), 160 * W := Finset.sum_le_sum fun j hj => by
            rw [show κ + 2 * W - (κ - W) = 3 * W by ring]
            exact Edge_halv_term W p b (11 + k) j (Finset.mem_range.1 hj) hW0.le hpb hbW
        _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hT1, hT2, hwsum] at hcost
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hK1 : (1 : ℝ) ≤ (k : ℝ) + 12 := by linarith
    have hKsq : (k : ℝ) + 12 ≤ ((k : ℝ) + 12) ^ 2 := le_self_pow₀ hK1 (by norm_num)
    have hn1 : ((i + 1 : ℕ) : ℝ) ≤ (k : ℝ) + 12 := by
      have : ((i + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast (by omega : i + 1 ≤ k)
      linarith
    have hgK : (g : ℝ) ≤ (k : ℝ) + 12 := by
      have : (g : ℝ) ≤ k := by exact_mod_cast (by omega : g ≤ k)
      linarith
    have hX1 : ((i + 1 : ℕ) : ℝ) ^ 2 * b ≤ ((k : ℝ) + 12) ^ 2 * W :=
      mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hn1 2) hbW hb0.le (sq_nonneg _)
    have hX2 : (g : ℝ) ^ 2 * W ≤ ((k : ℝ) + 12) ^ 2 * W :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hgK 2) hW0.le
    have hX3 : ((11 + k : ℕ) : ℝ) * W ≤ ((k : ℝ) + 12) ^ 2 * W :=
      mul_le_mul_of_nonneg_right (by push_cast; linarith) hW0.le
    have hX4 : ((k : ℝ) + 1) * (b / 2) ≤ ((k : ℝ) + 12) ^ 2 * W :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (sq_nonneg _)
    have hQ : 0 ≤ ((k : ℝ) + 12) ^ 2 * W := mul_nonneg (sq_nonneg _) hW0.le
    have hY1 := mul_le_mul_of_nonneg_left (show 4 * (((i + 1 : ℕ) : ℝ) ^ 2 * b) +
      2 * ((g : ℝ) ^ 2 * W) ≤ 6 * (((k : ℝ) + 12) ^ 2 * W) by linarith) hC0.le
    have hY2 := mul_le_mul_of_nonneg_left hX4 hC0.le
    have hY3 := mul_le_mul_of_nonneg_left hQ hC0.le
    linarith
  · intro S hS hbase
    have hhalfGrid : Edge_onGrid (Par.e k t / 2) (b / 2) := by
      have h0 := hens 0 (by omega)
      have htwo : b / 2 = 2 * (Par.e k t * ((2 ^ (i + 144 + 5 * k - 0) : ℕ) : ℝ)) := by
        rw [h0]
        norm_num <;> ring
      rw [htwo]
      exact Edge_onGrid_twice_e _ _
    have hleft := Edge_onGrid_sub hbase hhalfGrid
    rcases hCalls S hS with ⟨j, hj, nc, rfl, hwidth⟩ | ⟨nc, rfl, hwidth⟩
    · have hy : Edge_onGrid (Par.e k t / 2) (b / 2 ^ (j + 1)) := by
        rw [hdouble, ← hens j hj]
        exact Edge_onGrid_twice_e _ _
      exact Edge_bare_call_grid (Edge_onGrid_sub hleft hy) Nat.one_le_two_pow hwidth
    · have hy : Edge_onGrid (Par.e k t / 2) (b / 2 ^ (11 + k + 1)) := by
        rw [← henr]
        exact Edge_onGrid_e _ _
      exact Edge_bare_call_grid (Edge_onGrid_sub hleft hy) Nat.one_le_two_pow hwidth
  · intro s r r' hs hs' op hop
    exact hSafe s r r' (by rwa [← hD]) (by rwa [hgb]) op hop
  · intro ng E hNG hE hκ hW hr op hop
    have hbG : Edge_onGrid (Par.e k t / 2) b := by
      have he' : (2 ^ (i + 146 + 5 * k) : ℕ) * Par.e k t = b := by
        push_cast
        rwa [mul_comm]
      rw [← he', mul_comm]
      exact Edge_onGrid_e _ _
    have hb2 : Edge_onGrid (Par.e k t / 2) (b / 2) := by
      have eq : b / 2 = 2 * (Par.e k t * ((2 ^ (i + 144 + 5 * k - 0) : ℕ) : ℝ)) := by
        rw [hens 0 (by omega)]
        norm_num <;> ring
      rw [eq]
      exact Edge_onGrid_twice_e _ _
    have hL : Edge_onGrid (Par.e k t / 2) (κ - W) := by
      convert Edge_onGrid_sub hκ (Edge_onGrid_add hW hW) using 1 <;> ring
    have hR : Edge_onGrid (Par.e k t / 2) (κ + 2 * W) := by
      convert Edge_onGrid_add hκ hW using 1 <;> ring
    apply hGrid ng E hNG hE hL hR hr hbG (by rw [hpL]; exact hbG) _ _ op hop
    · rw [← henr]
      exact Edge_onGrid_sub (Edge_onGrid_sub hκ hb2) (Edge_onGrid_e _ _)
    · intro j hj
      rw [hdouble, ← hens j hj]
      exact Edge_onGrid_sub (Edge_onGrid_sub hκ hb2) (Edge_onGrid_twice_e _ _)
  · intro hbHalf op hop
    apply hArm κ (κ + W) (by linarith) (by linarith) _ _ _ _ _ op hop
    · linarith
    · rw [hpL]; linarith
    · linarith
    · rw [henr]; linarith
    · intro j hj
      rw [hens j hj]
      exact ⟨by linarith [hhalf j], by linarith [hdouble j, hq (j + 1 + 1)]⟩
  obtain ⟨hV1, hTrace, hP1, hF1, hF2, hK1, hL1, hR1, hEL1, hER1⟩ := hR R hRf Y
    (fun q hq => by rw [← hD]; exact hYs q hq)
    (fun j hj => Edge_agree_mono hYsup (Edge_column_sub (by linarith [hhalf j])
      (by rw [hens j hj]; linarith [hdouble j, hq (j + 1 + 1)])))
    (Edge_agree_mono hYsup (Edge_column_sub (by linarith) (by rw [henr]; linarith)))
  rw [← hD, hpL] at hEL1
  rw [← hD] at hER1
  refine ⟨hV1, hTrace, ?_, ?_, fun α β Z hα hβ hZ hY => ?_, hL1, fun z hz => by rw [hR1 z hz, hD], hEL1,
    hER1⟩
  · rw [hpL, show κ + W - 2 * b + b = κ + W - b by ring] at hP1
    exact hP1
  · have hch := Edge_column_chain (X := compose (run R ss Y) '' Y) (Z := Par.F k J)
      (fun j => κ + W - b / 2 - b / 2 ^ (j + 1)) (11 + k) (by omega) (fun j hj => by
        have := hF1 j hj
        rwa [hens j hj, show κ + W - b / 2 - b / 2 ^ (j + 1) + b / 2 ^ (j + 1 + 1) =
          κ + W - b / 2 - b / 2 ^ (j + 1 + 1) by rw [pow_succ (2 : ℝ) (j + 1)]; ring] at this)
    have hFs := Edge_column_cat hch hF2
    rwa [henr, show κ + W - b / 2 - b / 2 ^ (11 + k + 1) + b / 2 ^ (11 + k + 1) = κ + W - b / 2 by
      ring, show κ + W - b / 2 - b / 2 ^ (0 + 1) = κ + W - b by ring] at hFs
  · exact hK1 α β Z (by linarith) hβ
      (fun j hj => Or.inr (by rw [hens j hj]; linarith [hdouble j, hq (j + 1 + 1)]))
      (Or.inr (by rw [henr]; linarith)) (Or.inr (by rw [hpL]; linarith))
      (fun j _ z => hZ _ z) (fun z => by rw [← a16]; exact hZ _ z) hY

end TwoThirds
