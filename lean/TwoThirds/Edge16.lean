import TwoThirds.EdgeBandColors

/-! # Lemma 3.1, Step 2: one value of `a` (tex 288). -/

noncomputable section

open Set MeasureTheory
open scoped symmDiff

namespace TwoThirds

open Superexponential (TwoTorus stripes column)

theorem Edge_band_armSafe {k t nr : ℕ} {x X w D S a l r b : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x + w ≤ 1) (hX0 : 0 ≤ x + X) (hX1 : x + X + w ≤ 1)
    (ha : 0 ≤ a) (har : a ≤ r) (hlb : l ≤ b)
    (hAl : x + w ≤ a ∨ (l ≤ x ∧ x + w ≤ r) ∨ b ≤ x)
    (hBl : x + X + w ≤ a ∨ (l ≤ x + X ∧ x + X + w ≤ r) ∨ b ≤ x + X) :
    (Edge_band_action x w D S X nr).ArmSafe k t a l r b := by
  have sub (u : ℝ) : Edge_openBand u w S D nr ⊆ column u (u + w) := by
    intro z hz
    obtain ⟨j, hj, hz⟩ := mem_iUnion₂.1 hz
    obtain ⟨v, y, hv, hy, rfl⟩ := exists_of_mem_rect hz
    exact ⟨v, ⟨hv.1.le, hv.2.le⟩, rfl⟩
  exact Edge_armSwap_of_columns (sub x) (sub (x + X)) hx0 hx1 hX0 hX1 ha har hlb hAl hBl

theorem Edge_moves_cost (ms : List Move) :
    ((ms.map Step.move).map Step.cost).sum = totalCost ms := by
  simp [totalCost, Step.cost, Function.comp_def]

theorem Edge_moves_width (ms : List Move) (k t : ℕ) :
    ((ms.map Step.move).map (Step.width k t)).sum = 0 := by
  simp [Step.width, Function.comp_def]

set_option maxHeartbeats 1600000 in
/-- One value of `a` (tex 288), at a centre with the left arm starting at `a_L` and the right arm
ending at `b_R`. The squares `p × p` of the reserved column `[a_L - 2p + r, a_L - p + r]` at the
heights `iD`, `D = 2^L p`, are moved next to the arm (`Edge_swap_image`); `L` halvings
(`Edge_halvings`, `m = 2`, `M = 2^L`) finish the parts `[xs j, xs j + e ns j]` of the supply and
make the column `[a_L - b, a_L]`, `b = p/2^L`, prepared (`Edge_halvings_column`); it is exchanged
with its place `[P, P + b]` in the core (`Edge_swap_image`), and the rest `[x_r, x_r + e n_r]` of
the supply is finished (`finish_parts`). The part of the torus to the right moves down by
`(D - p) + p = D`. Tex 300: left of the arm the image agrees with the set off the squares of the
first exchange, the rectangles of the halvings and the column of width `b`; right of the arm it
agrees with the set moved down by `D` off the rectangles of the halvings on that side, moved down
by `p` by the finish of the rest. -/
theorem Edge_a_round (hS : SlideAeBij) (h21 : lemma_2_1_statement) (h23 : lemma_2_3_statement)
    (h22a : lemma_2_2_a_statement) : ∃ C > (0 : ℝ), ∀ (k J t : ℕ), 2 ≤ k → t ≤ J + Par.Q k →
    ∀ (L n1 M1 c : ℕ) (r p aL bR : ℝ) (xs : ℕ → ℝ) (ns : ℕ → ℕ) (xr : ℝ) (nrest : ℕ)
      (n2 A2 M2 nr2 : ℕ) (u2 P R0 : ℝ),
    1 ≤ L → 1 ≤ n1 → 0 < r → 2 * M1 = 2 ^ n1 → p = M1 * r → (c : ℝ) * (2 ^ L * p) = 1 →
    0 ≤ aL - 2 * p + r → aL + r ≤ 1 → bR + p / 2 ≤ 1 → aL ≤ bR →
    (∀ j < L, 1 ≤ ns j ∧ aL ≤ xs j ∧ xs j + Par.e k t * ns j ≤ bR ∧
      Par.V k * (Par.e k t * ns j) / 2 = 2 ^ L * (p / 2 ^ (j + 1))) →
    (∀ i < L, ∀ j < L, i ≠ j → xs i + Par.e k t * ns i ≤ xs j ∨ xs j + Par.e k t * ns j ≤ xs i) →
    1 ≤ nrest → aL ≤ xr → xr + Par.e k t * nrest ≤ bR → Par.V k * (Par.e k t * nrest) / 2 = p →
    (∀ j < L, xr + Par.e k t * nrest ≤ xs j ∨ xs j + Par.e k t * ns j ≤ xr) →
    aL ≤ P → P + p / 2 ^ L ≤ xr → (∀ j < L, P + p / 2 ^ L ≤ xs j ∨ xs j + Par.e k t * ns j ≤ P) →
    1 ≤ n2 → 0 < u2 → A2 ≤ M2 → M2 + A2 ≤ 2 ^ n2 → (A2 : ℝ) * u2 = p / 2 ^ L →
    (M2 : ℝ) * u2 = P - (aL - p / 2 ^ L) → aL - p / 2 ^ L + 2 ^ n2 * u2 ≤ 1 →
    (nr2 : ℝ) * (2 ^ n2 * u2) = 1 →
    bR + p / 2 ≤ R0 → aL - p / 2 ^ L + 2 ^ n2 * u2 ≤ R0 → aL + r ≤ R0 →
    ∃ ss : List Step, (∀ μ, Step.move μ ∈ ss → μ.Valid) ∧
      (∀ S, Step.call S ∈ ss → IsInput k (t + Par.Q k) S) ∧
      (ss.map Step.cost).sum ≤ C * (c * (n1 ^ 2 * (2 * p) ^ 2) + nr2 * (n2 ^ 2 * (2 ^ n2 * u2) ^ 2)) +
        ∑ j ∈ Finset.range L, 20 * ((2 : ℝ) * 2 ^ j) * (bR - aL + p / 2 ^ j) / 2 ^ L +
        C * (k + 1) * (∑ j ∈ Finset.range L, Par.e k t * ns j + Par.e k t * nrest) ∧
      (ss.map (Step.width k (t + Par.Q k))).sum =
        ∑ j ∈ Finset.range L, Par.e k t * ns j + Par.e k t * nrest ∧
      (∀ S, Step.call S ∈ ss →
        (∃ j < L, ∃ nc, S = [bareSegment (xs j) nc] ∧
          activeWidth k (t + Par.Q k) S = Par.e k t * ns j) ∨
        (∃ nc, S = [bareSegment xr nc] ∧ activeWidth k (t + Par.Q k) S = Par.e k t * nrest)) ∧
      ∃ ops : List EdgeAction,
      (∀ (s : ℝ) (r r' : ℕ), s = (r : ℝ) * (2 ^ L * p) →
        s = (r' : ℝ) * (2 ^ n2 * u2) → ∀ op ∈ ops, op.ColorSafe k t s univ) ∧
      (∀ (ng : ℕ) (E : Set TwoTorus), (ng : ℝ) * (Par.e k t / 2) = 1 →
        column (aL - 2 * p + r) R0 ⊆ E →
        Edge_onGrid (Par.e k t / 2) aL → Edge_onGrid (Par.e k t / 2) bR →
        Edge_onGrid (Par.e k t / 2) r → Edge_onGrid (Par.e k t / 2) u2 →
        Edge_onGrid (Par.e k t / 2) (p / 2 ^ L) →
        Edge_onGrid (Par.e k t / 2) xr → (∀ j < L, Edge_onGrid (Par.e k t / 2) (xs j)) →
        ∀ op ∈ ops, op.GridSafe k t E) ∧
      ((ops.map (EdgeAction.width k t)).sum = ∑ j ∈ Finset.range L, Par.e k t * ns j +
        Par.e k t * nrest) ∧
      (∀ (l r : ℝ), aL ≤ r → l ≤ bR → l ≤ P → P + p / 2 ^ L ≤ r →
        l ≤ xr → xr + Par.e k t * nrest ≤ r →
        (∀ j < L, l ≤ xs j ∧ xs j + Par.e k t * ns j ≤ r) →
        ∀ op ∈ ops, op.ArmSafe k t aL l r bR) ∧
      ∀ R : Input → Set TwoTorus → List Move, IsRefine k J (t + Par.Q k) R → ∀ Y : Set TwoTorus,
      (∀ i < c, AgreeOn Y (stripes (Par.e k t)) (rect (aL - 2 * p + r) (i * (2 ^ L * p)) p p)) →
      (∀ j < L, AgreeOn Y (stripes (Par.e k t)) (column (xs j) (xs j + Par.e k t * ns j))) →
      AgreeOn Y (stripes (Par.e k t)) (column xr (xr + Par.e k t * nrest)) →
      (∀ μ ∈ run R ss Y, μ.Valid) ∧
      Edge_trace_matches k J t ops Y (compose (run R ss Y) '' Y) ∧
      AgreeOn (compose (run R ss Y) '' Y) (stripes (Par.e k t)) (column P (P + p / 2 ^ L)) ∧
      (∀ j < L, AgreeOn (compose (run R ss Y) '' Y) (Par.F k J)
        (column (xs j) (xs j + Par.e k t * ns j))) ∧
      AgreeOn (compose (run R ss Y) '' Y) (Par.F k J) (column xr (xr + Par.e k t * nrest)) ∧
      (∀ (α β : ℝ) (Z : Set TwoTorus), aL ≤ α → β ≤ bR →
        (∀ j < L, β ≤ xs j ∨ xs j + Par.e k t * ns j ≤ α) →
        (β ≤ xr ∨ xr + Par.e k t * nrest ≤ α) → (β ≤ P ∨ P + p / 2 ^ L ≤ α) →
        (∀ j < L, ∀ z, up (Par.V k * (Par.e k t * ns j) / 2) z ∈ Z ↔ z ∈ Z) →
        (∀ z, up p z ∈ Z ↔ z ∈ Z) →
        AgreeOn Y Z (column α β) → AgreeOn (compose (run R ss Y) '' Y) Z (column α β)) ∧
      (∀ z : TwoTorus, 0 < rep z.1 → rep z.1 < aL - 2 * p + r → compose (run R ss Y) z = z) ∧
      (∀ z : TwoTorus, R0 < rep z.1 → compose (run R ss Y) z = down (2 ^ L * p) z) ∧
      AgreeOn (compose (run R ss Y) '' Y) Y {z | 0 < rep z.1 ∧ rep z.1 < aL ∧
        z ∉ Edge_band (aL - 2 * p + r) (2 * p) (2 ^ L * p) c ∧
        (∀ j < L, z ∉ Edge_errL aL p p (2 ^ L) c j) ∧ z ∉ column (aL - p / 2 ^ L) aL} ∧
      AgreeOn (compose (run R ss Y) '' Y) {z | up (2 ^ L * p) z ∈ Y}
        {z | bR < rep z.1 ∧ ∀ j < L, up p z ∉ Edge_errR bR p p (2 ^ L) c j L} := by
  obtain ⟨C1, hC1, hsw⟩ := Edge_swap_image h22a
  obtain ⟨CH, hCH, hH⟩ := Edge_halvings hS h21 h23 h22a
  obtain ⟨CF, hCF, hF⟩ := finish_parts hS h23 h22a
  refine ⟨C1 + CH + CF, by linarith, fun k J t hk ht L n1 M1 c r p aL bR xs ns xr nrest n2 A2 M2
    nr2 u2 P R0 hL hn1 hr h2M hp hc hs0 haL1 hbR haR hns hdis hnr1 hxr hxr1 hVr hdr hP0 hP1 hdP
    hn2 hu2 hAM2 hMA2 hA2 hM2 hx2 hnr2 hR0a hR0b hR0c => ?_⟩
  -- arithmetic
  have he0 : 0 ≤ Par.e k t := by simp only [Par.e, Par.w, Par.rho, Par.H, Par.K, Par.m]; positivity
  have h2n1 : 2 ≤ 2 ^ n1 :=
    le_trans (le_of_eq (pow_one 2).symm) (Nat.pow_le_pow_right (by norm_num) hn1)
  have hM1 : 1 ≤ M1 := by omega
  have hM1r : (1 : ℝ) ≤ M1 := by exact_mod_cast hM1
  have hp0 : 0 < p := by rw [hp]; exact mul_pos (by linarith) hr
  have hrp : r ≤ p := by rw [hp]; exact le_mul_of_one_le_left hr.le hM1r
  have hAr : ((M1 - 1 : ℕ) : ℝ) * r = p - r := by rw [Nat.cast_sub hM1, hp]; push_cast; ring
  have hMr : (M1 : ℝ) * r = p := hp.symm
  have hSr : (2 : ℝ) ^ n1 * r = 2 * p := by
    have : ((2 ^ n1 : ℕ) : ℝ) = 2 * M1 := by exact_mod_cast h2M.symm
    push_cast at this; rw [this, hp]; ring
  have h2L : (2 : ℝ) ≤ 2 ^ L := by
    have := pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) hL; simpa using this
  have hDp : 2 * p ≤ 2 ^ L * p := mul_le_mul_of_nonneg_right h2L hp0.le
  have hb0 : 0 < p / 2 ^ L := by positivity
  have hbp : p / 2 ^ L ≤ p := div_le_self hp0.le (by linarith)
  have hpa : p ≤ aL := by linarith
  have hx20 : 0 ≤ aL - p / 2 ^ L := by linarith
  have hA2r : 0 ≤ (A2 : ℝ) * u2 := by rw [hA2]; exact hb0.le
  have hM2r : (A2 : ℝ) * u2 ≤ M2 * u2 := mul_le_mul_of_nonneg_right (by exact_mod_cast hAM2) hu2.le
  have hMA2r : (M2 : ℝ) * u2 + A2 * u2 ≤ 2 ^ n2 * u2 := by
    rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hMA2) hu2.le
  have hnr0 : 0 ≤ Par.e k t * nrest := mul_nonneg he0 (Nat.cast_nonneg _)
  have hNc : (((2 * 2 ^ L * c : ℕ) : ℝ)) * (p / 2) = 1 := by
    push_cast; linear_combination hc
  -- the pieces
  obtain ⟨ms1, hv1, hc1, hf1, hi1⟩ := hsw n1 (M1 - 1) M1 c r (aL - 2 * p + r) (2 ^ L * p) hn1 hr
    (by omega) (by rw [← h2M]; omega) hs0 (by rw [hSr]; linarith) (by rw [hSr]; exact hDp) hc.le
  obtain ⟨ssH, hvH, hInH, hcH, hwH, hCallsH, opsH, hSafeH, hGridH, hWidthOpsH, hArmH, hRH⟩ := hH k J t aL bR (2 ^ L) hk ht L p (2 * 2 ^ L * c) 2
    xs ns hp0 hpa hbR hNc ⟨c, rfl⟩
    (fun j hj => by rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega))
    (fun j hj => by
      obtain ⟨a1, a2, a3, a4⟩ := hns j hj
      exact ⟨a1, a2, a3, by rw [a4]; push_cast; ring⟩) hdis
  obtain ⟨ms2, hv2, hc2, hf2, hi2⟩ := hsw n2 A2 M2 nr2 u2 (aL - p / 2 ^ L) (2 ^ n2 * u2) hn2 hu2
    hAM2 hMA2 hx20 hx2 le_rfl hnr2.le
  obtain ⟨msr, ncr, hvr, hcr, hfr, hInr, hAWr, hRr⟩ := hF k J t xr nrest hk hnr1 (by linarith)
    (by linarith)
  obtain ⟨ss, hss⟩ : ∃ ss : List Step, ss = ms1.map Step.move ++ (ssH ++ (ms2.map Step.move ++
      (msr.map Step.move ++ [Step.call [bareSegment xr ncr]]))) := ⟨_, rfl⟩
  let x₁ := aL - 2 * p + r
  let x₂ := aL - p / 2 ^ L
  let op₁ := Edge_band_action x₁ ((M1 - 1 : ℕ) * r) (2 ^ L * p) (2 ^ n1 * r) (M1 * r) c
  let op₂ := Edge_band_action x₂ (A2 * u2) (2 ^ n2 * u2) (2 ^ n2 * u2) (M2 * u2) nr2
  refine ⟨ss, fun μ h => ?_, fun S h => ?_, ?_, ?_, ?_,
    [op₁] ++ opsH ++ [op₂] ++ [.finish xr nrest], ?_, ?_, ?_, ?_, fun R hRf Y hYs hYp hYr => ?_⟩
  · rw [hss] at h
    have : μ ∈ ms1 ∨ Step.move μ ∈ ssH ∨ μ ∈ ms2 ∨ μ ∈ msr := by simp at h; tauto
    rcases this with h | h | h | h
    exacts [(hv1 μ h).2, hvH μ h, (hv2 μ h).2, (hvr μ h).2]
  · rw [hss] at h
    have : Step.call S ∈ ssH ∨ S = [bareSegment xr ncr] := by simp at h; tauto
    rcases this with h | h
    · exact hInH S h
    · rw [h]; exact hInr
  · rw [hss]
    simp only [List.map_append, List.sum_append, Edge_moves_cost]
    have hcall : (([Step.call [bareSegment xr ncr]] : List Step).map Step.cost).sum = 0 := by
      simp [Step.cost]
    rw [hcall]
    have hsumeq : ∑ j ∈ Finset.range L, 20 * (((2 : ℕ) : ℝ) * 2 ^ j) * (bR - aL + p / 2 ^ j) /
        ((2 ^ L : ℕ) : ℝ) = ∑ j ∈ Finset.range L, 20 * ((2 : ℝ) * 2 ^ j) * (bR - aL + p / 2 ^ j) /
        2 ^ L := Finset.sum_congr rfl fun j _ => by push_cast; ring
    rw [hsumeq] at hcH
    rw [hSr] at hc1
    have hX1 : 0 ≤ (c : ℝ) * (n1 ^ 2 * (2 * p) ^ 2) + nr2 * (n2 ^ 2 * (2 ^ n2 * u2) ^ 2) := by
      positivity
    have hX2 : 0 ≤ ∑ j ∈ Finset.range L, Par.e k t * ns j :=
      Finset.sum_nonneg fun j _ => mul_nonneg he0 (Nat.cast_nonneg _)
    have hX3 : 0 ≤ Par.e k t * nrest := mul_nonneg he0 (Nat.cast_nonneg _)
    have hk0 : (0 : ℝ) ≤ k + 1 := by positivity
    have k1 : C1 * ((c : ℝ) * (n1 ^ 2 * (2 * p) ^ 2) + nr2 * (n2 ^ 2 * (2 ^ n2 * u2) ^ 2)) ≤
        (C1 + CH + CF) * ((c : ℝ) * (n1 ^ 2 * (2 * p) ^ 2) + nr2 * (n2 ^ 2 * (2 ^ n2 * u2) ^ 2)) :=
      mul_le_mul_of_nonneg_right (by linarith) hX1
    have k2 : CH * (k + 1) * ∑ j ∈ Finset.range L, Par.e k t * ns j ≤
        (C1 + CH + CF) * (k + 1) * ∑ j ∈ Finset.range L, Par.e k t * ns j :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hk0) hX2
    have k3 : CF * (k + 1) * (Par.e k t * nrest) ≤ (C1 + CH + CF) * (k + 1) * (Par.e k t * nrest) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hk0) hX3
    linarith
  · rw [hss]
    simp only [List.map_append, List.sum_append, Edge_moves_width]
    have hcall : (([Step.call [bareSegment xr ncr]] : List Step).map
        (Step.width k (t + Par.Q k))).sum = activeWidth k (t + Par.Q k) [bareSegment xr ncr] := by
      simp [Step.width]
    rw [hcall, hwH, hAWr]
    ring
  · intro S h
    rw [hss] at h
    have covered : Step.call S ∈ ssH ∨ S = [bareSegment xr ncr] := by
      simp at h
      tauto
    rcases covered with h | h
    · exact Or.inl (hCallsH S h)
    · exact Or.inr ⟨ncr, h, by rw [h]; exact hAWr⟩
  · intro s r₁ r₂ hs₁ hs₂ op hop
    have hcases : op = op₁ ∨ op ∈ opsH ∨ op = op₂ ∨ op = .finish xr nrest := by
      simp only [List.mem_append, List.mem_singleton] at hop
      tauto
    rcases hcases with rfl | hop | rfl | rfl
    · exact Edge_band_colorSafe (by positivity) (by rw [hSr]; exact hDp) hc hs₁
        (by positivity) (by rw [hAr, hMr]; linarith) hs0 (by rw [hAr, hMr]; linarith)
    · apply hSafeH s r₁ _ op hop
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using hs₁
    · exact Edge_band_colorSafe (by positivity) le_rfl hnr2 hs₂ hA2r hM2r hx20 (by linarith)
    · exact ⟨by linarith, by linarith⟩
  · intro ng E hNG hE haG hbG hrG huG hpG hxrG hxsG op hop
    have hpgrid : Edge_onGrid (Par.e k t / 2) p := by
      have eq : p = (2 : ℝ) ^ L * (p / 2 ^ L) := by field_simp
      rw [eq]
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using Edge_onGrid_nat_mul (2 ^ L) hpG
    have h2p : Edge_onGrid (Par.e k t / 2) (2 * p) := by exact Edge_onGrid_nat_mul 2 hpgrid
    have hcases : op = op₁ ∨ op ∈ opsH ∨ op = op₂ ∨ op = .finish xr nrest := by
      simp only [List.mem_append, List.mem_singleton] at hop
      tauto
    rcases hcases with rfl | hop | rfl | rfl
    · have hxG : Edge_onGrid (Par.e k t / 2) x₁ := Edge_onGrid_add (Edge_onGrid_sub haG h2p) hrG
      refine Edge_band_gridSafe hNG (by positivity) hxG (Edge_onGrid_nat_mul M1 hrG)
        (Edge_onGrid_nat_mul (M1 - 1) hrG) ?_ ?_ ?_
      · exact_mod_cast Edge_onGrid_nat_mul (2 ^ L) hpgrid
      · exact_mod_cast Edge_onGrid_nat_mul (2 ^ n1) hrG
      · apply (Edge_grid_column_mono le_rfl _).trans hE
        dsimp [x₁]
        rw [hMr, hAr]
        linarith
    · exact hGridH ng E hNG ((Edge_grid_column_mono (by linarith) hR0a).trans hE)
        haG hbG hpG hxsG op hop
    · have hxG : Edge_onGrid (Par.e k t / 2) x₂ := Edge_onGrid_sub haG hpG
      have side : Edge_onGrid (Par.e k t / 2) (2 ^ n2 * u2) := by
        exact_mod_cast Edge_onGrid_nat_mul (2 ^ n2) huG
      refine Edge_band_gridSafe hNG (by positivity) hxG (Edge_onGrid_nat_mul M2 huG)
        (Edge_onGrid_nat_mul A2 huG) side side ?_
      apply (Edge_grid_column_mono (by dsimp [x₂]; linarith) _).trans hE
      dsimp [x₂]
      linarith
    · exact Edge_finish_gridSafe (by linarith) (by linarith) hxrG
  · simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, op₁, op₂, Edge_band_action, EdgeAction.width, hWidthOpsH]
    ring
  · intro l r' hl hr hPl hPr hxl hxr' hp' op hop
    have hcases : op = op₁ ∨ op ∈ opsH ∨ op = op₂ ∨ op = .finish xr nrest := by
      simp only [List.mem_append, List.mem_singleton] at hop
      tauto
    rcases hcases with rfl | hop | rfl | rfl
    · apply Edge_band_armSafe
      · exact hs0
      · dsimp [x₁]; rw [hAr]; linarith
      · dsimp [x₁]; rw [hMr]; linarith
      · dsimp [x₁]; rw [hMr, hAr]; linarith
      · linarith
      · exact hl
      · exact hr
      · left; dsimp [x₁]; rw [hAr]; linarith
      · left; dsimp [x₁]; rw [hMr, hAr]; linarith
    · exact hArmH l r' hl hr hp' op hop
    · apply Edge_band_armSafe
      · exact hx20
      · dsimp [x₂]; rw [hA2]; linarith
      · dsimp [x₂]; rw [hM2]; linarith
      · dsimp [x₂]; rw [hM2, hA2]; linarith
      · linarith
      · exact hl
      · exact hr
      · left; dsimp [x₂]; rw [hA2]; linarith
      · right; left; dsimp [x₂]; rw [hM2,hA2]; exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith, hxl, hxr', by linarith⟩
  -- the sets
  have hrun : run R ss Y = ms1 ++ (run R ssH (compose ms1 '' Y) ++
      (ms2 ++ Edge_fin R msr xr ncr (compose ms2 '' (compose (run R ssH (compose ms1 '' Y)) ''
        (compose ms1 '' Y))))) := by
    rw [hss, Edge_run_moves, Edge_run_append, Edge_run_moves]; rfl
  set Y1 := compose ms1 '' Y with hY1
  set Y2 := compose (run R ssH Y1) '' Y1 with hY2
  set Y3 := compose ms2 '' Y2 with hY3
  have himg : compose (run R ss Y) '' Y = compose (Edge_fin R msr xr ncr Y3) '' Y3 := by
    rw [hrun, Edge_image2, Edge_image2, Edge_image2]
  have hpt : ∀ z, compose (run R ss Y) z =
      compose (Edge_fin R msr xr ncr Y3) (compose ms2 (compose (run R ssH Y1) (compose ms1 z))) := by
    intro z; rw [hrun, compose_append, compose_append, compose_append]
  -- through the first exchange
  have thr1 : ∀ (Z : Set TwoTorus) (α β : ℝ), aL ≤ α → β ≤ 1 → AgreeOn Y Z (column α β) →
      AgreeOn Y1 Z (column α β) := fun Z α β h1 h2 hY =>
    Edge_agree_trans (Edge_agree_mono (hi1 Y) (subset_univ _))
      (Edge_agree_fix (fun N hN => Edge_exchange_null _ hN) hY
        (Edge_swap_fix (by linarith) h2 hs0 (by rw [hAr]; linarith) (by rw [hAr, hMr]; linarith)
          (by rw [hAr, hMr]; linarith) (Or.inr (by rw [hAr]; linarith))
          (Or.inr (by rw [hAr, hMr]; linarith))))
  have HY1 : ∀ q < 2 * 2 ^ L * c, q % (2 * 2 ^ L) < 2 →
      AgreeOn Y1 (stripes (Par.e k t)) (rect (aL - p) (q * (p / 2)) (p / 2) (p / 2)) ∧
      AgreeOn Y1 (stripes (Par.e k t)) (rect (aL - p / 2) (q * (p / 2)) (p / 2) (p / 2)) := by
    intro q hq hqm
    have hi : q / (2 * 2 ^ L) < c := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]; rw [mul_comm] at hq; exact hq
    have big := Edge_agree_trans (Edge_agree_mono (hi1 Y) (subset_univ _))
      (Edge_swap1_prep (A := M1 - 1) hr hp (by rw [Nat.cast_sub hM1]; push_cast; ring) hs0
        (by linarith) hSr hDp hc.le hYs (q / (2 * 2 ^ L)) hi)
    have hq' : (q : ℝ) * (p / 2) = ((q / (2 * 2 ^ L) : ℕ) : ℝ) * (2 ^ L * p) +
        ((q % (2 * 2 ^ L) : ℕ) : ℝ) * (p / 2) := by
      have := Nat.div_add_mod q (2 * 2 ^ L)
      have hcast : (q : ℝ) = 2 * 2 ^ L * ((q / (2 * 2 ^ L) : ℕ) : ℝ) +
          ((q % (2 * 2 ^ L) : ℕ) : ℝ) := by exact_mod_cast this.symm
      rw [hcast]; ring
    have hρ : ((q % (2 * 2 ^ L) : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (show q % (2 * 2 ^ L) ≤ 1 by omega)
    have hρ0 : (0 : ℝ) ≤ ((q % (2 * 2 ^ L) : ℕ) : ℝ) := Nat.cast_nonneg _
    have k1 := mul_le_mul_of_nonneg_right hρ (half_pos hp0).le
    have k0 := mul_nonneg hρ0 (half_pos hp0).le
    exact ⟨Edge_agree_mono big (Edge_rect_sub (by linarith) (by linarith) (by rw [hq']; linarith)
      (by rw [hq']; linarith)), Edge_agree_mono big (Edge_rect_sub (by linarith) (by linarith)
      (by rw [hq']; linarith) (by rw [hq']; linarith))⟩
  have hP1' : ∀ j < L, AgreeOn Y1 (stripes (Par.e k t)) (column (xs j) (xs j + Par.e k t * ns j)) :=
    fun j hj => thr1 _ _ _ (hns j hj).2.1 (by linarith [(hns j hj).2.2.1]) (hYp j hj)
  obtain ⟨hVH, hTH, hlev, hFH, hKH, hLH, hRtH, hELH, hERH⟩ := hRH R hRf Y1 HY1 hP1'
  have eM : (((2 ^ L : ℕ) : ℝ)) = 2 ^ L := by norm_num
  have e2 : ((2 : ℕ) : ℝ) * (p / 2) = p := by push_cast; ring
  have ec : 2 * 2 ^ L * c / (2 * 2 ^ L) = c := Nat.mul_div_cancel_left c (by positivity)
  rw [eM, e2, ec] at hELH hERH
  obtain ⟨SH, hSHd⟩ : ∃ SH, SH = ∑ j ∈ Finset.range L, Par.V k * (Par.e k t * ns j) / 2 :=
    ⟨_, rfl⟩
  rw [← hSHd] at hERH
  have hSH : SH + p = 2 ^ L * p := by
    have hsum : ∑ j ∈ Finset.range L, Par.V k * (Par.e k t * ns j) / 2 =
        ∑ j ∈ Finset.range L, (2 : ℝ) ^ L * (p / 2 ^ (j + 1)) :=
      Finset.sum_congr rfl fun j hj => (hns j (Finset.mem_range.1 hj)).2.2.2
    have hcan : (2 : ℝ) ^ L * p / 2 ^ L = p := by field_simp
    rw [hSHd, hsum, Edge_shift_sum, hcan]
    ring
  have hcol : AgreeOn Y2 (stripes (Par.e k t)) (column (aL - p / 2 ^ L) aL) :=
    Edge_halvings_column (N := 2 * 2 ^ L * c) (M := 2 ^ L) (m := 2) hp0 (by linarith)
      (by linarith) hNc (by positivity) (by ring) hlev
  -- through the second exchange
  have thr2 : ∀ (Z : Set TwoTorus) (α β : ℝ), aL ≤ α → β ≤ 1 → (β ≤ P ∨ P + p / 2 ^ L ≤ α) →
      AgreeOn Y2 Z (column α β) → AgreeOn Y3 Z (column α β) := fun Z α β h1 h2 h3 hY =>
    Edge_agree_trans (Edge_agree_mono (hi2 Y2) (subset_univ _))
      (Edge_agree_fix (fun N hN => Edge_exchange_null _ hN) hY
        (Edge_swap_fix (by linarith) h2 hx20 hA2r hM2r (by rw [hA2, hM2]; linarith)
          (Or.inr (by rw [hA2]; linarith))
          (by rw [hA2, hM2]; exact h3.imp (fun h => by linarith) (fun h => by linarith))))
  have hprep3 : AgreeOn Y3 (stripes (Par.e k t)) (column P (P + p / 2 ^ L)) := by
    have := Edge_swap2_col (Y := Y2) (S := 2 ^ n2 * u2) (nr := nr2) hx20 hu2 hb0 hA2 hM2
      (by linarith) (by linarith [hMA2r]) hx2 hnr2
      (by rw [show aL - p / 2 ^ L + p / 2 ^ L = aL by ring]; exact hcol)
    exact Edge_agree_trans (Edge_agree_mono (hi2 Y2) (subset_univ _)) this
  -- the rest of the supply is still prepared
  have hYr3 : AgreeOn Y3 (stripes (Par.e k t)) (column xr (xr + Par.e k t * nrest)) :=
    thr2 _ _ _ hxr (by linarith) (Or.inr hP1)
      (hKH _ _ _ hxr hxr1 hdr (fun j _ => Edge_shift_stripes_e k t (ns j))
        (thr1 _ _ _ hxr (by linarith) hYr))
  obtain ⟨hVr3, hFr, hLr, hRtr, hKLr, hKRr⟩ := hRr R hRf Y3 hYr3
  rw [himg]
  refine ⟨fun μ h => ?_, ?_, ?_, fun j hj => ?_, hFr, fun α β Z h1 h2 h3 h4 h5 h6 h7 hY => ?_,
    fun z h0 h1 => ?_, fun z h => ?_, ?_, ?_⟩
  · rw [hrun] at h
    simp only [List.mem_append] at h
    rcases h with h | h | h | h
    exacts [(hv1 μ h).2, hVH μ h, (hv2 μ h).2, hVr3 μ h]
  · have first : Edge_trace_matches k J t [op₁] Y Y1 := by
      refine ⟨⟨trivial, trivial⟩, Edge_agree_trans (hi1 Y) ?_⟩
      exact Edge_band_action_image (k := k) (J := J) (t := t) hs0 (by rw [hSr]; linarith) (by positivity)
        (by rw [hSr]; exact hDp) hc.le (by positivity) (by positivity)
        (by rw [hAr, hMr, hSr]; linarith)
    have second : Edge_trace_matches k J t [op₂] Y2 Y3 := by
      refine ⟨⟨trivial, trivial⟩, Edge_agree_trans (hi2 Y2) ?_⟩
      exact Edge_band_action_image (k := k) (J := J) (t := t) hx20 hx2 (by positivity) le_rfl hnr2.le hA2r
        (by positivity) hMA2r
    obtain ⟨hleft, hright⟩ := image_outside (compose_aeBij hS _ hVr3) hLr hRtr Y3
    have hfinal := Edge_fin_target (by linarith : 0 ≤ xr)
      (by linarith : xr + Par.e k t * nrest < 1) hFr hleft hright
    exact Edge_trace_matches_append (Edge_trace_matches_append
      (Edge_trace_matches_append first hTH) second) (Edge_trace_matches_finish hYr3 hfinal)
  · exact hKLr P (P + p / 2 ^ L) _ (by linarith) hP1 hprep3
  · have h3 : AgreeOn Y3 (Par.F k J) (column (xs j) (xs j + Par.e k t * ns j)) :=
      thr2 _ _ _ (hns j hj).2.1 (by linarith [(hns j hj).2.2.1]) (hdP j hj).symm (hFH j hj)
    rcases hdr j hj with h | h
    · exact hKRr _ _ _ h (by linarith [(hns j hj).2.2.1])
        (fun z => Edge_shift_stripes_F k J t nrest ht z) h3
    · exact hKLr _ _ _ (by linarith [(hns j hj).2.1]) h h3
  · have hY3 : AgreeOn Y3 Z (column α β) :=
      thr2 _ _ _ h1 (by linarith) h5 (hKH α β Z h1 h2 h3 h6 (thr1 _ _ _ h1 (by linarith) hY))
    rcases h4 with h | h
    · exact hKLr _ _ _ (by linarith) h hY3
    · exact hKRr _ _ _ h (by linarith) (fun z => by rw [hVr]; exact h7 z) hY3
  · have e1 : compose ms1 z = z := hf1 z (Edge_not_mem_column hs0 (by rw [hSr]; linarith)
      (Or.inl ⟨h0, h1⟩))
    have e2 : compose (run R ssH Y1) z = z := hLH z h0 (by linarith)
    have e3 : compose ms2 z = z := hf2 z (Edge_not_mem_column hx20 hx2
      (Or.inl ⟨h0, by linarith⟩))
    rw [hpt, e1, e2, e3, hLr z h0 (by linarith)]
  · have e1 : compose ms1 z = z := hf1 z (Edge_not_mem_column hs0 (by rw [hSr]; linarith)
      (Or.inr (by rw [hSr]; linarith)))
    have e2 := hRtH z (by linarith)
    have e3 : compose ms2 (down (∑ j ∈ Finset.range L, Par.V k * (Par.e k t * ns j) / 2) z) =
        down (∑ j ∈ Finset.range L, Par.V k * (Par.e k t * ns j) / 2) z :=
      hf2 _ (Edge_not_mem_column hx20 hx2 (Or.inr (by show _ < rep z.1; linarith)))
    rw [hpt, e1, e2, e3, hRtr _ (by show _ < rep z.1; linarith), Edge_down_down, hVr, ← hSHd, hSH]
  · -- tex 300, left of the arm: the second exchange, the halvings and the first exchange
    have hO := (image_outside (compose_aeBij hS _ hVr3) hLr hRtr Y3).1
    have n2 : ∀ z : TwoTorus, 0 < rep z.1 → rep z.1 < aL → z ∉ column (aL - p / 2 ^ L + M2 * u2)
        (aL - p / 2 ^ L + M2 * u2 + A2 * u2) := fun z h0 h1 =>
      Edge_not_mem_column (by rw [hM2]; linarith) (by rw [hM2, hA2]; linarith)
        (Or.inl ⟨h0, by rw [hM2]; linarith⟩)
    refine Edge_agree_trans (Edge_agree_mono hO fun z hz => ⟨hz.1, by linarith [hz.2.1]⟩)
      (Edge_agree_trans (Edge_agree_trans (Edge_agree_mono (hi2 Y2) (subset_univ _))
        (Edge_agree_fix (fun N hN => Edge_exchange_null _ hN)
          (Edge_agree_of_eq_on fun _ _ => Iff.rfl)
          (Filter.Eventually.of_forall fun z hz => Edge_ex_out
            (fun hh => hz.2.2.2.2 (by
              have h1 := hh.1
              rwa [hA2, show aL - p / 2 ^ L + p / 2 ^ L = aL by ring] at h1))
            (fun hh => n2 z hz.1 hz.2.1 hh.1))))
      (Edge_agree_trans (Edge_agree_mono hELH fun z hz => ⟨hz.1, hz.2.1, hz.2.2.2.1⟩)
        (Edge_agree_trans (Edge_agree_mono (hi1 Y) (subset_univ _))
          (Edge_agree_fix (fun N hN => Edge_exchange_null _ hN)
            (Edge_agree_of_eq_on fun _ _ => Iff.rfl)
            (Filter.Eventually.of_forall fun z hz => Edge_ex_out
              (fun hh => hz.2.2.1 (by have h2 := hh.2; rwa [hSr] at h2))
              (fun hh => hz.2.2.1 (by have h2 := hh.2; rwa [hSr] at h2)))))))
  · -- right of the arm: the finish of the rest, the second exchange, the halvings, the first one
    have hO := (image_outside (compose_aeBij hS _ hVr3) hLr hRtr Y3).2
    rw [hVr] at hO
    have hcol : ∀ z : TwoTorus, bR < rep z.1 → z ∈ column bR 1 := fun z hz =>
      ⟨rep z.1, ⟨hz.le, (rep_mem _).2.le⟩, coe_rep _⟩
    have hS2 : AgreeOn Y3 Y2 {z | bR < rep z.1} := Edge_agree_mono (thr2 Y2 bR 1 haR le_rfl
      (Or.inr (by linarith)) (Edge_agree_of_eq_on fun _ _ => Iff.rfl)) hcol
    have hS1 : AgreeOn Y1 Y {z | bR < rep z.1} := Edge_agree_mono (thr1 Y bR 1 haR le_rfl
      (Edge_agree_of_eq_on fun _ _ => Iff.rfl)) hcol
    refine Edge_agree_trans (Edge_agree_mono hO fun z hz => lt_of_le_of_lt hxr1 hz.1)
      (Edge_agree_trans (Edge_agree_mono (Edge_agree_upPre p hS2) fun z hz => hz.1)
      (Edge_agree_trans (Edge_agree_mono (Edge_agree_upPre p hERH) fun z hz => ⟨hz.1, hz.2⟩)
      (Edge_agree_trans (Edge_agree_of_eq_on fun z _ => ?_)
      (Edge_agree_trans (Edge_agree_mono (Edge_agree_upPre (p + SH) hS1) fun z hz => hz.1)
        (Edge_agree_of_eq_on fun z _ => ?_)))))
    · show up SH (up p z) ∈ Y1 ↔ up (p + SH) z ∈ Y1
      rw [Edge_up_add]
    · show up (p + SH) z ∈ Y ↔ up (2 ^ L * p) z ∈ Y
      rw [add_comm, hSH]

end TwoThirds
