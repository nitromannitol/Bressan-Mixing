import TwoThirds.EdgeErr
import TwoThirds.EdgeHalvingColors
import TwoThirds.EdgeGridActions
import TwoThirds.EdgeTraceArms

/-! # Lemma 3.1, Step 2: the iteration of the halvings (tex 288). -/

noncomputable section

open Set MeasureTheory
open scoped symmDiff

namespace TwoThirds

open Superexponential (TwoTorus stripes column)

/-! ## Helpers -/

theorem Edge_halvProg_move {ms1 msf ms2 : List Move} {x0 : ℝ} {nc : ℕ} {μ : Move}
    (h : Step.move μ ∈ Edge_halvProg ms1 msf ms2 x0 nc) : μ ∈ ms1 ++ msf ++ ms2 := by
  simp [Edge_halvProg] at h ⊢; tauto

theorem Edge_halvProg_call {ms1 msf ms2 : List Move} {x0 : ℝ} {nc : ℕ} {S : Input}
    (h : Step.call S ∈ Edge_halvProg ms1 msf ms2 x0 nc) : S = [bareSegment x0 nc] := by
  simpa [Edge_halvProg] using h

theorem Edge_halvProg_cost (ms1 msf ms2 : List Move) (x0 : ℝ) (nc : ℕ) :
    ((Edge_halvProg ms1 msf ms2 x0 nc).map Step.cost).sum = totalCost (ms1 ++ msf ++ ms2) := by
  simp [Edge_halvProg, totalCost, Step.cost, Function.comp_def]

theorem Edge_halvProg_width (ms1 msf ms2 : List Move) (x0 : ℝ) (nc : ℕ) (k t : ℕ) :
    ((Edge_halvProg ms1 msf ms2 x0 nc).map (Step.width k t)).sum =
      activeWidth k t [bareSegment x0 nc] := by
  simp [Edge_halvProg, Step.width, Function.comp_def]

theorem Edge_image2 (l1 l2 : List Move) (Y : Set TwoTorus) :
    compose (l1 ++ l2) '' Y = compose l2 '' (compose l1 '' Y) := by
  rw [← Set.image_comp]; congr 1; funext z; exact compose_append _ _ z

theorem Edge_filter_band_length (M m : ℕ) : ∀ n : ℕ,
    ((List.range n).filter (fun q => decide (M ≤ q ∧ q < M + m))).length = min (M + m) n - min M n
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.filter_append, List.length_append, Edge_filter_band_length M m n]
    by_cases h : M ≤ n ∧ n < M + m
    · have e : decide (M ≤ n ∧ n < M + m) = true := decide_eq_true h
      simp only [List.filter_cons, List.filter_nil, e, if_true, List.length_singleton]
      omega
    · have e : decide (M ≤ n ∧ n < M + m) = false := decide_eq_false h
      simp only [List.filter_cons, List.filter_nil, e, Bool.false_eq_true, if_false, List.length_nil]
      omega

/-- The grid `{q s : M ≤ q mod 2M < M + m, q < 2Mc}` has `c m` squares, `m` in each period. -/
theorem Edge_grid_band_length (M m c : ℕ) (hm : m ≤ M) (s : ℝ) :
    (Edge_grid (2 * M * c) (fun q => decide (M ≤ q % (2 * M) ∧ q % (2 * M) < M + m)) s).length =
      c * m := by
  unfold Edge_grid
  rw [List.length_map]
  induction c with
  | zero => simp
  | succ c ih =>
    rw [show 2 * M * (c + 1) = 2 * M * c + 2 * M by ring, List.range_add, List.filter_append,
      List.length_append, ih, List.filter_map, List.length_map]
    have e : (List.range (2 * M)).filter
        ((fun q => decide (M ≤ q % (2 * M) ∧ q % (2 * M) < M + m)) ∘ (2 * M * c + ·)) =
        (List.range (2 * M)).filter (fun q => decide (M ≤ q ∧ q < M + m)) := by
      refine List.filter_congr fun q hq => ?_
      have hq' : q < 2 * M := List.mem_range.1 hq
      simp only [Function.comp_apply]
      rw [add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq']
    rw [e, Edge_filter_band_length]
    have h1 : min (M + m) (2 * M) = M + m := min_eq_left (by omega)
    have h2 : min M (2 * M) = M := min_eq_left (by omega)
    rw [h1, h2]
    rw [Nat.add_sub_cancel_left]
    ring

theorem Edge_down_down (a b : ℝ) (z : TwoTorus) : down a (down b z) = down (b + a) z := by
  refine Prod.ext rfl ?_
  show z.2 - ((b : ℝ) : UnitAddCircle) - ((a : ℝ) : UnitAddCircle) = z.2 - ((b + a : ℝ) : UnitAddCircle)
  rw [AddCircle.coe_add, sub_sub]

/-! ## The halvings -/

/-- The iteration of `halving_step` (tex 288) for `j < L`: at level `j` the prepared material is
`[a - u_j, a] × (i d_j + [0, p])` on the grid of side `u_j/2`, `u_j = u/2^j`, `d_j = 2M u_j/2`,
and the part `[xs j, xs j + e ns j]` of the supply is finished, which moves the right side down by
`V e ns j/2 = M u_j/2 = d_j/2`. After the `L` halvings the material is prepared at level `L`, the
parts are finished, the rest of the core between `a` and `b` keeps its agreement with every set
invariant under the shifts, points left of `a - u` are fixed and points right of `b + u/2` move
down by the sum of the shifts. The exchanges of the halving `j` move `m_j = m 2^j` squares of side
`u_j/2` per period `2M`, on each side, by at most `b - a + u_j`: they cost
`20 m_j (b - a + u_j)/M = O((u_j + w) p/d_j)` (tex 288), and the finishes `C (k + 1)` times their
widths. -/
theorem Edge_halvings (hS : SlideAeBij) (h21 : lemma_2_1_statement) (h23 : lemma_2_3_statement)
    (h22a : lemma_2_2_a_statement) : ∃ C > (0 : ℝ), ∀ (k J t : ℕ) (a b : ℝ) (M : ℕ), 2 ≤ k →
    t ≤ J + Par.Q k → ∀ (L : ℕ) (u : ℝ) (N m : ℕ) (xs : ℕ → ℝ) (ns : ℕ → ℕ), 0 < u → u ≤ a →
    b + u / 2 ≤ 1 → (N : ℝ) * (u / 2) = 1 → 2 * M ∣ N → (∀ j < L, m * 2 ^ j ≤ M) →
    (∀ j < L, 1 ≤ ns j ∧ a ≤ xs j ∧ xs j + Par.e k t * ns j ≤ b ∧
      Par.V k * (Par.e k t * ns j) / 2 = M * (u / 2 ^ (j + 1))) →
    (∀ i < L, ∀ j < L, i ≠ j →
      xs i + Par.e k t * ns i ≤ xs j ∨ xs j + Par.e k t * ns j ≤ xs i) →
    ∃ ss : List Step, (∀ μ, Step.move μ ∈ ss → μ.Valid) ∧
      (∀ S, Step.call S ∈ ss → IsInput k (t + Par.Q k) S) ∧
      (ss.map Step.cost).sum ≤
        ∑ j ∈ Finset.range L, 20 * ((m : ℝ) * 2 ^ j) * (b - a + u / 2 ^ j) / M +
        C * (k + 1) * ∑ j ∈ Finset.range L, Par.e k t * ns j ∧
      (ss.map (Step.width k (t + Par.Q k))).sum = ∑ j ∈ Finset.range L, Par.e k t * ns j ∧
      (∀ S, Step.call S ∈ ss → ∃ j < L, ∃ nc, S = [bareSegment (xs j) nc] ∧
        activeWidth k (t + Par.Q k) S = Par.e k t * ns j) ∧
      ∃ ops : List EdgeAction,
      (∀ (s : ℝ) (r : ℕ), s = (r : ℝ) * ((M : ℝ) * u) →
        ∀ op ∈ ops, op.ColorSafe k t s univ) ∧
      (∀ (ng : ℕ) (E : Set TwoTorus), (ng : ℝ) * (Par.e k t / 2) = 1 →
        column (a - u) (b + u / 2) ⊆ E →
        Edge_onGrid (Par.e k t / 2) a → Edge_onGrid (Par.e k t / 2) b →
        Edge_onGrid (Par.e k t / 2) (u / 2 ^ L) →
        (∀ j < L, Edge_onGrid (Par.e k t / 2) (xs j)) →
        ∀ op ∈ ops, op.GridSafe k t E) ∧
      ((ops.map (EdgeAction.width k t)).sum = ∑ j ∈ Finset.range L, Par.e k t * ns j) ∧
      (∀ (l r : ℝ), a ≤ r → l ≤ b →
        (∀ j < L, l ≤ xs j ∧ xs j + Par.e k t * ns j ≤ r) →
        ∀ op ∈ ops, op.ArmSafe k t a l r b) ∧
      ∀ R : Input → Set TwoTorus → List Move, IsRefine k J (t + Par.Q k) R → ∀ Y : Set TwoTorus,
      (∀ q < N, q % (2 * M) < m →
        AgreeOn Y (stripes (Par.e k t)) (rect (a - u) (q * (u / 2)) (u / 2) (u / 2)) ∧
        AgreeOn Y (stripes (Par.e k t)) (rect (a - u / 2) (q * (u / 2)) (u / 2) (u / 2))) →
      (∀ j < L, AgreeOn Y (stripes (Par.e k t)) (column (xs j) (xs j + Par.e k t * ns j))) →
      (∀ μ ∈ run R ss Y, μ.Valid) ∧
      Edge_trace_matches k J t ops Y (compose (run R ss Y) '' Y) ∧
      (∀ q < N * 2 ^ L, q % (2 * M) < m * 2 ^ L →
        AgreeOn (compose (run R ss Y) '' Y) (stripes (Par.e k t))
          (rect (a - u / 2 ^ L) (q * (u / 2 ^ L / 2)) (u / 2 ^ L / 2) (u / 2 ^ L / 2)) ∧
        AgreeOn (compose (run R ss Y) '' Y) (stripes (Par.e k t))
          (rect (a - u / 2 ^ L / 2) (q * (u / 2 ^ L / 2)) (u / 2 ^ L / 2) (u / 2 ^ L / 2))) ∧
      (∀ j < L, AgreeOn (compose (run R ss Y) '' Y) (Par.F k J)
        (column (xs j) (xs j + Par.e k t * ns j))) ∧
      (∀ (α β : ℝ) (Z : Set TwoTorus), a ≤ α → β ≤ b →
        (∀ j < L, β ≤ xs j ∨ xs j + Par.e k t * ns j ≤ α) →
        (∀ j < L, ∀ z, up (Par.V k * (Par.e k t * ns j) / 2) z ∈ Z ↔ z ∈ Z) →
        AgreeOn Y Z (column α β) → AgreeOn (compose (run R ss Y) '' Y) Z (column α β)) ∧
      (∀ z : TwoTorus, 0 < rep z.1 → rep z.1 < a - u → compose (run R ss Y) z = z) ∧
      (∀ z : TwoTorus, b + u / 2 < rep z.1 → compose (run R ss Y) z =
        down (∑ j ∈ Finset.range L, Par.V k * (Par.e k t * ns j) / 2) z) ∧
      AgreeOn (compose (run R ss Y) '' Y) Y {z | 0 < rep z.1 ∧ rep z.1 < a ∧
        ∀ j < L, z ∉ Edge_errL a u (m * (u / 2)) M (N / (2 * M)) j} ∧
      AgreeOn (compose (run R ss Y) '' Y)
        {z | up (∑ j ∈ Finset.range L, Par.V k * (Par.e k t * ns j) / 2) z ∈ Y}
        {z | b < rep z.1 ∧ ∀ j < L, z ∉ Edge_errR b u (m * (u / 2)) M (N / (2 * M)) j L} := by
  obtain ⟨C, hC, hH⟩ := halving_step hS h21 h23 h22a
  refine ⟨C, hC, fun k J t a b M hk ht L => ?_⟩
  induction L with
  | zero =>
    intro u N m xs ns hu hua hb hN hMN hmM hns hdis
    refine ⟨[], by simp, by simp, by simp, by simp, by simp, [], by simp, by simp, by simp, by simp, fun R hR Y HY hP => ?_⟩
    have e0 : compose (run R [] Y) '' Y = Y := by
      rw [show compose (run R [] Y) = id from rfl, Set.image_id]
    rw [e0]
    refine ⟨by simp [run], ⟨trivial, Edge_agree_of_eq_on (fun _ _ => Iff.rfl)⟩, fun q hq hqm => ?_, fun j hj => absurd hj (Nat.not_lt_zero _),
      fun α β Z _ _ _ _ h => h, fun z _ _ => rfl, fun z _ => ?_,
      Edge_agree_of_eq_on fun _ _ => Iff.rfl, Edge_agree_of_eq_on fun z _ => ?_⟩
    · simp only [pow_zero, mul_one, div_one] at hq hqm ⊢
      exact HY q hq hqm
    · rw [Finset.sum_range_zero, Edge_down_zero]; rfl
    · simp only [mem_setOf_eq, Finset.sum_range_zero, Edge_up_zero]
  | succ L ih =>
    intro u N m xs ns hu hua hb hN hMN hmM hns hdis
    obtain ⟨hn0, hax0, hxb0, hD0⟩ := hns 0 (Nat.succ_pos L)
    have hD0' : Par.V k * (Par.e k t * ns 0) / 2 = M * (u / 2) := by rw [hD0]; norm_num
    have hm0 : m ≤ M := by simpa using hmM 0 (Nat.succ_pos L)
    have hs : 0 < u / 2 := by linarith
    have hN' : (N : ℝ) * (u / 2) ≤ 1 := hN.le
    have hx0 : 0 ≤ xs 0 := by linarith
    have hx1 : xs 0 + Par.e k t * ns 0 < 1 := by linarith
    have hab : a ≤ b := by
      have : 0 ≤ Par.e k t * ns 0 := by
        simp only [Par.e, Par.w, Par.rho, Par.H, Par.K, Par.m]; positivity
      linarith
    obtain ⟨g1b, g1p⟩ := Edge_grid_ok (fun q => decide (q % (2 * M) < m)) hs hN'
    obtain ⟨g3b, g3p⟩ :=
      Edge_grid_ok (fun q => decide (M ≤ q % (2 * M) ∧ q % (2 * M) < M + m)) hs hN'
    obtain ⟨ms1, msf, ms2, nc, hv, hc, hIn, hAW, hR⟩ := hH k J t (ns 0) a b (xs 0) u _ _ hk hn0
      hu hua hax0 hxb0 hb g1b g1p g3b g3p
    obtain ⟨ss', hv', hIn', hc', hw', hCalls', ops, hSafe, hGrid, hOpWidth, hArm, hR'⟩ := ih (u / 2) (2 * N) (2 * m) (fun j => xs (j + 1))
      (fun j => ns (j + 1)) hs (by linarith) (by linarith) (by push_cast; linear_combination hN)
      (dvd_mul_of_dvd_right hMN 2)
      (fun j hj => by have := hmM (j + 1) (by omega); rw [pow_succ] at this; linarith)
      (fun j hj => by
        obtain ⟨a1, a2, a3, a4⟩ := hns (j + 1) (by omega)
        exact ⟨a1, a2, a3, by rw [a4]; ring⟩)
      (fun i hi j hj hij => hdis (i + 1) (by omega) (j + 1) (by omega) (by omega))
    let g₁ := Edge_grid N (fun q => decide (q % (2 * M) < m)) (u / 2)
    let g₂ := Edge_grid N (fun q => decide (M ≤ q % (2 * M) ∧ q % (2 * M) < M + m)) (u / 2)
    let firstTrace := Edge_halving_trace a b (xs 0) u (ns 0) g₁ g₂
    refine ⟨Edge_halvProg ms1 msf ms2 (xs 0) nc ++ ss', fun μ h => ?_, fun S h => ?_, ?_, ?_, ?_,
      firstTrace ++ ops, ?_, ?_, ?_, ?_, fun R hRf Y HY hP => ?_⟩
    · rcases List.mem_append.1 h with h | h
      exacts [(hv μ (Edge_halvProg_move h)).2, hv' μ h]
    · rcases List.mem_append.1 h with h | h
      · rw [Edge_halvProg_call h]; exact hIn
      · exact hIn' S h
    · rw [List.map_append, List.sum_append, Edge_halvProg_cost, Finset.sum_range_succ',
        Finset.sum_range_succ']
      obtain ⟨c0, hc0⟩ := hMN
      have hM : 0 < M := by
        rcases Nat.eq_zero_or_pos M with h | h
        · rw [hc0, h] at hN; simp at hN
        · exact h
      have hMc : (M : ℝ) * c0 * u = 1 := by
        have h' := hN; rw [hc0] at h'; push_cast at h'; linear_combination h'
      have l1 : (Edge_grid N (fun q => decide (q % (2 * M) < m)) (u / 2)).length = c0 * m := by
        rw [hc0]; exact Edge_grid_length M m c0 (by omega) _
      have l3 : (Edge_grid N (fun q => decide (M ≤ q % (2 * M) ∧ q % (2 * M) < M + m))
          (u / 2)).length = c0 * m := by
        rw [hc0]; exact Edge_grid_band_length M m c0 hm0 _
      rw [l1, l3] at hc
      push_cast at hc
      have k2 : ((c0 : ℝ) * m + c0 * m) * (10 * u * (b - a + u)) =
          20 * ((m : ℝ) * 2 ^ 0) * (b - a + u / 2 ^ 0) / M := by
        rw [eq_div_iff (by positivity)]
        simp only [pow_zero, mul_one, div_one]
        linear_combination (20 * m * (b - a + u)) * hMc
      have hsum : ∑ j ∈ Finset.range L, 20 * (((2 * m : ℕ) : ℝ) * 2 ^ j) * (b - a + u / 2 / 2 ^ j) /
          M = ∑ j ∈ Finset.range L, 20 * ((m : ℝ) * 2 ^ (j + 1)) * (b - a + u / 2 ^ (j + 1)) / M :=
        Finset.sum_congr rfl fun j _ => by push_cast; ring
      rw [hsum] at hc'
      linarith
    · rw [List.map_append, List.sum_append, Edge_halvProg_width, hAW, hw',
        Finset.sum_range_succ']
      ring
    · intro S h
      rcases List.mem_append.1 h with h | h
      · exact ⟨0, Nat.succ_pos L, nc, Edge_halvProg_call h, by
          rw [Edge_halvProg_call h]; exact hAW⟩
      · obtain ⟨j, hj, nc', heq, hw⟩ := hCalls' S h
        exact ⟨j + 1, by omega, nc', heq, hw⟩
    · intro s r hs op hop
      rcases List.mem_append.1 hop with hop | hop
      · exact Edge_halving_trace_colorSafe hu hua hax0 hxb0 hb hN hMN hs op hop
      · apply hSafe s (2 * r) _ op hop
        rw [hs]
        push_cast
        ring
    · intro ng E hNGrid hE hAg hBg hUg hXsg op hop
      rcases List.mem_append.1 hop with hop | hop
      · have hhalf : Edge_onGrid (Par.e k t / 2) (u / 2) := by
          have eq : u / 2 = (2 : ℝ) ^ L * (u / 2 ^ (L + 1)) := by
            rw [pow_succ]
            field_simp
          rw [eq]
          simpa only [Nat.cast_pow, Nat.cast_ofNat] using Edge_onGrid_nat_mul (2 ^ L) hUg
        exact Edge_halving_trace_gridSafe hNGrid hu hua hax0 hxb0 hb hAg hBg
          (hXsg 0 (Nat.succ_pos L)) hhalf hE op hop
      · refine hGrid ng E hNGrid ((Edge_grid_column_mono (by linarith) (by linarith)).trans hE)
          hAg hBg ?_ (fun j hj => hXsg (j + 1) (by omega)) op hop
        rw [show u / 2 / 2 ^ L = u / 2 ^ (L + 1) by ring]
        exact hUg
    · simp only [firstTrace, List.map_append, List.sum_append, Edge_halving_trace, List.map_cons, List.sum_cons,
        List.map_nil, List.sum_nil, Edge_square_action, EdgeAction.width, hOpWidth,
        Finset.sum_range_succ']
      ring
    · intro l r har hlb hPos op hop
      rcases List.mem_append.1 hop with hop | hop
      · simp only [firstTrace, Edge_halving_trace, List.mem_cons, List.not_mem_nil, or_false] at hop
        have he0 : 0 ≤ Par.e k t * ns 0 := by
          simp only [Par.e, Par.w, Par.rho, Par.H, Par.K, Par.m]
          positivity
        have hab : a ≤ b := by linarith
        rcases hop with rfl | rfl | rfl
        · apply Edge_square_armSafe (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
            har hlb hab (by linarith)
        · exact ⟨by linarith, by linarith, (hPos 0 (Nat.succ_pos L)).1,
            (hPos 0 (Nat.succ_pos L)).2, by linarith⟩
        · apply Edge_square_armSafe (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
            har hlb hab (by linarith)
      · exact hArm l r har hlb (fun j hj => hPos (j + 1) (by omega)) op hop
    -- the sets
    have hT : AgreeOn (compose (run R (Edge_halvProg ms1 msf ms2 (xs 0) nc) Y) '' Y)
        (Edge_halvTarget k J t (ns 0) a b (xs 0) u
          (Edge_grid N (fun q => decide (q % (2 * M) < m)) (u / 2))
          (Edge_grid N (fun q => decide (M ≤ q % (2 * M) ∧ q % (2 * M) < M + m)) (u / 2)) Y)
        univ := (hR R hRf Y (hP 0 (Nat.succ_pos L))).2.1
    obtain ⟨hV, -, hLf, hRt⟩ := hR R hRf Y (hP 0 (Nat.succ_pos L))
    have hprep := Edge_halving_prepared (J := J) hu hua hax0 hxb0 hb hN hMN hm0 hD0' HY
    have HY1 : ∀ q < 2 * N, q % (2 * M) < 2 * m →
        AgreeOn (compose (run R (Edge_halvProg ms1 msf ms2 (xs 0) nc) Y) '' Y)
          (stripes (Par.e k t)) (rect (a - u / 2) (q * (u / 2 / 2)) (u / 2 / 2) (u / 2 / 2)) ∧
        AgreeOn (compose (run R (Edge_halvProg ms1 msf ms2 (xs 0) nc) Y) '' Y)
          (stripes (Par.e k t)) (rect (a - u / 2 / 2) (q * (u / 2 / 2)) (u / 2 / 2) (u / 2 / 2)) := by
      intro q hq hqm
      have hq2 : q / 2 < N := by omega
      have hqm2 : q / 2 % M < m := by
        rw [← Nat.mod_mul_right_div_self]
        generalize q % (2 * M) = r at hqm ⊢
        omega
      have big : AgreeOn (compose (run R (Edge_halvProg ms1 msf ms2 (xs 0) nc) Y) '' Y)
          (stripes (Par.e k t)) (rect (a - u / 2) (((q / 2 : ℕ) : ℝ) * (u / 2)) (u / 2) (u / 2)) :=
        Edge_agree_trans (Edge_agree_mono hT (subset_univ _)) (hprep (q / 2) hq2 hqm2)
      have c1 : 2 * ((q / 2 : ℕ) : ℝ) ≤ q := by exact_mod_cast (show 2 * (q / 2) ≤ q by omega)
      have c2 : (q : ℝ) ≤ 2 * ((q / 2 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (show q ≤ 2 * (q / 2) + 1 by omega)
      have hu4 : (0 : ℝ) ≤ u / 2 / 2 := by positivity
      have y3 : ((q / 2 : ℕ) : ℝ) * (u / 2) ≤ q * (u / 2 / 2) :=
        calc ((q / 2 : ℕ) : ℝ) * (u / 2) = 2 * ((q / 2 : ℕ) : ℝ) * (u / 2 / 2) := by ring
          _ ≤ q * (u / 2 / 2) := mul_le_mul_of_nonneg_right c1 hu4
      have y4 : (q : ℝ) * (u / 2 / 2) + u / 2 / 2 ≤ ((q / 2 : ℕ) : ℝ) * (u / 2) + u / 2 :=
        calc (q : ℝ) * (u / 2 / 2) + u / 2 / 2
            ≤ (2 * ((q / 2 : ℕ) : ℝ) + 1) * (u / 2 / 2) + u / 2 / 2 := by
              have := mul_le_mul_of_nonneg_right c2 hu4; linarith
          _ = ((q / 2 : ℕ) : ℝ) * (u / 2) + u / 2 := by ring
      exact ⟨Edge_agree_mono big (Edge_rect_sub (by linarith) (by linarith) y3 y4),
        Edge_agree_mono big (Edge_rect_sub (by linarith) (by linarith) y3 y4)⟩
    have keep0 : ∀ (α β : ℝ) (Z : Set TwoTorus), a ≤ α → β ≤ b →
        (β ≤ xs 0 ∨ xs 0 + Par.e k t * ns 0 ≤ α) →
        (∀ z, up (Par.V k * (Par.e k t * ns 0) / 2) z ∈ Z ↔ z ∈ Z) → AgreeOn Y Z (column α β) →
        AgreeOn (compose (run R (Edge_halvProg ms1 msf ms2 (xs 0) nc) Y) '' Y) Z (column α β) :=
      fun α β Z h1 h2 h3 h4 h5 => Edge_agree_trans (Edge_agree_mono hT (subset_univ _))
        (Edge_halv_keep hu hua hb g1b g3b h1 h2 hx0 hx1 h3 h4 h5)
    have hP1 : ∀ j < L, AgreeOn (compose (run R (Edge_halvProg ms1 msf ms2 (xs 0) nc) Y) '' Y)
        (stripes (Par.e k t)) (column (xs (j + 1)) (xs (j + 1) + Par.e k t * ns (j + 1))) :=
      fun j hj => keep0 _ _ _ (hns (j + 1) (by omega)).2.1 (hns (j + 1) (by omega)).2.2.1
        (hdis (j + 1) (by omega) 0 (Nat.succ_pos L) (by omega)) (Edge_shift_stripes_e k t (ns 0))
        (hP (j + 1) (by omega))
    obtain ⟨hV2, htrace, hlev, hF2, hK2, hL2, hR2, hEL2, hER2⟩ := hR' R hRf _ HY1 hP1
    have eh : ((2 * m : ℕ) : ℝ) * (u / 2 / 2) = m * (u / 2) := by push_cast; ring
    have en : 2 * N / (2 * M) = 2 * (N / (2 * M)) := Nat.mul_div_assoc 2 hMN
    have hS' : ∑ j ∈ Finset.range L, Par.V k * (Par.e k t * ns (j + 1)) / 2 =
        M * (u / 2) - M * (u / 2 ^ (L + 1)) := by
      rw [Finset.sum_congr rfl fun j hj =>
        (hns (j + 1) (by have := Finset.mem_range.1 hj; omega)).2.2.2]
      exact Edge_geom2 M u L
    rw [Edge_run_append, Edge_image2]
    refine ⟨fun μ h => ?_, ?_, fun q hq hqm => ?_, fun j hj => ?_, fun α β Z h1 h2 h3 h4 h5 => ?_,
      fun z h0 h1 => ?_, fun z h => ?_, ?_, ?_⟩
    · rcases List.mem_append.1 h with h | h
      exacts [hV μ h, hV2 μ h]
    · have ready := Edge_halving_trace_ready (J := J) (g₂ := g₂) hu hua hax0 hxb0 hb g1b (hP 0 (Nat.succ_pos L))
      have first : Edge_trace_matches k J t firstTrace Y _ :=
        ⟨ready, by simpa only [firstTrace, Edge_halving_trace_image, g₁, g₂] using hT⟩
      exact Edge_trace_matches_append first htrace
    · have := hlev q (by rw [show 2 * N * 2 ^ L = N * 2 ^ (L + 1) by ring]; exact hq)
        (by rw [show 2 * m * 2 ^ L = m * 2 ^ (L + 1) by ring]; exact hqm)
      rwa [show u / 2 / 2 ^ L = u / 2 ^ (L + 1) by ring] at this
    · rcases j with _ | j
      · exact hK2 (xs 0) (xs 0 + Par.e k t * ns 0) (Par.F k J) hax0 hxb0
          (fun j hj => hdis 0 (Nat.succ_pos L) (j + 1) (by omega) (by omega))
          (fun j _ z => Edge_shift_stripes_F k J t (ns (j + 1)) ht z)
          (Edge_agree_trans (Edge_agree_mono hT (subset_univ _))
            (Edge_halv_part hu hua hax0 hxb0 hb g1b g3b))
      · exact hF2 j (by omega)
    · exact hK2 α β Z h1 h2 (fun j hj => h3 (j + 1) (by omega)) (fun j hj => h4 (j + 1) (by omega))
        (keep0 α β Z h1 h2 (h3 0 (Nat.succ_pos L)) (h4 0 (Nat.succ_pos L)) h5)
    · rw [compose_append, hLf z h0 h1, hL2 z h0 (by linarith)]
    · rw [compose_append, hRt z h, hR2 (down (Par.V k * (Par.e k t * ns 0) / 2) z)
        (show b + u / 2 / 2 < rep z.1 by linarith),
        Edge_down_down]
      congr 1
      rw [Finset.sum_range_succ']
      ring
    · -- tex 300: left of `a`, the wrong tiles lie in the rectangles of the halvings
      refine Edge_agree_trans (Edge_agree_mono hEL2 fun z hz => ⟨hz.1, hz.2.1, fun j hj => ?_⟩)
        (Edge_agree_trans (Edge_agree_mono hT (subset_univ _))
          (Edge_agree_of_eq_on fun z hz => ?_))
      · rw [Edge_errL_succ a u _ _ M _ _ j eh en]; exact hz.2.2 (j + 1) (by omega)
      · exact Edge_halv_errL_grid hu hax0 hxb0 hb hN' hMN hz.1 hz.2.1 (hz.2.2 0 (Nat.succ_pos L))
    · -- right of `b`, the same after the moves down
      refine Edge_agree_trans (Edge_agree_mono hER2 fun z hz => ⟨hz.1, fun j hj => ?_⟩)
        (Edge_agree_trans (Edge_agree_mono (Edge_agree_upPre
          (∑ j ∈ Finset.range L, Par.V k * (Par.e k t * ns (j + 1)) / 2)
          hT) fun _ _ => trivial)
          (Edge_agree_of_eq_on fun z hz => ?_))
      · rw [Edge_errR_succ b u _ _ M _ _ j L eh en]; exact hz.2 (j + 1) (by omega)
      · refine (Edge_halv_errR_grid hu hua hax0 hxb0 hb hN' hMN hD0' hS' hz.1
          (hz.2 0 (Nat.succ_pos L))).trans ?_
        simp only [mem_setOf_eq]
        rw [Finset.sum_range_succ' _ L]

end TwoThirds
