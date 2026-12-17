import TwoThirds.EdgeCoverList

/-! # A cover of every possibly wrong ordinary pair at a center -/

noncomputable section

open Set

namespace TwoThirds

open Superexponential (TwoTorus column)

namespace EdgeCover

theorem full_grid_exponent {k t n : ℕ} (hn : n ≤ 8 * Par.Lambda k)
    (h : n ≤ t + 9 * k + 169) :
    N k t = 2 ^ n * (N k t / 2 ^ n) := by
  obtain ⟨q, hq⟩ := show 2 ^ n ∣ N k t from
    ⟨2 ^ (t + 9 * k + 169 - n), by rw [N, ← pow_add, Nat.add_sub_of_le h]⟩
  rw [hq, Nat.mul_div_cancel_left _ (by positivity)]

/-- The possible horizontal excursion of a round is far smaller than
the half-width of its ordinary column. -/
theorem scales (k t : ℕ) (hk : 3 ≤ k) :
    (2 : ℝ) ^ (W k + 3) * (Par.e k t / 2) = 8 * Par.w k t ∧
    (∀ i < k - 2, (2 : ℝ) ^ (P k i + 3) * (Par.e k t / 2) = 8 * edgeP k t (i + 1)) ∧
    8 * edgeP k t (k - 2) ≤ Par.rho k t / 2 ∧
    Par.w k t ≤ edgeP k t (k - 2) := by
  refine ⟨?_, fun i hi => ?_, ?_, ?_⟩
  · rw [pow_add, mul_right_comm, W_tile]
    norm_num [mul_comm]
  · rw [pow_add, mul_right_comm, P_tile]
    norm_num [mul_comm]
  · have hp : 0 < edgeP k t (k - 2) := by
      rw [Edge_P_eq]
      exact mul_pos (by positivity) (Edge_w_pos k t)
    linarith [Edge_P_small k t]
  · rw [Edge_P_eq]
    exact le_mul_of_one_le_left (Edge_w_pos k t).le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by norm_num))

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 2048 in
theorem cover_correct {k t center : ℕ} (hk : 3 ≤ k) {κ θ : ℝ}
    (hc : (center : ℝ) * (Par.e k t / 2) = κ + Par.w k t / 2)
    (hθ : Edge_onGrid (Par.e k t / 2) θ)
    (h₀ : 0 ≤ κ + Par.w k t / 2 - Par.rho k t / 4)
    (h₁ : κ + Par.w k t / 2 + Par.rho k t / 4 ≤ 1) :
    ∃ Q : List Box,
      (∀ q ∈ Q, 1 ≤ q.2.2 ∧ q.1 + 2 ^ q.2.2 ≤ N k t ∧ q.2.1 + 2 ^ q.2.2 ≤ N k t ∧
        q.2.2 ≤ 8 * Par.Lambda k ∧
        κ + Par.w k t / 2 - Par.rho k t / 4 ≤ (q.1 : ℝ) * (Par.e k t / 2) ∧
        (q.1 : ℝ) * (Par.e k t / 2) + 2 ^ q.2.2 * (Par.e k t / 2) ≤
          κ + Par.w k t / 2 + Par.rho k t / 4) ∧
      (Q.map (area (Par.e k t))).sum ≤ 3080 * Par.w k t * (Par.Lambda k : ℝ) ∧
      (∀ i j, i < N k t → 2 * center - 1 - i < N k t → i ≤ 2 * center - 1 → j < N k t →
        (∃ z ∈ Edge_tile (Par.e k t) i j, ¬ Edge_okL k t κ z) ∨
          (∃ z ∈ Edge_tile (Par.e k t) (2 * center - 1 - i) j,
            ¬ Edge_okR k t κ (k - 2) (up θ z)) →
        ∃ q ∈ Q, Edge_inSq q.1 q.2.1 q.2.2 i j ∧ Edge_inSq q.1 q.2.1 q.2.2 (2 * center - 1 - i) j) := by
  classical
  let s := Par.e k t / 2
  let w := Par.w k t
  let ρ := Par.rho k t
  let M := N k t
  have hMpos : 0 < M := by unfold M N; positivity
  let u := κ + w / 2
  let mate (i : ℕ) := 2 * center - 1 - i
  have he : 0 < Par.e k t := Sec4_e_pos _ _
  have hw := Edge_w_pos k t
  have hM : (M : ℝ) * s = 1 := N_tile k t
  obtain ⟨hstrip, hfixed, hpmax, hwmax⟩ := scales k t hk
  have win (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ t + 9 * k + 169) (hN' : n ≤ 8 * Par.Lambda k)
      (hx : (2 : ℝ) ^ n * s ≤ ρ / 2) :
      Edge_coverStart center n + 2 ^ n ≤ M ∧
        (Edge_coverStart center n : ℝ) * s = u - (2 : ℝ) ^ n * s / 2 ∧
        M = 2 ^ n * (M / 2 ^ n) := by
    have size := Edge_center_window he hM hn (by rw [hc]; exact h₀) (by rw [hc]; exact h₁) hx
    exact ⟨size.1, by rw [size.2, hc], full_grid_exponent hN' hn'⟩
  have stripWin := win (W k + 3) (by unfold W; omega) (by unfold W; omega)
    ((exponents (k := k) (i := 0) (by omega) 0).1) (by rw [hstrip]; linarith)
  have fixedWin (i : ℕ) (hi : i < k - 2) :=
    win (P k i + 3) (by unfold P W; omega) (by unfold P W; omega) (exponents hi 0).2.1
      (by rw [hfixed i hi]; linarith [Edge_P_mono k t (show i + 1 ≤ k - 2 by omega)])
  have halfWin (i j : ℕ) (hi : i < k - 2) :=
    win (halfExp k i j) (by unfold halfExp; omega) (by unfold halfExp P W; omega) (exponents hi j).2.2
      (by
        rw [half_side]
        have hp := Edge_P_mono k t (show i + 1 ≤ k - 2 by omega)
        have hle := div_le_self (show 0 ≤ edgeP k t (i + 1) by rw [Edge_P_eq]; positivity)
          (show (1 : ℝ) ≤ 2 ^ j from one_le_pow₀ (by norm_num))
        have := max_le hwmax (hle.trans hp)
        linarith)
  let startR (i j : ℕ) : ℝ := -θ - Edge_tailD k t i (k - 2)
  let start (i j : ℕ) (f : Fin 4) : ℝ :=
    if f = 0 then 0 else
    if f = 1 then edgeD k t (i + 1) / 2 ^ (j + 1) else
    if f = 2 then startR i j else startR i j - edgeD k t (i + 1) / 2 ^ j
  have start_grid (i j : ℕ) (hi : i < k - 2) (hj : j < 11 + k) (f : Fin 4) :
      Edge_onGrid s (start i j f) := by
    have dp (j' : ℕ) (hj' : j' ≤ 11 + k) : Edge_onGrid s (edgeD k t (i + 1) / 2 ^ j') := by
      refine ⟨2 ^ (11 + k + P k i - j'), ?_⟩
      simpa using (Edge_phase_period_grid (k := k) (t := t) hi (by omega : j' ≤ 11 + k + P k i)).symm
    have hz : Edge_onGrid s 0 := ⟨0, by simp⟩
    have hr : Edge_onGrid s (startR i j) :=
      Edge_onGrid_sub (by simpa only [zero_sub] using Edge_onGrid_sub hz hθ) (Edge_tailD_grid k t le_rfl)
    change Edge_onGrid s (start i j f)
    unfold start
    split_ifs
    · exact hz
    · exact dp (j + 1) (by omega)
    · exact hr
    · exact Edge_onGrid_sub hr (dp j hj.le)
  let starts (i j : ℕ) (f : Fin 4) : ℤ :=
    if h : i < k - 2 ∧ j < 11 + k then (start_grid i j h.1 h.2 f).choose else 0
  have starts_eq (i j : ℕ) (hi : i < k - 2) (hj : j < 11 + k) (f : Fin 4) :
      start i j f = (starts i j f : ℝ) * s := by
    simp only [starts, dif_pos (And.intro hi hj)]
    exact (start_grid i j hi hj f).choose_spec
  let Q := boxes k t center starts
  refine ⟨Q, ?_, areas_boxes t center hk starts, ?_⟩
  · intro q hq
    have extend {n : ℕ} (hn : 1 ≤ n) (he : n ≤ 8 * Par.Lambda k)
        (hAL : (2 : ℝ) ^ n * s ≤ ρ / 2)
        (hs : Edge_coverStart center n + 2 ^ n ≤ M)
        (hstart : (Edge_coverStart center n : ℝ) * s = u - (2 : ℝ) ^ n * s / 2)
        (hq₁ : q.1 = Edge_coverStart center n) (hq₂ : q.2.2 = n)
        (hq₃ : q.2.1 + 2 ^ n ≤ M) :
        1 ≤ q.2.2 ∧ q.1 + 2 ^ q.2.2 ≤ M ∧ q.2.1 + 2 ^ q.2.2 ≤ M ∧
          q.2.2 ≤ 8 * Par.Lambda k ∧ u - ρ / 4 ≤ (q.1 : ℝ) * s ∧
          (q.1 : ℝ) * s + 2 ^ q.2.2 * s ≤ u + ρ / 4 := by
      rw [hq₁, hq₂, hstart]
      exact ⟨hn, hs, hq₃, he, by linarith, by linarith⟩
    rcases List.mem_append.1 hq with hq | hq
    · obtain ⟨h1, h2, h3⟩ := full_mem hq
      rw [← stripWin.2.2] at h3
      exact extend (by unfold W; omega) ((exponents (i := 0) (by omega) 0).1)
        (by rw [hstrip]; linarith) stripWin.1 stripWin.2.1 h1 h2 h3
    obtain ⟨i, hi, hq⟩ := List.mem_flatMap.1 hq
    have hi' := List.mem_range.1 hi
    rcases List.mem_append.1 hq with hq | hq
    · have wv := fixedWin i hi'
      have hb : 0 < M / 2 ^ (P k i + 3) := by
        by_contra! hn
        have hz := wv.2.2
        rw [Nat.eq_zero_of_le_zero hn, mul_zero] at hz
        omega
      obtain ⟨h1, h2, h3⟩ := window_mem (k := k) (t := t) (center := center) (n := P k i + 3)
        (by unfold P W; omega) hb (by
          change Edge_coverStart center (P k i + 3) + 2 ^ (P k i + 3) ≤ 2 ^ (P k i + 3) * (M / 2 ^ (P k i + 3))
          rw [← wv.2.2]
          exact wv.1) hq
      rw [← wv.2.2] at h3
      exact extend (by unfold P W; omega) (exponents hi' 0).2.1
        (by rw [hfixed i hi']; linarith [Edge_P_mono k t (show i + 1 ≤ k - 2 by omega)])
        wv.1 wv.2.1 h1 h2 h3
    · obtain ⟨j, hj, hq⟩ := List.mem_flatMap.1 hq
      obtain ⟨l, hl, hq⟩ := List.mem_flatten.1 hq
      obtain ⟨f, rfl⟩ := List.mem_ofFn.1 hl
      have wv := halfWin i j hi'
      have hb : 0 < M / 2 ^ halfExp k i j := by
        by_contra! hn
        have hz := wv.2.2
        rw [Nat.eq_zero_of_le_zero hn, mul_zero] at hz
        omega
      obtain ⟨h1, h2, h3⟩ := window_mem (k := k) (t := t) (center := center) (n := halfExp k i j)
        (by unfold halfExp; omega) hb (by
          change Edge_coverStart center (halfExp k i j) + 2 ^ halfExp k i j ≤
            2 ^ halfExp k i j * (M / 2 ^ halfExp k i j)
          rw [← wv.2.2]
          exact wv.1) hq
      rw [← wv.2.2] at h3
      exact extend (by unfold halfExp; omega) (exponents hi' j).2.2
        (by
          rw [half_side]
          have hp := Edge_P_mono k t (show i + 1 ≤ k - 2 by omega)
          have hle := div_le_self (show 0 ≤ edgeP k t (i + 1) by rw [Edge_P_eq]; positivity)
            (show (1 : ℝ) ≤ 2 ^ j from one_le_pow₀ (by norm_num))
          have := max_le hwmax (hle.trans hp)
          linarith)
        wv.1 wv.2.1 h1 h2 h3
  · intro i j hi hi' hij hj hwrong
    have hswap : mate (mate i) = i := Nat.sub_sub_self hij
    have sides (n r : ℕ) (hn : 1 ≤ n) (hw : Edge_coverStart center n + 2 ^ n ≤ M)
        (hs : (Edge_coverStart center n : ℝ) * s = u - (2 : ℝ) ^ n * s / 2)
        (hir : r < M) {z : TwoTorus} (ht : z ∈ Edge_tile (Par.e k t) r j)
        (hl : u - (2 : ℝ) ^ n * s / 2 ≤ rep z.1) (hr : rep z.1 ≤ u + (2 : ℝ) ^ n * s / 2) :
        (Edge_coverStart center n ≤ r ∧ r < Edge_coverStart center n + 2 ^ n) ∧
          (Edge_coverStart center n ≤ mate r ∧ mate r < Edge_coverStart center n + 2 ^ n) :=
      Edge_cover_columns he hM hn hw (by rw [hc]; exact hs) hir ht
        (by rwa [hc]) (by rwa [hc])
    have membership {q : Box} {a b : ℕ} (ha : a < k - 2) (hb : b < 11 + k) (f : Fin 4)
        (hq : q ∈ halfBoxes k t center a b (starts a b f)) : q ∈ Q := by
      refine List.mem_append.2 (Or.inr (List.mem_flatMap.2 ⟨a, List.mem_range.2 ha, ?_⟩))
      exact List.mem_append.2 (Or.inr (List.mem_flatMap.2 ⟨b, List.mem_range.2 hb,
        List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨f, rfl⟩, hq⟩⟩))
    have half (a b r : ℕ) (ha : a < k - 2) (hb : b < 11 + k)
        (f : Fin 4) (hr : r < M) {x v : ℝ} {z : TwoTorus}
        (ht : z ∈ Edge_tile (Par.e k t) r j)
        (hx : u - 4 * max w (edgeP k t (a + 1) / 2 ^ b) ≤ x)
        (hv : x + v ≤ u + 4 * max w (edgeP k t (a + 1) / 2 ^ b))
        (hz : z ∈ Edge_bands x v (start a b f) (edgeP k t (a + 1))
          (edgeD k t (a + 1) / 2 ^ b) (periods k t a * 2 ^ b)) :
        ∃ q ∈ Q, Edge_inSq q.1 q.2.1 q.2.2 r j ∧ Edge_inSq q.1 q.2.1 q.2.2 (mate r) j := by
      have hscale : (2 : ℝ) ^ halfExp k a b * s / 2 =
          4 * max w (edgeP k t (a + 1) / 2 ^ b) := by
        rw [half_side]
        ring
      have window := halfWin a b ha
      have left_nonneg : 0 ≤ x := by
        have hstart : (0 : ℝ) ≤ (Edge_coverStart center (halfExp k a b) : ℝ) * s :=
          mul_nonneg (Nat.cast_nonneg _) (half_pos he).le
        rw [window.2.1, hscale] at hstart
        exact hstart.trans hx
      have right_le : x + v ≤ 1 := by
        have hup := mul_le_mul_of_nonneg_right (show
          (((Edge_coverStart center (halfExp k a b) + 2 ^ halfExp k a b : ℕ) : ℝ)) ≤ M
          by exact_mod_cast window.1) (half_pos he).le
        push_cast at hup
        rw [add_mul, window.2.1, hM] at hup
        change u - (2 : ℝ) ^ halfExp k a b * s / 2 + (2 : ℝ) ^ halfExp k a b * s ≤ 1 at hup
        linarith only [hup, hscale, hv]
      obtain ⟨y, hy, hz'⟩ := mem_iUnion₂.1 hz
      have hrep := Edge_rect_x left_nonneg right_le hz'
      have hbnd := sides _ r (by unfold halfExp; omega) window.1 window.2.1 hr ht
        (by rw [hscale]; linarith [hrep.1]) (by rw [hscale]; linarith [hrep.2])
      rw [starts_eq a b ha hb f, ← P_tile k t a,
        ← Edge_phase_period_grid (k := k) (t := t) ha (by omega : b ≤ 11 + k + P k a)] at hz
      push_cast at hz
      have hz'' : z ∈ Edge_bands x v ((starts a b f : ℝ) * s) (((2 ^ P k a : ℕ) : ℝ) * s)
          (((2 ^ (11 + k + P k a - b) : ℕ) : ℝ) * s) (periods k t a * 2 ^ b) := by
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using hz
      obtain ⟨q, hq, hq₁, hq₂⟩ := Edge_phaseSquares_observed he hM window.2.2 hj hbnd.1 hbnd.2 ht hz''
      exact ⟨q, membership ha hb f hq, hq₁, hq₂⟩
    rcases hwrong with ⟨z, hT, hbad⟩ | ⟨z, hT, hbad⟩
    · unfold Edge_okL at hbad
      simp only [not_forall, Classical.not_imp, not_and_or, not_not] at hbad
      obtain ⟨a, ha, hzBand | hzHalv | hzCol⟩ := hbad
      · let p := edgeP k t (a + 1)
        have hpw : w ≤ p := by
          dsimp [p, w]
          rw [Edge_P_eq]
          exact le_mul_of_one_le_left hw.le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by norm_num))
        have hp₁ : edgeP k t 1 ≤ p := Edge_P_mono k t (show 1 ≤ a + 1 by omega)
        have hp₁0 : 0 ≤ edgeP k t 1 := by
          rw [Edge_P_eq]
          exact mul_nonneg (by positivity) hw.le
        have wv := fixedWin a ha
        have hscale : (2 : ℝ) ^ (P k a + 3) * s = 8 * p := hfixed a ha
        obtain ⟨y, hy, hz⟩ := mem_iUnion₂.1 hzBand
        have hx : 0 ≤ κ - w - 2 * p + edgeP k t 1 := by
          have hz0 : (0 : ℝ) ≤ (Edge_coverStart center (P k a + 3) : ℝ) * s :=
            mul_nonneg (Nat.cast_nonneg _) (half_pos he).le
          rw [wv.2.1, hscale] at hz0
          change (0 : ℝ) ≤ κ + w / 2 - (8 * p) / 2 at hz0
          linarith only [hz0, hpw, hp₁0, hw]
        have hR : κ - w - 2 * p + edgeP k t 1 + 2 * p ≤ 1 := by
          have hp : p ≤ edgeP k t (k - 2) := Edge_P_mono k t (show a + 1 ≤ k - 2 by omega)
          have hw' : 0 < w := hw
          change κ + w / 2 + ρ / 4 ≤ 1 at h₁
          change 8 * edgeP k t (k - 2) ≤ ρ / 2 at hpmax
          linarith only [hp, hp₁, hpmax, h₁, hw', hpw]
        have hrep := Edge_rect_x hx hR hz
        have hhor := sides _ i (by unfold P W; omega) wv.1 wv.2.1 hi hT
          (by rw [hscale]; dsimp [u]; linarith only [hrep.1, hpw, hp₁0, hw])
          (by rw [hscale]; dsimp [u]; linarith only [hrep.2, hp₁, hpw, hw])
        have hband : z ∈ Edge_bands (κ - w - 2 * p + edgeP k t 1) (2 * p) ((0 : ℤ) * s)
            (((2 * 2 ^ P k a : ℕ) : ℝ) * s) (((2 ^ (11 + k + P k a) : ℕ) : ℝ) * s)
            (periods k t a) := by
          have hD : (2 : ℝ) ^ (11 + k + P k a) * s = edgeD k t (a + 1) := by
            simpa only [Nat.sub_zero, pow_zero, div_one, Nat.cast_pow, Nat.cast_ofNat] using
              Edge_phase_period_grid (k := k) (t := t) (j := 0) ha (by omega)
          push_cast
          rw [mul_assoc, P_tile]
          rw [hD, zero_mul]
          exact mem_iUnion₂.2 ⟨y, hy, by simpa only [zero_add] using hz⟩
        obtain ⟨q, hq, hq₁, hq₂⟩ := Edge_phaseSquares_observed he hM wv.2.2 hj hhor.1 hhor.2 hT hband
        exact ⟨q, List.mem_append.2 (Or.inr (List.mem_flatMap.2
          ⟨a, List.mem_range.2 ha, List.mem_append.2 (Or.inl hq)⟩)), hq₁, hq₂⟩
      · obtain ⟨b, hb, hzHalv⟩ := hzHalv
        let p := edgeP k t (a + 1)
        have hp0 : 0 ≤ p := by dsimp [p]; rw [Edge_P_eq]; exact mul_nonneg (by positivity) hw.le
        have hW := le_max_left w (p / 2 ^ b)
        have hP := le_max_right w (p / 2 ^ b)
        have hu : p / 2 ^ (b + 1) ≤ p / 2 ^ b := Edge_div_pow_mono hp0 (by omega)
        rcases Edge_left_error_bands ha hzHalv with h | h
        · refine half a b i ha hb 0 hi (x := κ - w - p / 2 ^ b) (v := p / 2 ^ (b + 1)) hT ?_ ?_ ?_
          · change κ + w / 2 - 4 * max w (p / 2 ^ b) ≤ κ - w - p / 2 ^ b
            linarith only [hW, hP, hw]
          · change κ - w - p / 2 ^ b + p / 2 ^ (b + 1) ≤ κ + w / 2 + 4 * max w (p / 2 ^ b)
            linarith only [hW, hP, hw, hu]
          · simpa [start] using h
        · refine half a b i ha hb 1 hi (x := κ - w - p / 2 ^ (b + 1)) (v := p / 2 ^ (b + 1)) hT ?_ ?_ ?_
          · change κ + w / 2 - 4 * max w (p / 2 ^ b) ≤ κ - w - p / 2 ^ (b + 1)
            linarith only [hW, hP, hw, hu]
          · change κ - w - p / 2 ^ (b + 1) + p / 2 ^ (b + 1) ≤ κ + w / 2 + 4 * max w (p / 2 ^ b)
            linarith only [hW, hw]
          · simpa [start] using h
      · have hbo := Edge_B_le k t (a + 1) (by omega)
        change 0 ≤ κ + w / 2 - ρ / 4 at h₀
        change κ + w / 2 + ρ / 4 ≤ 1 at h₁
        change 8 * edgeP k t (k - 2) ≤ ρ / 2 at hpmax
        have hrep := (mem_column_iff (by linarith only [h₀, hpmax, hwmax, hbo, hw] :
          0 ≤ κ - w - edgeB k t (a + 1))
          (by linarith only [h₁, hpmax, hwmax, hw] : κ - w < 1) z).1 hzCol
        have hhor := sides _ i (by unfold W; omega) stripWin.1 stripWin.2.1 hi hT
          (by rw [hstrip]; dsimp [u]; linarith [hrep.1])
          (by rw [hstrip]; dsimp [u]; linarith [hrep.2])
        obtain ⟨q, hq, hq₁, hq₂⟩ := full_covers (blocks := M / 2 ^ (W k + 3)) (j := j)
          hhor.1 hhor.2 (by rw [← stripWin.2.2]; exact hj)
        exact ⟨q, List.mem_append.2 (Or.inl hq), hq₁, hq₂⟩
    · obtain ⟨a, ha, b, hb, hz⟩ := Edge_bad_right_round hbad
      let p := edgeP k t (a + 1)
      have hp0 : 0 ≤ p := by dsimp [p]; rw [Edge_P_eq]; exact mul_nonneg (by positivity) hw.le
      have hW := le_max_left w (p / 2 ^ b)
      have hP := le_max_right w (p / 2 ^ b)
      have hu : p / 2 ^ (b + 1) ≤ p / 2 ^ b := Edge_div_pow_mono hp0 (by omega)
      have hwv : u - 4 * max w (p / 2 ^ b) ≤ κ + 2 * w := by dsimp [u]; linarith
      have hpv : κ + 2 * w + p / 2 ^ (b + 1) ≤ u + 4 * max w (p / 2 ^ b) := by dsimp [u]; linarith
      have exists_q : ∃ q ∈ Q, Edge_inSq q.1 q.2.1 q.2.2 (mate i) j ∧
          Edge_inSq q.1 q.2.1 q.2.2 (mate (mate i)) j := by
        rcases Edge_right_error_bands ha hz with h | h
        · refine half a b (mate i) ha hb 2 hi' (x := κ + 2 * w) (v := p / 2 ^ (b + 1)) hT hwv hpv ?_
          simpa [start, startR, sub_eq_add_neg, add_comm] using h
        · refine half a b (mate i) ha hb 3 hi' (x := κ + 2 * w) (v := p / 2 ^ (b + 1)) hT hwv hpv ?_
          simpa [start, startR, sub_eq_add_neg, add_comm] using h
      obtain ⟨q, hq, hq₁, hq₂⟩ := exists_q
      rw [hswap] at hq₂
      exact ⟨q, hq, hq₂, hq₁⟩

end EdgeCover

end TwoThirds
