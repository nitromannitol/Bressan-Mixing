import Bressan.TurnsPairsWeakArcs

/-! # Step 3 of the proof of Lemma 4 of the paper *Mixing by turns and shears*

For `λ > 0`, the integral over `z` of the number of `a ∈ {0} ∪ Λ(z)` with
`ω*(a, nextStep a; x(z_a)) > λ` is at most `(1 + 3L) σ / λ`.

Fix an arc `Γ` and `θ = λ |Γ| > 0`. The running sums `ω(0, k; Γ)` are nondecreasing in `k`; the
steps `k` at which `⌊ω(0, k; Γ)/θ⌋` increases are at most `ω(0, N + 1; Γ)/θ` in number, and every
interval `(a₁, a₃)` with `ω(a₁, a₃; Γ) > θ` contains one of them. As in the paper, the intervals
`(a, nextStep a)` for `a ∈ {0} ∪ Λ(z)` are disjoint, `x(z_k) = x(z_a)` for `a ≤ k < nextStep a`,
and the set of `z` with `x(z_k) ∈ Γ` has area at most `|Γ|`. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace Bressan.Turns.PairsWeak

theorem omega_nonneg (ms : List Move) (a b : ℕ) (Γ : ℝ × ℝ) : 0 ≤ omega ms a b Γ :=
  Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg

theorem omega_mono_right (ms : List Move) (Γ : ℝ × ℝ) (a : ℕ) {b b' : ℕ} (h : b ≤ b') :
    omega ms a b Γ ≤ omega ms a b' Γ :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioo_subset_Ioo_right h)
    (fun _ _ _ => ENNReal.toReal_nonneg)

/-- `ω(0, b; Γ) = ω(0, a + 1; Γ) + ω(a, b; Γ)` for `a < b`. -/
theorem omega_split (ms : List Move) (Γ : ℝ × ℝ) {a b : ℕ} (hab : a < b) :
    omega ms 0 b Γ = omega ms 0 (a + 1) Γ + omega ms a b Γ := by
  unfold omega
  rw [← Finset.sum_union]
  · congr 1
    ext k
    simp only [Finset.mem_Ioo, Finset.mem_union]
    omega
  · rw [Finset.disjoint_left]
    intro k hk hk'
    simp only [Finset.mem_Ioo] at hk hk'
    omega

theorem omega_succ_of_length_lt (ms : List Move) (Γ : ℝ × ℝ) {k : ℕ} (hk : ms.length < k) :
    omega ms 0 (k + 1) Γ = omega ms 0 k Γ := by
  unfold omega
  rw [show Finset.Ioo 0 (k + 1) = insert k (Finset.Ioo 0 k) by
      ext j
      simp only [Finset.mem_Ioo, Finset.mem_insert]
      omega,
    Finset.sum_insert (by simp), stepMove_of_length_lt hk]
  simp [Move.profile, eVariationOn_zero_fun]

/-- The arcs of `𝒟` have positive length. -/
theorem arcs_snd_pos {ε : ℝ} {Γ : ℝ × ℝ} (h : Γ ∈ arcs ε) : 0 < Γ.2 := by
  unfold arcs at h
  rw [Finset.mem_insert, Finset.mem_biUnion] at h
  rcases h with rfl | ⟨j, -, h⟩
  · norm_num
  · rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at h
    rcases h with ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩ <;> positivity

/-- The steps `1 ≤ k ≤ N` at which `⌊ω(0, k; Γ)/θ⌋` increases. -/
def crossSteps (ms : List Move) (Γ : ℝ × ℝ) (θ : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ms.length).filter fun k => ⌊omega ms 0 k Γ / θ⌋₊ < ⌊omega ms 0 (k + 1) Γ / θ⌋₊

/-- If `f a < f c`, then `f k < f (k + 1)` for some `a ≤ k < c`. -/
theorem exists_lt_succ_of_lt (f : ℕ → ℕ) {a c : ℕ} (hac : a ≤ c) (h : f a < f c) :
    ∃ k, a ≤ k ∧ k < c ∧ f k < f (k + 1) := by
  induction c, hac using Nat.le_induction with
  | base => exact absurd h (lt_irrefl _)
  | succ c hac ih =>
    by_cases h' : f a < f c
    · obtain ⟨k, hk1, hk2, hk3⟩ := ih h'
      exact ⟨k, hk1, by omega, hk3⟩
    · exact ⟨c, hac, by omega, by omega⟩

/-- Every interval `(a, b)` with `ω(a, b; Γ) > θ` contains an element of `crossSteps`. -/
theorem exists_mem_crossSteps (ms : List Move) (Γ : ℝ × ℝ) {θ : ℝ} (hθ : 0 < θ) {a b : ℕ}
    (hab : a < b) (h : θ < omega ms a b Γ) : ∃ k ∈ crossSteps ms Γ θ, a < k ∧ k < b := by
  set f : ℕ → ℕ := fun n => ⌊omega ms 0 n Γ / θ⌋₊ with hf_def
  have hf : f (a + 1) < f b := by
    have h0 : 0 ≤ omega ms 0 (a + 1) Γ / θ := div_nonneg (omega_nonneg _ _ _ _) hθ.le
    have hxy : omega ms 0 (a + 1) Γ / θ + 1 ≤ omega ms 0 b Γ / θ := by
      rw [omega_split ms Γ hab, add_div]
      have := (one_lt_div hθ).2 h
      linarith
    show ⌊omega ms 0 (a + 1) Γ / θ⌋₊ < ⌊omega ms 0 b Γ / θ⌋₊
    calc ⌊omega ms 0 (a + 1) Γ / θ⌋₊ < ⌊omega ms 0 (a + 1) Γ / θ⌋₊ + 1 := Nat.lt_succ_self _
      _ = ⌊omega ms 0 (a + 1) Γ / θ + 1⌋₊ := (Nat.floor_add_one h0).symm
      _ ≤ _ := Nat.floor_le_floor hxy
  obtain ⟨k, hk1, hk2, hk3⟩ := exists_lt_succ_of_lt f (by omega : a + 1 ≤ b) hf
  refine ⟨k, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, ?_⟩, hk3⟩, by omega, hk2⟩
  by_contra hk
  have : f (k + 1) = f k := by
    simp only [hf_def]
    rw [omega_succ_of_length_lt ms Γ (by omega)]
  omega

/-- `#crossSteps ≤ ω(0, N + 1; Γ)/θ`. -/
theorem card_crossSteps_le (ms : List Move) (Γ : ℝ × ℝ) {θ : ℝ} (hθ : 0 < θ) :
    ((crossSteps ms Γ θ).card : ℝ) ≤ omega ms 0 (ms.length + 1) Γ / θ := by
  set f : ℕ → ℕ := fun n => ⌊omega ms 0 n Γ / θ⌋₊ with hf_def
  have hmono : Monotone f := fun m n hmn =>
    Nat.floor_le_floor (div_le_div_of_nonneg_right (omega_mono_right ms Γ 0 hmn) hθ.le)
  have h1 : (crossSteps ms Γ θ).card ≤ ∑ k ∈ crossSteps ms Γ θ, (f (k + 1) - f k) := by
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum fun k hk => ?_
    have : f k < f (k + 1) := (Finset.mem_filter.1 hk).2
    omega
  have h2 : ∑ k ∈ crossSteps ms Γ θ, (f (k + 1) - f k) ≤
      ∑ k ∈ Finset.range (ms.length + 1), (f (k + 1) - f k) := by
    refine Finset.sum_le_sum_of_subset fun k hk => ?_
    have := (Finset.mem_filter.1 hk).1
    simp only [Finset.mem_Icc] at this
    simp only [Finset.mem_range]
    omega
  have h3 := Finset.sum_range_tsub hmono (ms.length + 1)
  have h4 : (f (ms.length + 1) : ℝ) ≤ omega ms 0 (ms.length + 1) Γ / θ :=
    Nat.floor_le (div_nonneg (omega_nonneg _ _ _ _) hθ.le)
  have h5 : (crossSteps ms Γ θ).card ≤ f (ms.length + 1) := by
    have := h1.trans h2
    rw [h3] at this
    omega
  calc ((crossSteps ms Γ θ).card : ℝ) ≤ (f (ms.length + 1) : ℝ) := by exact_mod_cast h5
    _ ≤ _ := h4

open scoped Classical in
/-- The number of `a ∈ {0} ∪ Λ(z)` with `x(z_a) ∈ Γ` and `ω(a, nextStep a; Γ) > θ` is at most the
number of `k ∈ crossSteps` with `x(z_k) ∈ Γ`. -/
theorem card_arc_le_card_crossSteps (ms : List Move) (z : TwoTorus) (Γ : ℝ × ℝ) {θ : ℝ}
    (hθ : 0 < θ) :
    ((insert 0 (turnSteps ms z)).filter fun a =>
        inArc (traj ms a z).1 Γ ∧ θ < omega ms a (nextStep ms z a) Γ).card ≤
      ((crossSteps ms Γ θ).filter fun k => inArc (traj ms k z).1 Γ).card := by
  refine Finset.card_le_card_of_forall_subsingleton (fun a k => a < k ∧ k < nextStep ms z a)
    ?_ ?_
  · intro a ha
    rw [Finset.mem_filter] at ha
    obtain ⟨-, hin, hω⟩ := ha
    obtain ⟨k, hk, hak, hkb⟩ := exists_mem_crossSteps ms Γ hθ (lt_nextStep ms z a) hω
    refine ⟨k, Finset.mem_filter.2 ⟨hk, ?_⟩, hak, hkb⟩
    rw [traj_fst_eq_of_lt_nextStep hak.le hkb]
    exact hin
  · intro k _ a ha a' ha'
    simp only [Set.mem_setOf_eq, Finset.mem_filter] at ha ha'
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact not_mem_of_lt_nextStep h (ha'.2.1.trans ha.2.2) ha'.1.1
    · exact not_mem_of_lt_nextStep h (ha.2.1.trans ha'.2.2) ha.1.1

open scoped Classical in
/-- The integral of the number of `k ∈ crossSteps` with `x(z_k) ∈ Γ`, for `θ = λ |Γ|`, is at most
`ω(0, N + 1; Γ)/λ`. -/
theorem lintegral_card_crossSteps_le {ms : List Move} (hv : ∀ m ∈ ms, m.Valid) (Γ : ℝ × ℝ)
    (hΓ : 0 < Γ.2) {t : ℝ} (ht : 0 < t) :
    ∫⁻ z, (((crossSteps ms Γ (t * Γ.2)).filter fun k => inArc (traj ms k z).1 Γ).card : ℝ≥0∞) ≤
      ENNReal.ofReal (omega ms 0 (ms.length + 1) Γ / t) := by
  rw [lintegral_card_filter _ _ (fun k _ => measurableSet_traj_inArc hv k Γ)]
  calc ∑ k ∈ crossSteps ms Γ (t * Γ.2), volume {z | inArc (traj ms k z).1 Γ}
      ≤ ∑ k ∈ crossSteps ms Γ (t * Γ.2), ENNReal.ofReal Γ.2 :=
        Finset.sum_le_sum fun k _ => volume_traj_inArc_le hv k Γ
    _ = (crossSteps ms Γ (t * Γ.2)).card * ENNReal.ofReal Γ.2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ENNReal.ofReal (omega ms 0 (ms.length + 1) Γ / (t * Γ.2)) * ENNReal.ofReal Γ.2 := by
        gcongr
        rw [← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal (card_crossSteps_le ms Γ (mul_pos ht hΓ))
    _ = ENNReal.ofReal (omega ms 0 (ms.length + 1) Γ / t) := by
        rw [← ENNReal.ofReal_mul (div_nonneg (omega_nonneg _ _ _ _) (by positivity))]
        congr 1
        field_simp

open scoped Classical in
/-- Step 3 of the proof of Lemma 4: for `λ > 0`, the integral over `z` of the number of
`a ∈ {0} ∪ Λ(z)` with `ω*(a, nextStep a; x(z_a)) > λ` is at most `(1 + 3L) σ / λ`. -/
theorem lintegral_card_omegaStar_gt_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) {ms : List Move}
    (hv : ∀ m ∈ ms, m.Valid) {t : ℝ} (ht : 0 < t) :
    ∫⁻ z, (((insert 0 (turnSteps ms z)).filter fun a =>
        t < omegaStar ε ms a (nextStep ms z a) (traj ms a z).1).card : ℝ≥0∞) ≤
      ENNReal.ofReal ((1 + 3 * Real.log (1/ε)) * shearCost ms / t) := by
  have hpt : ∀ z, (((insert 0 (turnSteps ms z)).filter fun a =>
      t < omegaStar ε ms a (nextStep ms z a) (traj ms a z).1).card : ℝ≥0∞) ≤
      ∑ Γ ∈ arcs ε, (((crossSteps ms Γ (t * Γ.2)).filter
        fun k => inArc (traj ms k z).1 Γ).card : ℝ≥0∞) := by
    intro z
    have hsub : ((insert 0 (turnSteps ms z)).filter fun a =>
        t < omegaStar ε ms a (nextStep ms z a) (traj ms a z).1) ⊆
        (arcs ε).biUnion fun Γ => (insert 0 (turnSteps ms z)).filter fun a =>
          inArc (traj ms a z).1 Γ ∧ t * Γ.2 < omega ms a (nextStep ms z a) Γ := by
      intro a ha
      rw [Finset.mem_filter] at ha
      obtain ⟨ha, hlt⟩ := ha
      unfold omegaStar at hlt
      obtain ⟨Γ, hΓ, hlt⟩ := (Finset.lt_sup'_iff _).1 hlt
      rw [Finset.mem_biUnion]
      refine ⟨Γ, hΓ, Finset.mem_filter.2 ⟨ha, ?_⟩⟩
      split_ifs at hlt with hin
      · exact ⟨hin, by rwa [lt_div_iff₀ (arcs_snd_pos hΓ)] at hlt⟩
      · exact absurd hlt (not_lt.2 ht.le)
    have h1 := Finset.card_le_card hsub
    have h2 := (Finset.card_biUnion_le (s := arcs ε) (t := fun Γ =>
      (insert 0 (turnSteps ms z)).filter fun a =>
        inArc (traj ms a z).1 Γ ∧ t * Γ.2 < omega ms a (nextStep ms z a) Γ))
    have h3 := Finset.sum_le_sum fun Γ (hΓ : Γ ∈ arcs ε) =>
      card_arc_le_card_crossSteps ms z Γ (mul_pos ht (arcs_snd_pos hΓ))
    exact_mod_cast (h1.trans h2).trans h3
  calc _ ≤ ∫⁻ z, ∑ Γ ∈ arcs ε, (((crossSteps ms Γ (t * Γ.2)).filter
        fun k => inArc (traj ms k z).1 Γ).card : ℝ≥0∞) := lintegral_mono hpt
    _ = ∑ Γ ∈ arcs ε, ∫⁻ z, (((crossSteps ms Γ (t * Γ.2)).filter
        fun k => inArc (traj ms k z).1 Γ).card : ℝ≥0∞) :=
        lintegral_finsetSum _ fun Γ _ =>
          measurable_card_filter _ _ (fun k _ => measurableSet_traj_inArc hv k Γ)
    _ ≤ ∑ Γ ∈ arcs ε, ENNReal.ofReal (omega ms 0 (ms.length + 1) Γ / t) :=
        Finset.sum_le_sum fun Γ hΓ => lintegral_card_crossSteps_le hv Γ (arcs_snd_pos hΓ) ht
    _ = ENNReal.ofReal (∑ Γ ∈ arcs ε, omega ms 0 (ms.length + 1) Γ / t) :=
        (ENNReal.ofReal_sum_of_nonneg fun Γ _ => div_nonneg (omega_nonneg _ _ _ _) ht.le).symm
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← Finset.sum_div]
        exact div_le_div_of_nonneg_right (sum_arcs_omega_le hε hε1 hv) ht.le

end Bressan.Turns.PairsWeak
