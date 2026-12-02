import Bressan.DoubleLog.Steps
import Bressan.DoubleLog.Mixing
import Bressan.DoubleLog.UniformCost

/-! # The grid of Step 2 of Section 6, and the energy at time zero

This file proves three elementary facts used in the proof of Proposition 3 of the paper
(`proofs/double-logarithmic-lower-bound.tex`, Section 6, Step 2 and the energy at time zero).

* `exists_grid_le`: for a measurable periodic `f ≥ 0` and `2ρN = 1`, there is a translate `ξ` of the
  grid `y_ℓ = ξ + 2ρℓ`, `ℓ ∈ {0, …, N − 1}²`, with `Σ_ℓ f(y_ℓ) ≤ (4ρ²)⁻¹ ∫_{cell} f`. The squares
  `2ρℓ + [0, 2ρ)²` tile the unit cell (`unitCell_eq_iUnion_gridSq`), so the integral over
  `ξ ∈ [0, 2ρ)²` of `Σ_ℓ f(ξ + 2ρℓ)` is `∫_{cell} f` (`lintegral_sum_gridPt`), and some `ξ` is below
  the average.
* `sum_lintegral_ball_grid_le`: the overlap bound `Σ_ℓ ∫_{B_s(y_ℓ)} f ≤ π (s + √2ρ)²/(4ρ²) ∫_{cell} f`
  (equations (e:sumnu), (e:summ)). By periodicity `∫_A f = ∫_{cell} Σ_k 1_{A - k} f`
  (`lintegral_eq_tsum_cell`), and the pairs `(ℓ, k)` with `x + k ∈ B_s(y_ℓ)` are counted
  (`count_le`) by the disjoint squares of side `2ρ` centred at the points `y_ℓ - k` of `ξ + 2ρℤ²`,
  which lie in `B_{s + √2ρ}(x)` (`card_le_of_near`).
* `energy_id_le`: `energy ρ δ id id ≤ 2` for `0 < δ < ρ ≤ 1/8`. Here `gap ≥ ρ - |u - c|`
  (`sub_dist_le_gap`) and `∫_{B_ρ(c)} log (ρ/(ρ - |u - c|)) du ≤ 2πρ²` by the layer cake formula
  (`lintegral_log_ball_le`).
-/

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace Bressan.DoubleLog

/-! ## Half-open squares of the plane -/

/-- The half-open square `[a, a + h) × [b, b + h)` of the plane. -/
def sqIco (a b h : ℝ) : Set Plane :=
  Shear.coords ⁻¹' (Ico a (a + h) ×ˢ Ico b (b + h))

theorem mem_sqIco {a b h : ℝ} {p : Plane} :
    p ∈ sqIco a b h ↔ p 0 ∈ Ico a (a + h) ∧ p 1 ∈ Ico b (b + h) := Iff.rfl

theorem measurableSet_sqIco (a b h : ℝ) : MeasurableSet (sqIco a b h) :=
  Shear.coords.measurable (measurableSet_Ico.prod measurableSet_Ico)

theorem volume_sqIco (a b : ℝ) {h : ℝ} (_ : 0 ≤ h) :
    volume (sqIco a b h) = ENNReal.ofReal h * ENNReal.ofReal h := by
  rw [sqIco, volume_coords_box]; simp

theorem unitCell_eq_sqIco : unitCell = sqIco 0 0 1 := by
  rw [unitCell_eq_box, sqIco]; simp

/-- The index vector of a grid square or point. -/
def gridIdx {N : ℕ} (ℓ : Fin N × Fin N) : Fin 2 → ℤ := ![((ℓ.1 : ℕ) : ℤ), ((ℓ.2 : ℕ) : ℤ)]

theorem gridPt_apply (ξ : Plane) (ρ : ℝ) {N : ℕ} (ℓ : Fin N × Fin N) (i : Fin 2) :
    gridPt ξ ρ ℓ i = ξ i + 2 * ρ * (gridIdx ℓ i : ℝ) := by
  simp [gridPt, gridIdx, lattice]

/-- The square `y_ℓ + [0, 2ρ)²` of side `2ρ` with lower left corner `y_ℓ = 2ρℓ`. -/
def gridSq (ρ : ℝ) {N : ℕ} (ℓ : Fin N × Fin N) : Set Plane :=
  sqIco (2 * ρ * (gridIdx ℓ 0 : ℝ)) (2 * ρ * (gridIdx ℓ 1 : ℝ)) (2 * ρ)

theorem measurableSet_gridSq (ρ : ℝ) {N : ℕ} (ℓ : Fin N × Fin N) : MeasurableSet (gridSq ρ ℓ) :=
  measurableSet_sqIco _ _ _

theorem gridSq_disjoint {ρ : ℝ} (hρ : 0 < ρ) {N : ℕ} {ℓ ℓ' : Fin N × Fin N} (h : ℓ ≠ ℓ') :
    Disjoint (gridSq ρ ℓ) (gridSq ρ ℓ') := by
  rw [Set.disjoint_left]
  intro p hp hp'
  have hne : ∃ i, gridIdx ℓ i ≠ gridIdx ℓ' i := by
    by_contra hcon
    push Not at hcon
    apply h
    have h0 := hcon 0
    have h1 := hcon 1
    simp [gridIdx] at h0 h1
    exact Prod.ext (Fin.ext h0) (Fin.ext h1)
  obtain ⟨i, hi⟩ := hne
  have key : ∀ i, p i ∈ Ico (2 * ρ * (gridIdx ℓ i : ℝ)) (2 * ρ * (gridIdx ℓ i : ℝ) + 2 * ρ) ∧
      p i ∈ Ico (2 * ρ * (gridIdx ℓ' i : ℝ)) (2 * ρ * (gridIdx ℓ' i : ℝ) + 2 * ρ) := by
    intro i
    fin_cases i
    · exact ⟨hp.1, hp'.1⟩
    · exact ⟨hp.2, hp'.2⟩
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := key i
  rcases lt_or_gt_of_ne hi with hlt | hlt
  · have : (gridIdx ℓ i : ℝ) + 1 ≤ gridIdx ℓ' i := by exact_mod_cast hlt
    nlinarith
  · have : (gridIdx ℓ' i : ℝ) + 1 ≤ gridIdx ℓ i := by exact_mod_cast hlt
    nlinarith

theorem unitCell_eq_iUnion_gridSq {ρ : ℝ} {N : ℕ} (hN : 0 < N) (hρ : 2 * ρ * N = 1) :
    unitCell = ⋃ ℓ ∈ (Finset.univ : Finset (Fin N × Fin N)), gridSq ρ ℓ := by
  have hρ0 : 0 < ρ := by
    have : (0 : ℝ) < N := by exact_mod_cast hN
    by_contra hcon
    have hcon := not_lt.1 hcon
    nlinarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  ext p
  simp only [mem_iUnion, Finset.mem_univ, exists_true_left]
  constructor
  · intro hp
    have hp0 : p 0 ∈ Ico (0 : ℝ) 1 := hp 0
    have hp1 : p 1 ∈ Ico (0 : ℝ) 1 := hp 1
    -- the index of a coordinate
    have idx : ∀ t : ℝ, t ∈ Ico (0 : ℝ) 1 → ∃ m : Fin N,
        t ∈ Ico (2 * ρ * ((m : ℕ) : ℝ)) (2 * ρ * ((m : ℕ) : ℝ) + 2 * ρ) := by
      intro t ht
      have h2ρ : 0 < 2 * ρ := by linarith
      have hfl : 0 ≤ t / (2 * ρ) := div_nonneg ht.1 h2ρ.le
      have hlt : t / (2 * ρ) < N := by
        rw [div_lt_iff₀ h2ρ]; nlinarith [ht.2]
      refine ⟨⟨⌊t / (2 * ρ)⌋₊, ?_⟩, ?_⟩
      · exact_mod_cast (Nat.floor_lt hfl).2 hlt
      · have h1 := Nat.floor_le hfl
        have h2 := Nat.lt_floor_add_one (t / (2 * ρ))
        rw [le_div_iff₀ h2ρ] at h1
        rw [div_lt_iff₀ h2ρ] at h2
        constructor <;> nlinarith
    obtain ⟨m0, hm0⟩ := idx _ hp0
    obtain ⟨m1, hm1⟩ := idx _ hp1
    exact ⟨(m0, m1), by simpa [gridSq, gridIdx, mem_sqIco] using ⟨hm0, hm1⟩⟩
  · rintro ⟨ℓ, hℓ⟩ i
    have h0 : (0 : ℝ) ≤ 2 * ρ * ((gridIdx ℓ i : ℤ) : ℝ) := by
      have : (0 : ℝ) ≤ ((gridIdx ℓ i : ℤ) : ℝ) := by
        fin_cases i <;> simp [gridIdx]
      positivity
    have hle : ((gridIdx ℓ i : ℤ) : ℝ) + 1 ≤ N := by
      fin_cases i
      · have := ℓ.1.2; simp only [gridIdx]; norm_num; exact_mod_cast this
      · have := ℓ.2.2; simp only [gridIdx]; norm_num; exact_mod_cast this
    have key : p i ∈ Ico (2 * ρ * (gridIdx ℓ i : ℝ)) (2 * ρ * (gridIdx ℓ i : ℝ) + 2 * ρ) := by
      fin_cases i
      · exact hℓ.1
      · exact hℓ.2
    refine ⟨le_trans h0 key.1, lt_of_lt_of_le key.2 ?_⟩
    nlinarith

/-- The sum over the grid, integrated over one square `[0, 2ρ)²` of translations, is the integral of
`f` over the unit cell. -/
theorem lintegral_sum_gridPt {f : Plane → ℝ≥0∞} (hf : Measurable f) {N : ℕ} (hN : 0 < N) {ρ : ℝ}
    (hρ : 2 * ρ * N = 1) :
    ∫⁻ ξ in sqIco 0 0 (2 * ρ), ∑ ℓ : Fin N × Fin N, f (gridPt ξ ρ ℓ) =
      ∫⁻ y in unitCell, f y := by
  have hshift : ∀ ℓ : Fin N × Fin N,
      ∫⁻ ξ in sqIco 0 0 (2 * ρ), f (gridPt ξ ρ ℓ) = ∫⁻ y in gridSq ρ ℓ, f y := by
    intro ℓ
    set a : Plane := (2 * ρ) • lattice ![((ℓ.1 : ℕ) : ℤ), ((ℓ.2 : ℕ) : ℤ)] with ha
    have hmp : MeasurePreserving (fun ξ : Plane => ξ + a) volume volume :=
      measurePreserving_add_right volume a
    have hemb : MeasurableEmbedding (fun ξ : Plane => ξ + a) :=
      (MeasurableEquiv.addRight a).measurableEmbedding
    have hpre : sqIco 0 0 (2 * ρ) = (fun ξ : Plane => ξ + a) ⁻¹' (gridSq ρ ℓ) := by
      ext p
      have h0 := gridPt_apply p ρ ℓ 0
      have h1 := gridPt_apply p ρ ℓ 1
      have e0 : (p + a) 0 = p 0 + 2 * ρ * (gridIdx ℓ 0 : ℝ) := by rw [← h0]; rfl
      have e1 : (p + a) 1 = p 1 + 2 * ρ * (gridIdx ℓ 1 : ℝ) := by rw [← h1]; rfl
      simp only [gridSq, mem_sqIco, mem_preimage, e0, e1, mem_Ico]
      constructor <;> rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ <;> refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith
    have := hmp.setLIntegral_comp_preimage_emb hemb f (gridSq ρ ℓ)
    rw [← this, hpre]
    rfl
  have hmeas : ∀ ℓ : Fin N × Fin N, Measurable (fun ξ : Plane => f (gridPt ξ ρ ℓ)) := by
    intro ℓ
    exact hf.comp (measurable_add_const _)
  rw [lintegral_finsetSum _ (fun ℓ _ => hmeas ℓ)]
  simp only [hshift]
  rw [unitCell_eq_iUnion_gridSq hN hρ, lintegral_biUnion_finset]
  · intro ℓ _ ℓ' _ h
    have hρ0 : 0 < ρ := by
      have : (0 : ℝ) < N := by exact_mod_cast hN
      by_contra hcon
      have hcon := not_lt.1 hcon
      nlinarith
    exact gridSq_disjoint hρ0 h
  · intro ℓ _
    exact measurableSet_gridSq ρ ℓ

/-- Step 2 of Section 6, choice of the grid: some translate `ξ + 2ρℤ²` of the grid has
`Σ_ℓ f(y_ℓ) ≤ (1/(4ρ²)) ∫_{cell} f` (the average over `ξ ∈ [0, 2ρ)²`). -/
theorem exists_grid_le {f : Plane → ℝ≥0∞} (hf : Measurable f)
    (hper : ∀ y k, f (y + lattice k) = f y) {N : ℕ} (hN : 0 < N) {ρ : ℝ} (hρ : 2 * ρ * N = 1) :
    ∃ ξ : Plane, ∑ ℓ : Fin N × Fin N, f (gridPt ξ ρ ℓ) ≤
      ENNReal.ofReal (1 / (4 * ρ ^ 2)) * ∫⁻ y in unitCell, f y := by
  have _ := hper
  have hρ0 : 0 < ρ := by
    have : (0 : ℝ) < N := by exact_mod_cast hN
    by_contra hcon
    have hcon := not_lt.1 hcon
    nlinarith
  have hvol : volume (sqIco 0 0 (2 * ρ)) = ENNReal.ofReal (4 * ρ ^ 2) := by
    rw [volume_sqIco _ _ (by linarith), ← ENNReal.ofReal_mul (by linarith)]
    congr 1; ring
  have hg : Measurable (fun ξ : Plane => ∑ ℓ : Fin N × Fin N, f (gridPt ξ ρ ℓ)) :=
    Finset.measurable_sum _ fun ℓ _ => hf.comp (measurable_add_const _)
  have hne : volume (sqIco 0 0 (2 * ρ)) ≠ 0 := by
    rw [hvol]; exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  obtain ⟨ξ, -, hξ⟩ := exists_le_setLAverage (μ := volume) hne (by rw [hvol]; exact ENNReal.ofReal_ne_top)
    hg.aemeasurable
  refine ⟨ξ, hξ.trans ?_⟩
  rw [setLAverage_eq, lintegral_sum_gridPt hf hN hρ, hvol, div_eq_mul_inv, mul_comm,
    ← ENNReal.ofReal_inv_of_pos (by positivity), one_div]

/-! ## Counting the grid points near a point -/

theorem int_aux {N a a' k k' : ℤ} (hN : 0 < N) (ha : 0 ≤ a) (ha2 : a < N) (ha' : 0 ≤ a')
    (ha2' : a' < N) (h : a - N * k = a' - N * k') : a = a' ∧ k = k' := by
  have hk : k = k' := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have : k + 1 ≤ k' := hlt
      nlinarith
    · have : k' + 1 ≤ k := hlt
      nlinarith
  subst hk
  exact ⟨by linarith, rfl⟩

theorem norm_le_sqrt_two_mul {v : Plane} {ρ : ℝ} (h0 : |v 0| ≤ ρ) (h1 : |v 1| ≤ ρ) :
    ‖v‖ ≤ Real.sqrt 2 * ρ := by
  have hρ : 0 ≤ ρ := (abs_nonneg _).trans h0
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have a0 := abs_le.1 h0
  have a1 := abs_le.1 h1
  have e : (Real.sqrt 2 * ρ) ^ 2 = 2 * ρ ^ 2 := by rw [mul_pow, h2]
  nlinarith [sq_le_sq' a0.1 a0.2, sq_le_sq' a1.1 a1.2]

/-- The vector of the lattice `ξ + 2ρℤ²` associated with a pair `(ℓ, k)`: the grid point `y_ℓ`
translated back by `-k`. -/
def gridLatt (ξ : Plane) (ρ : ℝ) {N : ℕ} (p : (Fin N × Fin N) × (Fin 2 → ℤ)) : Plane :=
  gridPt ξ ρ p.1 - lattice p.2

theorem gridLatt_apply {N : ℕ} {ξ : Plane} {ρ : ℝ} (hρ : 2 * ρ * N = 1)
    (p : (Fin N × Fin N) × (Fin 2 → ℤ)) (i : Fin 2) :
    gridLatt ξ ρ p i = ξ i + 2 * ρ * ((gridIdx p.1 i - N * p.2 i : ℤ) : ℝ) := by
  have : (p.2 i : ℝ) = 2 * ρ * N * p.2 i := by rw [hρ, one_mul]
  simp only [gridLatt, PiLp.sub_apply, gridPt_apply]
  simp only [lattice]
  push_cast
  linarith

theorem exists_ne_of_ne {N : ℕ} (hN : 0 < N) {p p' : (Fin N × Fin N) × (Fin 2 → ℤ)} (h : p ≠ p') :
    ∃ i, gridIdx p.1 i - N * p.2 i ≠ gridIdx p'.1 i - N * p'.2 i := by
  by_contra hcon
  push Not at hcon
  apply h
  have hb : ∀ i, 0 ≤ gridIdx p.1 i ∧ gridIdx p.1 i < N ∧ 0 ≤ gridIdx p'.1 i ∧
      gridIdx p'.1 i < N := by
    intro i
    fin_cases i
    · simp only [gridIdx]
      refine ⟨by simp, ?_, by simp, ?_⟩
      · have := p.1.1.2; simp
      · have := p'.1.1.2; simp
    · simp only [gridIdx]
      refine ⟨by simp, ?_, by simp, ?_⟩
      · have := p.1.2.2; simp
      · have := p'.1.2.2; simp
  have key : ∀ i, gridIdx p.1 i = gridIdx p'.1 i ∧ p.2 i = p'.2 i := fun i =>
    int_aux (by exact_mod_cast hN) (hb i).1 (hb i).2.1 (hb i).2.2.1 (hb i).2.2.2 (hcon i)
  have h0 := (key 0).1
  have h1 := (key 1).1
  simp only [gridIdx, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  exact Prod.ext (Prod.ext (Fin.ext (by exact_mod_cast h0)) (Fin.ext (by exact_mod_cast h1)))
    (funext fun i => (key i).2)

/-- The number of pairs `(ℓ, k)` in a finite set `F` with `x + k ∈ B_s(y_ℓ)` is at most
`π (s + √2 ρ)² / (4ρ²)`: the squares of side `2ρ` centred at the points `y_ℓ - k` of the lattice
`ξ + 2ρℤ²` are disjoint and lie in `B_{s+√2ρ}(x)`. -/
theorem card_le_of_near {N : ℕ} (hN : 0 < N) {ρ : ℝ} (hρ : 2 * ρ * N = 1) (ξ x : Plane) {s : ℝ}
    (hs0 : 0 ≤ s) (F : Finset ((Fin N × Fin N) × (Fin 2 → ℤ)))
    (hF : ∀ p ∈ F, x + lattice p.2 ∈ Metric.ball (gridPt ξ ρ p.1) s) :
    (F.card : ℝ≥0∞) ≤ ENNReal.ofReal (Real.pi * (s + Real.sqrt 2 * ρ) ^ 2 / (4 * ρ ^ 2)) := by
  have hρ0 : 0 < ρ := by
    have : (0 : ℝ) < N := by exact_mod_cast hN
    by_contra hcon
    have hcon := not_lt.1 hcon
    nlinarith
  let S : (Fin N × Fin N) × (Fin 2 → ℤ) → Set Plane := fun p =>
    sqIco (gridLatt ξ ρ p 0 - ρ) (gridLatt ξ ρ p 1 - ρ) (2 * ρ)
  have hSd : Set.PairwiseDisjoint (↑F) S := by
    intro p _ p' _ hpp'
    obtain ⟨i, hi⟩ := exists_ne_of_ne hN hpp'
    rw [Function.onFun, Set.disjoint_left]
    intro y hy hy'
    have key : ∀ i, y i ∈ Ico (gridLatt ξ ρ p i - ρ) (gridLatt ξ ρ p i - ρ + 2 * ρ) ∧
        y i ∈ Ico (gridLatt ξ ρ p' i - ρ) (gridLatt ξ ρ p' i - ρ + 2 * ρ) := by
      intro i
      fin_cases i
      · exact ⟨hy.1, hy'.1⟩
      · exact ⟨hy.2, hy'.2⟩
    obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := key i
    rw [gridLatt_apply hρ] at a1 a2 b1 b2
    rcases lt_or_gt_of_ne hi with hlt | hlt
    · have : ((gridIdx p.1 i - N * p.2 i : ℤ) : ℝ) + 1 ≤ ((gridIdx p'.1 i - N * p'.2 i : ℤ) : ℝ) :=
        by exact_mod_cast hlt
      nlinarith
    · have : ((gridIdx p'.1 i - N * p'.2 i : ℤ) : ℝ) + 1 ≤ ((gridIdx p.1 i - N * p.2 i : ℤ) : ℝ) :=
        by exact_mod_cast hlt
      nlinarith
  have hSsub : (⋃ p ∈ F, S p) ⊆ Metric.ball x (s + Real.sqrt 2 * ρ) := by
    intro y hy
    simp only [mem_iUnion] at hy
    obtain ⟨p, hp, hy⟩ := hy
    have hz : dist (gridLatt ξ ρ p) x < s := by
      have := hF p hp
      rw [Metric.mem_ball, dist_comm] at this
      rw [dist_eq_norm] at this ⊢
      calc ‖gridLatt ξ ρ p - x‖ = ‖gridPt ξ ρ p.1 - (x + lattice p.2)‖ := by
            congr 1; simp only [gridLatt]; abel
        _ < s := this
    have hyz : ‖y - gridLatt ξ ρ p‖ ≤ Real.sqrt 2 * ρ := by
      apply norm_le_sqrt_two_mul
      · have := (mem_sqIco.1 hy).1
        simp only [PiLp.sub_apply]
        rw [abs_le]; constructor <;> linarith [this.1, this.2]
      · have := (mem_sqIco.1 hy).2
        simp only [PiLp.sub_apply]
        rw [abs_le]; constructor <;> linarith [this.1, this.2]
    rw [Metric.mem_ball, dist_eq_norm]
    calc ‖y - x‖ = ‖(y - gridLatt ξ ρ p) + (gridLatt ξ ρ p - x)‖ := by congr 1; abel
      _ ≤ ‖y - gridLatt ξ ρ p‖ + ‖gridLatt ξ ρ p - x‖ := norm_add_le _ _
      _ < Real.sqrt 2 * ρ + s := by
          have := (dist_eq_norm (gridLatt ξ ρ p) x) ▸ hz
          linarith
      _ = s + Real.sqrt 2 * ρ := by ring
  have hvol : volume (⋃ p ∈ F, S p) = F.card * ENNReal.ofReal (4 * ρ ^ 2) := by
    rw [measure_biUnion_finset hSd (fun p _ => measurableSet_sqIco _ _ _)]
    have : ∀ p ∈ F, volume (S p) = ENNReal.ofReal (4 * ρ ^ 2) := by
      intro p _
      simp only [S]
      rw [volume_sqIco _ _ (by linarith), ← ENNReal.ofReal_mul (by linarith)]
      congr 1; ring
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
  have hle : (F.card : ℝ≥0∞) * ENNReal.ofReal (4 * ρ ^ 2) ≤
      ENNReal.ofReal (Real.pi * (s + Real.sqrt 2 * ρ) ^ 2) := by
    rw [← hvol, ← volume_ball_plane x (by positivity)]
    exact measure_mono hSsub
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
  have hle' : (F.card : ℝ) ≤ Real.pi * (s + Real.sqrt 2 * ρ) ^ 2 / (4 * ρ ^ 2) := by
    rw [le_div_iff₀ (by positivity)]; exact hle
  calc (F.card : ℝ≥0∞) = ENNReal.ofReal (F.card) := (ENNReal.ofReal_natCast _).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hle'

/-- The integral over `ℝ²` of a periodic function over a set `A` is the integral over the unit cell
of the sum over the translates: `∫_A f = ∫_{cell} Σ_k 1_{A - k} f`. -/
theorem lintegral_eq_tsum_cell {f : Plane → ℝ≥0∞} (hf : Measurable f)
    (hper : ∀ y k, f (y + lattice k) = f y) {A : Set Plane} (hA : MeasurableSet A) :
    ∫⁻ x in A, f x = ∫⁻ x in unitCell, ∑' k : Fin 2 → ℤ, (shift k A).indicator f x := by
  have hU : A = ⋃ k : Fin 2 → ℤ, A ∩ cellIndex ⁻¹' {k} := by
    ext y; simp
  have hdisj : Pairwise (Function.onFun Disjoint fun k : Fin 2 → ℤ => A ∩ cellIndex ⁻¹' {k}) := by
    intro k l hkl
    refine Set.disjoint_left.2 fun y hk hl => hkl ?_
    exact (hk.2 : cellIndex y = k).symm.trans hl.2
  have hk : ∀ k : Fin 2 → ℤ, ∫⁻ x in A ∩ cellIndex ⁻¹' {k}, f x =
      ∫⁻ x in unitCell, (shift k A).indicator f x := by
    intro k
    have hmp : MeasurePreserving (fun y : Plane => y + lattice k) volume volume :=
      measurePreserving_add_right volume (lattice k)
    have hemb : MeasurableEmbedding (fun y : Plane => y + lattice k) :=
      (MeasurableEquiv.addRight (lattice k)).measurableEmbedding
    have hpre : (fun y : Plane => y + lattice k) ⁻¹' (A ∩ cellIndex ⁻¹' {k}) =
        shift k A ∩ unitCell := by
      ext y
      simp only [shift, mem_inter_iff, mem_preimage, mem_singleton_iff, cellIndex_add]
      rw [← cellIndex_eq_zero_iff]
      simp
    have := hmp.setLIntegral_comp_preimage_emb hemb f (A ∩ cellIndex ⁻¹' {k})
    rw [← this, hpre, setLIntegral_indicator (measurable_shift k hA)]
    simp only [hper]
  conv_lhs => rw [hU]
  rw [lintegral_iUnion (fun k => hA.inter (measurableSet_cellIndex k)) hdisj,
    lintegral_tsum (fun k => (hf.indicator (measurable_shift k hA)).aemeasurable)]
  exact tsum_congr hk

open Classical in
/-- The overlap count of Step 2 of Section 6: for every `x`, the number of pairs `(ℓ, k)` with
`x + k ∈ B_s(y_ℓ)` is at most `π (s + √2 ρ)² / (4ρ²)`. -/
theorem count_le {N : ℕ} (hN : 0 < N) {ρ : ℝ} (hρ : 2 * ρ * N = 1) (ξ x : Plane) {s : ℝ}
    (hs0 : 0 ≤ s) :
    ∑ ℓ : Fin N × Fin N, ∑' k : Fin 2 → ℤ,
        (if x + lattice k ∈ Metric.ball (gridPt ξ ρ ℓ) s then (1 : ℝ≥0∞) else 0) ≤
      ENNReal.ofReal (Real.pi * (s + Real.sqrt 2 * ρ) ^ 2 / (4 * ρ ^ 2)) := by
  classical
  have h1 : ∑ ℓ : Fin N × Fin N, ∑' k : Fin 2 → ℤ,
        (if x + lattice k ∈ Metric.ball (gridPt ξ ρ ℓ) s then (1 : ℝ≥0∞) else 0) =
      ∑' p : (Fin N × Fin N) × (Fin 2 → ℤ),
        (if x + lattice p.2 ∈ Metric.ball (gridPt ξ ρ p.1) s then (1 : ℝ≥0∞) else 0) := by
    refine Eq.trans ?_ (ENNReal.tsum_prod (f := fun (ℓ : Fin N × Fin N) (k : Fin 2 → ℤ) =>
      (if x + lattice k ∈ Metric.ball (gridPt ξ ρ ℓ) s then (1 : ℝ≥0∞) else 0))).symm
    rw [tsum_fintype]
  rw [h1, ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun F => ?_
  rw [Finset.sum_boole]
  exact card_le_of_near hN hρ ξ x hs0 _ (fun p hp => (Finset.mem_filter.1 hp).2)

open Classical in
/-- Step 2 of Section 6, the overlap bound (e:sumnu), (e:summ): for a periodic `f`, the sum over
the grid of the integrals of `f` over the disks `B_s(y_ℓ)` is at most
`π (s + √2 ρ)² / (4ρ²)` times the integral of `f` over the cell. -/
theorem sum_lintegral_ball_grid_le {f : Plane → ℝ≥0∞} (hf : Measurable f)
    (hper : ∀ y k, f (y + lattice k) = f y) {N : ℕ} (hN : 1000 ≤ N) {ρ : ℝ} (hρ : 2 * ρ * N = 1)
    (ξ : Plane) {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 100 * ρ) :
    ∑ ℓ : Fin N × Fin N, ∫⁻ x in Metric.ball (gridPt ξ ρ ℓ) s, f x ≤
      ENNReal.ofReal (Real.pi * (s + Real.sqrt 2 * ρ) ^ 2 / (4 * ρ ^ 2)) *
        ∫⁻ x in unitCell, f x := by
  have _ := hs
  have hN0 : 0 < N := by omega
  have step : ∀ ℓ : Fin N × Fin N, ∫⁻ x in Metric.ball (gridPt ξ ρ ℓ) s, f x =
      ∫⁻ x in unitCell, ∑' k : Fin 2 → ℤ,
        (shift k (Metric.ball (gridPt ξ ρ ℓ) s)).indicator f x := fun ℓ =>
    lintegral_eq_tsum_cell hf hper Metric.isOpen_ball.measurableSet
  rw [Finset.sum_congr rfl fun ℓ _ => step ℓ, ← lintegral_finsetSum _ (fun ℓ _ =>
    (Measurable.tsum fun k => hf.indicator (measurable_shift k
      Metric.isOpen_ball.measurableSet))), ← lintegral_const_mul _ hf]
  refine lintegral_mono fun x => ?_
  have hx : ∑ ℓ : Fin N × Fin N, ∑' k : Fin 2 → ℤ,
      (shift k (Metric.ball (gridPt ξ ρ ℓ) s)).indicator f x =
      f x * ∑ ℓ : Fin N × Fin N, ∑' k : Fin 2 → ℤ,
        (if x + lattice k ∈ Metric.ball (gridPt ξ ρ ℓ) s then (1 : ℝ≥0∞) else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun k => ?_
    by_cases h : x + lattice k ∈ Metric.ball (gridPt ξ ρ ℓ) s
    · simp [Set.indicator_of_mem (show x ∈ shift k (Metric.ball (gridPt ξ ρ ℓ) s) from h), h]
    · simp [Set.indicator_of_notMem (show x ∉ shift k (Metric.ball (gridPt ξ ρ ℓ) s) from h), h]
  rw [hx, mul_comm]
  exact mul_le_mul_left (count_le hN0 hρ ξ x hs0) _

/-! ## The energy at time zero -/

theorem exists_not_mem_periodicBall (c : Plane) {ρ : ℝ} (hρ : ρ ≤ 1 / 8) :
    ∃ w, w ∉ periodicBall c ρ := by
  refine ⟨c + pt (1 / 2) 0, ?_⟩
  simp only [periodicBall, mem_iUnion, Metric.mem_ball, not_exists]
  intro k hk
  have h1 : |(1 / 2 : ℝ) - k 0| ≤ ‖c + pt (1 / 2) 0 - (c + lattice k)‖ := by
    have := PiLp.norm_apply_le (c + pt (1 / 2) 0 - (c + lattice k)) 0
    rw [Real.norm_eq_abs] at this
    convert this using 2
    simp [pt, lattice]
  rw [← dist_eq_norm] at h1
  have h2 : (1 / 2 : ℝ) ≤ |(1 / 2 : ℝ) - k 0| := by
    by_cases hk0 : k 0 ≤ 0
    · have : (k 0 : ℝ) ≤ 0 := by exact_mod_cast hk0
      rw [abs_of_nonneg (by linarith)]; linarith
    · have : (1 : ℝ) ≤ k 0 := by exact_mod_cast (not_le.1 hk0)
      rw [abs_of_nonpos (by linarith)]; linarith
  linarith

theorem sub_dist_le_gap {c u : Plane} {ρ : ℝ} (hρ : ρ ≤ 1 / 8) :
    ρ - dist u c ≤ gap id id ρ u c := by
  obtain ⟨w, hw⟩ := exists_not_mem_periodicBall c hρ
  unfold gap
  rw [Set.image_id]
  rw [Metric.le_infDist ⟨w, hw⟩]
  intro y hy
  by_contra hlt
  rw [not_le] at hlt
  change dist u y < _ at hlt
  apply hy
  refine mem_iUnion.2 ⟨0, ?_⟩
  rw [lattice_zero, add_zero, Metric.mem_ball]
  calc dist y c ≤ dist y u + dist u c := dist_triangle _ _ _
    _ < ρ := by rw [dist_comm y u]; linarith

/-- The integral of `log (ρ / (ρ - |u - c|))` over the disk `B_ρ(c)` is at most `2πρ²` (the exact
value is `3πρ²/2`); by the layer cake formula. -/
theorem lintegral_log_ball_le (c : Plane) {ρ : ℝ} (hρ : 0 < ρ) :
    ∫⁻ u in Metric.ball c ρ, ENNReal.ofReal (Real.log (ρ / (ρ - dist u c))) ≤
      ENNReal.ofReal (2 * Real.pi * ρ ^ 2) := by
  have hmeas : Measurable (fun u : Plane => Real.log (ρ / (ρ - dist u c))) :=
    Real.measurable_log.comp (measurable_const.div
      (measurable_const.sub (measurable_id.dist measurable_const)))
  have hnn : 0 ≤ᵐ[volume.restrict (Metric.ball c ρ)]
      (fun u : Plane => Real.log (ρ / (ρ - dist u c))) := by
    refine (ae_restrict_iff' Metric.isOpen_ball.measurableSet).2 (Filter.Eventually.of_forall ?_)
    intro u hu
    have hd : dist u c < ρ := hu
    exact Real.log_nonneg ((one_le_div (by linarith)).2 (by linarith [dist_nonneg (x := u) (y := c)]))
  rw [lintegral_eq_lintegral_meas_lt _ hnn hmeas.aemeasurable]
  have hbound : ∀ t ∈ Ioi (0 : ℝ),
      (volume.restrict (Metric.ball c ρ)) {a | t < Real.log (ρ / (ρ - dist a c))} ≤
        ENNReal.ofReal (2 * Real.pi * ρ ^ 2 * Real.exp (-t)) := by
    intro t ht
    have ht : 0 < t := ht
    set e := Real.exp (-t) with he
    have he0 : 0 < e := Real.exp_pos _
    have he1 : e < 1 := by rw [he, Real.exp_lt_one_iff]; linarith
    rw [Measure.restrict_apply' Metric.isOpen_ball.measurableSet]
    have hsub : {a : Plane | t < Real.log (ρ / (ρ - dist a c))} ∩ Metric.ball c ρ ⊆
        Metric.ball c ρ \ Metric.ball c (ρ * (1 - e)) := by
      rintro a ⟨ha, hab⟩
      refine ⟨hab, ?_⟩
      have hd : dist a c < ρ := hab
      have hpos : 0 < ρ / (ρ - dist a c) := div_pos hρ (by linarith)
      have := (Real.lt_log_iff_exp_lt hpos).1 ha
      rw [lt_div_iff₀ (by linarith)] at this
      have hee : Real.exp t * e = 1 := by rw [he, ← Real.exp_add]; simp
      rw [Metric.mem_ball, not_lt]
      nlinarith
    calc _ ≤ volume (Metric.ball c ρ \ Metric.ball c (ρ * (1 - e))) := measure_mono hsub
      _ = volume (Metric.ball c ρ) - volume (Metric.ball c (ρ * (1 - e))) :=
          measure_sdiff (Metric.ball_subset_ball (by nlinarith)) Metric.isOpen_ball.nullMeasurableSet
            measure_ball_lt_top.ne
      _ = ENNReal.ofReal (Real.pi * ρ ^ 2 - Real.pi * (ρ * (1 - e)) ^ 2) := by
          rw [volume_ball_plane c hρ.le, volume_ball_plane c (by nlinarith),
            ← ENNReal.ofReal_sub _ (by positivity)]
      _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          nlinarith [Real.pi_pos, mul_pos Real.pi_pos (mul_pos hρ hρ), mul_pos he0 (mul_pos Real.pi_pos (mul_pos hρ hρ))]
  calc _ ≤ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (2 * Real.pi * ρ ^ 2 * Real.exp (-t)) :=
        setLIntegral_mono' measurableSet_Ioi hbound
    _ = ENNReal.ofReal (2 * Real.pi * ρ ^ 2) := by
        rw [← ofReal_integral_eq_lintegral_ofReal
          ((integrableOn_exp_neg_Ioi 0).const_mul _)
          (Filter.Eventually.of_forall fun t => by positivity)]
        rw [integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]

/-- At time zero the energy of moving disks is at most `2` (the exact value is `3/2`). -/
theorem energy_id_le {ρ δ : ℝ} (hδ : 0 < δ) (hδρ : δ < ρ) (hρ : ρ ≤ 1/8) :
    energy ρ δ id id ≤ 2 := by
  have hρ0 : 0 < ρ := hδ.trans hδρ
  have hinner : ∀ c : Plane, ∫⁻ u in Metric.ball c ρ,
      ENNReal.ofReal (Real.log (ρ / max δ (gap id id ρ u c))) ≤
        ENNReal.ofReal (2 * Real.pi * ρ ^ 2) := by
    intro c
    refine le_trans (setLIntegral_mono' Metric.isOpen_ball.measurableSet fun u hu => ?_)
      (lintegral_log_ball_le c hρ0)
    apply ENNReal.ofReal_le_ofReal
    have hd : dist u c < ρ := hu
    have hg := sub_dist_le_gap (c := c) (u := u) hρ
    have hr : 0 < ρ - dist u c := by linarith
    apply Real.log_le_log (div_pos hρ0 (lt_max_of_lt_left hδ))
    exact div_le_div_of_nonneg_left hρ0.le hr (hg.trans (le_max_right _ _))
  unfold energy
  calc ENNReal.ofReal (1 / (Real.pi * ρ ^ 2)) * ∫⁻ c in unitCell, ∫⁻ u in Metric.ball c ρ,
        ENNReal.ofReal (Real.log (ρ / max δ (gap id id ρ u c))) ≤
      ENNReal.ofReal (1 / (Real.pi * ρ ^ 2)) * ∫⁻ c in unitCell,
        ENNReal.ofReal (2 * Real.pi * ρ ^ 2) :=
        mul_le_mul_right (lintegral_mono fun c => hinner c) _
    _ = ENNReal.ofReal (1 / (Real.pi * ρ ^ 2) * (2 * Real.pi * ρ ^ 2)) := by
        rw [setLIntegral_const, volume_unitCell, mul_one,
          ← ENNReal.ofReal_mul (by positivity)]
    _ = 2 := by
        have : 1 / (Real.pi * ρ ^ 2) * (2 * Real.pi * ρ ^ 2) = 2 := by
          field_simp
        rw [this, ENNReal.ofReal_ofNat]

end Bressan.DoubleLog
