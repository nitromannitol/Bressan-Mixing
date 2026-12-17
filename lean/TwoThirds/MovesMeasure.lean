import TwoThirds.Main
import TwoThirds.SlideMP
import Superexponential.Ambrosio.Moves

/-!
# Area and continuity in measure for our moves (Ambrosio route, step 4)

* `MovesM_mp`: every valid move (shift, half turn, slide) preserves the area of the torus, and so does
  every composition of valid moves (`MovesM_compose_mp`). The shift and the half turn are a
  measure-preserving map (`down s`, `z ↦ c - z`) on a region it maps onto itself and the identity
  off it (`MovesM_piecewise_mp`, the argument of Superexponential's `turn_measurePreserving`); the
  slide is `slide_measurePreserving`.
* `MovesM_precomp`: precomposition with measure-preserving maps is continuous in measure, for any
  measurable `g` of the torus. The torus is cut into cells of side `1/N` (`MovesM_cell`), and the
  preimage under `g` of each cell is approximated from inside, and its complement too, by compact
  sets at positive distance (`MovesM_setClose`).
* `MovesM_approx_comp`: `Superexponential.Ambrosio.ApproxRealizes.comp` with its oscillation
  hypothesis on `g` replaced by `MovesM_precomp` (the slide is not continuous at the scale needed
  there near its ridge, and measurability suffices); `MovesM_approx_compose` and
  `MovesM_approxCompose`: `ApproxCompose` (`Main.lean`) from the approximate realization of each
  single valid move.
-/

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace TwoThirds

open Superexponential (TwoTorus project column)
open Superexponential.Ambrosio (ApproxRealizes approxRealizes_id)

/-! ### Area -/

open scoped Classical in
/-- A measure-preserving map on a region it maps onto itself, and the identity off it. -/
theorem MovesM_piecewise_mp {S : Set TwoTorus} (hS : MeasurableSet S) {d : TwoTorus → TwoTorus}
    (hd : MeasurePreserving d volume volume) (hdS : d ⁻¹' S = S) :
    MeasurePreserving (fun z => if z ∈ S then d z else z) volume volume := by
  have hfm : Measurable (fun z : TwoTorus => if z ∈ S then d z else z) :=
    Measurable.ite hS hd.measurable measurable_id
  refine ⟨hfm, Measure.ext fun T hT => ?_⟩
  rw [Measure.map_apply hfm hT]
  have h1 : (fun z => if z ∈ S then d z else z) ⁻¹' T ∩ S = d ⁻¹' (T ∩ S) := by
    ext z
    constructor
    · rintro ⟨h, hz⟩
      simp only [mem_preimage, hz, if_true] at h
      exact ⟨h, by rw [← hdS] at hz; exact hz⟩
    · rintro ⟨h, hz⟩
      have hz' : z ∈ S := by rw [← hdS]; exact hz
      exact ⟨by simpa [hz'] using h, hz'⟩
  have h2 : (fun z => if z ∈ S then d z else z) ⁻¹' T \ S = T \ S := by
    ext z
    constructor
    · rintro ⟨h, hz⟩
      simp only [mem_preimage, hz, if_false] at h
      exact ⟨h, hz⟩
    · rintro ⟨h, hz⟩
      exact ⟨by simpa [hz] using h, hz⟩
  rw [← measure_inter_add_sdiff _ hS, h1, h2, hd.measure_preimage (hT.inter hS).nullMeasurableSet,
    measure_inter_add_sdiff _ hS]

theorem MovesM_measurableSet_column (α β : ℝ) : MeasurableSet (column α β) := by
  have hc : IsClosed (((↑) : ℝ → UnitAddCircle) '' Icc α β) :=
    (isCompact_Icc.image QuotientAddGroup.continuous_mk).isClosed
  exact measurable_fst hc.measurableSet

open scoped Classical in
theorem MovesM_shift_mp (α β s : ℝ) : MeasurePreserving (Move.shift α β s).map volume volume := by
  have hd : MeasurePreserving (down s) volume volume :=
    (MeasurePreserving.id volume).prod (measurePreserving_sub_right volume (s : UnitAddCircle))
  have e : (Move.shift α β s).map = fun z => if z ∈ column α β then down s z else z := rfl
  rw [e]
  exact MovesM_piecewise_mp (MovesM_measurableSet_column α β) hd (by ext z; exact Iff.rfl)

open scoped Classical in
theorem MovesM_half_mp (x y w h : ℝ) (hv : (Move.half x y w h).Valid) :
    MeasurePreserving (Move.half x y w h).map volume volume := by
  obtain ⟨-, hw1, -, hh1⟩ := hv
  have hd : MeasurePreserving (fun z : TwoTorus => pt (2 * x + w) (2 * y + h) - z) volume volume :=
    (Measure.measurePreserving_sub_left (volume : Measure UnitAddCircle) _).prod
      (Measure.measurePreserving_sub_left (volume : Measure UnitAddCircle) _)
  have hmem : ∀ z ∈ rect x y w h, pt (2 * x + w) (2 * y + h) - z ∈ rect x y w h := by
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨(2 * x + w - p.1, 2 * y + h - p.2),
      ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, ⟨by linarith [hp.2.2], by linarith [hp.2.1]⟩⟩, ?_⟩
    show pt (2 * x + w - p.1) (2 * y + h - p.2) = pt (2 * x + w) (2 * y + h) - pt p.1 p.2
    simp only [pt, Prod.mk_sub_mk, AddCircle.coe_sub]
  have hdS : (fun z : TwoTorus => pt (2 * x + w) (2 * y + h) - z) ⁻¹' rect x y w h =
      rect x y w h := by
    ext z
    constructor
    · intro hz
      have := hmem _ hz
      rwa [sub_sub_cancel] at this
    · exact hmem z
  have e : (Move.half x y w h).map =
      fun z => if z ∈ rect x y w h then pt (2 * x + w) (2 * y + h) - z else z := rfl
  rw [e]
  exact MovesM_piecewise_mp (rect_measurable hw1 hh1) hd hdS

/-- **Every valid move preserves area.** -/
theorem MovesM_mp {m : Move} (hm : m.Valid) : MeasurePreserving m.map volume volume := by
  cases m with
  | shift α β s => exact MovesM_shift_mp α β s
  | half x y w h => exact MovesM_half_mp x y w h hm
  | slide x y W h a cw => exact slide_measurePreserving x y W h a cw hm

theorem MovesM_compose_append (ms : List Move) (m : Move) :
    compose (ms ++ [m]) = m.map ∘ compose ms := by
  funext z
  simp [compose, List.foldl_append]

theorem MovesM_totalCost_append (ms : List Move) (m : Move) :
    totalCost (ms ++ [m]) = totalCost ms + m.cost := by
  simp [totalCost]

/-- **Every composition of valid moves preserves area.** -/
theorem MovesM_compose_mp : ∀ ms : List Move, (∀ m ∈ ms, m.Valid) →
    MeasurePreserving (compose ms) volume volume := by
  intro ms
  induction ms using List.reverseRecOn with
  | nil => intro _; exact MeasurePreserving.id _
  | append_singleton ms m ih =>
    intro hv
    rw [MovesM_compose_append]
    exact (MovesM_mp (hv m (by simp))).comp (ih fun m' hm' => hv m' (by simp [hm']))

/-! ### Precomposition is continuous in measure -/

/-- A measurable set and its complement are approximated from inside by compact sets at positive
distance `ρ`; so if `Φ` and `f` preserve area, `Φ z ∈ E` and `f z ∉ E` force `ρ ≤ dist (Φ z) (f z)`
outside two small sets. -/
theorem MovesM_setClose {E : Set TwoTorus} (hE : MeasurableSet E) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ ρ > (0 : ℝ), ∀ Φ f : TwoTorus → TwoTorus, MeasurePreserving Φ volume volume →
      MeasurePreserving f volume volume →
      volume (Φ ⁻¹' E \ f ⁻¹' E) ≤ volume {z | ρ ≤ dist (Φ z) (f z)} + ε + ε := by
  obtain ⟨K, hKE, hK, hKv⟩ := hE.exists_isCompact_sdiff_lt (μ := volume) (measure_ne_top _ _) hε
  obtain ⟨L, hLE, hL, hLv⟩ :=
    hE.compl.exists_isCompact_sdiff_lt (μ := volume) (measure_ne_top _ _) hε
  have hKL : K ⊆ Lᶜ := by
    intro x hx hxL
    exact hLE hxL (hKE hx)
  obtain ⟨δ, hδ, hδK⟩ := hK.exists_thickening_subset_open hL.isClosed.isOpen_compl hKL
  refine ⟨δ, hδ, fun Φ f hΦ hf => ?_⟩
  have hsub : Φ ⁻¹' E \ f ⁻¹' E ⊆
      ({z | δ ≤ dist (Φ z) (f z)} ∪ Φ ⁻¹' (E \ K)) ∪ f ⁻¹' (Eᶜ \ L) := by
    rintro z ⟨hz1, hz2⟩
    by_cases hK' : Φ z ∈ K
    · by_cases hL' : f z ∈ L
      · left; left
        show δ ≤ dist (Φ z) (f z)
        by_contra hlt
        rw [not_le] at hlt
        have : f z ∈ Metric.thickening δ K :=
          Metric.mem_thickening_iff.2 ⟨Φ z, hK', by rw [dist_comm]; exact hlt⟩
        exact hδK this hL'
      · right; exact ⟨hz2, hL'⟩
    · left; right; exact ⟨hz1, hK'⟩
  refine (measure_mono hsub).trans ?_
  refine (measure_union_le _ _).trans
    (add_le_add ((measure_union_le _ _).trans (add_le_add le_rfl ?_)) ?_)
  · rw [hΦ.measure_preimage (hE.diff hK.isClosed.measurableSet).nullMeasurableSet]
    exact hKv.le
  · rw [hf.measure_preimage (hE.compl.diff hL.isClosed.measurableSet).nullMeasurableSet]
    exact hLv.le

/-- The cell of side `1/N` of a point of the torus. -/
def MovesM_cell (N : ℕ) (q : TwoTorus) : ℤ × ℤ :=
  (⌊(N : ℝ) * rep q.1⌋, ⌊(N : ℝ) * rep q.2⌋)

theorem MovesM_cell_measurable (N : ℕ) : Measurable (MovesM_cell N) := by
  unfold MovesM_cell
  exact (Int.measurable_floor.comp (measurable_const.mul (mp_measurable_rep.comp measurable_fst))).prodMk
    (Int.measurable_floor.comp (measurable_const.mul (mp_measurable_rep.comp measurable_snd)))

theorem MovesM_rep_mem (u : UnitAddCircle) : 0 ≤ rep u ∧ rep u < 1 := by
  have h : rep u ∈ Ico (0 : ℝ) (0 + 1) := (AddCircle.equivIco 1 0 u).2
  rw [zero_add] at h
  exact ⟨h.1, h.2⟩

theorem MovesM_coe_rep (u : UnitAddCircle) : ((rep u : ℝ) : UnitAddCircle) = u := by
  show ((AddCircle.equivIco 1 0 u : ℝ) : UnitAddCircle) = u
  rw [AddCircle.coe_equivIco]

theorem MovesM_dist_le (u v : UnitAddCircle) : dist u v ≤ |rep u - rep v| := by
  have := Superexponential.Ambrosio.Moves.norm_coe_le_abs (rep u - rep v)
  rwa [AddCircle.coe_sub, MovesM_coe_rep, MovesM_coe_rep, ← dist_eq_norm] at this

theorem MovesM_cell_dist {N : ℕ} (hN : 0 < N) {a b : TwoTorus}
    (h : MovesM_cell N a = MovesM_cell N b) : dist a b < 1 / N := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have h1 : ⌊(N : ℝ) * rep a.1⌋ = ⌊(N : ℝ) * rep b.1⌋ := congrArg Prod.fst h
  have h2 : ⌊(N : ℝ) * rep a.2⌋ = ⌊(N : ℝ) * rep b.2⌋ := congrArg Prod.snd h
  have e1 := Int.abs_sub_lt_one_of_floor_eq_floor h1
  have e2 := Int.abs_sub_lt_one_of_floor_eq_floor h2
  rw [← mul_sub, abs_mul, abs_of_pos hN'] at e1 e2
  rw [Prod.dist_eq, max_lt_iff]
  constructor
  · refine (MovesM_dist_le _ _).trans_lt ?_
    rw [lt_div_iff₀ hN']; linarith
  · refine (MovesM_dist_le _ _).trans_lt ?_
    rw [lt_div_iff₀ hN']; linarith

theorem MovesM_cell_mem {N : ℕ} (hN : 0 < N) (q : TwoTorus) :
    MovesM_cell N q ∈ Finset.Ico (0 : ℤ) N ×ˢ Finset.Ico (0 : ℤ) N := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have a1 := MovesM_rep_mem q.1
  have a2 := MovesM_rep_mem q.2
  simp only [MovesM_cell, Finset.mem_product, Finset.mem_Ico]
  refine ⟨⟨Int.floor_nonneg.2 (mul_nonneg hN'.le a1.1), ?_⟩,
    ⟨Int.floor_nonneg.2 (mul_nonneg hN'.le a2.1), ?_⟩⟩
  · rw [Int.floor_lt]; push_cast; nlinarith
  · rw [Int.floor_lt]; push_cast; nlinarith

theorem MovesM_finset_min {ι : Type*} (S : Finset ι) (r : ι → ℝ) (hr : ∀ i, 0 < r i) :
    ∃ ρ > (0 : ℝ), ∀ i ∈ S, ρ ≤ r i := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun i hi => by simp at hi⟩
  | insert a S ha ih =>
    obtain ⟨ρ, hρ, h⟩ := ih
    refine ⟨min ρ (r a), lt_min hρ (hr a), fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (h i hi)

/-- **Precomposition with measure-preserving maps is continuous in measure**, for any measurable
map `g` of the torus. -/
theorem MovesM_precomp {g : TwoTorus → TwoTorus} (hg : Measurable g) {κ η : ℝ} (hκ : 0 < κ)
    (hη : 0 < η) :
    ∃ ρ > (0 : ℝ), ∃ ρ' > (0 : ℝ), ∀ Φ f : TwoTorus → TwoTorus,
      MeasurePreserving Φ volume volume → MeasurePreserving f volume volume →
      volume {z | ρ ≤ dist (Φ z) (f z)} ≤ ENNReal.ofReal ρ' →
      volume {z | κ ≤ dist (g (Φ z)) (g (f z))} ≤ ENNReal.ofReal η := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / κ)
  have hN0 : (0 : ℝ) < N := lt_trans (by positivity) hN
  have hNpos : 0 < N := by exact_mod_cast hN0
  have hNκ : 1 / (N : ℝ) < κ := by
    rw [div_lt_iff₀ hN0]; rw [div_lt_iff₀ hκ] at hN; linarith
  set S : Finset (ℤ × ℤ) := Finset.Ico (0 : ℤ) N ×ˢ Finset.Ico (0 : ℤ) N with hS
  set M : ℕ := S.card with hM
  have hM0 : (0 : ℝ) < M := by
    have hmem : ((0 : ℤ), (0 : ℤ)) ∈ S := by simp [hS, hNpos]
    have h1 : 0 < M := Finset.card_pos.2 ⟨_, hmem⟩
    exact_mod_cast h1
  have hMne : (M : ℝ) ≠ 0 := hM0.ne'
  set ε : ℝ := η / (3 * M) with hε
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hE : ∀ k : ℤ × ℤ, MeasurableSet ((MovesM_cell N ∘ g) ⁻¹' {k}) :=
    fun k => ((MovesM_cell_measurable N).comp hg) (measurableSet_singleton k)
  have hB := fun k => MovesM_setClose (hE k) (ENNReal.ofReal_pos.2 hε0).ne'
  choose r hr hB using hB
  obtain ⟨ρ, hρ, hρr⟩ := MovesM_finset_min S r hr
  refine ⟨ρ, hρ, ε, hε0, fun Φ f hΦ hf hclose => ?_⟩
  have hsub : {z | κ ≤ dist (g (Φ z)) (g (f z))} ⊆
      ⋃ k ∈ S, (Φ ⁻¹' ((MovesM_cell N ∘ g) ⁻¹' {k}) \ f ⁻¹' ((MovesM_cell N ∘ g) ⁻¹' {k})) := by
    intro z hz
    have hz' : κ ≤ dist (g (Φ z)) (g (f z)) := hz
    refine mem_iUnion₂.2 ⟨MovesM_cell N (g (Φ z)), MovesM_cell_mem hNpos _, rfl, fun h => ?_⟩
    have h' : MovesM_cell N (g (f z)) = MovesM_cell N (g (Φ z)) := h
    have := MovesM_cell_dist hNpos h'.symm
    linarith
  calc volume {z | κ ≤ dist (g (Φ z)) (g (f z))}
      ≤ volume (⋃ k ∈ S, (Φ ⁻¹' ((MovesM_cell N ∘ g) ⁻¹' {k}) \
          f ⁻¹' ((MovesM_cell N ∘ g) ⁻¹' {k}))) := measure_mono hsub
    _ ≤ ∑ k ∈ S, volume (Φ ⁻¹' ((MovesM_cell N ∘ g) ⁻¹' {k}) \
          f ⁻¹' ((MovesM_cell N ∘ g) ⁻¹' {k})) := measure_biUnion_finset_le _ _
    _ ≤ ∑ k ∈ S, ENNReal.ofReal (3 * ε) := by
        refine Finset.sum_le_sum fun k hk => ?_
        refine (hB k Φ f hΦ hf).trans ?_
        have hsub2 : {z | r k ≤ dist (Φ z) (f z)} ⊆ {z | ρ ≤ dist (Φ z) (f z)} := by
          intro z hz
          have hz' : r k ≤ dist (Φ z) (f z) := hz
          show ρ ≤ dist (Φ z) (f z)
          exact (hρr k hk).trans hz'
        have h1 : volume {z | r k ≤ dist (Φ z) (f z)} ≤ ENNReal.ofReal ε :=
          (measure_mono hsub2).trans hclose
        rw [show 3 * ε = ε + ε + ε by ring, ENNReal.ofReal_add (by linarith) hε0.le,
          ENNReal.ofReal_add hε0.le hε0.le]
        exact add_le_add (add_le_add h1 le_rfl) le_rfl
    _ = ENNReal.ofReal η := by
        rw [Finset.sum_const, nsmul_eq_mul, ← hM, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1
        rw [hε]
        first | (field_simp; ring) | field_simp

/-! ### Composition of approximate realizations -/

/-- `ApproxRealizes.comp` with the oscillation hypothesis on `g` replaced by continuity in measure of
the precomposition (`MovesM_precomp`). -/
theorem MovesM_approx_comp {f g : TwoTorus → TwoTorus} {ε₁ η₁ c₁ ε₂ η₂ c₂ κ η : ℝ}
    (H₁ : ApproxRealizes f ε₁ η₁ c₁) (H₂ : ApproxRealizes g ε₂ η₂ c₂)
    (hgk : ∀ Φ : TwoTorus → TwoTorus, MeasurePreserving Φ volume volume →
      volume {z | ε₁ ≤ dist (Φ z) (f z)} ≤ ENNReal.ofReal η₁ →
      volume {z | κ ≤ dist (g (Φ z)) (g (f z))} ≤ ENNReal.ofReal η)
    (hη₂ : 0 ≤ η₂) (hη : 0 ≤ η) :
    ApproxRealizes (g ∘ f) (ε₂ + κ) (η₂ + η) (c₁ + c₂) := by
  obtain ⟨X, Φ, hΦ, hp, hc1, hX⟩ := H₁
  obtain ⟨Y, Ψ, hΨ, hq, hc2, hY⟩ := H₂
  refine ⟨Superexponential.Smoothing.Concatenation.append X Y, Φ.trans Ψ, hΨ.comp hΦ, ?_, ?_, ?_⟩
  · intro p
    change project (Superexponential.Smoothing.Concatenation.motion X Y 1 p) = _
    rw [Superexponential.Smoothing.Concatenation.endpoint_motion, hq, hp]
    rfl
  · have hsub : {z | ε₂ + κ ≤ dist ((Φ.trans Ψ) z) ((g ∘ f) z)} ⊆
        Φ ⁻¹' {w | ε₂ ≤ dist (Ψ w) (g w)} ∪ {z | κ ≤ dist (g (Φ z)) (g (f z))} := by
      intro z hz
      by_contra hcon
      simp only [mem_union, mem_setOf_eq, mem_preimage, not_or, not_le] at hcon
      obtain ⟨h1, h2⟩ := hcon
      have : dist ((Φ.trans Ψ) z) ((g ∘ f) z) < ε₂ + κ := by
        change dist (Ψ (Φ z)) (g (f z)) < ε₂ + κ
        calc dist (Ψ (Φ z)) (g (f z)) ≤ dist (Ψ (Φ z)) (g (Φ z)) + dist (g (Φ z)) (g (f z)) :=
              dist_triangle _ _ _
          _ < ε₂ + κ := add_lt_add h1 h2
      exact absurd hz (not_le.mpr this)
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    rw [ENNReal.ofReal_add hη₂ hη]
    refine add_le_add ?_ (hgk Φ hΦ hc1)
    rw [hΦ.measure_preimage_equiv]
    exact hc2
  · rw [Superexponential.Smoothing.Concatenation.cost_append]
    exact add_le_add hX hY

/-- Every finite sequence of valid moves is realized approximately, to any precision, if every valid
move is (copy of `approxRealizes_compose`). -/
theorem MovesM_approx_compose {C : ℝ}
    (hmove : ∀ m : Move, m.Valid → ∀ ε > (0 : ℝ), ApproxRealizes m.map ε ε (C * m.cost)) :
    ∀ ms : List Move, (∀ m ∈ ms, m.Valid) → ∀ ε > (0 : ℝ), ∀ η > (0 : ℝ),
      ApproxRealizes (compose ms) ε η (C * totalCost ms) := by
  intro ms
  induction ms using List.reverseRecOn with
  | nil =>
    intro _ ε hε η _
    have : compose [] = id := by funext z; rfl
    rw [this, show totalCost [] = 0 from rfl, mul_zero]
    exact approxRealizes_id hε η
  | append_singleton ms m ih =>
    intro hv ε hε η hη
    have hm : m.Valid := hv m (by simp)
    have hv' : ∀ m' ∈ ms, m'.Valid := fun m' hm' => hv m' (by simp [hm'])
    set τ := min (ε / 2) (η / 2) with hτ
    have hτ0 : 0 < τ := lt_min (by positivity) (by positivity)
    obtain ⟨ρ, hρ, ρ', hρ', hpre⟩ := MovesM_precomp (MovesM_mp hm).measurable hτ0 (half_pos hη)
    have H₁ := ih hv' ρ hρ ρ' hρ'
    have H₂ := hmove m hm τ hτ0
    have H := MovesM_approx_comp H₁ H₂
      (fun Φ hΦ hc => hpre Φ (compose ms) hΦ (MovesM_compose_mp ms hv') hc) hτ0.le
      (half_pos hη).le
    rw [MovesM_compose_append, MovesM_totalCost_append, mul_add]
    refine H.mono ?_ ?_ le_rfl
    · have := min_le_left (ε / 2) (η / 2); linarith
    · have := min_le_right (ε / 2) (η / 2); linarith

/-- **`ApproxCompose` from the single moves**: if every valid move is realized approximately at cost
`C` times its cost, then so is every sequence of valid moves. -/
theorem MovesM_approxCompose
    (hmove : ∃ C > (0 : ℝ), ∀ m : Move, m.Valid → ∀ ε > (0 : ℝ),
      ApproxRealizes m.map ε ε (C * m.cost)) :
    ApproxCompose := by
  obtain ⟨C, hC, h⟩ := hmove
  exact ⟨C, hC, fun ms hv ρ hρ => MovesM_approx_compose h ms hv ρ hρ ρ hρ⟩

end TwoThirds
