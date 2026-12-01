import Superexponential.Ambrosio.ChordClose
import Superexponential.Ambrosio.Statements
import Superexponential.ComposeInjective
import Superexponential.Smoothing.FlowList
import Superexponential.Smoothing.Action
import Superexponential.Smoothing.FlowDivergence
import Superexponential.Smoothing.TorusArea

/-!
# Theorem 1.2 the way Appendix A proves it

This file proves `main_of_ambrosio : Discrete → Main` from the statements of
`Superexponential.Ambrosio.Statements` and General B's Lemma A.1, following the paper's proof of
Theorem 1.2:

* each move is the time-one map of the regular Lagrangian flow of its field (Lemma A.1: General
  B's `ShiftFieldFlow`, `TurnFieldFlow`, existence), of total variation at most `8` times its cost
  (`ShiftFieldStatic`, `TurnFieldStatic`);
* mollifying the field gives a smooth divergence-free field of no larger cost (`MollifySmooth`,
  `MollifyDivergenceFree`, `MollifyCost`), whose flow (`FlowsOfFields`, `FlowsDescend`) converges
  in measure to the regular Lagrangian flow, hence to the move, by uniqueness and stability
  (`ShiftUniqueness`, `TurnUniqueness`, `ShiftStability`, `TurnStability`);
* running these flows one after another (General B's `Concatenation.append`) gives a smooth flow
  whose time-one map converges in measure to `ψ_N ∘ ⋯ ∘ ψ_1` (`ApproxRealizes.comp`, using that the
  moves preserve area and are continuous in measure: `MovesPreserveArea`,
  `MovesContinuousInMeasure`);
* since the boundary of `A_h` has area zero, `|Φ(A) △ A_h|` is small
  (`volume_real_image_symmDiff_le_of_close`), and the chord estimate concludes
  (`deviation_le_of_symmDiff`).

The constant is the paper's: `C = 48 C₁`, with `C₁` the constant of Proposition 1.3.
-/

noncomputable section

open Set MeasureTheory
open scoped ENNReal ContDiff symmDiff

namespace Superexponential.Ambrosio

open Smoothing.Chord Smoothing.Repair

/-- The time-one map of a flow of a smooth periodic divergence-free field descends to a
measure-preserving bijection of the torus. -/
def FlowsDescend : Prop :=
  ∀ w : Plane → Plane, ContDiff ℝ ∞ w → (∀ p k, w (p + lattice k) = w p) →
    (∀ p, divergence w p = 0) → ∀ φ : ℝ → Plane → Plane, IsFlow w φ →
      ∃ Φ : TwoTorus ≃ᵐ TwoTorus, MeasurePreserving Φ volume volume ∧
        ∀ p, project (φ 1 p) = Φ (project p)

/-! ## Approximate realizations -/

/-- The map `f` of the torus is realized approximately by a smooth incompressible flow, at cost at
most `price`: the time-one map of the flow descends to a measure-preserving bijection `Φ` of the
torus that is within `ε` of `f` outside a set of area at most `η`. -/
def ApproxRealizes (f : TwoTorus → TwoTorus) (ε η price : ℝ) : Prop :=
  ∃ (X : IncompressibleFlow) (Φ : TwoTorus ≃ᵐ TwoTorus),
    MeasurePreserving Φ volume volume ∧ (∀ p, project (X.trajectory 1 p) = Φ (project p)) ∧
    volume {z | ε ≤ dist (Φ z) (f z)} ≤ ENNReal.ofReal η ∧ cost X ≤ price

theorem ApproxRealizes.mono {f : TwoTorus → TwoTorus} {ε ε' η η' c c' : ℝ}
    (H : ApproxRealizes f ε η c) (hε : ε ≤ ε') (hη : η ≤ η') (hc : c ≤ c') :
    ApproxRealizes f ε' η' c' := by
  obtain ⟨X, Φ, h1, h2, h3, h4⟩ := H
  refine ⟨X, Φ, h1, h2, (measure_mono fun z hz => ?_).trans (h3.trans
    (ENNReal.ofReal_le_ofReal hη)), h4.trans hc⟩
  exact hε.trans hz

/-- The stationary flow realizes the identity. -/
theorem approxRealizes_id {ε : ℝ} (hε : 0 < ε) (η : ℝ) : ApproxRealizes id ε η 0 := by
  refine ⟨Smoothing.Concatenation.stationary, MeasurableEquiv.refl _, MeasurePreserving.id _,
    fun p => rfl, ?_, Smoothing.Concatenation.stationary_cost.le⟩
  have : {z : TwoTorus | ε ≤ dist ((MeasurableEquiv.refl TwoTorus) z) (id z)} = ∅ := by
    ext z
    simp only [MeasurableEquiv.refl_apply, id_eq, dist_self, mem_setOf_eq, mem_empty_iff_false,
      iff_false, not_le]
    exact hε
  rw [this, measure_empty]
  exact bot_le

/-- Approximate realizations compose, if the first map preserves area and the second is
continuous in measure at the scale of the first error. -/
theorem ApproxRealizes.comp {f g : TwoTorus → TwoTorus} {ε₁ η₁ c₁ ε₂ η₂ c₂ κ ρ κ' : ℝ}
    (H₁ : ApproxRealizes f ε₁ η₁ c₁) (hf : MeasurePreserving f volume volume)
    (H₂ : ApproxRealizes g ε₂ η₂ c₂)
    (hg : volume {w | ∃ w', dist w w' < ρ ∧ κ ≤ dist (g w) (g w')} ≤ ENNReal.ofReal κ')
    (hε : ε₁ ≤ ρ) (hη₁ : 0 ≤ η₁) (hη₂ : 0 ≤ η₂) (hκ' : 0 ≤ κ') :
    ApproxRealizes (g ∘ f) (ε₂ + κ) (η₁ + η₂ + κ') (c₁ + c₂) := by
  obtain ⟨X, Φ, hΦ, hp, hc1, hX⟩ := H₁
  obtain ⟨Y, Ψ, hΨ, hq, hc2, hY⟩ := H₂
  refine ⟨Smoothing.Concatenation.append X Y, Φ.trans Ψ, hΨ.comp hΦ, ?_, ?_, ?_⟩
  · intro p
    change project (Smoothing.Concatenation.motion X Y 1 p) = _
    rw [Smoothing.Concatenation.endpoint_motion, hq, hp]
    rfl
  · have hsub : {z | ε₂ + κ ≤ dist ((Φ.trans Ψ) z) ((g ∘ f) z)} ⊆
        ({z | ε₁ ≤ dist (Φ z) (f z)} ∪ Φ ⁻¹' {w | ε₂ ≤ dist (Ψ w) (g w)}) ∪
          f ⁻¹' {w | ∃ w', dist w w' < ρ ∧ κ ≤ dist (g w) (g w')} := by
      intro z hz
      by_contra hcon
      simp only [mem_union, mem_setOf_eq, mem_preimage, not_or, not_le, not_exists, not_and]
        at hcon
      obtain ⟨⟨h1, h2⟩, h3⟩ := hcon
      have h4 : dist (g (f z)) (g (Φ z)) < κ :=
        h3 (Φ z) (by rw [dist_comm]; exact h1.trans_le hε)
      have : dist ((Φ.trans Ψ) z) ((g ∘ f) z) < ε₂ + κ := by
        change dist (Ψ (Φ z)) (g (f z)) < ε₂ + κ
        calc dist (Ψ (Φ z)) (g (f z)) ≤ dist (Ψ (Φ z)) (g (Φ z)) + dist (g (Φ z)) (g (f z)) :=
              dist_triangle _ _ _
          _ < ε₂ + κ := add_lt_add h2 (by rw [dist_comm]; exact h4)
      exact absurd hz (not_le.mpr this)
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    rw [ENNReal.ofReal_add (by linarith [hη₁, hη₂]) hκ', ENNReal.ofReal_add hη₁ hη₂]
    refine add_le_add ((measure_union_le _ _).trans (add_le_add hc1 ?_)) ?_
    · rw [hΦ.measure_preimage_equiv]; exact hc2
    · exact (measure_preimage_le_of_measurePreserving hf _).trans hg
  · rw [Smoothing.Concatenation.cost_append]
    exact add_le_add hX hY

/-! ## One move -/

/-- The field of a valid move is measurable, bounded and divergence-free, with total variation at
most `8` times the cost of the move (General B's `ShiftFieldStatic` and `TurnFieldStatic`). -/
theorem moveField_static (hSS : ShiftFieldStatic) (hTS : TurnFieldStatic) {m : Move}
    (hm : m.Valid) :
    Measurable (moveField m) ∧ (∃ B, ∀ z, ‖moveField m z‖ ≤ B) ∧ DivergenceFree (moveField m) ∧
      totalVariation (moveField m) ≤ ENNReal.ofReal (8 * m.cost) := by
  cases m with
  | shift α β s =>
    obtain ⟨h1, h2⟩ := hm
    obtain ⟨meas, bd, div, tv⟩ := hSS α β s h1 h2
    refine ⟨meas, ⟨|s|, bd⟩, div, tv.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    simp only [Move.cost]
    nlinarith [abs_nonneg s]
  | turn a₁ a₂ ℓ ccw =>
    obtain ⟨h1, h2⟩ := hm
    obtain ⟨meas, bd, div, tv⟩ := hTS a₁ a₂ ℓ ccw h1 h2
    exact ⟨meas, ⟨ℓ, bd⟩, div, by simpa [Move.cost, moveField] using tv⟩

theorem Move.cost_nonneg (m : Move) : 0 ≤ m.cost := by
  cases m with
  | shift α β s => simp only [Move.cost]; positivity
  | turn a₁ a₂ ℓ ccw => simp only [Move.cost]; positivity

/-- **The mollified flows of the field of a move converge to the move** (the paper's use of
Ambrosio's Theorems 6.2, 6.4 and 6.6): the field has a regular Lagrangian flow whose time-one map
is the move (Lemma A.1, existence), the time-one maps of the flows of the mollified fields converge
to the time-one map of any regular Lagrangian flow (uniqueness and stability), hence to the move. -/
theorem moveField_converges (hSF : ShiftFieldFlow) (hTF : TurnFieldFlow)
    (hSU : ShiftUniqueness) (hTU : TurnUniqueness) (hSSt : ShiftStability)
    (hTSt : TurnStability) {m : Move} (hm : m.Valid) :
    MollifiedFlowsConverge (moveField m ∘ project) (fun x => m.map (project x)) := by
  cases m with
  | shift α β s =>
    obtain ⟨h1, h2⟩ := hm
    obtain ⟨X, hX, one⟩ := hSF α β s h1 h2
    exact (shift_mollifiedFlowsConverge_rlf hSSt hSU h1 h2 hX).congr_ae one
  | turn a₁ a₂ ℓ ccw =>
    obtain ⟨h1, h2⟩ := hm
    obtain ⟨X, hX, one⟩ := hTF a₁ a₂ ℓ ccw h1 h2
    exact (turn_mollifiedFlowsConverge_rlf hTSt hTU h1 h2 hX).congr_ae one

/-- The ingredients of the proof of Theorem 1.2, other than Proposition 1.3: Lemma A.1 (General B),
the special cases of Ambrosio's theorems and the facts about mollification, which are the premises
of the paper's proof; and four facts that this formal route needs and the paper does not state:
`flows` (the smooth field `b_δ` as an `IncompressibleFlow`), `descend` (its time-one map descends to
the torus), `movesArea` and `movesCont` (needed because the moves are composed by hand, see
`main_of_ambrosio`). All of them are proved (`Ambrosio/Main.lean`). -/
structure AppendixA : Prop where
  shiftStatic : ShiftFieldStatic
  turnStatic : TurnFieldStatic
  shiftFlow : ShiftFieldFlow
  turnFlow : TurnFieldFlow
  shiftUnique : ShiftUniqueness
  turnUnique : TurnUniqueness
  shiftStable : ShiftStability
  turnStable : TurnStability
  mollifySmooth : MollifySmooth
  mollifyDiv : MollifyDivergenceFree
  mollifyCost : MollifyCost
  flows : FlowsOfFields
  descend : FlowsDescend
  movesArea : MovesPreserveArea
  movesCont : MovesContinuousInMeasure

/-- Each valid move is realized approximately by the flow of its mollified field, at cost at most
`8` times its cost. -/
theorem approxRealizes_move (H : AppendixA) {m : Move} (hm : m.Valid) {ε : ℝ} (hε : 0 < ε) :
    ApproxRealizes m.map ε ε (8 * m.cost) := by
  obtain ⟨meas, bd, div, tv⟩ := moveField_static H.shiftStatic H.turnStatic hm
  obtain ⟨δ₀, hδ₀, conv⟩ := moveField_converges H.shiftFlow H.turnFlow H.shiftUnique
    H.turnUnique H.shiftStable H.turnStable hm ε hε
  set δ := δ₀ / 2 with hδdef
  have hδ : δ ∈ Ioo (0 : ℝ) δ₀ := ⟨by positivity, by linarith⟩
  set w := mollify δ (moveField m ∘ project) with hw
  obtain ⟨wsmooth, wper⟩ := H.mollifySmooth (moveField m) meas bd δ hδ.1
  have wdiv := H.mollifyDiv (moveField m) meas bd div δ hδ.1
  have wcost := H.mollifyCost (moveField m) meas bd δ hδ.1
  obtain ⟨X, hXcost, φ, hφ, hXφ⟩ := H.flows w wsmooth wper wdiv
  obtain ⟨Φ, hΦ, hcomm⟩ := H.descend w wsmooth wper wdiv φ hφ
  refine ⟨X, Φ, hΦ, fun p => by rw [hXφ, hcomm], ?_, ?_⟩
  · have hmm : Measurable m.map := (H.movesArea m hm).measurable
    have hS : MeasurableSet {z | ε ≤ dist (Φ z) (m.map z)} :=
      measurableSet_le measurable_const (Φ.measurable.dist hmm)
    have hcell := Smoothing.TorusArea.cell_volume hS
    have heq : project ⁻¹' {z | ε ≤ dist (Φ z) (m.map z)} ∩ unitCell =
        {x | x ∈ unitCell ∧ ε ≤ dist (project (φ 1 x)) (m.map (project x))} := by
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_setOf_eq, hcomm]
      exact and_comm
    have hfin : volume {x | x ∈ unitCell ∧ ε ≤ dist (project (φ 1 x)) (m.map (project x))} ≠ ⊤ :=
      ne_top_of_le_ne_top volume_unitCell_ne_top (measure_mono fun x hx => hx.1)
    have hbound := conv δ hδ φ hφ
    change volume {z | ε ≤ dist (Φ z) (m.map z)} ≤ _
    rw [← hcell]
    change volume (project ⁻¹' {z | ε ≤ dist (Φ z) (m.map z)} ∩ unitCell) ≤ _
    rw [heq, ← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal hbound
  · have h8 : 0 ≤ 8 * m.cost := by have := Move.cost_nonneg m; positivity
    have := (wcost.trans tv)
    rw [ENNReal.ofReal_le_ofReal_iff h8] at this
    exact hXcost.trans this

/-! ## Sequences of moves -/

theorem compose_append (ms : List Move) (m : Move) :
    compose (ms ++ [m]) = m.map ∘ compose ms := by
  funext z
  simp [compose, List.foldl_append]

theorem totalCost_append (ms : List Move) (m : Move) :
    totalCost (ms ++ [m]) = totalCost ms + m.cost := by
  simp [totalCost]

theorem compose_measurePreserving (hMP : MovesPreserveArea) :
    ∀ ms : List Move, (∀ m ∈ ms, m.Valid) → MeasurePreserving (compose ms) volume volume := by
  intro ms
  induction ms using List.reverseRecOn with
  | nil => intro _; exact MeasurePreserving.id _
  | append_singleton ms m ih =>
    intro hv
    rw [compose_append]
    exact (hMP m (hv m (by simp))).comp (ih fun m' hm' => hv m' (by simp [hm']))

/-- Every finite sequence of valid moves is realized approximately, to any precision, at cost at
most `8` times its total cost. -/
theorem approxRealizes_compose (H : AppendixA) :
    ∀ ms : List Move, (∀ m ∈ ms, m.Valid) → ∀ ε > (0 : ℝ), ∀ η > (0 : ℝ),
      ApproxRealizes (compose ms) ε η (8 * totalCost ms) := by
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
    set κ := min (ε / 2) (η / 3) with hκ
    have hκpos : 0 < κ := lt_min (by positivity) (by positivity)
    obtain ⟨ρ, hρ, hcont⟩ := H.movesCont m hm κ hκpos
    have H₁ := ih hv' ρ hρ (η / 3) (by positivity)
    have H₂ := approxRealizes_move H hm hκpos
    have H := ApproxRealizes.comp H₁ (compose_measurePreserving H.movesArea ms hv') H₂ hcont
      le_rfl (by positivity) hκpos.le hκpos.le
    rw [compose_append, totalCost_append, mul_add]
    refine H.mono ?_ ?_ le_rfl
    · have := min_le_left (ε / 2) (η / 3); linarith
    · have := min_le_right (ε / 2) (η / 3); linarith

/-! ## Theorem 1.2 -/

/-- `n^n ≥ M^{2M}` when `n ≥ 2M` and `M ≥ 1`, in the form `exp(-2 M log M) ≥ 1 / n^n` (as in
General B's `Deduction.lean`). -/
theorem inv_pow_self_le {M : ℝ} (hM : 1 ≤ M) {n : ℕ} (hn : 2 * M ≤ n) :
    1 / (n : ℝ) ^ n ≤ Real.exp (-(M * Real.log M)) ^ 2 := by
  have hn0 : (0 : ℝ) < n := by linarith
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg hM
  have hlog : Real.log M ≤ Real.log n := Real.log_le_log (by linarith) (by linarith)
  have key : 2 * M * Real.log M ≤ n * Real.log n :=
    mul_le_mul hn hlog hlogM hn0.le
  rw [← Real.exp_nat_mul, ← Real.exp_log (pow_pos hn0 n), Real.log_pow, one_div,
    ← Real.exp_neg]
  apply Real.exp_le_exp.mpr
  push_cast
  linarith

/-- **Theorem 1.2 the way Appendix A proves it**: from Proposition 1.3, Lemma A.1 and the special
cases of Ambrosio's existence, uniqueness and stability theorems, by mollifying the fields of the
moves; with the paper's constant `C = 48 C₁`. It follows Appendix A, with one difference: the
paper applies Ambrosio's theorems once, to the time-dependent field `b` that runs the moves one
after another, while here their special cases are applied to each move's autonomous field and the
resulting flows are composed by hand (`ApproxRealizes.comp`), which uses that the moves preserve
area and are continuous in measure. -/
theorem main_of_ambrosio (H : AppendixA) : Discrete → Main := by
  rintro ⟨C₁, hC₁, disc⟩
  refine ⟨48 * C₁, by positivity, fun M hM => ?_⟩
  set ε := Real.exp (-(M * Real.log M)) with hε
  have εpos : 0 < ε := Real.exp_pos _
  have εle : ε ≤ 1 := by
    rw [hε, Real.exp_le_one_iff, neg_nonpos]
    exact mul_nonneg (by linarith) (Real.log_nonneg hM)
  set n : ℕ := ⌈2 * M⌉₊ with hn
  have hn2 : 2 * M ≤ n := Nat.le_ceil _
  have hn3 : (n : ℝ) < 2 * M + 1 := Nat.ceil_lt_add_one (by linarith)
  have hn1 : 1 ≤ n := by
    have : (1 : ℝ) ≤ n := by linarith
    exact_mod_cast this
  obtain ⟨ms, valid, msCost, N, hN, null⟩ := disc n n hn1
  have hnpos : (0 : ℝ) < n := by linarith
  have Npos : 0 < N := by
    have : (0 : ℝ) < N := lt_of_lt_of_le (pow_pos hnpos n) hN
    exact_mod_cast this
  have Npos' : (0 : ℝ) < N := by exact_mod_cast Npos
  set η := ε ^ 3 / 16 with hη
  set ρ := η / (1 + 4 * N) with hρ
  have ρpos : 0 < ρ := by positivity
  obtain ⟨X, Φ, hΦ, comm, close, costX⟩ :=
    approxRealizes_compose H ms valid ρ ρpos ρ ρpos
  have herr := volume_real_image_symmDiff_le_of_close Φ (compose ms) hΦ
    (compose_measurePreserving H.movesArea ms valid) (composeInjective ms valid) null Npos
    ρpos.le close
  have herr' : ρ + 4 * N * ρ = η := by
    rw [hρ]; field_simp
  rw [herr'] at herr
  refine ⟨X, X.divergence_free, ?_, fun p => ?_⟩
  · calc cost X ≤ 8 * totalCost ms := costX
      _ ≤ 8 * (C₁ * (n + n)) := mul_le_mul_of_nonneg_left msCost (by norm_num)
      _ ≤ 48 * C₁ * M := by nlinarith
  · refine (deviation_le_of_symmDiff X Φ comm herr Npos εpos εle p).trans ?_
    have mesh : 1 / (N : ℝ) ≤ ε ^ 2 :=
      (one_div_le_one_div_of_le (pow_pos hnpos n) hN).trans (inv_pow_self_le hM hn2)
    have hπ : 1 < Real.pi := by linarith [Real.pi_gt_three]
    have t₁ : 1 / (2 * Real.pi * ε * N) ≤ ε / (2 * Real.pi) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      rw [div_le_iff₀ Npos'] at mesh
      nlinarith [Real.pi_pos]
    have t₂ : 8 * η / (Real.pi * ε ^ 2) = ε / (2 * Real.pi) := by
      rw [hη]
      field_simp
      ring
    have t₃ : ε / (2 * Real.pi) + ε / (2 * Real.pi) ≤ ε := by
      rw [← add_div, div_le_iff₀ (by positivity)]
      nlinarith
    linarith

end Superexponential.Ambrosio
