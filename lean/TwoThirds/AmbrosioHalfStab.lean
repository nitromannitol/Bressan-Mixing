import TwoThirds.AmbrosioHalfStabGood

/-!
# Ambrosio's Theorem 6.6 for the half turn (tex 443, 453)

`half_stability`: for a valid `Move.half x₀ y₀ w h`, the time-one maps of the flows of the
mollified fields `mollify δ (halfField x₀ y₀ w h ∘ project)` converge in measure to the half turn;
`half_stability_rlf`: with `half_uniqueness`, they converge to the time-one map of any regular
Lagrangian flow of the field (the form in which the paper uses Ambrosio's Theorems 6.4 and 6.6).

The proof copies Superexponential's `turnStability_of_hamiltonian` in the scaled coordinates
`z = S Y`, with `δ' = 2δ/(wh)`:
* at the good points, `2r ≤ sup z ≤ 1/2 - δ' - δ'/r`, `AmbrosioHalfStab_good`;
* outside, `sup z > 1/2 + δ'`, the mollified field vanishes, so the flow is the identity, and so is
  the half turn (`AmbrosioHalfStab_flow_const`, `AmbrosioHalf_map_of_ge`);
* the rest lies in `AmbrosioHalfStab_bad`, a set of the torus defined by
  `ρ(q) = max(d(q₁, c₁)/w, d(q₂, c₂)/h)` (`ρ ∘ project = sup z`), whose sublevel sets are products
  of arcs; its area is at most `16 r² + 4(2δ' + δ'/r)`.
-/

noncomputable section

open Set MeasureTheory Filter Topology
open scoped NNReal

namespace TwoThirds

open Superexponential (Plane TwoTorus project lattice unitCell cellAt volume_lift_inter_cellAt
  IsRegularLagrangianFlow)
open Superexponential.Ambrosio (mollify IsFlow bump MollifiedFlowsConverge)
open Superexponential.Ambrosio.Turn

/-! ## The points outside the rectangle -/

theorem AmbrosioHalfStab_mollify_zero (x₀ y₀ : ℝ) {w h : ℝ} (hw : 0 < w) (hh : 0 < h)
    {δ δ' : ℝ} (hδ : 0 < δ) (hM : (1 / w + 1 / h) * δ ≤ δ') {p : Plane}
    (hp : 1 / 2 + δ' ≤ sup (AmbrosioHalf_z x₀ y₀ w h p)) :
    mollify δ (halfField x₀ y₀ w h ∘ project) p = 0 := by
  unfold mollify
  have hM0 : 0 < 1 / w + 1 / h := add_pos (one_div_pos.2 hw) (one_div_pos.2 hh)
  have hL := AmbrosioHalf_lipschitz_act x₀ y₀ hw hh
  have : ∀ ζ : Plane, (bump δ).normed volume ζ • (halfField x₀ y₀ w h ∘ project) (p - ζ) = 0 := by
    intro ζ
    by_cases hz : (bump δ).normed volume ζ = 0
    · simp [hz]
    · have hzn := norm_lt_of_normed_ne hδ hz
      have h1 : dist (sup (AmbrosioHalf_z x₀ y₀ w h p)) (sup (AmbrosioHalf_z x₀ y₀ w h (p - ζ))) ≤
          ((1 / w + 1 / h).toNNReal : ℝ) * dist p (p - ζ) := hL.dist_le_mul p (p - ζ)
      rw [Real.coe_toNNReal _ hM0.le, Real.dist_eq, dist_eq_norm, sub_sub_cancel] at h1
      have h2 : (1 / w + 1 / h) * ‖ζ‖ ≤ (1 / w + 1 / h) * δ :=
        mul_le_mul_of_nonneg_left hzn.le hM0.le
      have h3 := le_abs_self
        (sup (AmbrosioHalf_z x₀ y₀ w h p) - sup (AmbrosioHalf_z x₀ y₀ w h (p - ζ)))
      have h4 : 1 / 2 ≤ sup (AmbrosioHalf_z x₀ y₀ w h (p - ζ)) := by linarith
      simp [AmbrosioHalf_field_zero x₀ y₀ hw hh h4]
  exact (integral_congr_ae (Eventually.of_forall this)).trans (integral_zero _ _)

theorem AmbrosioHalfStab_flow_const (x₀ y₀ : ℝ) {w h : ℝ} (hw : 0 < w) (hh : 0 < h) {δ δ' : ℝ}
    (hδ : 0 < δ) (hM : (1 / w + 1 / h) * δ ≤ δ') {φ : ℝ → Plane → Plane}
    (hφ : IsFlow (mollify δ (halfField x₀ y₀ w h ∘ project)) φ) {x : Plane}
    (hx : 1 / 2 + δ' < sup (AmbrosioHalf_z x₀ y₀ w h x)) :
    ∀ t ∈ Icc (0 : ℝ) 1, φ t x = x := by
  set f : ℝ → Plane := fun t => φ t x with hf
  have hcontf : ContinuousOn f (Icc 0 1) := fun t ht => (hφ.2 x t ht).continuousWithinAt
  have gcont : ContinuousOn (fun t => sup (AmbrosioHalf_z x₀ y₀ w h (f t))) (Icc 0 1) :=
    (AmbrosioHalf_lipschitz_act x₀ y₀ hw hh).continuous.comp_continuousOn hcontf
  have hsub : Icc (0 : ℝ) 1 ⊆ {t | f t = x} := by
    refine IsClosed.Icc_subset_of_forall_exists_gt ?_ (hφ.1 x) ?_
    · have := hcontf.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := x))
      rw [inter_comm] at this
      exact this
    · rintro t ⟨htx, ht0, ht1⟩ y hy
      have htx' : f t = x := htx
      have hmem : t ∈ Icc (0 : ℝ) 1 := ⟨ht0, ht1.le⟩
      have hg : 1 / 2 + δ' < sup (AmbrosioHalf_z x₀ y₀ w h (f t)) := by rw [htx']; exact hx
      have hev := (gcont t hmem).eventually (lt_mem_nhds hg)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      obtain ⟨ε, hε, hεP⟩ := hev
      set t' := min y (min (t + ε / 2) 1) with ht'
      have ht'1 : t < t' := lt_min hy (lt_min (by linarith) ht1)
      have ht'2 : t' ≤ y := min_le_left _ _
      have ht'3 : t' ≤ t + ε / 2 := (min_le_right _ _).trans (min_le_left _ _)
      have ht'4 : t' ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
      have hzero : ∀ s ∈ Icc t t', mollify δ (halfField x₀ y₀ w h ∘ project) (f s) = 0 := by
        intro s hs
        have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨ht0.trans hs.1, hs.2.trans ht'4⟩
        have := hεP (y := s) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2])
          hs01
        exact AmbrosioHalfStab_mollify_zero x₀ y₀ hw hh hδ hM this.le
      have hconst := constant_of_has_deriv_right_zero (f := f) (a := t) (b := t')
        (hcontf.mono (Icc_subset_Icc ht0 ht'4)) (by
          intro s hs
          have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨ht0.trans hs.1, hs.2.le.trans ht'4⟩
          have hd := hφ.2 x s hs01
          have hz := hzero s ⟨hs.1, hs.2.le⟩
          rw [hz] at hd
          exact hd.mono_of_mem_nhdsWithin
            (Icc_mem_nhdsGE_of_mem ⟨hs01.1, lt_of_lt_of_le hs.2 ht'4⟩))
      refine ⟨t', ?_, ht'1, ht'2⟩
      have := hconst t' ⟨ht'1.le, le_rfl⟩
      show f t' = x
      rw [this, htx']
  exact fun t ht => hsub ht

/-! ## The exceptional set -/

/-- `ρ(q) = max(d(q₁, c₁)/w, d(q₂, c₂)/h)` on the torus, so that `ρ ∘ project = sup z`. -/
def AmbrosioHalfStab_rho (x₀ y₀ w h : ℝ) (q : TwoTorus) : ℝ :=
  max (dist q.1 (((liftCenter (x₀ + w / 2) (y₀ + h / 2) 0) 0 : ℝ) : UnitAddCircle) / w)
    (dist q.2 (((liftCenter (x₀ + w / 2) (y₀ + h / 2) 0) 1 : ℝ) : UnitAddCircle) / h)

theorem AmbrosioHalfStab_rho_project (x₀ y₀ : ℝ) {w h : ℝ} (hw : 0 < w) (hh : 0 < h) (p : Plane) :
    AmbrosioHalfStab_rho x₀ y₀ w h (project p) = sup (AmbrosioHalf_z x₀ y₀ w h p) := by
  rw [AmbrosioHalf_z, AmbrosioHalf_sup_S hw hh]
  simp only [AmbrosioHalfStab_rho, project_apply, dist_unitAddCircle, ctr, rep_apply,
    PiLp.sub_apply]

theorem AmbrosioHalfStab_rho_continuous (x₀ y₀ w h : ℝ) :
    Continuous (AmbrosioHalfStab_rho x₀ y₀ w h) := by
  unfold AmbrosioHalfStab_rho
  exact ((continuous_fst.dist continuous_const).div_const _).max
    ((continuous_snd.dist continuous_const).div_const _)

theorem AmbrosioHalfStab_volume_eq (x₀ y₀ : ℝ) {w h : ℝ} (hw : 0 < w) (hh : 0 < h) {s : ℝ}
    (hs : 0 ≤ s) :
    volume {q | AmbrosioHalfStab_rho x₀ y₀ w h q ≤ s} =
      ENNReal.ofReal (min 1 (2 * (s * w)) * min 1 (2 * (s * h))) := by
  have e : {q | AmbrosioHalfStab_rho x₀ y₀ w h q ≤ s} =
      Metric.closedBall (((liftCenter (x₀ + w / 2) (y₀ + h / 2) 0) 0 : ℝ) : UnitAddCircle) (s * w) ×ˢ
        Metric.closedBall (((liftCenter (x₀ + w / 2) (y₀ + h / 2) 0) 1 : ℝ) : UnitAddCircle)
          (s * h) := by
    ext q
    simp only [mem_setOf_eq, AmbrosioHalfStab_rho, max_le_iff, div_le_iff₀ hw, div_le_iff₀ hh,
      mem_prod, Metric.mem_closedBall]
  have h0 : 0 ≤ min 1 (2 * (s * w)) := le_min zero_le_one (by positivity)
  rw [e, Measure.volume_eq_prod, Measure.prod_prod, AddCircle.volume_closedBall,
    AddCircle.volume_closedBall, ← ENNReal.ofReal_mul h0]

/-- The points of the torus near the center (`ρ < 2r`) or near the boundary of the rectangle. -/
def AmbrosioHalfStab_bad (x₀ y₀ w h δ r : ℝ) : Set TwoTorus :=
  {q | AmbrosioHalfStab_rho x₀ y₀ w h q < 2 * r} ∪
    {q | 1 / 2 - δ - δ / r < AmbrosioHalfStab_rho x₀ y₀ w h q ∧
      AmbrosioHalfStab_rho x₀ y₀ w h q ≤ 1 / 2 + δ}

theorem AmbrosioHalfStab_measurableSet_bad (x₀ y₀ w h δ r : ℝ) :
    MeasurableSet (AmbrosioHalfStab_bad x₀ y₀ w h δ r) := by
  have hd := AmbrosioHalfStab_rho_continuous x₀ y₀ w h
  exact MeasurableSet.union (isOpen_lt hd continuous_const).measurableSet
    (MeasurableSet.inter (isOpen_lt continuous_const hd).measurableSet
      (isClosed_le hd continuous_const).measurableSet)

theorem AmbrosioHalfStab_volume_bad (x₀ y₀ : ℝ) {w h : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) (hh : 0 < h)
    (hh1 : h ≤ 1) {δ r : ℝ} (hr : 0 < r) (hδ : 0 ≤ δ) (ha : 0 ≤ 1 / 2 - δ - δ / r) :
    volume (AmbrosioHalfStab_bad x₀ y₀ w h δ r) ≤
      ENNReal.ofReal (16 * r ^ 2 + 4 * (2 * δ + δ / r)) := by
  unfold AmbrosioHalfStab_bad
  have hdr : 0 ≤ δ / r := by positivity
  have hd := AmbrosioHalfStab_rho_continuous x₀ y₀ w h
  set a := 1 / 2 - δ - δ / r with ha'
  set b := 1 / 2 + δ with hb
  have hwh : w * h ≤ 1 := by nlinarith
  have hwh0 : 0 ≤ w * h := by positivity
  have hvol : ∀ s, 0 ≤ s → volume {q | AmbrosioHalfStab_rho x₀ y₀ w h q ≤ s} ≤
      ENNReal.ofReal (4 * (w * h) * s ^ 2) := by
    intro s hs
    rw [AmbrosioHalfStab_volume_eq x₀ y₀ hw hh hs]
    apply ENNReal.ofReal_le_ofReal
    calc min 1 (2 * (s * w)) * min 1 (2 * (s * h)) ≤ (2 * (s * w)) * (2 * (s * h)) :=
          mul_le_mul (min_le_right _ _) (min_le_right _ _) (le_min zero_le_one (by positivity))
            (by positivity)
      _ = 4 * (w * h) * s ^ 2 := by ring
  have h1 : volume {q | AmbrosioHalfStab_rho x₀ y₀ w h q < 2 * r} ≤ ENNReal.ofReal (16 * r ^ 2) := by
    have hsub : {q | AmbrosioHalfStab_rho x₀ y₀ w h q < 2 * r} ⊆
        {q | AmbrosioHalfStab_rho x₀ y₀ w h q ≤ 2 * r} := fun q hq => by
      have hq' : AmbrosioHalfStab_rho x₀ y₀ w h q < 2 * r := hq
      show AmbrosioHalfStab_rho x₀ y₀ w h q ≤ 2 * r
      exact hq'.le
    refine (measure_mono hsub).trans ((hvol (2 * r) (by positivity)).trans
      (ENNReal.ofReal_le_ofReal ?_))
    have : 0 ≤ r ^ 2 := sq_nonneg r
    nlinarith
  have h2 : volume {q | a < AmbrosioHalfStab_rho x₀ y₀ w h q ∧ AmbrosioHalfStab_rho x₀ y₀ w h q ≤ b} ≤
      ENNReal.ofReal (4 * (2 * δ + δ / r)) := by
    have hsub : {q | a < AmbrosioHalfStab_rho x₀ y₀ w h q ∧ AmbrosioHalfStab_rho x₀ y₀ w h q ≤ b} ⊆
        {q | AmbrosioHalfStab_rho x₀ y₀ w h q ≤ b} \ {q | AmbrosioHalfStab_rho x₀ y₀ w h q ≤ a} :=
      fun q hq => ⟨hq.2, fun h' => absurd h' (not_le.2 hq.1)⟩
    refine (measure_mono hsub).trans ?_
    have hfin : volume {q | AmbrosioHalfStab_rho x₀ y₀ w h q ≤ a} ≠ ⊤ := measure_ne_top _ _
    have hab : {q | AmbrosioHalfStab_rho x₀ y₀ w h q ≤ a} ⊆
        {q | AmbrosioHalfStab_rho x₀ y₀ w h q ≤ b} := fun q hq => by
      have hq' : AmbrosioHalfStab_rho x₀ y₀ w h q ≤ a := hq
      show AmbrosioHalfStab_rho x₀ y₀ w h q ≤ b
      linarith
    rw [measure_sdiff hab (isClosed_le hd continuous_const).measurableSet.nullMeasurableSet hfin]
    have haw : 2 * (a * w) ≤ 1 := by nlinarith [mul_nonneg ha (sub_nonneg.2 hw1)]
    have hah : 2 * (a * h) ≤ 1 := by nlinarith [mul_nonneg ha (sub_nonneg.2 hh1)]
    have hva : volume {q | AmbrosioHalfStab_rho x₀ y₀ w h q ≤ a} =
        ENNReal.ofReal (4 * (w * h) * a ^ 2) := by
      rw [AmbrosioHalfStab_volume_eq x₀ y₀ hw hh ha, min_eq_right haw, min_eq_right hah]
      congr 1; ring
    rw [hva]
    calc volume {q | AmbrosioHalfStab_rho x₀ y₀ w h q ≤ b} - ENNReal.ofReal (4 * (w * h) * a ^ 2)
        ≤ ENNReal.ofReal (4 * (w * h) * b ^ 2) - ENNReal.ofReal (4 * (w * h) * a ^ 2) :=
          tsub_le_tsub_right (hvol b (by linarith)) _
      _ = ENNReal.ofReal (4 * (w * h) * b ^ 2 - 4 * (w * h) * a ^ 2) :=
          (ENNReal.ofReal_sub _ (by positivity)).symm
      _ ≤ ENNReal.ofReal (4 * (2 * δ + δ / r)) := by
          apply ENNReal.ofReal_le_ofReal
          have e : 4 * (w * h) * b ^ 2 - 4 * (w * h) * a ^ 2 =
              4 * ((2 * δ + δ / r) * ((w * h) * (1 - δ / r))) := by
            rw [hb, ha']; ring
          rw [e]
          have h3 : 0 ≤ 2 * δ + δ / r := by positivity
          have h5 : 0 ≤ 1 - δ / r := by linarith
          have h7 : (w * h) * (1 - δ / r) ≤ 1 := by nlinarith
          have h8 := mul_le_mul_of_nonneg_left h7 h3
          linarith
  refine (measure_union_le _ _).trans ?_
  exact (add_le_add h1 h2).trans_eq (ENNReal.ofReal_add (by positivity) (by positivity)).symm

/-! ## The theorems -/

/-- **Ambrosio's Theorem 6.6 for the half turn** (tex 443, 453), under mollification: the time-one
maps of the flows of the mollified fields converge in measure to the half turn. -/
theorem half_stability (x₀ y₀ w h : ℝ) (hv : (Move.half x₀ y₀ w h).Valid) :
    MollifiedFlowsConverge (halfField x₀ y₀ w h ∘ project)
      (fun x => (Move.half x₀ y₀ w h).map (project x)) := by
  obtain ⟨hw, hw1, hh, hh1⟩ := hv
  intro η hη
  have hw' := hw.ne'
  have hh' := hh.ne'
  have hwh : 0 < w * h := mul_pos hw hh
  set r : ℝ := min (1 / 8) (η / 16) with hr
  have hr0 : 0 < r := lt_min (by norm_num) (by positivity)
  have hr8 : r ≤ 1 / 8 := min_le_left _ _
  have hrη : r ≤ η / 16 := min_le_right _ _
  set m : ℝ := min (min (r ^ 2 / 2) (r / 4)) (r * η / 40) with hm
  have hm0 : 0 < m := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  refine ⟨w * h / 2 * m, by positivity, ?_⟩
  rintro δ ⟨hδ0, hδ1⟩ φ hφ
  set δ' := 2 * δ / (w * h) with hδ'
  have hδ'm : δ' < m := by
    rw [hδ', div_lt_iff₀ hwh]; nlinarith
  have hδ'0 : 0 < δ' := by rw [hδ']; positivity
  have hδa : δ' ≤ r ^ 2 / 2 := hδ'm.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδb : δ' ≤ r / 4 := hδ'm.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδc : δ' < r * η / 40 := hδ'm.trans_le (min_le_right _ _)
  have hM : (1 / w + 1 / h) * δ ≤ δ' := by
    rw [hδ']
    have e : (1 / w + 1 / h) * δ = (w + h) * δ / (w * h) := by
      first | (field_simp; ring) | field_simp
    rw [e]
    exact div_le_div_of_nonneg_right (by nlinarith) hwh.le
  have hdr : δ' / r ≤ r / 2 := by rw [div_le_iff₀ hr0]; nlinarith
  have hdrη : δ' / r < η / 40 := by rw [div_lt_iff₀ hr0]; linarith
  have ha : 0 ≤ 1 / 2 - δ' - δ' / r := by linarith
  have hsub : {x : Plane | x ∈ unitCell ∧
        η ≤ dist (project (φ 1 x)) ((Move.half x₀ y₀ w h).map (project x))} ⊆
      project ⁻¹' AmbrosioHalfStab_bad x₀ y₀ w h δ' r ∩ cellAt 0 := by
    rintro x ⟨hx, hηx⟩
    refine ⟨?_, by simpa [cellAt] using hx⟩
    by_contra hbad
    simp only [mem_preimage, AmbrosioHalfStab_bad, mem_union, mem_setOf_eq, not_or, not_lt,
      not_and, not_le, AmbrosioHalfStab_rho_project x₀ y₀ hw hh] at hbad
    obtain ⟨h1, h2⟩ := hbad
    by_cases hout : 1 / 2 + δ' < sup (AmbrosioHalf_z x₀ y₀ w h x)
    · have hconst := AmbrosioHalfStab_flow_const x₀ y₀ hw hh hδ0 hM hφ hout 1
        ⟨zero_le_one, le_rfl⟩
      have hmap := AmbrosioHalf_map_of_ge (x₀ := x₀) (y₀ := y₀) hw hw1 hh hh1 (x := x)
        (by linarith)
      rw [hconst, hmap, dist_self] at hηx
      linarith
    · rw [not_lt] at hout
      have hin : sup (AmbrosioHalf_z x₀ y₀ w h x) ≤ 1 / 2 - δ' - δ' / r := by
        by_contra h3
        rw [not_le] at h3
        linarith [h2 h3]
      have := AmbrosioHalfStab_good x₀ y₀ hw hw1 hh hh1 hδ0 hδ' hr0 hr8 hδa (by linarith) hφ h1 hin
      have e : 40 * δ' / r = 40 * (δ' / r) := by ring
      rw [e] at this
      linarith
  have hfin : volume (project ⁻¹' AmbrosioHalfStab_bad x₀ y₀ w h δ' r ∩ cellAt 0) ≠ ⊤ := by
    rw [volume_lift_inter_cellAt (AmbrosioHalfStab_measurableSet_bad x₀ y₀ w h δ' r) 0]
    exact measure_ne_top _ _
  calc volume.real {x : Plane | x ∈ unitCell ∧
          η ≤ dist (project (φ 1 x)) ((Move.half x₀ y₀ w h).map (project x))}
      ≤ volume.real (project ⁻¹' AmbrosioHalfStab_bad x₀ y₀ w h δ' r ∩ cellAt 0) :=
        measureReal_mono hsub hfin
    _ = (volume (AmbrosioHalfStab_bad x₀ y₀ w h δ' r)).toReal := by
        rw [Measure.real, volume_lift_inter_cellAt (AmbrosioHalfStab_measurableSet_bad x₀ y₀ w h δ' r) 0]
    _ ≤ η := by
        refine ENNReal.toReal_le_of_le_ofReal hη.le ?_
        refine (AmbrosioHalfStab_volume_bad x₀ y₀ hw hw1 hh hh1 hr0 hδ'0.le ha).trans
          (ENNReal.ofReal_le_ofReal ?_)
        have hrr : r * r ≤ r * (η / 16) := mul_le_mul_of_nonneg_left hrη hr0.le
        have hrη' : r * η ≤ η / 8 := by nlinarith
        have e1 : 16 * r ^ 2 ≤ η / 8 := by nlinarith
        have e2 : 4 * (2 * δ' + δ' / r) ≤ η * (3 / 4) := by nlinarith
        linarith

/-- **Stability of regular Lagrangian flows for the half turn** (the form in which the paper uses
Ambrosio's Theorems 6.4 and 6.6, tex 453): for a valid half turn, the time-one maps of the flows of
the mollified fields converge in measure to the time-one map of any regular Lagrangian flow of its
field. -/
theorem half_stability_rlf (x₀ y₀ w h : ℝ) (hv : (Move.half x₀ y₀ w h).Valid)
    {X : ℝ → Plane → Plane} (hX : IsRegularLagrangianFlow (halfField x₀ y₀ w h ∘ project) X) :
    MollifiedFlowsConverge (halfField x₀ y₀ w h ∘ project) (fun x => project (X 1 x)) :=
  (half_stability x₀ y₀ w h hv).congr_ae
    ((half_uniqueness x₀ y₀ w h hv X hX).mono fun _ hx => hx.symm)

end TwoThirds
