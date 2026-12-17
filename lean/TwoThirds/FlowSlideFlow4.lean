import TwoThirds.FlowSlideFlow3
import TwoThirds.FlowSlide
import Superexponential.TurnFlow
import Superexponential.TurnFlowPlane

/-!
# Lemma A.1 for the slide: the flow on the plane (tex 449)

With `q = cen x y 1 p ∈ [-1/2, 1/2)²` the coordinates of `p` centered at `(x + 1/2, y + 1/2)`, the
local coordinates of `project p` are `q + (1/2, 1/2)`, and the flow is
`FlowSlide_flow t p = p + (Yc (s t) q - q)` with `Yc δ q = X δ (q + (1/2, 1/2)) - (1/2, 1/2)`.
Each cell `K n` of the plane is mapped into itself (`FlowSlide_Yc_cell`), as for the turn in
`Superexponential.TurnFlowPlane`; so the flow compresses area at most twice
(`FlowSlide_flow_compress`). It is measurable, continuous in time, and its time-one map is the slide
(`FlowSlide_flow_one`).
-/

noncomputable section

open Set MeasureTheory Filter Topology

namespace TwoThirds

open Superexponential (TwoTorus Plane project pl)
open Superexponential.TurnFlow (toPlane cen)
open Superexponential.TurnFlowPlane (E K)

/-- The sign `±1` of the slide. -/
def FlowSlide_sg (cw : Bool) : ℝ := if cw then 1 else -1

/-- The shift `(1/2, 1/2)` from centered to local coordinates. -/
def FlowSlide_h0 : ℝ × ℝ := (1 / 2, 1 / 2)

/-- The time-`δ` map in centered coordinates. -/
def FlowSlide_Yc (W h a δ : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  FlowSlide_X W h a δ (q + FlowSlide_h0) - FlowSlide_h0

/-- The flow of the slide field on the plane. -/
def FlowSlide_flow (x y W h a : ℝ) (cw : Bool) (t : ℝ) (p : Plane) : Plane :=
  p + toPlane (FlowSlide_Yc W h a (FlowSlide_sg cw * t) (cen x y 1 p) - cen x y 1 p)

theorem FlowSlide_cl_bounds {m x : ℝ} (hm : 0 ≤ m) :
    0 ≤ FlowSlide_cl m x ∧ FlowSlide_cl m x ≤ m := by
  unfold FlowSlide_cl; exact ⟨le_max_left _ _, max_le hm (min_le_right _ _)⟩

theorem FlowSlide_cl_mono (m : ℝ) {x x' : ℝ} (hx : x ≤ x') : FlowSlide_cl m x ≤ FlowSlide_cl m x' := by
  unfold FlowSlide_cl; exact max_le_max le_rfl (min_le_min_right _ hx)

section
variable {W h a : ℝ}

/-- `X δ` maps the open rectangle into itself. -/
theorem FlowSlide_X_box (ha : 0 < a) (hh : 0 < h) (δ : ℝ) {p : ℝ × ℝ}
    (hp : p ∈ FlowSlide_box W h) : FlowSlide_X W h a δ p ∈ FlowSlide_box W h := by
  have hc0 := (FlowSlide_lev ha hh hp).1
  obtain ⟨hth, htv, hthv, htvh⟩ := FlowSlide_box_facts ha hh hp
  rw [FlowSlide_X, if_pos hp, FlowSlide_core_eq]
  generalize slideLev W h a p.1 p.2 = c at *
  have hL0 : 0 < a * c / h := div_pos (mul_pos ha hc0) hh
  have hP0 : 0 ≤ slidePer W h a c := by unfold slidePer; linarith
  obtain ⟨σ, hσ0, hσP, hσ⟩ : ∃ σ, 0 ≤ σ ∧ σ ≤ slidePer W h a c ∧
      (if slidePer W h a c = 0 then 0 else Int.fract ((slidePhase W h a c p.1 p.2 + δ) /
        slidePer W h a c) * slidePer W h a c) = σ := by
    split_ifs with hP
    · exact ⟨0, le_rfl, hP0, rfl⟩
    · refine ⟨_, mul_nonneg (Int.fract_nonneg _) hP0, ?_, rfl⟩
      have := Int.fract_lt_one ((slidePhase W h a c p.1 p.2 + δ) / slidePer W h a c)
      nlinarith [Int.fract_nonneg ((slidePhase W h a c p.1 p.2 + δ) / slidePer W h a c)]
  rw [hσ, FlowSlide_pos_eq hth htv hthv htvh hσ0 hσP]
  unfold FlowSlide_cpos
  have b1 := FlowSlide_cl_bounds (x := σ) hth
  have b2 := FlowSlide_cl_bounds (x := σ - slideTh W h a c - slideTv h c) hth
  have b3 := FlowSlide_cl_bounds (x := σ - slideTh W h a c) htv
  have b4 := FlowSlide_cl_bounds (x := σ - 2 * slideTh W h a c - slideTv h c) htv
  have o1 := FlowSlide_cl_mono (slideTh W h a c) (show σ - slideTh W h a c - slideTv h c ≤ σ by linarith)
  have o2 := FlowSlide_cl_mono (slideTv h c)
    (show σ - 2 * slideTh W h a c - slideTv h c ≤ σ - slideTh W h a c by linarith)
  generalize FlowSlide_cl (slideTh W h a c) σ = k1 at *
  generalize FlowSlide_cl (slideTh W h a c) (σ - slideTh W h a c - slideTv h c) = k2 at *
  generalize FlowSlide_cl (slideTv h c) (σ - slideTh W h a c) = k3 at *
  generalize FlowSlide_cl (slideTv h c) (σ - 2 * slideTh W h a c - slideTv h c) = k4 at *
  have m1 : a * (k1 - k2) ≤ a * slideTh W h a c := mul_le_mul_of_nonneg_left (by linarith) ha.le
  have m2 : 0 ≤ a * (k1 - k2) := mul_nonneg ha.le (by linarith)
  have m3 : h * (k3 - k4) ≤ h * slideTv h c := mul_le_mul_of_nonneg_left (by linarith) hh.le
  have m4 : 0 ≤ h * (k3 - k4) := mul_nonneg hh.le (by linarith)
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> dsimp only <;> nlinarith

/-- In centered coordinates the time-`δ` map sends the centered cell into itself. -/
theorem FlowSlide_Yc_cell (hW1 : W ≤ 1) (hh1 : h ≤ 1) (ha : 0 < a) (hh : 0 < h) (δ : ℝ)
    {q : ℝ × ℝ} (hq : q ∈ Superexponential.TurnFlowPlane.cell) :
    FlowSlide_Yc W h a δ q ∈ Superexponential.TurnFlowPlane.cell := by
  unfold FlowSlide_Yc
  by_cases hb : q + FlowSlide_h0 ∈ FlowSlide_box W h
  · obtain ⟨⟨a1, a2⟩, b1, b2⟩ := FlowSlide_X_box ha hh δ hb
    generalize FlowSlide_X W h a δ (q + FlowSlide_h0) = Z at a1 a2 b1 b2 ⊢
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [Prod.fst_sub, Prod.snd_sub, FlowSlide_h0] <;> linarith
  · rw [FlowSlide_X_out hb, add_sub_cancel_right]; exact hq

theorem FlowSlide_measYc (ha : 0 < a) (hh : 0 < h) (δ : ℝ) : Measurable (FlowSlide_Yc W h a δ) :=
  ((FlowSlide_measX ha hh δ).comp (measurable_id.add_const _)).sub_const _

/-- `Yc δ` compresses area at most twice. -/
theorem FlowSlide_Yc_compress (ha : 0 < a) (hh : 0 < h) (δ : ℝ) {S : Set (ℝ × ℝ)}
    (hS : MeasurableSet S) : volume (FlowSlide_Yc W h a δ ⁻¹' S) ≤ 2 * volume S := by
  have e : FlowSlide_Yc W h a δ ⁻¹' S = (· + FlowSlide_h0) ⁻¹'
      (FlowSlide_X W h a δ ⁻¹' ((· + (-FlowSlide_h0)) ⁻¹' S)) := by
    ext q; simp only [mem_preimage, FlowSlide_Yc, sub_eq_add_neg]
  rw [e, measure_preimage_add_right]
  calc volume (FlowSlide_X W h a δ ⁻¹' ((· + (-FlowSlide_h0)) ⁻¹' S))
      ≤ 2 * volume ((· + (-FlowSlide_h0)) ⁻¹' S) :=
        FlowSlide_X_compress ha hh δ (measurable_add_const _ hS)
    _ = 2 * volume S := by rw [measure_preimage_add_right]

end

section
variable {x y W h a : ℝ} {cw : Bool}

theorem FlowSlide_flow_eq_on_K (t : ℝ) {n : ℤ × ℤ} {p : Plane} (hp : p ∈ K x y 1 n) :
    FlowSlide_flow x y W h a cw t p =
      (E x y 1 n).symm (FlowSlide_Yc W h a (FlowSlide_sg cw * t) (E x y 1 n p)) := by
  unfold FlowSlide_flow cen
  rw [Superexponential.TurnFlowPlane.centered_eq_E x y 1 hp,
    Superexponential.TurnFlowPlane.E_symm_apply]
  set z := E x y 1 n p with hz
  have hpz : p = pl (z + Superexponential.TurnFlowPlane.shift x y 1 n) := by
    rw [hz, ← Superexponential.TurnFlowPlane.E_symm_apply]; simp
  set Y := FlowSlide_Yc W h a (FlowSlide_sg cw * t) z
  have : toPlane (Y - z) = pl (Y - z) := rfl
  rw [this]
  conv_lhs => rw [hpz]
  rw [← Superexponential.pl_add]
  congr 1
  abel

theorem FlowSlide_measFlow (ha : 0 < a) (hh : 0 < h) (t : ℝ) :
    Measurable (FlowSlide_flow x y W h a cw t) := by
  unfold FlowSlide_flow
  exact measurable_id.add (Superexponential.TurnFlow.continuous_toPlane.measurable.comp
    (((FlowSlide_measYc ha hh _).comp (Superexponential.TurnFlow.measurable_cen x y 1)).sub
      (Superexponential.TurnFlow.measurable_cen x y 1)))

theorem FlowSlide_contFlow (ha : 0 < a) (hh : 0 < h) (p : Plane) :
    Continuous fun t => FlowSlide_flow x y W h a cw t p := by
  unfold FlowSlide_flow FlowSlide_Yc
  exact continuous_const.add (Superexponential.TurnFlow.continuous_toPlane.comp
    (((FlowSlide_X_cont ha hh _ _).sub continuous_const).sub continuous_const))

/-- The compression bound on each cell. -/
theorem FlowSlide_cell_le (hW1 : W ≤ 1) (hh1 : h ≤ 1) (ha : 0 < a) (hh : 0 < h) (t : ℝ)
    (n : ℤ × ℤ) {B : Set Plane} (hB : MeasurableSet B) :
    volume (FlowSlide_flow x y W h a cw t ⁻¹' B ∩ K x y 1 n) ≤ 2 * volume (B ∩ K x y 1 n) := by
  set e := E x y 1 n with he
  set Y := FlowSlide_Yc W h a (FlowSlide_sg cw * t) with hY
  set B' : Set (ℝ × ℝ) := e.symm ⁻¹' B with hB'
  have hB'm : MeasurableSet B' := e.symm.measurable hB
  have hcm : MeasurableSet Superexponential.TurnFlowPlane.cell :=
    measurableSet_Ico.prod measurableSet_Ico
  have h1 : FlowSlide_flow x y W h a cw t ⁻¹' B ∩ K x y 1 n =
      e ⁻¹' (Y ⁻¹' (B' ∩ Superexponential.TurnFlowPlane.cell) ∩
        Superexponential.TurnFlowPlane.cell) := by
    ext p
    simp only [mem_inter_iff, mem_preimage, K, he, hB']
    constructor
    · rintro ⟨h1, h2⟩
      have hp : p ∈ K x y 1 n := h2
      rw [FlowSlide_flow_eq_on_K t hp] at h1
      exact ⟨⟨h1, FlowSlide_Yc_cell hW1 hh1 ha hh _ h2⟩, h2⟩
    · rintro ⟨⟨h1, _⟩, h2⟩
      have hp : p ∈ K x y 1 n := h2
      rw [FlowSlide_flow_eq_on_K t hp]
      exact ⟨h1, h2⟩
  have h2 : B ∩ K x y 1 n = e ⁻¹' (B' ∩ Superexponential.TurnFlowPlane.cell) := by
    ext p
    simp only [mem_inter_iff, mem_preimage, K, hB', MeasurableEquiv.symm_apply_apply]
    rfl
  rw [h1, h2, (Superexponential.TurnFlowPlane.E_preserves x y 1 n).measure_preimage_equiv,
    (Superexponential.TurnFlowPlane.E_preserves x y 1 n).measure_preimage_equiv]
  exact (measure_mono inter_subset_left).trans
    (FlowSlide_Yc_compress ha hh _ (hB'm.inter hcm))

/-- The flow compresses area at most twice. -/
theorem FlowSlide_flow_compress (hW1 : W ≤ 1) (hh1 : h ≤ 1) (ha : 0 < a) (hh : 0 < h) (t : ℝ)
    {B : Set Plane} (hB : MeasurableSet B) :
    volume (FlowSlide_flow x y W h a cw t ⁻¹' B) ≤ 2 * volume B := by
  have hcover : FlowSlide_flow x y W h a cw t ⁻¹' B =
      ⋃ n, (FlowSlide_flow x y W h a cw t ⁻¹' B ∩ K x y 1 n) := by
    rw [← inter_iUnion, Superexponential.TurnFlowPlane.iUnion_K, inter_univ]
  have hcoverB : B = ⋃ n, (B ∩ K x y 1 n) := by
    rw [← inter_iUnion, Superexponential.TurnFlowPlane.iUnion_K, inter_univ]
  calc volume (FlowSlide_flow x y W h a cw t ⁻¹' B)
      ≤ ∑' n, volume (FlowSlide_flow x y W h a cw t ⁻¹' B ∩ K x y 1 n) :=
        (congrArg volume hcover).le.trans (measure_iUnion_le _)
    _ ≤ ∑' n, 2 * volume (B ∩ K x y 1 n) :=
        ENNReal.tsum_le_tsum fun n => FlowSlide_cell_le hW1 hh1 ha hh t n hB
    _ = 2 * ∑' n, volume (B ∩ K x y 1 n) := ENNReal.tsum_mul_left
    _ = 2 * volume B := by
        congr 1
        conv_rhs => rw [hcoverB]
        exact (measure_iUnion
          ((Superexponential.TurnFlowPlane.disjoint_K x y 1).mono fun n m h =>
            h.mono inter_subset_right inter_subset_right)
          fun n => hB.inter (Superexponential.TurnFlowPlane.measurableSet_K x y 1 n)).symm

/-! ### Local coordinates and the time-one map -/

theorem FlowSlide_fst (p : Plane) :
    (project p).1 = ((x + 1 / 2 + (cen x y 1 p).1 : ℝ) : UnitAddCircle) := by
  have h1 := Superexponential.TurnFlow.coe_cen_fst x y 1 p
  rw [AddCircle.coe_add, h1]
  simp only [Superexponential.turnCenter]
  abel

theorem FlowSlide_snd (p : Plane) :
    (project p).2 = ((y + 1 / 2 + (cen x y 1 p).2 : ℝ) : UnitAddCircle) := by
  have h1 := Superexponential.TurnFlow.coe_cen_snd x y 1 p
  rw [AddCircle.coe_add, h1]
  simp only [Superexponential.turnCenter]
  abel

theorem FlowSlide_loc1 (p : Plane) :
    rep ((project p).1 - (x : UnitAddCircle)) = (cen x y 1 p).1 + 1 / 2 := by
  rw [FlowSlide_fst, FlowSlide_rep x _ (Superexponential.TurnFlow.inCell_cen x y 1 p).1]

theorem FlowSlide_loc2 (p : Plane) :
    rep ((project p).2 - (y : UnitAddCircle)) = (cen x y 1 p).2 + 1 / 2 := by
  rw [FlowSlide_snd, FlowSlide_rep y _ (Superexponential.TurnFlow.inCell_cen x y 1 p).2]

/-- The local coordinates of `project p` are `cen p + (1/2, 1/2)`. -/
theorem FlowSlide_loc_cen (p : Plane) :
    (rep ((project p).1 - (x : UnitAddCircle)), rep ((project p).2 - (y : UnitAddCircle))) =
      cen x y 1 p + FlowSlide_h0 := by
  rw [FlowSlide_loc1, FlowSlide_loc2]
  rfl

theorem FlowSlide_mem_rect (hW1 : W ≤ 1) (hh1 : h ≤ 1) (p : Plane) :
    project p ∈ rect x y W h ↔ cen x y 1 p + FlowSlide_h0 ∈ FlowSlide_box W h := by
  have hl := FlowSlide_loc_cen (x := x) (y := y) p
  constructor
  · rintro ⟨⟨u, v⟩, ⟨⟨hu1, hu2⟩, hv1, hv2⟩, he⟩
    rw [← hl, ← he]
    simp only [pt]
    rw [← AddCircle.coe_sub, ← AddCircle.coe_sub,
      rep_coe_of_mem ⟨by linarith, by linarith⟩, rep_coe_of_mem ⟨by linarith, by linarith⟩]
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · rintro ⟨⟨hu1, hu2⟩, hv1, hv2⟩
    refine ⟨(x + 1 / 2 + (cen x y 1 p).1, y + 1 / 2 + (cen x y 1 p).2),
      ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
    · simp only [Prod.fst_add, FlowSlide_h0] at hu1; dsimp only; linarith
    · simp only [Prod.fst_add, FlowSlide_h0] at hu2; dsimp only; linarith
    · simp only [Prod.snd_add, FlowSlide_h0] at hv1; dsimp only; linarith
    · simp only [Prod.snd_add, FlowSlide_h0] at hv2; dsimp only; linarith
    · exact Prod.ext (FlowSlide_fst p).symm (FlowSlide_snd p).symm

/-- At time one the flow is the slide. -/
theorem FlowSlide_flow_one (hW1 : W ≤ 1) (hh1 : h ≤ 1) (p : Plane) :
    project (FlowSlide_flow x y W h a cw 1 p) = (Move.slide x y W h a cw).map (project p) := by
  unfold FlowSlide_flow
  rw [Superexponential.TurnFlow.project_add_toPlane]
  by_cases hb : cen x y 1 p + FlowSlide_h0 ∈ FlowSlide_box W h
  · have hr := (FlowSlide_mem_rect hW1 hh1 p).2 hb
    simp only [Move.map, if_pos hr]
    rw [FlowSlide_loc1, FlowSlide_loc2]
    have e : FlowSlide_Yc W h a (FlowSlide_sg cw * 1) (cen x y 1 p) =
        slideLocal W h a cw ((cen x y 1 p).1 + 1 / 2) ((cen x y 1 p).2 + 1 / 2) -
          FlowSlide_h0 := by
      rw [FlowSlide_Yc, FlowSlide_X, if_pos hb, mul_one]
      exact congrArg (· - FlowSlide_h0) (slideLocal_eq_comp W h a cw _).symm
    rw [e]
    generalize slideLocal W h a cw ((cen x y 1 p).1 + 1 / 2) ((cen x y 1 p).2 + 1 / 2) = Q
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, Prod.fst_sub, pt, FlowSlide_h0]
      rw [FlowSlide_fst (x := x) (y := y) p, ← AddCircle.coe_add]
      congr 1; ring
    · simp only [Prod.snd_add, Prod.snd_sub, pt, FlowSlide_h0]
      rw [FlowSlide_snd (x := x) (y := y) p, ← AddCircle.coe_add]
      congr 1; ring
  · have hr : project p ∉ rect x y W h := fun h' => hb ((FlowSlide_mem_rect hW1 hh1 p).1 h')
    simp only [Move.map, if_neg hr]
    rw [FlowSlide_Yc, FlowSlide_X_out hb, add_sub_cancel_right, sub_self]
    simp

end

end TwoThirds
