import Bressan.PairsReversal

/-! Area preservation of the literal guarded endpoint on the unit torus. -/
noncomputable section
namespace Bressan.Pairs
open Set MeasureTheory Bressan.Schedule Bressan.Repair
variable (P : ℝ) [hP : Fact (0<P)]

def fundamentalStrip : Set (ℝ × AddCircle P) := Prod.fst ⁻¹' Ioc 0 P
def stripMeasure : Measure (ℝ × AddCircle P) := areaFactor P • volume.restrict (fundamentalStrip P)

theorem rawTorus_measurable : Measurable (rawTorus P) := by
  have fst : Measurable (fun a : ℝ × AddCircle P => ((a.1/P:ℝ):UnitAddCircle)) :=
    (AddCircle.continuous_mk' (1:ℝ)).measurable.comp (measurable_fst.div_const P)
  have snd := (AddCircle.homeomorphAddCircle (1:ℝ) P one_ne_zero hP.out.ne').symm.continuous.measurable
  exact fst.prodMk (snd.comp measurable_snd)

theorem torusRaw_preserving : MeasurePreserving (torusRaw P) volume (stripMeasure P) := by
  let S := fundamentalStrip P
  let A : Set (ℝ × ℝ) := Prod.fst ⁻¹' Ioc 0 1
  have hm : MeasurableSet S := measurable_fst measurableSet_Ioc
  have pre : sample P ⁻¹' S = A := by
    ext p
    change (0 < p.1*P ∧ p.1*P ≤ P) ↔ (0 < p.1 ∧ p.1 ≤ 1)
    rw [mul_pos_iff_of_pos_right hP.out]
    apply and_congr_right
    intro _
    simpa only [one_mul] using (mul_le_mul_iff_left₀ hP.out : p.1*P ≤ 1*P ↔ p.1 ≤ 1)
  have source : (volume.prod (volume.restrict (Ioc (0:ℝ) 1))).restrict A =
      (volume : Measure (ℝ × ℝ)).restrict unitRoot.region := by
    have box : (volume.prod (volume.restrict (Ioc (0:ℝ) 1))) =
        (volume : Measure (ℝ × ℝ)).restrict (univ ×ˢ Ioc (0:ℝ) 1) := by
      change _ = (volume.prod volume).restrict _
      rw [← Measure.prod_restrict,Measure.restrict_univ]
    rw [box,Measure.restrict_restrict (measurable_fst measurableSet_Ioc : MeasurableSet A)]
    congr 1
    ext p
    simp [unitRoot,SquareCell.region,and_assoc]
  have law := (sample_preserving P).restrict_preimage hm
  rw [pre,source,Measure.restrict_smul] at law
  have combined := law.comp representative_preserving
  have eqq : torusRaw P = sample P ∘ representative := funext (torusRaw_eq_sample P)
  rw [eqq]; exact combined

theorem rawTorus_preserving : MeasurePreserving (rawTorus P) (stripMeasure P) volume := by
  refine ⟨rawTorus_measurable P,?_⟩
  rw [← (torusRaw_preserving P).map_eq,Measure.map_map (rawTorus_measurable P) (torusRaw_preserving P).measurable]
  have eq : rawTorus P ∘ torusRaw P = id := funext (rawTorus_torusRaw P)
  rw [eq,Measure.map_id]

theorem raw_guarded_preserving {B : ℤ} (hB : 64 ≤ B) (ev : 2 ∣ B) (bp : 0 < B)
    (top : ℕ) (fit : P=(period B top:ℝ)) :
    MeasurePreserving (guardedEndpoint P bp top) (stripMeasure P) (stripMeasure P) := by
  have eq : guardedEndpoint P bp top ⁻¹' fundamentalStrip P = fundamentalStrip P := by
    ext p; exact guardedEndpoint_box P hB ev bp top fit p
  have hm : MeasurableSet (fundamentalStrip P) := measurable_fst measurableSet_Ioc
  have law := (guardedEndpoint_preserving P bp top).restrict_preimage hm
  rw [eq] at law
  exact law.smul_measure _

theorem quotientForward_preserving {B : ℤ} (hB : 64 ≤ B) (ev : 2 ∣ B) (bp : 0 < B)
    (top : ℕ) (fit : P=(period B top:ℝ)) :
    MeasurePreserving (quotientForward P bp top) volume volume :=
  (rawTorus_preserving P).comp ((raw_guarded_preserving P hB ev bp top fit).comp (torusRaw_preserving P))

def guardedEquiv {B : ℤ} (hB : 64 ≤ B) (ev : 2 ∣ B) (bp : 0 < B)
    (top : ℕ) (fit : P=(period B top:ℝ)) : Torus ≃ᵐ Torus where
  toFun := quotientForward P bp top
  invFun := quotientReverse P bp top
  left_inv := (quotient_inverse P hB ev bp top fit).1
  right_inv := (quotient_inverse P hB ev bp top fit).2
  measurable_toFun := (quotientForward_preserving P hB ev bp top fit).measurable
  measurable_invFun := by
    have inv := quotient_inverse P hB ev bp top fit
    have emb := (quotientForward_preserving P hB ev bp top fit).measurable.measurableEmbedding inv.1.injective
    intro s hs
    have eq : quotientReverse P bp top ⁻¹' s = quotientForward P bp top '' s := by
      ext q
      constructor
      · intro h; exact ⟨_,h,inv.2 q⟩
      · rintro ⟨p,hp,rfl⟩
        change quotientReverse P bp top (quotientForward P bp top p) ∈ s
        rwa [inv.1 p]
    change MeasurableSet (quotientReverse P bp top ⁻¹' s)
    rw [eq]; exact emb.measurableSet_image.mpr hs

theorem quotientReverse_preserving {B : ℤ} (hB : 64 ≤ B) (ev : 2 ∣ B) (bp : 0 < B)
    (top : ℕ) (fit : P=(period B top:ℝ)) :
    MeasurePreserving (quotientReverse P bp top) volume volume :=
  MeasurePreserving.symm (guardedEquiv P hB ev bp top fit) (quotientForward_preserving P hB ev bp top fit)

end Bressan.Pairs
