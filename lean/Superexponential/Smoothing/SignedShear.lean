import Superexponential.Smoothing.BandsRealization
import Superexponential.Smoothing.BandsTiles
import Superexponential.Smoothing.EdgeShear

/-! Realize an actual normalized shear letter in the signed chronological word.

Adapted from `lean/Bressan/SignedShear.lean`,
in the formalization of the earlier papers in this repository.
-/
noncomputable section
open Set MeasureTheory
open scoped ContDiff ENNReal
namespace Superexponential.Smoothing.Shear
open Superexponential.Smoothing.Repair Superexponential.Smoothing.Bands

def repX (x : UnitAddCircle) : ℝ := AddCircle.measurableEquivIoc 1 0 x

theorem repX_measurable : Measurable repX :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIoc 1 0).measurable

theorem periodic_eq_of_coe {f : ℝ → ℝ} (per : ∀ x (k : ℤ), f (x+k)=f x)
    {x y : ℝ} (eq : (x : UnitAddCircle) = y) : f x = f y := by
  have zero : ((x-y : ℝ) : UnitAddCircle) = 0 := by rw [AddCircle.coe_sub,eq,sub_self]
  obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff 1).mp zero
  have h : (n:ℝ) = x-y := by simpa using hn
  rw [show x = y+n by linarith,per]

def onCircle (f : UnitAddCircle → UnitAddCircle) (mf : Measurable f) : Torus ≃ᵐ Torus where
  toFun z := (z.1,z.2+f z.1)
  invFun z := (z.1,z.2-f z.1)
  left_inv := by intro z; simp
  right_inv := by intro z; simp
  measurable_toFun := measurable_fst.prodMk (measurable_snd.add (mf.comp measurable_fst))
  measurable_invFun := measurable_fst.prodMk (measurable_snd.sub (mf.comp measurable_fst))

theorem onCircle_preserving (f : UnitAddCircle → UnitAddCircle) (mf : Measurable f) :
    MeasurePreserving (onCircle f mf) volume volume :=
  (MeasurePreserving.id (volume : Measure UnitAddCircle)).skew_product
    (measurable_snd.add (mf.comp measurable_fst))
    (Filter.Eventually.of_forall fun x => (measurePreserving_add_right volume (f x)).map_eq)

theorem strip_impl {a b k ε : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (herr : 0 < ε) :
    Nonempty (SignedImplementation
      (fun x : Torus => wrap ((representative x).1, (representative x).2 +
        if (representative x).1 ∈ Ioo a b then k else 0)) (2*|k|) ε) := by
  let δ := min ((b-a)/8) (ε/8)
  have hd : 0 < δ := lt_min (by linarith) (by linarith)
  have d1 : δ ≤ (b-a)/8 := min_le_left _ _
  have d2 : δ ≤ ε/8 := min_le_right _ _
  let l := a+δ
  let r := b-2*δ
  have hl : 0 < l := by dsimp [l]; linarith
  have hg : l+δ ≤ r := by dsimp [l,r]; linarith
  have hr : r+δ < 1 := by dsimp [r]; linarith
  let f := fun x => k * Cutoff.periodicWindow l δ r δ x
  have hf : ContDiff ℝ ∞ f := contDiff_const.mul (Cutoff.smooth_periodicWindow hl hd hd hg hr)
  have per : ∀ x (n:ℤ), f (x+n) = f x := by intro x n; simp [f,Cutoff.periodicWindow_add_int]
  let F := fun x : UnitAddCircle => ((f (repX x)) : UnitAddCircle)
  have mF : Measurable F := (AddCircle.continuous_mk' 1).measurable.comp
      (hf.continuous.measurable.comp repX_measurable)
  let back := flow (fun x => -f x) hf.neg (fun x n => by rw [per])
  let U := Icc a (l+δ) ∪ Icc r b
  let E := (fun x : Torus => repX x.1) ⁻¹' U
  have mU : MeasurableSet U := measurableSet_Icc.union measurableSet_Icc
  have eqE : E = representative ⁻¹' (U ×ˢ (univ : Set ℝ)) := by
    ext x; change repX x.1 ∈ U ↔ (representative x).1 ∈ U ∧ (representative x).2 ∈ (univ : Set ℝ)
    rw [and_iff_left (Set.mem_univ _)]
    rfl
  have budget : volume E ≤ ENNReal.ofReal ε := by
    rw [eqE,representative_preserving.measure_preimage (mU.prod MeasurableSet.univ).nullMeasurableSet,
      Measure.restrict_apply (mU.prod MeasurableSet.univ)]
    have inc : (U ×ˢ (univ : Set ℝ)) ∩ unitRoot.region ⊆ U ×ˢ Ioc (0:ℝ) 1 := fun _ h => ⟨h.1.1,by simpa [unitRoot,SquareCell.region] using h.2.2⟩
    apply (measure_mono inc).trans
    rw [Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ioc]
    simp only [sub_zero,ENNReal.ofReal_one,mul_one]
    apply (measure_union_le _ _).trans
    rw [Real.volume_Icc,Real.volume_Icc,← ENNReal.ofReal_add (show 0 ≤ l+δ-a by dsimp [l]; linarith)
      (show 0 ≤ b-r by dsimp [r]; linarith)]
    exact ENNReal.ofReal_le_ofReal (by dsimp [l,r]; linarith)
  refine ⟨⟨onCircle F mF,onCircle_preserving F mF,back,?_,?_,E,mU.preimage
    (repX_measurable.comp measurable_fst),?_,?_⟩⟩
  · intro p
    have h : f (repX ((p 0 : ℝ) : UnitAddCircle)) = f (p 0) :=
      periodic_eq_of_coe per (AddCircle.coe_equivIoc (a:=(0:ℝ)) (p:=(1:ℝ)))
    ext1
    · change (((move (fun x => -f x) 1 p) 0 : ℝ) : UnitAddCircle) = ((p 0 : ℝ) : UnitAddCircle)
      exact congrArg (fun u : ℝ => (u : UnitAddCircle)) (move_horizontal _ _ _)
    · change (((move (fun x => -f x) 1 p) 1 : ℝ) : UnitAddCircle) = _ - F _
      simp [move,velocity,PiLp.add_apply,PiLp.smul_apply,F,h,project,planePair,wrap,sub_eq_add_neg]
  · obtain ⟨Y,hv,bd⟩ := pulse_cost hl hd hd hg hr (-k)
    have eq : cost back = cost Y := by
      simp only [cost,hv]; congr 1; ext t; congr 1; ext p
      change gradientSize (fderiv ℝ (velocity (fun x => -f x)) p) = _
      simp [f,neg_mul]
    simpa [eq] using (show cost back ≤ 2*|-k| from eq.le.trans bd)
  · exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top budget).trans_eq (ENNReal.toReal_ofReal herr.le)
  · intro x hx
    let u := repX x.1
    have hu : u ∈ Ioc 0 1 := by simpa [u,repX] using ((AddCircle.measurableEquivIoc 1 0) x.1).property
    have exc : u ∉ U := hx
    have value : f u = if u ∈ Ioo a b then k else 0 := by
      by_cases endpt : u = 1
      · have hh : (1:ℝ) ∉ Ioo a b := fun h => by linarith [h.2]
        simp [endpt,f,Cutoff.periodicWindow,hh,Cutoff.outside_window hd hd hg (t:=0) (Or.inl hl.le)]
      have fract : Int.fract u = u := Int.fract_eq_self.2 ⟨hu.1.le,lt_of_le_of_ne hu.2 endpt⟩
      simp only [f,Cutoff.periodicWindow,fract]
      by_cases inside : u ∈ Ioo a b
      · have interior : u ∈ Icc (l+δ) r :=
          ⟨(lt_of_not_ge (fun h => exc (Or.inl ⟨inside.1.le,h⟩))).le,
            (lt_of_not_ge (fun h => exc (Or.inr ⟨h,inside.2.le⟩))).le⟩
        rw [if_pos inside,Cutoff.plateau hd hd interior,mul_one]
      · have outside : u ≤ l ∨ r+δ ≤ u := by
          by_cases left : u ≤ a
          · exact Or.inl (by dsimp [l]; linarith)
          · have hh : b ≤ u := le_of_not_gt (fun h => inside ⟨lt_of_not_ge left,h⟩)
            exact Or.inr (by dsimp [r]; linarith)
        rw [if_neg inside,Cutoff.outside_window hd hd hg outside,mul_zero]
    have ident := wrap_representative x
    ext1
    · exact (congrArg Prod.fst ident).symm
    · change x.2 + ((f u : ℝ) : UnitAddCircle) = ((((representative x).2 + (if u ∈ Ioo a b then k else 0)) : ℝ) : UnitAddCircle)
      rw [AddCircle.coe_add, value]
      exact congrArg₂ (· + ·) (congrArg Prod.snd ident).symm rfl

end Superexponential.Smoothing.Shear
