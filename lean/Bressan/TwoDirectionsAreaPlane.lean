import Bressan.FiniteCrossings
import Bressan.TwoDirectionsAreaIntegrals
import Bressan.TwoDirectionsAreaExceptional
import Bressan.TwoDirectionsIncrements
import Bressan.TwoDirectionsAreaParameter

/-! # The area of the witness set for finite half-plane shifts -/

noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
namespace Bressan.TwoDirections
namespace PlaneWord

/-- For the one-sided ramp, the graph centers satisfy the crossing equations (9). -/
theorem exists_crossings (w : PlaneWord) {η : ℝ} (hη : 0 < η) :
    ∃ U W : w.Centers, w.Crossings η U W := by
  classical
  refine Bressan.FiniteCrossings.exists_centers _ _ _ _ ?_ ?_ (ramp η) ?_ ?_ ?_ ?_
  · intro i j
    unfold rowCoeff
    split_ifs
    · linarith [neg_abs_le w[j].horizJump]
    · simp
  · intro j i
    unfold colCoeff
    split_ifs
    · exact sub_nonneg.mpr (le_abs_self _)
    · simp
  · unfold ramp
    fun_prop
  · intro x y h
    exact min_le_min_left 1 (max_le_max_left 0 (div_le_div_of_nonneg_right h hη.le))
  · intro x
    exact ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  · intro t ht
    simp [ramp, max_eq_left (div_nonpos_of_nonpos_of_nonneg ht hη.le)]

/-- The derivative signs and the three integrals in (10). -/
theorem crossing_integrals (w : PlaneWord) {η : ℝ} (hη : 0 < η) (U W : w.Centers) :
    let a := w.verticalRamp η W
    let b := w.horizontalRamp η U
    (∃ C : ℝ≥0, LipschitzWith C a ∧ LipschitzWith C b) ∧
      (∀ z, a z ∈ Icc 0 w.verticalMass ∧ b z ∈ Icc 0 w.horizontalMass) ∧
      (∀ᵐ z, 0 ≤ partialU a z ∧ 0 ≤ partialV a z ∧ partialU b z ≤ 0 ∧ 0 ≤ partialV b z) ∧
      Integrable (partialV a) ∧ Integrable (fun z => -partialU b z) ∧
      Integrable (jacobianDensity a b) ∧
      (∫ z, partialV a z) = (∑ i, ∑ j, |w[i].vertJump| * w.rowCoeff i j) ∧
      (∫ z, -partialU b z) = (∑ j, ∑ i, |w[j].horizJump| * w.colCoeff j i) ∧
      (∫ z, jacobianDensity a b z) = w.verticalMass * w.horizontalMass :=
  w.crossing_ramp_integrals hη U W

/-- The parametrization is onto and satisfies the image area bound at the end of Section 4.2. -/
theorem parameterMap_area (w : PlaneWord) {η : ℝ} (hη : 0 < η) (U W : w.Centers) :
    Function.Surjective (w.parameterMap η U W) ∧
    ∀ D : Set (ℝ × ℝ), MeasurableSet D →
      volume (w.parameterMap η U W '' D) ≤
        volume D + ENNReal.ofReal (5 * w.verticalMass * w.horizontalMass) := by
  obtain ⟨⟨K,ha,hb⟩,hr,hs,hT,hS,hJ,hTI,hSI,hJI⟩ := w.crossing_integrals hη U W
  refine ⟨surjective_add_sub_of_monotone _ _ ha.continuous hb.continuous
    (w.horizontalRamp_monotone hη U) (fun z => (hr z).1) (fun z => (hr z).2), ?_⟩
  intro D hD
  refine (measure_image_add_sub_le ha hb hs hT hS hJ D hD).trans (add_le_add_right
    (ENNReal.ofReal_le_ofReal ?_) _)
  rw [hTI,hSI,hJI]
  linarith [w.weighted_rowCoeff_le, w.weighted_colCoeff_le]

/-- Away from an exceptional set of area at most `32 VH` plus the strips (11), all cuts within
the tested radii contribute their weights to the increments of the two ramps. -/
theorem exists_exceptional_set (w : PlaneWord) {η : ℝ} (hη : 0 < η)
    {U W : w.Centers} (hUW : w.Crossings η U W) (R : ℝ) (hR : 0 ≤ R) :
    ∃ D : Set (ℝ × ℝ), MeasurableSet D ∧
      volume D ≤ ENNReal.ofReal (32 * w.verticalMass * w.horizontalMass +
        8 * R * η * ((w.length : ℝ) + (w.length : ℝ)^2)) ∧
      ∀ p ∈ (Icc (-R) R ×ˢ Icc (-R) R) \ D, ∀ d > η, ∀ e > η,
        w.vertBand (w.parameterMap η U W p) d ≤
          w.verticalRamp η W (p.1 + 3*d, p.2) - w.verticalRamp η W (p.1 - 3*d, p.2) ∧
        w.horizBand (w.parameterMap η U W p) e ≤
          w.horizontalRamp η U (p.1, p.2 + 3*e) - w.horizontalRamp η U (p.1, p.2 - 3*e) := by
  obtain ⟨⟨K,ha,hb⟩,_,_,hT,hS,_,hTI,hSI,_⟩ := w.crossing_integrals hη U W
  exact w.exceptional_set_of_integrals hη hUW ha hb hT hS
    (hTI.trans_le w.weighted_rowCoeff_le) (hSI.trans_le w.weighted_colCoeff_le) R hR

/-- One of the two one-sided increments carries at least half the centered increment. -/
private theorem choose_half {c r d x : ℝ} (f : ℝ → ℝ) (hc : 0 < c)
    (h : d ≤ c*(f (x+3*r)-f (x-3*r))) :
    ∃ b, 3*d ≤ (6*c)*oneSidedIncrement f x (3*r) b := by
  by_cases hh : f (x+3*r)-f x ≤ f x-f (x-3*r)
  · refine ⟨false,?_⟩
    simp only [oneSidedIncrement, Bool.false_eq_true, if_false]
    nlinarith [mul_le_mul_of_nonneg_left hh hc.le]
  · refine ⟨true,?_⟩
    simp only [oneSidedIncrement, if_true]
    nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge hh) hc.le]

/-- Start in a bounded box and take both radii bounded away from zero. -/
private def boundedStarts (w : PlaneWord) (c : ℝ) (n : ℕ) : Set (ℝ × ℝ) :=
  {z | |z.1| ≤ n ∧ |z.2| ≤ n ∧ ∃ d > 1/((n:ℝ)+1), ∃ e > 1/((n:ℝ)+1),
    e ≤ c*w.vertBand z d ∧ d ≤ c*w.horizBand z e}

private theorem measure_boundedStarts_le (w : PlaneWord) {c : ℝ} (hc : 0 < c) (n : ℕ)
    {η : ℝ} (hη : 0 < η) (hηn : η < 1/((n:ℝ)+1)) :
    let k := 6*c
    let R := (n:ℝ)+w.verticalMass+w.horizontalMass
    volume (boundedStarts w c n) ≤ ENNReal.ofReal
      ((37+48*k+16*k^2)*w.verticalMass*w.horizontalMass+
        8*R*η*((w.length:ℝ)+(w.length:ℝ)^2)) := by
  let k := 6*c
  let V := w.verticalMass
  let H := w.horizontalMass
  let R := (n:ℝ)+V+H
  have hk : 0 < k := by dsimp [k]; positivity
  have hV : 0 ≤ V := w.verticalMass_nonneg
  have hH : 0 ≤ H := w.horizontalMass_nonneg
  have hR : 0 ≤ R := by dsimp [R]; positivity
  obtain ⟨U,W,hw⟩ := w.exists_crossings hη
  let a := w.verticalRamp η W
  let b := w.horizontalRamp η U
  let P := w.parameterMap η U W
  obtain ⟨⟨K,ha,hb⟩,hr,hs,hT,hS,hJ,hTI,hSI,hJI⟩ := w.crossing_integrals hη U W
  have ht : (∫ z,partialV a z) ≤ 2*V*H := hTI.trans_le w.weighted_rowCoeff_le
  have hss : (∫ z,-partialU b z) ≤ 2*V*H := hSI.trans_le w.weighted_colCoeff_le
  have hab : Bornology.IsBounded (range a) := isCompact_Icc.isBounded.subset (range_subset_iff.mpr (fun z => (hr z).1))
  have hbb : Bornology.IsBounded (range b) := isCompact_Icc.isBounded.subset (range_subset_iff.mpr (fun z => (hr z).2))
  let I (f : Bool × Bool) := incrementSet a b k f.1 f.2
  let B := (12*k+4*k^2)*V*H
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have inc (f : Bool × Bool) : volume (I f) ≤ ENNReal.ofReal B := by
    apply (increments_bound a b K K ha hb hab hbb hs hT hS hJ k hk f.1 f.2).trans
    apply ENNReal.ofReal_le_ofReal
    change _ ≤ (12*k+4*k^2)*V*H
    rw [show (∫ z,jacobianDensity a b z) = V*H from hJI]
    split_ifs
    · calc _ ≤ 2*k*(2*V*H+2*k*(V*H))+4*k*(2*V*H) := by gcongr
           _ = _ := by ring
    · calc _ ≤ 2*k*(2*V*H+2*k*(V*H))+4*k*(2*V*H) := by gcongr
           _ = _ := by ring
  have hI : volume (⋃ i,I i) ≤ ENNReal.ofReal (4*B) := by
    calc _ ≤ ∑ i,volume (I i) := measure_iUnion_fintype_le _ _
         _ ≤ ∑ _i : Bool × Bool,ENNReal.ofReal B := Finset.sum_le_sum (fun i _ => inc i)
         _ = _ := by simp [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4)]
  obtain ⟨D,hD,hvs,hoff⟩ := w.exists_exceptional_set hη hw R hR
  have hmeas := hD.union (MeasurableSet.iUnion (fun i : Bool × Bool =>
    measurableSet_incrementSet ha.continuous hb.continuous k i.1 i.2))
  /- Every inverse image lies in a box independent of the ramp width. Outside the exceptional
  set, the margins (12) give the two one-sided increments for one of the four orientations. -/
  have cover : boundedStarts w c n ⊆ P '' (D ∪ ⋃ i,I i) := by
    rintro z ⟨hx,hy,d,hd,e,he,hev,hdh⟩
    obtain ⟨p,hp⟩ := (w.parameterMap_area hη U W).1 z
    refine ⟨p,?_,hp⟩
    by_cases hpD : p ∈ D
    · exact Or.inl hpD
    right
    have hPx : p.1+b p = z.1 := congrArg Prod.fst hp
    have hPy : p.2-a p = z.2 := congrArg Prod.snd hp
    have hbnd : p ∈ Icc (-R) R ×ˢ Icc (-R) R := by
      obtain ⟨ha',hb'⟩ := hr p
      change a p ∈ Icc 0 V at ha'
      change b p ∈ Icc 0 H at hb'
      dsimp [R]
      rcases abs_le.mp hx with ⟨hl,hu⟩
      rcases abs_le.mp hy with ⟨hl',hu'⟩
      exact ⟨⟨by linarith [hb'.2],by linarith [hb'.1]⟩,⟨by linarith [ha'.1],by linarith [ha'.2]⟩⟩
    obtain ⟨hve,hhd⟩ := hoff p ⟨hbnd,hpD⟩ d (hηn.trans hd) e (hηn.trans he)
    rw [hp] at hve hhd
    obtain ⟨α,hα⟩ := choose_half (fun x => a (x,p.2)) hc
      (hev.trans (mul_le_mul_of_nonneg_left hve hc.le))
    obtain ⟨β,hβ⟩ := choose_half (fun y => b (p.1,y)) hc
      (hdh.trans (mul_le_mul_of_nonneg_left hhd hc.le))
    exact mem_iUnion.mpr ⟨(α,β),3*d,mul_pos (by norm_num) (hη.trans (hηn.trans hd)),3*e,mul_pos (by norm_num) (hη.trans (hηn.trans he)),hα,hβ⟩
  have hpvol := (w.parameterMap_area hη U W).2 _ hmeas
  let E := 8*R*η*((w.length:ℝ)+(w.length:ℝ)^2)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  calc volume (boundedStarts w c n) ≤ volume (P '' (D ∪ ⋃ i,I i)) := measure_mono cover
       _ ≤ volume (D ∪ ⋃ i,I i) + ENNReal.ofReal (5*V*H) := hpvol
       _ ≤ (volume D + volume (⋃ i,I i)) + ENNReal.ofReal (5*V*H) := by gcongr; apply measure_union_le
       _ ≤ (ENNReal.ofReal (32*V*H+E) + ENNReal.ofReal (4*B)) + ENNReal.ofReal (5*V*H) := by
          exact add_le_add_left (add_le_add hvs hI) _
       _ = _ := by
         rw [← ENNReal.ofReal_add (by positivity) (by positivity),
           ← ENNReal.ofReal_add (by positivity) (by positivity)]
         congr 1
         dsimp [k,R,V,H,B,E]
         ring

/-- The area estimate (7) for finitely many signed half-plane shifts. -/
theorem measure_witnesses_le (w : PlaneWord) {c : ℝ} (hc : 0 < c) :
    let k := 6*c
    volume (w.witnesses c) ≤ ENNReal.ofReal
      ((37 + 48*k + 16*k^2) * w.verticalMass * w.horizontalMass) := by
  let S := boundedStarts w c
  have hm : Monotone S := by
    rintro i j hij z ⟨hx,hy,d,hd,e,he,hv,hh⟩
    have hi : (i:ℝ) ≤ j := by exact_mod_cast hij
    have hrec : 1/((j:ℝ)+1) ≤ 1/((i:ℝ)+1) := by gcongr
    exact ⟨hx.trans hi,hy.trans hi,d,hrec.trans_lt hd,e,hrec.trans_lt he,hv,hh⟩
  have heq : w.witnesses c = ⋃ n,S n := by
    ext z
    constructor
    · rintro ⟨d,hd,e,he,hv,hh⟩
      obtain ⟨n,hn⟩ := exists_nat_gt (max (max |z.1| |z.2|) (max (1/d) (1/e)))
      have hd' : 1/d < n := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hn
      have he' : 1/e < n := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hn
      apply mem_iUnion.mpr ⟨n,?_⟩
      refine ⟨((le_max_left _ _).trans (le_max_left _ _)).trans hn.le,
        ((le_max_right _ _).trans (le_max_left _ _)).trans hn.le,d,?_,e,?_,hv,hh⟩
      · apply (div_lt_iff₀ (by positivity)).mpr; nlinarith [(div_lt_iff₀ hd).mp hd']
      · apply (div_lt_iff₀ (by positivity)).mpr; nlinarith [(div_lt_iff₀ he).mp he']
    · intro hz
      obtain ⟨n,hx,hy,d,hd,e,he,hv,hh⟩ := mem_iUnion.mp hz
      exact ⟨d,(by positivity : (0:ℝ) < 1/((n:ℝ)+1)).trans hd,e,(by positivity : (0:ℝ) < 1/((n:ℝ)+1)).trans he,hv,hh⟩
  rw [heq,hm.measure_iUnion]
  apply iSup_le
  intro n
  let R := (n:ℝ)+w.verticalMass+w.horizontalMass
  let L := 8*R*((w.length:ℝ)+(w.length:ℝ)^2)
  let B := (37+48*(6*c)+16*(6*c)^2)*w.verticalMass*w.horizontalMass
  /- On a fixed box, the area of the graph strips tends to zero with their width. -/
  let u (j : ℕ) : ℝ := 1/((j:ℝ)+1) / (2*((n:ℝ)+1))
  have hu : Tendsto u atTop (𝓝 0) := by
    simpa [u] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const (2*((n:ℝ)+1))
  have ht : Tendsto (fun j => ENNReal.ofReal (B+L*u j)) atTop (𝓝 (ENNReal.ofReal B)) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_const_nhds (x := B) |>.add
      ((tendsto_const_nhds (x := L)).mul hu))
  apply le_of_tendsto_of_tendsto' tendsto_const_nhds ht
  intro j
  have hlt : u j < 1/((n:ℝ)+1) := by
    dsimp [u]
    apply (div_lt_iff₀ (by positivity)).mpr
    have h0 : 0 < (n:ℝ)+1 := by positivity
    field_simp [h0.ne']
    linarith
  have h := measure_boundedStarts_le w hc n (η := u j) (by dsimp [u]; positivity) hlt
  calc volume (S n) ≤ _ := h
       _ = ENNReal.ofReal (B+L*u j) := by
         congr 1
         dsimp [R,L,B]
         ring

end PlaneWord
end Bressan.TwoDirections
