import Superexponential.Smoothing.RoundedFlow
import Superexponential.Smoothing.EnergyCutoff

/-! Adapted from `lean/Bressan/SquareRealization.lean`,
in the formalization of the earlier papers in this repository. -/

noncomputable section
open Set MeasureTheory
open scoped Classical
namespace Superexponential.Smoothing.Smooth

/-! ## Part F. Explicit profiles, sublevel areas, and the smooth quarter-turn of the square -/

section Square

open scoped ContDiff Pointwise
open Real

variable {p : ℕ}

lemma volume_rect {a b c d : ℝ} (hab : a ≤ b) (_hcd : c ≤ d) :
    volume (rect a b c d) = ENNReal.ofReal ((b - a) * (d - c)) := by
  rw [rect, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
    ← ENNReal.ofReal_mul (by linarith)]

lemma volume_Kp_le (hp : 0 < p) : volume (Kp p) ≤ 4 := by
  calc volume (Kp p) ≤ volume (rect (-1) 1 (-1) 1) := measure_mono (Kp_subset_square hp)
    _ = 4 := by rw [volume_rect (by norm_num) (by norm_num)]; norm_num

lemma measurableSet_Hp_lt (p : ℕ) (E : ℝ) : MeasurableSet {z : ℝ × ℝ | Hp p z < E} :=
  measurableSet_lt (continuous_Hp p).measurable measurable_const

/-- **Area of sublevel sets** (paper, §Realization and cost): `|{H_p < E}| = 2E |K_p|`. -/
theorem volume_Hp_lt (hp : 0 < p) {E : ℝ} (hE : 0 < E) :
    volume {z : ℝ × ℝ | Hp p z < E} = ENNReal.ofReal (2 * E) * volume (Kp p) := by
  have h2E : (0 : ℝ) < 2 * E := by linarith
  have hr : 0 < Real.sqrt (2 * E) := Real.sqrt_pos.2 h2E
  have hset : {z : ℝ × ℝ | Hp p z < E} = Real.sqrt (2 * E) • Kp p := by
    ext z
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne']
    show Hp p z < E ↔ Hp p ((Real.sqrt (2 * E))⁻¹ • z) < 1 / 2
    rw [Hp_smul hp, inv_pow, Real.sq_sqrt h2E.le, inv_mul_lt_iff₀ h2E]
    constructor <;> intro h <;> linarith
  have hfin : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  rw [hset, Measure.addHaar_smul, hfin, Real.sq_sqrt h2E.le, abs_of_pos h2E]

/-- The thin band of energies `[c, 1/2)` has area at most `4 (1 - 2c)`. -/
lemma volume_band_le (hp : 0 < p) {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1 / 2) :
    volume {z : ℝ × ℝ | c ≤ Hp p z ∧ Hp p z < 1 / 2} ≤ ENNReal.ofReal (4 * (1 - 2 * c)) := by
  have hsplit : Kp p = {z : ℝ × ℝ | Hp p z < c} ∪ {z : ℝ × ℝ | c ≤ Hp p z ∧ Hp p z < 1 / 2} := by
    ext z
    simp only [Kp, mem_union]
    show Hp p z < 1 / 2 ↔ Hp p z < c ∨ (c ≤ Hp p z ∧ Hp p z < 1 / 2)
    constructor
    · intro h
      by_cases h' : Hp p z < c
      · exact Or.inl h'
      · exact Or.inr ⟨not_lt.mp h', h⟩
    · rintro (h | h)
      · linarith
      · exact h.2
  have hdisj : Disjoint {z : ℝ × ℝ | Hp p z < c} {z : ℝ × ℝ | c ≤ Hp p z ∧ Hp p z < 1 / 2} := by
    rw [Set.disjoint_left]
    intro z h1 h2
    exact absurd h2.1 (not_le.mpr h1)
  have hmeas : MeasurableSet {z : ℝ × ℝ | c ≤ Hp p z ∧ Hp p z < 1 / 2} :=
    (measurableSet_le measurable_const (continuous_Hp p).measurable).inter (measurableSet_Hp_lt p _)
  have hK := volume_Kp_le hp
  have hKfin : volume (Kp p) ≠ ⊤ := ne_top_of_le_ne_top (by norm_num) hK
  have heq := measure_union hdisj hmeas (μ := volume)
  rw [← hsplit, volume_Hp_lt hp hc] at heq
  set B := volume {z : ℝ × ℝ | c ≤ Hp p z ∧ Hp p z < 1 / 2}
  set K := (volume (Kp p)).toReal with hKdef
  have hKeq : volume (Kp p) = ENNReal.ofReal K := (ENNReal.ofReal_toReal hKfin).symm
  have hK0 : 0 ≤ K := ENNReal.toReal_nonneg
  have hK4 : K ≤ 4 := by
    have := ENNReal.toReal_mono (by norm_num) hK
    simpa using this
  rw [hKeq, ← ENNReal.ofReal_mul (by linarith)] at heq
  have hB : B = ENNReal.ofReal K - ENNReal.ofReal (2 * c * K) :=
    ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top (by rw [add_comm]; exact heq.symm)
  rw [hB, ← ENNReal.ofReal_sub _ (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  nlinarith

/-- One profile leaves less than the prescribed area of the open square off its
plateau. The same exceptional set works for all signed turns. -/
theorem square_profile {δ : ℝ} (hδ : 0 < δ) :
    ∃ (p : ℕ) (_ : 0 < p) (P : Profile),
      volume {z | z ∈ rect (-1) 1 (-1) 1 ∧ P.g (Hp p z) ≠ 1} < ENNReal.ofReal δ ∧
      (∫⁻ z, ENNReal.ofReal (entrySum (fderiv ℝ (rotField p P.g) z))) ≤ 64 := by
  set δ₁ := min δ 1 with hδ₁
  have hδ₁0 : 0 < δ₁ := lt_min hδ one_pos
  have hδ₁1 : δ₁ ≤ 1 := min_le_right _ _
  have hδ₁δ : δ₁ ≤ δ := min_le_left _ _
  set p : ℕ := ⌈12 / δ₁⌉₊ + 1 with hp_def
  have hp : 0 < p := Nat.succ_pos _
  have hp_gt : 12 / δ₁ < p := by
    rw [hp_def]; push_cast; linarith [Nat.le_ceil (12 / δ₁)]
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have h4p : 4 / (p : ℝ) < δ₁ / 3 := by
    rw [div_lt_iff₀ hpR]; rw [div_lt_iff₀ hδ₁0] at hp_gt; nlinarith
  set a' := δ₁ / 48
  set a := δ₁ / 96
  set b' := 1 / 2 - δ₁ / 48
  set b := 1 / 2 - δ₁ / 96
  have ha : 0 < a := by positivity
  have haa : a < a' := by simp only [a, a']; linarith
  have hab : a' < b' := by simp only [a', b']; linarith
  have hbb : b' < b := by simp only [b', b]; linarith
  have hb : b < 1 / 2 := by simp only [b]; linarith
  let P := energyProfile (ha.trans haa) hab.le (hbb.trans hb)
  let S := {z | z ∈ rect (-1) 1 (-1) 1 ∧ P.g (Hp p z) ≠ 1}
  have hsub : S ⊆ (rect (-1) 1 (-1) 1 \ Kp p) ∪ {z | Hp p z < a'} ∪
      {z | b' ≤ Hp p z ∧ Hp p z < 1/2} := by
    intro z hz
    rcases lt_or_ge (Hp p z) a' with lower|lower
    · exact Or.inl (Or.inr lower)
    rcases le_or_gt (Hp p z) b' with upper|upper
    · exact False.elim (hz.2 (profile_plateau _ _ _ ⟨lower,upper⟩))
    by_cases inside : z ∈ Kp p
    · exact Or.inr ⟨upper.le,inside⟩
    · exact Or.inl (Or.inl ⟨hz.1,inside⟩)
  refine ⟨p,hp,P,?_,uniform_rotation_gradient _ _ _ hp⟩
  have hv1 := volume_square_diff_Kp_le hp
  have ha' : 0 < a' := ha.trans haa
  have hv2 : volume {z : ℝ × ℝ | Hp p z < a'} ≤ ENNReal.ofReal (8 * a') := by
    rw [volume_Hp_lt hp ha']
    calc
      _ ≤ ENNReal.ofReal (2*a') * 4 := mul_le_mul_right (volume_Kp_le hp) _
      _ = ENNReal.ofReal ((2*a')*4) := by rw [ENNReal.ofReal_mul (show 0 ≤ 2*a' by positivity)]; norm_num
      _ = _ := by congr 1; ring
  have hv3 := volume_band_le hp (c := b') (by unfold b'; linarith) (by unfold b'; linarith)
  have hmax := (measure_union_le ((rect (-1) 1 (-1) 1 \ Kp p) ∪ {z | Hp p z < a'})
    {z | b' ≤ Hp p z ∧ Hp p z < 1/2} (μ:=volume)).trans
    (add_le_add (measure_union_le _ _) le_rfl)
  apply (measure_mono hsub).trans_lt
  apply (hmax.trans (add_le_add (add_le_add hv1 hv2) hv3)).trans_lt
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (show 0 ≤ 4*(1-2*b') by unfold b'; linarith),
      ENNReal.ofReal_lt_ofReal_iff hδ]
  unfold a' b'; linarith

end Square
end Superexponential.Smoothing.Smooth
