import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Group.AddCircle
import Mathlib.Tactic

/-! # Dyadic repair and the terminal disk condition

We use a balanced tree with four children to represent area fractions on a
finite dyadic square grid. All fractions, including the footprint of a
repair, are relative to the area of the current square.

Adapted from `lean/Bressan/Repair.lean`,
in the formalization of the earlier papers in this repository.
-/

namespace Superexponential.Smoothing.Repair

noncomputable section

/-- A complete dyadic subdivision. A leaf stores its blue area fraction. -/
inductive Grid : ℕ → Type
  | leaf (blue : ℝ) : Grid 0
  | split {n : ℕ} (children : Fin 4 → Grid n) : Grid (n+1)

def mean (f : Fin 4 → ℝ) : ℝ := (f 0 + f 1 + f 2 + f 3) / 4

def blue : {n : ℕ} → Grid n → ℝ
  | _, .leaf p => p
  | _, .split f => mean fun i => blue (f i)

def allLeaves (P : ℝ → Prop) : {n : ℕ} → Grid n → Prop
  | _, .leaf p => P p
  | _, .split f => ∀ i, allLeaves P (f i)

/-- Relative area occupied by leaves with minority fraction below one quarter. -/
def bad : {n : ℕ} → Grid n → ℝ
  | _, .leaf p => if 1/4 ≤ p ∧ p ≤ 3/4 then 0 else 1
  | _, .split f => mean fun i => bad (f i)

private lemma mean_nonneg {f : Fin 4 → ℝ} (h : ∀ i, 0 ≤ f i) : 0 ≤ mean f := by
  unfold mean
  linarith [h 0, h 1, h 2, h 3]

lemma bad_nonneg {n : ℕ} (g : Grid n) : 0 ≤ bad g := by
  induction g with
  | leaf p => simp only [bad]; split <;> norm_num
  | split f ih => exact mean_nonneg ih

/-- Good leaves supply one quarter of their area to each color. -/
theorem colors_from_good {n : ℕ} (g : Grid n)
    (hg : allLeaves (fun p => 0 ≤ p ∧ p ≤ 1) g) :
    (1 - bad g)/4 ≤ blue g ∧ blue g ≤ 1 - (1 - bad g)/4 := by
  induction g with
  | leaf p =>
    change 0 ≤ p ∧ p ≤ 1 at hg
    simp only [blue, bad]
    split <;> rename_i h
    · constructor <;> linarith [h.1, h.2]
    · constructor <;> linarith [hg.1, hg.2]
  | split f ih =>
    change ∀ i, allLeaves _ (f i) at hg
    simp only [blue, bad, mean]
    constructor <;> linarith [(ih 0 (hg 0)).1, (ih 1 (hg 1)).1,
      (ih 2 (hg 2)).1, (ih 3 (hg 3)).1, (ih 0 (hg 0)).2,
      (ih 1 (hg 1)).2, (ih 2 (hg 2)).2, (ih 3 (hg 3)).2]

def uniform : (n : ℕ) → ℝ → Grid n
  | 0, p => .leaf p
  | n+1, p => .split fun _ => uniform n p

lemma blue_uniform (n : ℕ) (p : ℝ) : blue (uniform n p) = p := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [uniform, blue, mean, ih]; ring

lemma leaves_uniform (P : ℝ → Prop) (n : ℕ) (p : ℝ) (h : P p) :
    allLeaves P (uniform n p) := by
  induction n with
  | zero => exact h
  | succ n ih => exact fun _ => ih

/-- Stop at a parent with a majority-bad child and propagate the parent's
fraction to all descendants. Otherwise inspect the children separately. -/
def repair : {n : ℕ} → Grid n → Grid n
  | _, .leaf p => .leaf p
  | n+1, .split f => if ∃ i, 1/2 < bad (f i) then
      uniform (n+1) (blue (.split f)) else .split fun i => repair (f i)

/-- Relative area of the disjoint parents selected for redistribution. -/
def footprint : {n : ℕ} → Grid n → ℝ
  | _, .leaf _ => 0
  | _, .split f => if ∃ i, 1/2 < bad (f i) then 1
      else mean fun i => footprint (f i)

theorem blue_repair {n : ℕ} (g : Grid n) : blue (repair g) = blue g := by
  induction g with
  | leaf _ => rfl
  | split f ih =>
    simp only [repair]
    split
    · exact blue_uniform _ _
    · simp only [blue, mean, ih]

theorem repair_footprint {n : ℕ} (g : Grid n) : footprint g ≤ 8 * bad g := by
  induction g with
  | leaf p => simpa [footprint] using mul_nonneg (by norm_num : (0:ℝ) ≤ 8) (bad_nonneg (.leaf p))
  | split f ih =>
    simp only [footprint]
    split
    · rename_i h
      obtain ⟨i, hi⟩ := h
      simp only [bad, mean]
      have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> decide
      rcases hi' with rfl | rfl | rfl | rfl <;> linarith [bad_nonneg (f 0), bad_nonneg (f 1),
        bad_nonneg (f 2), bad_nonneg (f 3)]
    · simp only [bad, mean]
      linarith [ih 0, ih 1, ih 2, ih 3]

theorem repaired_leaves {n : ℕ} (g : Grid n)
    (hg : allLeaves (fun p => 0 ≤ p ∧ p ≤ 1) g)
    (hb : bad g ≤ 1/2) : allLeaves (fun p => 1/8 ≤ p ∧ p ≤ 7/8) (repair g) := by
  induction g with
  | leaf p =>
    change 1/8 ≤ p ∧ p ≤ 7/8
    simp only [bad] at hb
    split at hb
    · rename_i h
      constructor <;> linarith [h.1, h.2]
    · norm_num at hb
  | split f ih =>
    simp only [repair]
    split
    · apply leaves_uniform
      obtain ⟨h₁,h₂⟩ := colors_from_good (.split f) hg
      constructor <;> linarith
    · rename_i h
      exact fun i => ih i (hg i) (le_of_not_gt fun hi => h ⟨i,hi⟩)

open MeasureTheory Set

/-- A cyclic shift of a half-width column can split any integrable
slice-density in half. The chosen half-interval does not wrap. -/
theorem exists_balanced_half (f : ℝ → ℝ) (hf : Integrable f)
    (a w : ℝ) (hw : 0 ≤ w) :
    ∃ t ∈ Icc a (a+w), (∫ x in t..t+w, f x) = (∫ x in a..a+2*w, f x)/2 := by
  let F (s : ℝ) := ∫ x in a..s, f x
  let window (t : ℝ) := F (t+w) - F t
  have hc : Continuous F := hf.continuous_primitive _
  have hwc : Continuous window := (hc.comp (continuous_id.add continuous_const)).sub hc
  have he (t : ℝ) : window t = ∫ x in t..t+w, f x := by
    dsimp [window,F]
    linarith [intervalIntegral.integral_add_adjacent_intervals
      (a := a) (b := t) (c := t+w) hf.intervalIntegrable hf.intervalIntegrable]
  have hsum : window a + window (a+w) = ∫ x in a..a+2*w, f x := by
    rw [he, he, show a+w+w = a+2*w by ring]
    exact intervalIntegral.integral_add_adjacent_intervals hf.intervalIntegrable hf.intervalIntegrable
  let target := (∫ x in a..a+2*w, f x)/2
  have ht : target ∈ window '' Icc a (a+w) := by
    rcases le_total (window a) (window (a+w)) with h | h
    · apply intermediate_value_Icc (by linarith) hwc.continuousOn
      constructor <;> dsimp [target] <;> linarith
    · apply intermediate_value_Icc' (by linarith) hwc.continuousOn
      constructor <;> dsimp [target] <;> linarith
  obtain ⟨t, ht, heq⟩ := ht
  exact ⟨t,ht,(he t).symm.trans heq⟩

abbrev Torus := UnitAddCircle × UnitAddCircle

/-- Projection of the plane onto the two-dimensional unit flat torus. -/
def wrap : ℝ × ℝ → Torus := Prod.map ((↑) : ℝ → UnitAddCircle) ((↑) : ℝ → UnitAddCircle)

/-- The geodesic Euclidean disk (the product type's default metric is the max metric). -/
def flatDisk (z : Torus) (r : ℝ) : Set Torus :=
  {q | Real.sqrt (dist q.1 z.1 ^ 2 + dist q.2 z.2 ^ 2) < r}

theorem measurable_flatDisk (z : Torus) (r : ℝ) : MeasurableSet (flatDisk z r) := by
  unfold flatDisk
  apply measurableSet_lt _ measurable_const
  fun_prop

/-- Normalized torus area of a geodesic disk cannot exceed the planar disk area. -/
theorem volume_flatDisk_le (z : Torus) (r : ℝ) (hr : 0 ≤ r) :
    volume.real (flatDisk z r) ≤ Real.pi * r^2 := by
  obtain ⟨⟨a⟩,⟨b⟩⟩ := z
  let A := Ioc (a-1/2) (a-1/2+1)
  let B := Ioc (b-1/2) (b-1/2+1)
  let D := flatDisk ((a : UnitAddCircle), (b : UnitAddCircle)) r
  have hD : MeasurableSet D := measurable_flatDisk _ _
  have hmp : MeasurePreserving wrap ((volume.restrict A).prod (volume.restrict B)) volume :=
    (UnitAddCircle.measurePreserving_mk _).prod (UnitAddCircle.measurePreserving_mk _)
  have hE := hmp.measure_preimage hD.nullMeasurableSet
  rw [Measure.prod_restrict, Measure.restrict_apply (hmp.measurable hD)] at hE
  let U := (wrap ⁻¹' D) ∩ (A ×ˢ B)
  have hu : volume U = volume D := hE
  let c : ℂ := ⟨a,b⟩
  have sub : Complex.measurableEquivRealProd ⁻¹' U ⊆ Metric.ball c r := by
    intro q hq
    obtain ⟨hd,hx,hy⟩ := hq
    change Real.sqrt (dist (q.re : UnitAddCircle) (a : UnitAddCircle) ^ 2 +
      dist (q.im : UnitAddCircle) (b : UnitAddCircle) ^ 2) < r at hd
    change a-1/2 < q.re ∧ q.re ≤ a-1/2+1 at hx
    change b-1/2 < q.im ∧ q.im ≤ b-1/2+1 at hy
    have eqd (s t : ℝ) (h : |s-t| ≤ 1/2) :
        dist (s : UnitAddCircle) (t : UnitAddCircle) = |s-t| := by
      rw [dist_eq_norm, ← QuotientAddGroup.mk_sub]
      apply (AddCircle.norm_coe_eq_abs_iff 1 (by norm_num)).2
      simpa using h
    rw [eqd _ _ (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩),
      eqd _ _ (abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩), sq_abs, sq_abs] at hd
    simpa [Metric.mem_ball, Complex.dist_eq_re_im, c] using hd
  have vu : volume D ≤ volume (Metric.ball c r) := by
    rw [← hu, ← Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv U]
    exact measure_mono sub
  change (volume D).toReal ≤ _
  rw [Complex.volume_ball] at vu
  have v := ENNReal.toReal_mono (by finiteness) vu
  simpa [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr, mul_comm] using v

/-- A translated half-open square in a lift of the unit torus. -/
def square (a b h : ℝ) : Set Torus := wrap '' (Ico a (a+h) ×ˢ Ico b (b+h))

theorem square_subset_disk {a b h : ℝ} (hh : 0 < h) {z : Torus}
    (hz : z ∈ square a b h) : square a b h ⊆ flatDisk z (2*h) := by
  obtain ⟨⟨u,v⟩, ⟨hu,hv⟩,rfl⟩ := hz
  rintro _ ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
  have d (x u a : ℝ) (hx : x ∈ Ico a (a+h)) (hu : u ∈ Ico a (a+h)) :
      dist (x : UnitAddCircle) (u : UnitAddCircle) ≤ h := by
    rw [dist_eq_norm, ← QuotientAddGroup.mk_sub]
    calc
      _ ≤ ‖x-u‖ := QuotientAddGroup.norm_mk_le_norm
      _ ≤ h := abs_le.mpr ⟨by linarith [hx.1,hu.2], by linarith [hx.2,hu.1]⟩
  change Real.sqrt (dist (x : UnitAddCircle) (u : UnitAddCircle)^2 +
    dist (y : UnitAddCircle) (v : UnitAddCircle)^2) < 2*h
  apply (Real.sqrt_lt' (by positivity)).2
  nlinarith [sq_le_sq' (by linarith [(dist_nonneg : 0 ≤ dist (x : UnitAddCircle) (u : UnitAddCircle))]) (d x u a hx hu),
    sq_le_sq' (by linarith [(dist_nonneg : 0 ≤ dist (y : UnitAddCircle) (v : UnitAddCircle))]) (d y v b hy hv),
    sq_pos_of_pos hh]

/-- Number of dyadic balancing generations integrated over all selected parents.
One full generation inside a parent charges its area once. -/
def work : {n : ℕ} → Grid n → ℝ
  | _, .leaf _ => 0
  | n+1, .split f => if ∃ i, 1/2 < bad (f i) then (n+1 : ℕ)
      else mean fun i => work (f i)

theorem footprint_nonneg {n : ℕ} (g : Grid n) : 0 ≤ footprint g := by
  induction g with
  | leaf _ => exact le_rfl
  | split f ih =>
    simp only [footprint]
    split
    · norm_num
    · exact mean_nonneg ih

theorem work_bound {n : ℕ} (g : Grid n) : work g ≤ n * footprint g := by
  induction g with
  | leaf _ => simp [work, footprint]
  | @split k f ih =>
    simp only [work, footprint]
    split
    · simp
    · simp only [mean, Nat.cast_succ]
      nlinarith [ih 0, ih 1, ih 2, ih 3, footprint_nonneg (f 0),
        footprint_nonneg (f 1), footprint_nonneg (f 2), footprint_nonneg (f 3)]

theorem square_cover {h : ℝ} (hh : 0 < h) (z : Torus) :
    ∃ i j : ℤ, z ∈ square (i*h) (j*h) h := by
  obtain ⟨⟨x⟩,⟨y⟩⟩ := z
  have covers (s : ℝ) : s ∈ Ico (⌊s/h⌋ *h) (⌊s/h⌋ *h+h) := by
    constructor
    · exact (le_div_iff₀ hh).mp (Int.floor_le _)
    · have t := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one (s/h))
      linarith
  exact ⟨⌊x/h⌋,⌊y/h⌋,(x,y),⟨covers x,covers y⟩,rfl⟩

open scoped symmDiff

/-- A global terminal coloring error controls the loss inside every testing set. -/
theorem local_color_loss {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (ideal actual box : Set X) :
    μ.real (box ∩ ideal) ≤ μ.real (box ∩ actual) + μ.real (ideal ∆ actual) := by
  have inc : box ∩ ideal ⊆ (box ∩ actual) ∪ (ideal ∆ actual) := by
    rintro x ⟨hx, hi⟩
    by_cases ha : x ∈ actual
    · exact Or.inl ⟨hx,ha⟩
    · exact Or.inr (Set.mem_symmDiff.mpr (Or.inl ⟨hi,ha⟩))
  exact (measureReal_mono inc).trans (measureReal_union_le _ _)

/-- If the ideal mixing fractions hold on the grid and the smooth approximation
has small symmetric difference, the actual color satisfies both tests on every
Euclidean disk of radius twice the physical mesh. -/
theorem every_disk_of_grid {h : ℝ} (hh : 0 < h) (ideal actual : Set Torus)
    (herr : volume.real (ideal ∆ actual) ≤ h^2/32)
    (grid : ∀ i j : ℤ, let Q := square (i*h) (j*h) h
      h^2/8 ≤ volume.real (Q ∩ ideal) ∧ h^2/8 ≤ volume.real (Q ∩ idealᶜ)) (z : Torus) :
    let D := flatDisk z (2*h)
    volume.real D / (64*Real.pi) ≤ volume.real (D ∩ actual) ∧
    volume.real D / (64*Real.pi) ≤ volume.real (D ∩ actualᶜ) := by
  obtain ⟨i,j,hz⟩ := square_cover hh z
  let Q := square (i*h) (j*h) h
  let D := flatDisk z (2*h)
  have hQD : Q ⊆ D := square_subset_disk hh hz
  have hcap : volume.real D / (64*Real.pi) ≤ h^2/16 := by
    apply (div_le_iff₀ (by positivity)).2
    refine (volume_flatDisk_le z (2*h) (by positivity)).trans_eq ?_
    ring
  have bound (I A : Set Torus) (hm : h^2/8 ≤ volume.real (Q ∩ I))
      (hd : volume.real (I ∆ A) ≤ h^2/32) :
      volume.real D / (64*Real.pi) ≤ volume.real (D ∩ A) := by
    have loss := local_color_loss volume I A Q
    have mono : volume.real (Q ∩ A) ≤ volume.real (D ∩ A) :=
      measureReal_mono (inter_subset_inter hQD Subset.rfl)
    nlinarith [sq_nonneg h]
  exact ⟨bound _ _ (grid i j).1 herr, bound _ _ (grid i j).2 (by simpa using herr)⟩

end

end Superexponential.Smoothing.Repair
