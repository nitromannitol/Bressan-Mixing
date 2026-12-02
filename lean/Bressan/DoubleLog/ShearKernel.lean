import Bressan.DoubleLog.Slice

/-! # Lemma 9 with a distance function in place of a set

`Slice.lean` proves Lemma 9 of the paper with the distance `infDist x S` to a set `S`. For the
frozen field of Step 2 of Section 6, the bound `Sh` on the deformation term may depend on the closed
set only through its distance function `d`. This file restates the kernel of the proof of Lemma 9
with `d` in place of `infDist · S` (`glueShearKernel`), proves its measurability (also with parameters),
and the Tonelli step `lintegral_glueShearKernel_le`, taken from the proof of `slice_bound`.
-/

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace Bressan.DoubleLog

open Classical in
/-- The integrand of the proof of Lemma 9, with a distance function `d`. -/
def glueShearKernel (d : Plane → ℝ) (U : Set Plane) (n : Plane) (g : ℝ → ℝ) (x : Plane) (s : ℝ) :
    ℝ≥0∞ :=
  if x ∈ U then ENNReal.ofReal (varpi s (d x)) * ENNReal.ofReal |deriv g (inner ℝ x n)| else 0

theorem glueSliceKernel_eq (S U : Set Plane) (n : Plane) (g : ℝ → ℝ) :
    sliceKernel S U n g = glueShearKernel (fun x => Metric.infDist x S) U n g := rfl

theorem measurable_glueShearKernel_param {α : Type*} [MeasurableSpace α] {D : α → Plane → ℝ}
    (hD : Measurable (fun q : α × Plane => D q.1 q.2)) {U : α → Set Plane}
    (hU : MeasurableSet {q : α × Plane | q.2 ∈ U q.1}) (n : Plane) (g : ℝ → ℝ) :
    Measurable (fun q : α × Plane × ℝ => glueShearKernel (D q.1) (U q.1) n g q.2.1 q.2.2) := by
  unfold glueShearKernel
  have hq : MeasurableSet {q : α × Plane × ℝ | q.2.1 ∈ U q.1} :=
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd)) hU
  refine Measurable.ite hq ?_ measurable_const
  have h1 : Measurable fun q : α × Plane × ℝ =>
      ENNReal.ofReal (varpi q.2.2 (D q.1 q.2.1)) :=
    ENNReal.measurable_ofReal.comp (measurable_varpi.comp ((measurable_snd.comp measurable_snd).prodMk
      (hD.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))))
  have h2 : Measurable fun q : α × Plane × ℝ => ENNReal.ofReal |deriv g (inner ℝ q.2.1 n)| :=
    ENNReal.measurable_ofReal.comp
      (((measurable_deriv g).comp (by fun_prop : Measurable fun q : α × Plane × ℝ =>
        inner ℝ q.2.1 n)).abs)
  exact h1.mul h2

theorem measurable_glueShearKernel {d : Plane → ℝ} (hd : Measurable d) {U : Set Plane}
    (hU : MeasurableSet U) (n : Plane) (g : ℝ → ℝ) :
    Measurable (fun p : Plane × ℝ => glueShearKernel d U n g p.1 p.2) := by
  have := measurable_glueShearKernel_param (α := Unit) (D := fun _ => d) (U := fun _ => U)
    (hd.comp measurable_snd) (measurable_snd hU) n g
  exact this.comp (measurable_const.prodMk measurable_id : Measurable fun p : Plane × ℝ => ((), p))

/-- Tonelli twice and translation invariance (steps `e1`–`e3` and `step3` of `slice_bound`), for
any measurable `d ≥ 0`. -/
theorem lintegral_glueShearKernel_le {d : Plane → ℝ} (hd : Measurable d) (hd0 : ∀ x, 0 ≤ d x)
    {U : Set Plane} (hU : MeasurableSet U) (n : Plane) (g : ℝ → ℝ) :
    ∫⁻ z, ∫⁻ s, glueShearKernel d U n g (z + s • n) s ≤
      11 * ∫⁻ x in U, ENNReal.ofReal |deriv g (inner ℝ x n)| := by
  have hK := measurable_glueShearKernel hd hU n g
  have hKs : Measurable (fun p : Plane × ℝ => glueShearKernel d U n g (p.1 + p.2 • n) p.2) :=
    hK.comp (by fun_prop : Measurable fun q : Plane × ℝ => (q.1 + q.2 • n, q.2))
  have e1 : ∫⁻ z, ∫⁻ s, glueShearKernel d U n g (z + s • n) s =
      ∫⁻ s, ∫⁻ z, glueShearKernel d U n g (z + s • n) s :=
    lintegral_lintegral_swap (f := fun z s => glueShearKernel d U n g (z + s • n) s)
      hKs.aemeasurable
  have e2 : ∫⁻ s, ∫⁻ z, glueShearKernel d U n g (z + s • n) s =
      ∫⁻ s, ∫⁻ x, glueShearKernel d U n g x s :=
    lintegral_congr fun s =>
      lintegral_add_right_eq_self (fun x => glueShearKernel d U n g x s) (s • n)
  have e3 : ∫⁻ s, ∫⁻ x, glueShearKernel d U n g x s = ∫⁻ x, ∫⁻ s, glueShearKernel d U n g x s :=
    (lintegral_lintegral_swap (f := fun x s => glueShearKernel d U n g x s) hK.aemeasurable).symm
  have h11 : ∀ a : ℝ, 0 ≤ a → ∫⁻ s, ENNReal.ofReal (varpi s a) ≤ 11 := by
    intro a ha
    rcases ha.eq_or_lt with rfl | ha
    · simp [varpi_zero]
    · refine (lintegral_varpi_le ha).trans ?_
      have h3 : √3 ≤ 7 / 4 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      calc ENNReal.ofReal (4 + 4 * √3) ≤ ENNReal.ofReal 11 :=
            ENNReal.ofReal_le_ofReal (by linarith)
        _ = 11 := by simp
  have step3 : ∀ x, ∫⁻ s, glueShearKernel d U n g x s ≤
      U.indicator (fun x => 11 * ENNReal.ofReal |deriv g (inner ℝ x n)|) x := by
    intro x
    by_cases hx : x ∈ U
    · rw [Set.indicator_of_mem hx]
      have : ∀ s, glueShearKernel d U n g x s =
          ENNReal.ofReal (varpi s (d x)) *
            ENNReal.ofReal |deriv g (inner ℝ x n)| := fun s => if_pos hx
      simp only [this]
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul_left (h11 _ (hd0 x)) _ |>.trans_eq (by rw [mul_comm])
    · rw [Set.indicator_of_notMem hx]
      simp [glueShearKernel, hx]
  calc ∫⁻ z, ∫⁻ s, glueShearKernel d U n g (z + s • n) s
      = ∫⁻ x, ∫⁻ s, glueShearKernel d U n g x s := e1.trans (e2.trans e3)
    _ ≤ ∫⁻ x, U.indicator (fun x => 11 * ENNReal.ofReal |deriv g (inner ℝ x n)|) x :=
        lintegral_mono step3
    _ = 11 * ∫⁻ x in U, ENNReal.ofReal |deriv g (inner ℝ x n)| := by
        rw [lintegral_indicator hU, lintegral_const_mul' _ _ (by simp)]

end Bressan.DoubleLog
