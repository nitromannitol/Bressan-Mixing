import Superexponential.Smoothing.Cutoff
import Mathlib.Algebra.Order.Floor.Ring

/-! Adapted from `lean/Bressan/PeriodicShear.lean`,
in the formalization of the earlier papers in this repository. -/

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace Superexponential.Smoothing.Cutoff

/-- Periodize a smooth displacement whose support is strictly inside the unit interval. -/
def periodicWindow (a w b v x : ℝ) := window a w b v (Int.fract x)

theorem periodicWindow_add_int (a w b v x : ℝ) (k : ℤ) :
    periodicWindow a w b v (x+k) = periodicWindow a w b v x := by
  simp [periodicWindow, Int.fract_add_intCast]

theorem smooth_periodicWindow {a w b v : ℝ} (ha : 0 < a) (hw : 0 < w) (hv : 0 < v)
    (hab : a+w ≤ b) (hb : b+v < 1) : ContDiff ℝ ∞ (periodicWindow a w b v) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  let k := ⌊x⌋
  have hk : (k:ℝ) ≤ x := Int.floor_le x
  have hk' : x < (k:ℝ) + 1 := Int.lt_floor_add_one x
  by_cases edge : (k:ℝ) = x
  · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds (show (k:ℝ) + (b+v-1) < x by linarith)
      (show x < (k:ℝ) + a by linarith)] with y hy
    change window a w b v (Int.fract y) = 0
    rw [← Int.fract_sub_intCast y k]
    by_cases side : y < (k:ℝ)
    · rw [← Int.fract_add_one (y-k), Int.fract_eq_self.2 ⟨by linarith [hy.1], by linarith⟩]
      apply outside_window hw hv hab (Or.inr (by linarith [hy.1]))
    · rw [Int.fract_eq_self.2 ⟨by linarith, by linarith [hy.2]⟩]
      apply outside_window hw hv hab (Or.inl (by linarith [hy.2]))
  · have hsm : ContDiffAt ℝ ∞ (fun y : ℝ => window a w b v (y-k)) x :=
      ((smooth_window a w b v).comp (contDiff_id.sub contDiff_const)).contDiffAt
    apply hsm.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds (lt_of_le_of_ne hk edge) hk'] with y hy
    change window a w b v (Int.fract y) = window a w b v (y-k)
    rw [← Int.fract_sub_intCast y k, Int.fract_eq_self.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩]

/-- Away from the two smoothing intervals the periodic velocity is the original jump. -/
theorem agrees_with_shear {a w b v : ℝ} (hw : 0 < w) (hv : 0 < v)
    (hab : a+w ≤ b) (x : ℝ)
    (good : Int.fract x ≤ a ∨ Int.fract x ∈ Icc (a+w) b ∨ b+v ≤ Int.fract x) :
    periodicWindow a w b v x = if a < Int.fract x ∧ Int.fract x ≤ b then 1 else 0 := by
  unfold periodicWindow
  rcases good with h | h | h
  · rw [if_neg (fun t => (not_lt_of_ge h) t.1), outside_window hw hv hab (Or.inl h)]
  · rw [plateau hw hv h, if_pos ⟨by linarith [h.1], h.2⟩]
  · rw [if_neg (fun t => by linarith [t.2]), outside_window hw hv hab (Or.inr h)]

end Superexponential.Smoothing.Cutoff
