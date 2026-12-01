import Superexponential.Smoothing.Base

/-! A local velocity and its displacement can be repeated on unit cells. Compact
spatial support inside the open cell allows smoothness across every lattice seam.

Adapted from `lean/Bressan/Periodization.lean`,
in the formalization of the earlier papers in this repository. -/
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Superexponential.Smoothing.Periodization

def frac (p : Plane) : Plane := WithLp.toLp 2 (fun i => Int.fract (p i))
def cellIndex (p : Plane) (i : Fin 2) : ℤ := ⌊p i⌋

@[simp] theorem frac_apply (p : Plane) (i : Fin 2) : frac p i = Int.fract (p i) := rfl

theorem frac_eq_sub (p : Plane) : frac p = p - lattice (cellIndex p) := by
  ext i; exact (Int.self_sub_floor (p i)).symm

theorem frac_periodic (p : Plane) (n : Fin 2 → ℤ) : frac (p + lattice n) = frac p := by
  ext i; exact Int.fract_add_intCast (p i) (n i)

theorem frac_mem (p : Plane) : frac p ∈ unitCell :=
  fun _ => ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩

theorem frac_id {p : Plane} (h : p ∈ unitCell) : frac p = p := by
  ext i; exact Int.fract_eq_self.2 (h i)

/-- Close to an integer seam the translated and fractional coordinates can be
different, but then both are off the support interval. -/
theorem chart_1d {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) (x : ℝ) :
    ∀ᶠ (y : ℝ) in 𝓝 x, Int.fract y = y - (⌊x⌋ : ℝ) ∨
      (Int.fract y ∉ Icc a b ∧ y - (⌊x⌋ : ℝ) ∉ Icc a b) := by
  let k := ⌊x⌋
  have hk : (k:ℝ) ≤ x := Int.floor_le x
  have hk' : x < (k:ℝ)+1 := Int.lt_floor_add_one x
  by_cases edge : (k:ℝ) = x
  · filter_upwards [Ioo_mem_nhds (show (k:ℝ)+(b-1) < x by linarith)
      (show x < (k:ℝ)+a by linarith)] with y hy
    change Int.fract y = y-k ∨ (Int.fract y ∉ Icc a b ∧ y-k ∉ Icc a b)
    rw [← Int.fract_sub_intCast y k]
    by_cases side : y < (k:ℝ)
    · right
      rw [← Int.fract_add_one (y-k),Int.fract_eq_self.2 ⟨by linarith [hy.1],by linarith⟩]
      exact ⟨fun h => by linarith [h.2,hy.1],fun h => by linarith [h.1]⟩
    · exact Or.inl (Int.fract_eq_self.2 ⟨by linarith,by linarith [hy.2]⟩)
  · filter_upwards [Ioo_mem_nhds (lt_of_le_of_ne hk edge) hk'] with y hy
    left
    rw [← Int.fract_sub_intCast y k,Int.fract_eq_self.2 ⟨by linarith [hy.1],by linarith [hy.2]⟩]

def supported {V : Type*} [Zero V] (a b : ℝ) (f : ℝ → Plane → V) : Prop :=
  ∀ t p i, p i ∉ Icc a b → f t p = 0

def extend {V : Type*} (f : ℝ → Plane → V) (t : ℝ) (p : Plane) := f t (frac p)

theorem chart {V : Type*} [Zero V] {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    {f : ℝ → Plane → V} (hf : supported a b f) (p : Plane) :
    ∀ᶠ q in 𝓝 p, ∀ t, extend f t q = f t (q-lattice (cellIndex p)) := by
  classical
  have coord (i : Fin 2) : ∀ᶠ (q : Plane) in 𝓝 p, Int.fract (q i) = q i - (⌊p i⌋ : ℝ) ∨ (Int.fract (q i) ∉ Icc a b ∧ q i - (⌊p i⌋ : ℝ) ∉ Icc a b) := ((EuclideanSpace.proj i : Plane →L[ℝ] ℝ).continuous.continuousAt (x := p)).tendsto.eventually
    (chart_1d ha hab hb (p i))
  filter_upwards [Filter.eventually_all.mpr coord] with q hq
  intro t
  by_cases same : frac q = q - lattice (cellIndex p)
  · simp [extend,same]
  · obtain ⟨i,hi⟩ : ∃ i, frac q i ≠ (q - lattice (cellIndex p)) i := by
      by_contra! h; exact same (by ext i; exact h i)
    rcases hq i with eq|outside
    · exact False.elim (hi eq)
    · exact (hf t (frac q) i outside.1).trans (hf t _ i outside.2).symm

theorem smooth_extend {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    {f : ℝ → Plane → V} (hs : supported a b f) (hf : ContDiff ℝ ∞ (Function.uncurry f)) :
    ContDiff ℝ ∞ (Function.uncurry (extend f)) := by
  rw [contDiff_iff_contDiffAt]
  rintro ⟨t,p⟩
  have h := chart ha hab hb hs p
  have hc : ContDiff ℝ ∞ (fun z : ℝ × Plane => f z.1 (z.2-lattice (cellIndex p))) :=
    hf.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const))
  apply hc.contDiffAt.congr_of_eventuallyEq
  filter_upwards [(continuous_snd.continuousAt (x := (t,p))).tendsto.eventually h] with z hz
  exact hz z.1

end Superexponential.Smoothing.Periodization
