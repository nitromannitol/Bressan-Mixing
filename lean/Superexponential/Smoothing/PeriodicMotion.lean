import Superexponential.Smoothing.Periodization

/-! Repeating an identity-off-support smooth motion in every unit cell.

Adapted from `lean/Bressan/PeriodicMotion.lean`,
in the formalization of the earlier papers in this repository.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace Superexponential.Smoothing.Periodization

def displacement (F : ℝ → Plane → Plane) (t : ℝ) (p : Plane) := F t p - p

def motion (F : ℝ → Plane → Plane) (t : ℝ) (p : Plane) :=
  p + extend (displacement F) t p

theorem motion_eq (F : ℝ → Plane → Plane) (t : ℝ) (p : Plane) :
    motion F t p = F t (frac p) + lattice (cellIndex p) := by
  unfold motion extend displacement
  conv_lhs => rw [show p = frac p + lattice (cellIndex p) by rw [frac_eq_sub]; abel]
  simp only [frac_periodic, frac_id (frac_mem p)]
  abel

theorem motion_equivariant (F : ℝ → Plane → Plane) (t : ℝ) (p : Plane) (k : Fin 2 → ℤ) :
    motion F t (p+lattice k) = motion F t p+lattice k := by
  unfold motion extend; rw [frac_periodic]; abel

theorem smooth_motion {F : ℝ → Plane → Plane} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    (hs : supported a b (displacement F)) (hf : ContDiff ℝ ∞ (Function.uncurry F)) :
    ContDiff ℝ ∞ (Function.uncurry (motion F)) :=
  contDiff_snd.add (smooth_extend ha hab hb hs (hf.sub contDiff_snd))

theorem fixes_off_cell {F : ℝ → Plane → Plane} {a b : ℝ} (ha : 0 < a) (hb : b < 1)
    (hs : supported a b (displacement F)) (t : ℝ) {q : Plane} (hq : q ∉ unitCell) : F t q = q := by
  rw [unitCell,Set.mem_setOf_eq] at hq
  push Not at hq
  obtain ⟨i,hi⟩ := hq
  apply sub_eq_zero.mp (hs t q i _)
  exact fun h => hi ⟨ha.le.trans h.1,h.2.trans_lt hb⟩

theorem maps_cell {F : ℝ → Plane → Plane} {t : ℝ} (fixed : ∀ p ∉ unitCell, F t p = p)
    (inj : Function.Injective (F t)) : MapsTo (F t) unitCell unitCell := by
  intro p hp
  by_contra hn
  have he := inj (fixed (F t p) hn)
  exact hn (he.symm ▸ hp)

theorem frac_motion {F : ℝ → Plane → Plane} {t : ℝ} (maps : MapsTo (F t) unitCell unitCell)
    (p : Plane) : frac (motion F t p) = F t (frac p) := by
  rw [motion_eq,frac_periodic,frac_id (maps (frac_mem p))]

theorem bijective_motion {F : ℝ → Plane → Plane} {t : ℝ} (fixed : ∀ p ∉ unitCell, F t p = p)
    (bij : Function.Bijective (F t)) : Function.Bijective (motion F t) := by
  have maps := maps_cell fixed bij.1
  constructor
  · intro p q eq
    have fracEq := congrArg frac eq
    rw [frac_motion maps, frac_motion maps] at fracEq
    have he := bij.1 fracEq
    rw [motion_eq,motion_eq,he] at eq
    have lat := add_left_cancel eq
    calc
      p = frac p + lattice (cellIndex p) := by rw [frac_eq_sub]; abel
      _ = frac q + lattice (cellIndex q) := by rw [he,lat]
      _ = q := by rw [frac_eq_sub]; abel
  · intro q
    obtain ⟨p,hp⟩ := bij.2 (frac q)
    have mem : p ∈ unitCell := by
      by_contra hn
      exact hn ((fixed p hn) ▸ hp.symm ▸ frac_mem q)
    refine ⟨p+lattice (cellIndex q),?_⟩
    rw [motion_equivariant]
    have localEq : motion F t p = F t p := by
      simp [motion,extend,frac_id mem,displacement]
    rw [localEq,hp,frac_eq_sub]; abel

theorem derivative_motion {F : ℝ → Plane → Plane} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    (hs : supported a b (displacement F)) {t : ℝ} (hd : Differentiable ℝ (F t)) (p : Plane) :
    fderiv ℝ (motion F t) p = fderiv ℝ (F t) (frac p) := by
  let k := lattice (cellIndex p)
  have ev : motion F t =ᶠ[𝓝 p] fun q => F t (q-k)+k := by
    filter_upwards [chart ha hab hb hs p] with q hq
    unfold motion; rw [hq t]; unfold displacement; dsimp [k]; abel
  rw [ev.fderiv_eq]
  have d := (((hd (p-k)).hasFDerivAt).comp p ((hasFDerivAt_id p).sub_const k)).add_const k
  simpa [frac_eq_sub,k] using d.fderiv

theorem preserving_of_det {f : Plane → Plane} (hd : Differentiable ℝ f)
    (bij : Function.Bijective f) (det : ∀ p, (fderiv ℝ f p).toLinearMap.det = 1) :
    MeasurePreserving f volume volume := by
  refine ⟨hd.continuous.measurable,Measure.ext (fun s ms => ?_)⟩
  rw [Measure.map_apply hd.continuous.measurable ms]
  have h := lintegral_abs_det_fderiv_eq_addHaar_image (volume : Measure Plane)
    (hd.continuous.measurable ms) (fun p _ => (hd p).hasFDerivAt.hasFDerivWithinAt)
    bij.1.injOn
  simpa [det,Set.image_preimage_eq _ bij.2] using h

end Superexponential.Smoothing.Periodization
