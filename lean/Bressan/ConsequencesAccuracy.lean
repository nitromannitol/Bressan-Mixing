import Bressan.Counterexample

/-! # Joint control of action, disk radius, and density accuracy -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace Bressan.Consequences
open Chord Repair

private theorem discrepancy_le {h r δ : ℝ} (hh : 0 ≤ h) (hr : 0 < r)
    (hδ : 0 < δ) (small : δ ≤ 1) (mesh : h ≤ δ*r) :
    h/(2*Real.pi*r) + h^2/(Real.pi*r^2) ≤ δ := by
  have h2 : h^2 ≤ δ*r^2 := calc
    h^2 ≤ (δ*r)^2 := pow_le_pow_left₀ hh mesh _
    _ = δ^2*r^2 := mul_pow _ _ _
    _ ≤ δ*r^2 := mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr small)]) (sq_nonneg _)
  have pi₁ : δ*r ≤ δ/2*(2*Real.pi*r) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr (show 1≤Real.pi by linarith [Real.pi_gt_three])) (mul_nonneg hδ.le hr.le)]
  have pi₂ : δ*r^2 ≤ δ/2*(Real.pi*r^2) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr (show 2≤Real.pi by linarith [Real.pi_gt_three])) (mul_nonneg hδ.le (sq_nonneg r))]
  have first := (div_le_iff₀ (show 0 < 2*Real.pi*r by positivity)).mpr (mesh.trans pi₁)
  have second := (div_le_iff₀ (show 0 < Real.pi*r^2 by positivity)).mpr (h2.trans pi₂)
  linarith

/-- One flow works for every center and every testing radius from ε through
the injectivity radius 1/2. The absolute constant is independent of both
the prescribed scale and the target accuracy. -/
theorem joint_accuracy :
    ∃ C > (0:ℝ), ∀ ε δ : ℝ, 0 < ε → 0 < δ → δ ≤ 1 → 4 ≤ logScale (ε*δ) →
      ∃ X : IncompressibleFlow, cost X ≤ C*logScale (ε*δ)/Real.log (logScale (ε*δ)) ∧
        ∀ r ∈ Icc ε (1/2:ℝ), ∀ p : Plane, deviation X r p ≤ δ := by
  obtain ⟨C,hC,finite⟩ := finite_band_construction
  refine ⟨32*C,by positivity,?_⟩
  intro ε δ hε hδ small hL
  let L := logScale (ε*δ)
  let n := SmallRadii.order L
  obtain ⟨divis,eight,upper,_,_⟩ := SmallRadii.order_bounds hL
  have nn : 0 < n := by change 0 < SmallRadii.order (logScale (ε*δ)); omega
  have nr : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have mp : 0 < n^n := pow_pos nn _
  let h := 1/((n^n:ℕ):ℝ)
  have hp : 0 < h := by dsimp [h]; positivity
  have mesh : h ≤ ε*δ/n := by simpa [h,n,L,logScale] using SmallRadii.mesh_le (mul_pos hε hδ) hL
  obtain ⟨X,A,hA,color,err,act⟩ := finite n n eight divis nn (h^2) (sq_pos_of_pos hp)
  refine ⟨X,?_,?_⟩
  · calc
      _ ≤ C*((n:ℝ)+n) := act
      _ = (2*C)*n := by ring
      _ ≤ (2*C)*(16*L/Real.log L) := mul_le_mul_of_nonneg_left upper (by positivity)
      _ = _ := by dsimp [L]; ring
  · intro r hr p
    have rp := hε.trans_le hr.1
    have area : volume.real (Metric.ball p r ∩ finalColor X) =
        volume.real (Metric.ball p r ∩ project ⁻¹' A) :=
      measureReal_congr ((ae_eq_refl (Metric.ball p r)).inter color)
    unfold deviation
    rw [area]
    apply (uniform_disk_density mp rp hr.2 A hA err p).trans
    apply discrepancy_le hp.le rp hδ small
    calc
      h ≤ ε*δ/n := mesh
      _ ≤ ε*δ := div_le_self (mul_nonneg hε.le hδ.le) nr
      _ ≤ δ*r := by rw [mul_comm ε δ]; exact mul_le_mul_of_nonneg_left hr.1 hδ.le

/-- Prescribing any fixed power of the observation radius as an accuracy
retains the all-radius action order of the original corollary. -/
theorem polynomial_accuracy :
    ∃ C > (0:ℝ), ∀ m : ℕ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → 4 ≤ logScale ε →
      ∃ X : IncompressibleFlow, cost X ≤ C*(m+1)*logScale ε/Real.log (logScale ε) ∧
        ∀ r ∈ Icc ε (1/2:ℝ), ∀ p : Plane, deviation X r p ≤ ε^m := by
  obtain ⟨C,hC,joint⟩ := joint_accuracy
  refine ⟨C,hC,?_⟩
  intro m ε hp small hL
  have power : logScale (ε*ε^m) = ((m:ℝ)+1)*logScale ε := by
    unfold logScale
    rw [← pow_succ',one_div,Real.log_inv,Real.log_pow,one_div,Real.log_inv]
    push_cast; ring
  have bigger : logScale ε ≤ logScale (ε*ε^m) := by
    rw [power]; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (by linarith : 0≤logScale ε)]
  obtain ⟨X,costX,discs⟩ := joint ε (ε^m) hp (pow_pos hp _) (pow_le_one₀ hp.le small) (hL.trans bigger)
  refine ⟨X,costX.trans ?_,discs⟩
  have logpos : 0 < Real.log (logScale ε) := Real.log_pos (by linarith)
  have num : 0 ≤ C*logScale (ε*ε^m) := mul_nonneg hC.le (by linarith)
  calc
    _ ≤ C*logScale (ε*ε^m)/Real.log (logScale ε) := div_le_div_of_nonneg_left num logpos
      (Real.log_le_log (by linarith) bigger)
    _ = _ := by rw [power]; ring

end Bressan.Consequences
