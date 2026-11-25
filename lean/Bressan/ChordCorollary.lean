import Bressan.ChordMixing
import Bressan.SmallRadii

/-! # All-radius corollary of the finite parallel-band theorem -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal symmDiff
namespace Bressan.Chord
open Bressan.Repair

/-- The finite-scale theorem of the four-page paper, for a single flow at
each choice of parameters and a constant independent of the error tolerance. -/
def FiniteBandConstruction : Prop :=
  ∃ C > (0:ℝ), ∀ B J : ℕ, 8 ≤ B → 4 ∣ B → 0 < J → ∀ η : ℝ, 0 < η →
    ∃ (X : IncompressibleFlow) (A : Set Torus), MeasurableSet A ∧
      finalColor X =ᵐ[volume] project ⁻¹' A ∧
      volume.real (quotientStripes (1/((B^J:ℕ):ℝ)) ∆ A) ≤ η ∧
      cost X ≤ C*((B:ℝ)+J)

/-- One realization of the forward ideal word and its smooth approximation
furnishes exactly the finite-band witness after reversing the smooth flow. -/
theorem finite_band_witness {B J : ℕ} {η C : ℝ} (X : IncompressibleFlow)
    (W Y : Torus ≃ᵐ Torus) (E : Set Torus)
    (ideal : W ⁻¹' quotientHalfBand =ᵐ[volume] quotientStripes (1/((B^J:ℕ):ℝ)))
    (comm : ∀ p, project (X.trajectory 1 p) = Y.symm (project p))
    (agree : ∀ x ∉ E, W x = Y x) (budget : volume.real E ≤ η)
    (price : cost X ≤ C*((B:ℝ)+J)) :
    ∃ A : Set Torus, MeasurableSet A ∧ finalColor X =ᵐ[volume] project ⁻¹' A ∧
      volume.real (quotientStripes (1/((B^J:ℕ):ℝ)) ∆ A) ≤ η ∧ cost X ≤ C*((B:ℝ)+J) := by
  refine ⟨Y.symm '' quotientHalfBand,Y.symm.measurableSet_image.mpr quotientHalfBand_measurable,
    finalColor_eq_project_ae X Y.symm comm,?_,price⟩
  have err := (inverse_color_error W Y quotientHalfBand E agree).trans budget
  rwa [measureReal_congr (ideal.symmDiff (ae_eq_refl _))] at err

def logScale (r : ℝ) := Real.log (1/r)
def deviation (X : IncompressibleFlow) (r : ℝ) (p : Plane) :=
  |volume.real (Metric.ball p r ∩ finalColor X)/(Real.pi*r^2) - 1/2|

def goodRadius (r : ℝ) : Prop := 0 < r ∧ r < 1/4 ∧ 4 ≤ logScale r

/-- This statement includes the supremum over all disk centers and the
stronger numerical envelope provided by the explicit parameters. -/
def AllRadiusBandCorollary : Prop :=
  ∃ C > (0:ℝ), ∃ X : ℝ → IncompressibleFlow,
    (∀ r, goodRadius r → cost (X r) ≤ C*logScale r/Real.log (logScale r) ∧
      mixed (finalColor (X r)) (1/4) r ∧
      ∀ p, deviation (X r) r p ≤ 2/Real.sqrt (logScale r)) ∧
    Tendsto (fun r => ⨆ p, deviation (X r) r p) (𝓝[>] 0) (𝓝 0)

theorem logScale_tendsto : Tendsto logScale (𝓝[>] 0) atTop := by
  unfold logScale
  simpa only [one_div,Function.comp_def] using
    (Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero : Tendsto (fun x : ℝ => x⁻¹) (𝓝[>] 0) atTop))

theorem eventually_good : ∀ᶠ r in 𝓝[>] (0:ℝ), goodRadius r := by
  have pos : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  have small : ∀ᶠ r in 𝓝[>] (0:ℝ), r < 1/4 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num))
  filter_upwards [pos, small,logScale_tendsto.eventually_ge_atTop 4] with r a b c
  exact ⟨a,b,c⟩

private theorem scale_estimate {r h n : ℝ} (hr : 0 < r) (hh : 0 < h) (hn : 1 ≤ n)
    (mesh : h ≤ r/n) : h/(2*Real.pi*r) + h^2/(Real.pi*r^2) ≤ 2/n := by
  have np : 0 < n := by linarith
  have hnr := (le_div_iff₀ np).mp mesh
  have small : h ≤ r := le_trans mesh (div_le_self hr.le hn)
  have hs : h^2*n ≤ r^2 := calc
    h^2*n = h*(h*n) := by ring
    _ ≤ r*r := mul_le_mul small hnr (by positivity) hr.le
    _ = _ := by ring
  have first : h/(2*Real.pi*r) ≤ 1/n := (div_le_div_iff₀ (by positivity) np).mpr
    (by nlinarith [mul_pos (sub_pos.mpr Real.pi_gt_three) hr])
  have second : h^2/(Real.pi*r^2) ≤ 1/n := (div_le_div_iff₀ (by positivity) np).mpr
    (by nlinarith [mul_pos (sub_pos.mpr Real.pi_gt_three) (sq_pos_of_pos hr)])
  exact (add_le_add first second).trans_eq (by ring)

theorem allRadius_of_finite (finite : FiniteBandConstruction) : AllRadiusBandCorollary := by
  classical
  obtain ⟨C,hC,finite⟩ := finite
  have per (r : ℝ) (good : goodRadius r) :
      ∃ X : IncompressibleFlow, cost X ≤ (32*C)*logScale r/Real.log (logScale r) ∧
        mixed (finalColor X) (1/4) r ∧
        ∀ p, deviation X r p ≤ 2/Real.sqrt (logScale r) := by
    obtain ⟨hr,small,hL⟩ := good
    let L := logScale r
    let n := SmallRadii.order L
    obtain ⟨divisible,nbound,nupper,root,_⟩ := SmallRadii.order_bounds hL
    have nn : (0:ℕ) < n := by dsimp [n,L]; omega
    have nr : (8:ℝ) ≤ n := by exact_mod_cast nbound
    have np : (0:ℝ) < n := by linarith
    have Mpos : 0 < n^n := pow_pos nn _
    let h : ℝ := 1/((n^n:ℕ):ℝ)
    have hh : 0 < h := by dsimp [h]; positivity
    have mesh : h ≤ r/n := by simpa [h,n,L,logScale] using SmallRadii.mesh_le hr hL
    obtain ⟨X,A,hA,color,err,price⟩ := finite n n nbound divisible nn (h^2) (sq_pos_of_pos hh)
    refine ⟨X,?_,?_,?_⟩
    · calc
        _ ≤ C*((n:ℝ)+n) := price
        _ = 2*C*n := by ring
        _ ≤ 2*C*(16*L/Real.log L) := mul_le_mul_of_nonneg_left nupper (by positivity)
        _ = _ := by dsimp [L]; ring
    · apply (mixed_congr_ae color _ _).mpr
      exact quarter_mixed Mpos hr (by linarith) (mesh.trans
        (div_le_div_of_nonneg_left hr.le (by norm_num) nr)) A hA err
    · intro p
      have area : volume.real (Metric.ball p r ∩ finalColor X) =
          volume.real (Metric.ball p r ∩ project ⁻¹' A) :=
        measureReal_congr ((ae_eq_refl (Metric.ball p r)).inter color)
      unfold deviation
      rw [area]
      apply (uniform_disk_density Mpos hr (by linarith) A hA err p).trans
      exact (scale_estimate hr hh (by linarith : (1:ℝ) ≤ n) mesh).trans
        (div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr (by linarith [hL])) root)
  obtain ⟨fallback,_,_,_,_,_⟩ := finite 8 1 (by norm_num) (by norm_num) (by norm_num) 1 (by norm_num)
  let X (r : ℝ) : IncompressibleFlow := if good : goodRadius r then (per r good).choose else fallback
  have good (r : ℝ) (g : goodRadius r) := (per r g).choose_spec
  have atR (r : ℝ) (g : goodRadius r) : cost (X r) ≤ (32*C)*logScale r/Real.log (logScale r) ∧
      mixed (finalColor (X r)) (1/4) r ∧
      ∀ p, deviation (X r) r p ≤ 2/Real.sqrt (logScale r) := by
    simpa only [X,dif_pos g] using good r g
  refine ⟨32*C,by positivity,X,atR,?_⟩
  have limit : Tendsto (fun r => 2/Real.sqrt (logScale r)) (𝓝[>] 0) (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp logScale_tendsto).const_div_atTop _
  apply squeeze_zero' _ _ limit
  · filter_upwards [eventually_good] with r g
    have bounded : BddAbove (range (deviation (X r) r)) :=
      ⟨_,by rintro _ ⟨p,rfl⟩; exact (atR r g).2.2 p⟩
    exact (abs_nonneg _).trans (le_ciSup bounded (0:Plane))
  · filter_upwards [eventually_good] with r g
    exact ciSup_le ((atR r g).2.2)

end Bressan.Chord
