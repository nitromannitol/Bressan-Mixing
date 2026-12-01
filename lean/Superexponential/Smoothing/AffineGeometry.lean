import Superexponential.Smoothing.AffineLocal

/-! Converting corner coordinates of normalized physical tiles to a chart.

Adapted from `lean/Bressan/AffineGeometry.lean`,
in the formalization of the earlier papers in this repository.
-/
noncomputable section
namespace Superexponential.Smoothing.AffineRect
open Set MeasureTheory

def corners {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀<x₁) (hy : y₀<y₁) : Chart where
  center := coord.symm ((x₀+x₁)/2,(y₀+y₁)/2)
  a := (x₁-x₀)/2
  b := (y₁-y₀)/2
  ha := by linarith
  hb := by linarith

theorem corners_bounds {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀<x₁) (hy : y₀<y₁) :
    (corners hx hy).left=x₀ ∧ (corners hx hy).right=x₁ ∧
    (corners hx hy).bottom=y₀ ∧ (corners hx hy).top=y₁ := by
  let c := corners hx hy
  have cx : c.center 0=(x₀+x₁)/2 := congrArg Prod.fst (coord.apply_symm_apply ((x₀+x₁)/2,(y₀+y₁)/2))
  have cy : c.center 1=(y₀+y₁)/2 := congrArg Prod.snd (coord.apply_symm_apply ((x₀+x₁)/2,(y₀+y₁)/2))
  change c.center 0-c.a=x₀ ∧ c.center 0+c.a=x₁ ∧ c.center 1-c.b=y₀ ∧ c.center 1+c.b=y₁
  rw [cx,cy]
  dsimp [c,corners]
  exact ⟨by ring,by ring,by ring,by ring⟩

theorem corners_fit {x₀ x₁ y₀ y₁ : ℝ} (xl : 0≤x₀) (hx : x₀<x₁) (xr : x₁≤1)
    (yb : 0≤y₀) (hy : y₀<y₁) (yt : y₁≤1) : (corners hx hy).Fits := by
  obtain ⟨L,R,B,T⟩ := corners_bounds hx hy
  exact ⟨by rwa [L],by rwa [R],by rwa [B],by rwa [T]⟩

theorem corners_width {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀<x₁) (hy : y₀<y₁) :
    2*max (corners hx hy).a (corners hx hy).b=max (x₁-x₀) (y₁-y₀) := by
  unfold corners
  dsimp only
  rw [mul_max_of_nonneg _ _ (by norm_num : 0≤(2:ℝ))]
  ring_nf

end Superexponential.Smoothing.AffineRect
