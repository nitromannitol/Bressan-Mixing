import Superexponential.Smoothing.AffineRounded
import Superexponential.Smoothing.AffineGeometry
import Superexponential.Smoothing.AffineDescent
import Superexponential.Smoothing.PeriodicQuotient
import Superexponential.Smoothing.BandsRealization

/-! Signed normalized rectangle and square rotation tiles, ready for the
chronological smooth-flow concatenation.

Adapted from `lean/Bressan/AffineTiles.lean`,
in the formalization of the earlier papers in this repository. -/
noncomputable section
namespace Superexponential.Smoothing.AffineRect
open Set MeasureTheory Superexponential.Smoothing.Smooth Superexponential.Smoothing.Repair Superexponential.Smoothing.Bands
open scoped ENNReal

theorem implement_at (c : Chart) (fit : c.Fits) (T : ℕ → ℝ)
    (hT : ∀ p, 0<p → |T p| ≤ 2*Real.pi) (ideal : Pair → Pair)
    (agree : ∀ (p : ℕ) (_ : 0<p) (P : Profile) (z : Pair), z ∉ missed p P →
      coord (c.place (scaledMotion p P (T p) 1 z))=ideal (coord (c.place z)))
    {error : ℝ} (hε : 0<error) :
    Nonempty (SignedImplementation (fun q => wrap (ideal (representative q)))
      ((128*Real.pi)*(2*max c.a c.b)^2) error) := by
  obtain ⟨p,hp,P,area,cost⟩ := c.choose_profile hε
  let X := c.rounded fit hp P (T p)
  let Y := c.rounded fit hp P (-(T p))
  have inv := c.rounded_inverse fit hp P (T p)
  let D : Set Plane := c.unplace ⁻¹' missed p P
  have hD : MeasurableSet D := (missed_measurable p P).preimage c.smooth_unplace.continuous.measurable
  refine ⟨⟨quotientEndpoint X Y inv.1 inv.2,quotientEndpoint_preserving X Y inv.1 inv.2,Y.periodicFlow,
    ?_,?_,quotientException D,quotientException_measurable hD,?_,?_⟩⟩
  · intro z
    rw [Periodization.project_motion]
    rfl
  · apply c.signed_turn_action fit hp P _ _ cost
    rw [abs_neg]; exact hT p hp
  · have bound := (quotientException_volume hD).trans area.le
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top bound).trans_eq (ENNReal.toReal_ofReal hε.le)
  · intro q good
    let a := coord.symm (representative q)
    have inside : c.unplace a ∉ missed p P := good
    have h := agree p hp P (c.unplace a) inside
    rw [c.place_unplace] at h
    change wrap (coord (c.place (scaledMotion p P (T p) 1 (c.unplace a)))) = wrap (ideal (representative q))
    apply congrArg wrap
    exact h.trans (congrArg ideal (coord.apply_symm_apply _))

/-- A positive physical half-turn tile contained in the closed unit cell. -/
theorem implement_half {x₀ x₁ y₀ y₁ ε : ℝ} (xl : 0≤x₀) (hx : x₀<x₁) (xr : x₁≤1)
    (yb : 0≤y₀) (hy : y₀<y₁) (yt : y₁≤1) (hε : 0<ε) :
    Nonempty (SignedImplementation (fun q => wrap (halfTurn x₀ x₁ y₀ y₁ (representative q)))
      ((128*Real.pi)*(max (x₁-x₀) (y₁-y₀))^2) ε) := by
  let c := corners hx hy
  obtain ⟨L,R,B,U⟩ := corners_bounds hx hy
  rw [← corners_width hx hy]
  apply implement_at c (corners_fit xl hx xr yb hy yt) (fun p => 2*Tq p) _ _ _ hε
  · intro p hp
    rw [abs_of_pos (mul_pos (by norm_num) (Tq_pos hp))]
    linarith [Tq_le_pi hp]
  · intro p hp P z good
    rw [scaledMotion_half hp P z good,c.halfTurn_conjugate]
    change halfTurn (corners hx hy).left (corners hx hy).right (corners hx hy).bottom (corners hx hy).top _ = _
    rw [L,R,B,U]

/-- A positive counterclockwise physical square tile in the closed unit cell. -/
theorem implement_quarter {x y s ε : ℝ} (xl : 0≤x) (yb : 0≤y) (hs : 0<s)
    (xr : x+s≤1) (yt : y+s≤1) (hε : 0<ε) :
    Nonempty (SignedImplementation (fun q => wrap (Smooth.quarterTurn x y s (representative q)))
      ((128*Real.pi)*s^2) ε) := by
  have hx : x<x+s := by linarith
  have hy : y<y+s := by linarith
  let c := corners hx hy
  obtain ⟨L,_,B,_⟩ := corners_bounds hx hy
  have eq : c.a=c.b := by dsimp [c,corners]; ring
  have side : 2*c.a=s := by dsimp [c,corners]; ring
  have price : s=2*max c.a c.b := by rw [← eq,max_self,side]
  conv in (128*Real.pi)*s^2 => rw [price]
  apply implement_at c (corners_fit xl hx xr yb hy yt) Tq _ _ _ hε
  · intro p hp
    rw [abs_of_pos (Tq_pos hp)]
    linarith [Tq_le_pi hp,Real.pi_pos]
  · intro p hp P z good
    rw [scaledMotion_quarter hp P z good,c.quarterTurn_conjugate eq]
    change Smooth.quarterTurn c.left c.bottom (2*c.a) _ = _
    rw [side,show c.left=x from L,show c.bottom=y from B]

end Superexponential.Smoothing.AffineRect
