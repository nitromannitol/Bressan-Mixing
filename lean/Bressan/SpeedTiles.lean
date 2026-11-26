import Bressan.SpeedConcurrent
import Bressan.AffineTiles
import Bressan.SignedShear

/-! # Speed of the elementary flows

The smooth rotations of Lemma 4 of the four-page paper move along the level sets of
`H(z) = ½ ‖z‖_{2p}²` on the square `(-1,1)²`, with `|∇H| ≤ 1` there, for a time at most `2π`. After
the affine change of variables onto a rectangle with longest side `s`, the speed is at most a
constant times `s`. The smoothed translation of a vertical strip by `k` moves at speed at most `|k|`.
These are the bounds on the elementary flows used in Section 2 of the companion paper. The
realizations are localized in the periodic copies of the rectangle they turn. -/
noncomputable section
open Set MeasureTheory
namespace Bressan.Speed
open Bressan.Repair Bressan.Bands Bressan.Smooth

/-- A smooth half-turn of a rectangle in the closed unit square, localized in the periodic copies
of the open rectangle, with speed at most eight times its longest side. -/
theorem half_turn_speed {x₀ x₁ y₀ y₁ ε : ℝ} (xl : 0 ≤ x₀) (hx : x₀ < x₁) (xr : x₁ ≤ 1)
    (yb : 0 ≤ y₀) (hy : y₀ < y₁) (yt : y₁ ≤ 1) (hε : 0 < ε) :
    ∃ I : SignedImplementation (fun q => wrap (halfTurn x₀ x₁ y₀ y₁ (representative q)))
        ((128*Real.pi)*(max (x₁-x₀) (y₁-y₀))^2) ε,
      Localized I.backward (project ⁻¹' (wrap '' rect x₀ x₁ y₀ y₁)) ∧
      SpeedBound I.backward (fun _ => 8 * max (x₁-x₀) (y₁-y₀)) := by
  sorry

/-- A smooth counterclockwise quarter turn of a square of side `s` in the closed unit square,
localized in the periodic copies of the open square, with speed at most `8 s`. -/
theorem quarter_turn_speed {x y s ε : ℝ} (xl : 0 ≤ x) (yb : 0 ≤ y) (hs : 0 < s)
    (xr : x + s ≤ 1) (yt : y + s ≤ 1) (hε : 0 < ε) :
    ∃ I : SignedImplementation (fun q => wrap (quarterTurn x y s (representative q)))
        ((128*Real.pi)*s^2) ε,
      Localized I.backward (project ⁻¹' (wrap '' rect x (x+s) y (y+s))) ∧
      SpeedBound I.backward (fun _ => 8 * s) := by
  sorry

/-- A smoothed vertical translation by `k` of the strip `a < x < b`, with speed at most `|k|`. -/
theorem strip_speed {a b k ε : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (hε : 0 < ε) :
    ∃ I : SignedImplementation
        (fun x : Torus => wrap ((representative x).1, (representative x).2 +
          if (representative x).1 ∈ Ioo a b then k else 0)) (2*|k|) ε,
      SpeedBound I.backward (fun _ => |k|) := by
  sorry

end Bressan.Speed
