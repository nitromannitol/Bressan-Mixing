import Bressan.CalendarFit
import Bressan.AffineTiles
import Bressan.SignedShear

/-! # The concrete signed implementation of every parallel-band calendar tile -/
noncomputable section
namespace Bressan.Bands

/-- The same constant works for rotating squares and all aspect ratios of
rectangles. Strip shears carry their exact separate price. -/
theorem Tile.implement_fitting {D : ℤ} (hD : 0 < D) (t : Tile) (fitting : t.Fits D)
    {ε : ℝ} (hε : 0 < ε) :
    Nonempty (SignedImplementation (t.onTorus D) (t.price D (128*Real.pi)) ε) := by
  cases t with
  | shear a b k =>
    exact Bressan.Shear.strip_impl fitting.1 fitting.2.1 fitting.2.2 hε
  | quarter a c s =>
    exact Bressan.AffineRect.implement_quarter fitting.1 fitting.2.1 fitting.2.2.1 fitting.2.2.2.1
      fitting.2.2.2.2 hε
  | half a b c d =>
    rw [half_price_physical hD]
    exact Bressan.AffineRect.implement_half fitting.1 fitting.2.1 fitting.2.2.1 fitting.2.2.2.1
      fitting.2.2.2.2.1 fitting.2.2.2.2.2 hε

theorem tileDiary_implement {B : ℤ} (hB : 8≤B) (top : ℕ) {t : Tile} (ht : t∈tileDiary B top)
    {ε : ℝ} (hε : 0 < ε) : Nonempty
      (SignedImplementation (t.onTorus (P B top)) (t.price (P B top) (128*Real.pi)) ε) :=
  t.implement_fitting (wpos (by omega : 0<B) (top+1)) (tileDiary_fits hB top ht) hε

end Bressan.Bands
