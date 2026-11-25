import Bressan.FromTiles
import Bressan.CalendarFitImplementation
import Bressan.BandsTileEndpoint

/-! The finite parallel-band theorem, its every-radius strengthening, and the
counterexample to the logarithmic lower bound for the prescribed half-band. -/
noncomputable section
namespace Bressan

theorem finite_band_construction : Chord.FiniteBandConstruction :=
  Bands.finite_from_tiles (128*Real.pi) (by positivity)
    (fun _ hD t ht _ hε => t.implement_fitting hD (t.valid_fits hD ht) hε)
    (fun _ hB multiple top => Bands.tileDiary_projection hB multiple top)

theorem all_small_radii : Chord.AllRadiusBandCorollary :=
  Chord.allRadius_of_finite finite_band_construction

theorem counterexample : Counterexample :=
  Chord.counterexample_of_finiteBand finite_band_construction

theorem no_logarithmic_lower_bound : ¬ LogLowerBound :=
  counterexample_refutes_bound counterexample

end Bressan
