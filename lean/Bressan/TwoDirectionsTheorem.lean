import Bressan.TwoDirectionsMixing
import Bressan.TwoDirectionsStretch

/-! # The cost of mixing by turns and shears in two directions -/

namespace Bressan.TwoDirections

/-- The main theorem, inequality (1). -/
theorem lower_bound : LowerBound := lower_bound_of_pairs pairs_bound

end Bressan.TwoDirections
