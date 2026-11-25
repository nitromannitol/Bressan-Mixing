import Bressan.PairsNullGrid
import Bressan.PairsOpening

/-! Recover the first-particle clearance from the explicit set of observed
bad events, using the owner's column and the row containing its current
vertical representative. -/
noncomputable section
namespace Bressan.Pairs
open Set MeasureTheory Bressan.Schedule
variable (P : ℝ) [Fact (0<P)]

theorem grid_phase_clear {s : ℝ} (hs : 0 < s) (w : ℝ)
    (pos : ℕ → ℝ × AddCircle P → ℝ × ℝ) {a : ℝ × AddCircle P}
    (safe : a ∉ gridInspection P s hs w pos) (c N : ℕ) (fit : P=(N:ℝ)*s)
    (hc : c<N) (hx : (pos c a).1 ∈ Ico ((c:ℝ)*s) ((c:ℝ)*s+s))
    (hy : (pos c a).2 ∈ Ico 0 P) : Int.fract ((pos c a).2/s) ∉ Collar w := by
  have nrows := rows_of_tiling P hs N fit
  let v := (pos c a).2/s
  have nonneg : 0 ≤ ⌊v⌋ := Int.floor_nonneg.mpr (div_nonneg hy.1 hs.le)
  let k := ⌊v⌋.toNat
  have cast_k : (k:ℝ) = (⌊v⌋:ℝ) := by exact_mod_cast Int.toNat_of_nonneg nonneg
  have low : (k:ℝ) ≤ v := cast_k ▸ Int.floor_le v
  have high : v < (k:ℝ)+1 := by rw [cast_k]; exact Int.lt_floor_add_one v
  have bound : v<N := (div_lt_iff₀ hs).mpr (by rw [← fit]; exact hy.2)
  have hk : k < N := by exact_mod_cast low.trans_lt bound
  have reg : pos c a ∈ (squareSite s hs c k).region := by
    refine ⟨hx,?_,?_⟩
    · have h := (le_div_iff₀ hs).mp low
      exact_mod_cast h
    · have h := (div_lt_iff₀ hs).mp high
      exact_mod_cast h
  intro bad
  apply safe
  refine mem_iUnion.2 ⟨c,mem_iUnion.2 ⟨Finset.mem_range.mpr (nrows ▸ hc),mem_iUnion.2 ⟨k,?_⟩⟩⟩
  exact mem_iUnion.2 ⟨Finset.mem_range.mpr (nrows ▸ hk), reg, bad⟩

/-- Canonical representative of a non-seam point stays strictly below P.
Used when changing from the Ioc circle convention to Ico grid intervals. -/
theorem observed_representative_inside {B V : ℤ} (bp : 0 < B) (top : ℕ)
    (hPcast : P = (V:ℝ)) {a : ℝ × AddCircle P} (safe : a ∉ inspectedSeams P bp top)
    (i c : ℕ) : (inspectedPrefix P bp top i c a).2 ∈ Ico 0 P := by
  have upper := (AddCircle.equivIoc P 0
    (Ticket.execute bp (actualRotations P bp) ((2*(B:ℝ):ℝ):AddCircle P)
      top (Ticket.columns B top) (beforeOpening B top i c) a).2).property
  exact ⟨upper.1.le, lt_of_le_of_ne (upper.2.trans_eq (zero_add P))
    (fun eq => (inspected_regular P bp top safe i c V).2 (eq.trans hPcast))⟩

theorem actual_opening_clear {B V : ℤ} (bp : 0 < B) (top i c N : ℕ)
    {a : ℝ × AddCircle P} (safe : a ∉ observedLoss P bp top i)
    (reg : a ∉ inspectedSeams P bp top) (hPcast : P=(V:ℝ))
    (fit : P=(N:ℝ)*physicalColumnWidth B i) (hc : c<N)
    (hx : (inspectedPrefix P bp top i c a).1 ∈
      Ico ((c:ℝ)*physicalColumnWidth B i) ((c:ℝ)*physicalColumnWidth B i+physicalColumnWidth B i)) :
    Int.fract ((inspectedPrefix P bp top i c a).2 / physicalColumnWidth B i) ∉ Collar (2/(B:ℝ)) :=
  grid_phase_clear P (physicalWidth_pos bp i) _ _ safe c N fit hc hx
    (observed_representative_inside P bp top hPcast reg i c)

end Bressan.Pairs
