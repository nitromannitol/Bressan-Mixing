import Bressan.Pairs
import Bressan.PairsArea

/-! Iterate the lifted physical square maps on the ancestral columns of both
particles. The top parent chart has side one, so the final color is the
prescribed horizontal half-band on the physical torus. -/
noncomputable section
namespace Bressan.Pairs
open Set MeasureTheory

def sideAt (s B : ℝ) (j : ℕ) : ℝ := s * B^j

def offsetAt (s B : ℝ) (left : ℕ → ℝ) (j : ℕ) : ℝ :=
  (left j-left (j+1))/(B*sideAt s B j)

def physicalPath (s B : ℝ) (left : ℕ → ℝ) (p : ℝ × ℝ) : ℕ → ℝ × ℝ
  | 0 => p
  | j+1 => physicalKick B (left j) (sideAt s B j)
      (physicalTurn (left j) (sideAt s B j) (physicalPath s B left p j))

theorem side_succ (s B : ℝ) (j : ℕ) : sideAt s B (j+1) = B*sideAt s B j := by
  unfold sideAt
  rw [pow_succ]
  ring

theorem chart_physical_path {s B : ℝ} (hs : 0 < s) (hB : 0 < B)
    (left : ℕ → ℝ) (p : ℝ × ℝ) (j : ℕ) :
    chart (left j) (sideAt s B j) (physicalPath s B left p j) =
      trajectory B (offsetAt s B left) (chart (left 0) s p) j := by
  induction j with
  | zero => simp [physicalPath, trajectory, sideAt]
  | succ j ih =>
    rw [physicalPath, side_succ, chart_physical_event hB (show 0 < sideAt s B j by unfold sideAt; positivity), ih]
    rfl

theorem physical_phase_eq {s B : ℝ} (hs : 0 < s) (hB : 0 < B)
    (left : ℕ → ℝ) (p : ℝ × ℝ) (j : ℕ) :
    (trajectory B (offsetAt s B left) (chart (left 0) s p) j).2 =
      (physicalPath s B left p j).2 / sideAt s B j := by
  rw [← chart_physical_path hs hB]
  rfl

/-- The canonical finest side is the reciprocal of B^J. -/
theorem canonical_top_side {B : ℝ} (hB : 0 < B) (J : ℕ) : sideAt (1/B^J) B J = 1 := by
  unfold sideAt
  field_simp

/-- All stages in physical coordinates. Each "site" is a rectangle in the
column under inspection, and pos is the location at its event time. The
coverage condition ties its row phase to the concrete particle being
followed. It suffices to prove spatial marginal domination on each site. -/
theorem physical_failed_pairs_mass {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    (μ : Measure α) {B s : ℝ} (hB : 4 ≤ B) (hs : 0 < s) (J : ℕ)
    (top : sideAt s B J = 1) (left : α → ℕ → ℝ) (p q : α → ℝ × ℝ)
    (hp : ∀ a, (chart (left a 0) s (p a)).1 ∈ Icc 0 1)
    (hq : ∀ a, (chart (left a 0) s (q a)).1 ∈ Icc 0 1)
    (hleaf : ∀ a, (q a).2 = (p a).2+s/2)
    (hoff : ∀ a i, i < J → ValidOffset B (offsetAt s B (left a) i))
    (hphase : ∀ i ≤ J, AEMeasurable (fun a =>
      Int.fract ((physicalPath s B (left a) (p a) i).2 / sideAt s B i)) μ)
    (cell : ℕ → ι → RowCell) (pos : ℕ → ι → α → ℝ × ℝ)
    (hm : ∀ i ≤ J, ∀ c, AEMeasurable (pos i c) μ)
    (hpos : ∀ i ≤ J, ∀ c, μ.map (pos i c) ≤ volume)
    (hcover : ∀ i ≤ J, ∀ a, ∃ c, pos i c a ∈ (cell i c).region ∧
      Int.fract ((physicalPath s B (left a) (p a) i).2 / sideAt s B i) =
        (cell i c).phase (pos i c a))
    (budget : ∀ i ≤ J, ∑ c, ENNReal.ofReal ((cell i c).width*(cell i c).side) ≤ 1) :
    μ {a | Low (physicalPath s B (left a) (p a) J).2 ↔
        Low (physicalPath s B (left a) (q a) J).2} ≤ (J+1:ℕ)*ENNReal.ofReal (8/B) := by
  have hb : 0 < B := by linarith
  let p₀ := fun a => chart (left a 0) s (p a)
  let q₀ := fun a => chart (left a 0) s (q a)
  have leaf (a : α) : NearHalf (p₀ a).2 (q₀ a).2 (2/B) := by
    change NearHalf ((p a).2/s) ((q a).2/s) (2/B)
    have he : (q a).2/s = (p a).2/s+1/2 := by rw [hleaf]; field_simp
    rw [he]
    exact leaf_separation hb
  have dom (i : ℕ) (hi : i ≤ J) := phase_domination_of_row_cells μ (cell i) (pos i)
    _ (hphase i hi) (hm i hi) (hpos i hi) (hcover i hi) (budget i hi)
  have hh := failed_pairs_mass μ hB J (fun a => offsetAt s B (left a)) p₀ q₀
    hp hq leaf hoff (fun i hi => by simpa only [p₀, physical_phase_eq hs hb] using hphase i hi)
    (fun i hi => by simpa only [p₀, physical_phase_eq hs hb] using dom i hi)
  simpa only [p₀,q₀,physical_phase_eq hs hb,top,div_one] using hh

end Bressan.Pairs
