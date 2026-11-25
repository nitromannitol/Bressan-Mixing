import Bressan.PairsCylinder
import Bressan.PairsSwap
import Bressan.ScheduleEndpoint

/-! Instantiate the schedule with explicit column rotations on the cylinder
and prove area preservation for every event history, in particular every
chronological prefix, before or after eliminating the exchanges. -/
noncomputable section
namespace Bressan.Pairs
open Set MeasureTheory Bressan.Schedule Bressan.StripExchange
variable (P : ℝ) [hP : Fact (0 < P)]

def physicalColumnWidth (B : ℤ) (i : ℕ) : ℝ := ((4*radius B i : ℤ) : ℝ)
def physicalColumnLeft (B : ℤ) (i : ℕ) (n : ℤ) : ℝ := ((edge B i n-4*radius B i : ℤ) : ℝ)
def rowCount (side : ℝ) := ⌊P/side⌋₊

theorem rowCount_fit {side : ℝ} (hs : 0 < side) : (rowCount P side : ℝ)*side ≤ P := by
  apply (le_div_iff₀ hs).mp
  exact Nat.floor_le (div_nonneg hP.out.le hs.le)

def actualRotations {B : ℤ} (bp : 0 < B) : Rotations B (AddCircle P) :=
  Rotations.ofColumn bp
    (fun i n => cylTurn P (physicalColumnLeft B i n) (physicalColumnWidth B i)
      (rowCount P (physicalColumnWidth B i)))
    (fun i n => by
      have e : physicalColumnLeft B i n + physicalColumnWidth B i = (edge B i n : ℝ) := by
        unfold physicalColumnLeft physicalColumnWidth; push_cast; ring
      change Confined (Prod.fst ⁻¹' Ico (physicalColumnLeft B i n) (edge B i n : ℝ)) _
      rw [← e]
      exact cylTurn_confined P (physicalColumnLeft B i n)
        (physicalColumnWidth B i) (rowCount P (physicalColumnWidth B i)))

theorem actualTurn_preserving {B : ℤ} (bp : 0 < B) (i : ℕ) (n : ℤ) :
    MeasurePreserving ((actualRotations P bp).turn i n) volume volume := by
  have pos : 0 < physicalColumnWidth B i := by
    dsimp [physicalColumnWidth]; exact_mod_cast mul_pos (by norm_num : (0:ℤ)<4) (radius_pos bp i)
  exact cylTurn_preserving P _ pos.le _ (rowCount_fit P pos)

theorem ticket_preserving {B : ℤ} (bp : 0 < B) (d : AddCircle P) (top : ℕ)
    (A : Finset (ℕ × ℤ)) (t : Ticket) :
    MeasurePreserving (Ticket.execute bp (actualRotations P bp) d top A [t]) volume volume := by
  cases t with
  | shear t => exact cyl_pulse_preserving P _ _ _
  | opening i n =>
    by_cases h : (i,n) ∈ A
    · change MeasurePreserving (fun p => Ticket.execute bp (actualRotations P bp) d top A [_] p) volume volume
      simpa only [Ticket.execute,Ticket.render,h,if_true,List.flatMap_cons,List.flatMap_nil,
        List.append_nil,List.map_cons,List.map_nil,run,List.foldl_cons,List.foldl_nil,
        Stroke.event,Event.map,Function.comp_def] using
        (cyl_adjustment_preserving P (strips B bp i n) ((radius B i).toNat • d)).comp
          (actualTurn_preserving P bp i n)
    · change MeasurePreserving (fun p => Ticket.execute bp (actualRotations P bp) d top A [_] p) volume volume
      simpa only [Ticket.execute,Ticket.render,h,if_false,List.flatMap_cons,List.flatMap_nil,
        List.append_nil,List.map_cons,List.map_nil,run,List.foldl_cons,List.foldl_nil,
        Stroke.event,Event.map,Function.comp_def] using
        (stripExchange_preserving (Y := AddCircle P) (strips B bp i n)).comp
          (actualTurn_preserving P bp i n)
  | restore i n =>
    by_cases h : (i,n) ∈ A
    · have eq : Ticket.execute bp (actualRotations P bp) d top A [Ticket.restore i n] = id := by
        funext p
        simp [Ticket.execute,Ticket.render,h,run]
      rw [eq]
      exact MeasurePreserving.id _
    · change MeasurePreserving (fun p => Ticket.execute bp (actualRotations P bp) d top A [_] p) volume volume
      simpa only [Ticket.execute,Ticket.render,h,if_false,List.flatMap_cons,List.flatMap_nil,
        List.append_nil,List.map_cons,List.map_nil,run,List.foldl_cons,List.foldl_nil,
        Stroke.event,Event.map] using stripExchange_preserving (Y := AddCircle P) (strips B bp i n)

/-- Applies both to the complete diary and to the prefix at any chosen event. -/
theorem actual_word_preserving {B : ℤ} (bp : 0 < B) (d : AddCircle P) (top : ℕ)
    (A : Finset (ℕ × ℤ)) (w : List Ticket) :
    MeasurePreserving (Ticket.execute bp (actualRotations P bp) d top A w) volume volume := by
  induction w with
  | nil => exact MeasurePreserving.id _
  | cons t w ih =>
    have eq : Ticket.execute bp (actualRotations P bp) d top A (t::w) =
        Ticket.execute bp (actualRotations P bp) d top A w ∘
          Ticket.execute bp (actualRotations P bp) d top A [t] := by
      funext p
      exact Ticket.execute_append bp (actualRotations P bp) d top A [t] w p
    rw [eq]
    exact ih.comp (ticket_preserving P bp d top A t)

/-- The actual guarded map evaluated on the prescribed odd-pulse calendar. -/
def guardedEndpoint {B : ℤ} (bp : 0 < B) (top : ℕ) : ℝ × AddCircle P → ℝ × AddCircle P :=
  Ticket.execute bp (actualRotations P bp) ((2*(B:ℝ) : ℝ) : AddCircle P) top ∅ (Ticket.diary B top)

theorem guardedEndpoint_preserving {B : ℤ} (bp : 0 < B) (top : ℕ) :
    MeasurePreserving (guardedEndpoint P bp top) volume volume :=
  actual_word_preserving P bp _ _ _ _

theorem guardedEndpoint_simplified {B : ℤ} (hB : 64 ≤ B) (ev : 2 ∣ B) (top : ℕ)
    (p : ℝ × AddCircle P) :
    guardedEndpoint P (by omega : 0 < B) top p =
      Ticket.execute (by omega : 0 < B) (actualRotations P (by omega : 0 < B))
        ((2*(B:ℝ) : ℝ) : AddCircle P) top (Ticket.columns B top) (Ticket.diary B top) p :=
  Ticket.full_endpoint _ _ _ hB ev p


/-- In canonical cylinder representatives the first marginal at every
chronological prefix is dominated by planar Lebesgue measure. This covers
the physical location of any initial ordered leaf observer law μ ≤ volume. -/
theorem prefix_plane_marginal {B : ℤ} (bp : 0 < B) (d : AddCircle P) (top : ℕ)
    (A : Finset (ℕ × ℤ)) (prefixWord : List Ticket)
    (μ : Measure (ℝ × AddCircle P)) (hμ : μ ≤ volume) :
    μ.map (liftCyl P ∘ Ticket.execute bp (actualRotations P bp) d top A prefixWord) ≤ volume := by
  have hp := (liftCyl_preserving P).comp (actual_word_preserving P bp d top A prefixWord)
  calc
    _ ≤ _ := Measure.map_mono hμ hp.measurable
    _ = boxMeasure P := hp.map_eq
    _ ≤ volume := by rw [boxMeasure_eq]; exact Measure.restrict_le_self

end Bressan.Pairs
