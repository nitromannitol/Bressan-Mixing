import Bressan.PairsGap
import Bressan.PairsWitness
import Bressan.ScheduleCharts

/-! The paired-particle result for the original physical calendar. -/
noncomputable section
namespace Bressan.Pairs
open Set MeasureTheory Bressan.Schedule
variable (P : ℝ) [Fact (0 < P)]

def guardedBlue {B : ℤ} (bp : 0 < B) (top : ℕ) (a : ℝ × AddCircle P) : Prop :=
  0 < phaseOf P P (guardedEndpoint P bp top a) ∧ phaseOf P P (guardedEndpoint P bp top a) < 1/2

def exceptional {B : ℤ} (bp : 0 < B) (top : ℕ) : Set (ℝ × AddCircle P) :=
  ((⋃ i ∈ Finset.range (top+1), observedLoss P bp top i) ∪ terminalCollar P bp top) ∪
    inspectedSeams P bp top

theorem exceptional_bound {B : ℤ} (bp : 0 < B) (top : ℕ) (μ : Measure (ℝ × AddCircle P))
    (hμ : μ ≤ volume) : μ (exceptional P bp top) ≤
      (top+2:ℕ)*(ENNReal.ofReal (P*P)*ENNReal.ofReal (8/(B:ℝ))) := by
  exact (measure_union_le _ _).trans (by rw [inspectedSeams_null P bp top μ hμ,add_zero]
                                         exact all_observed_and_terminal_bound P bp top μ hμ)

/-- Outside the measured union of bad events, the images of the two members
of every active original leaf domino have opposite prescribed half-band
colors. The map here is the actual guarded word, including both swaps. -/
theorem active_domino_opposite {B : ℤ} (hB : 64 ≤ B) (ev : 2 ∣ B) (bp : 0 < B)
    (top : ℕ) (hP : P=(period B top:ℝ)) (k : ℤ) (hk : 0 ≤ k) (x : ℝ)
    (lo : (2*k:ℤ) < x) (hi : x < (2*k+1:ℤ)) (active : x < (stop B top:ℝ))
    (y : AddCircle P) (safe : (x,y) ∉ exceptional P bp top) :
    ¬ (guardedBlue P bp top (x,y) ↔ guardedBlue P bp top (x+1,y)) := by
  let rot := actualRotations P bp
  let d : AddCircle P := ((2*(B:ℝ):ℝ):AddCircle P)
  obtain ⟨y₀,inspections,ends⟩ := Ticket.domino_snapshots bp rot (actual_source_confined P bp)
    d hB ev k hk x lo hi active y
  let a (i : ℕ) := Ticket.stagesFrom bp rot d x (x,y₀) i
  let b (i : ℕ) := Ticket.stagesFrom bp rot d x (x+1,y₀+d) i
  have arec (i : ℕ) : a (i+1) = Ticket.ownedStep bp rot d (i,homeIndex B i x) (a i) :=
    Ticket.stagesFrom_succ bp rot d x (x,y₀) i
  have brec (i : ℕ) : b (i+1) = Ticket.ownedStep bp rot d (i,homeIndex B i x) (b i) :=
    Ticket.stagesFrom_succ bp rot d x (x+1,y₀+d) i
  have op := domino_open bp k lo hi 0
  have oa (i : ℕ) : (a i).1 ∈ openColumn B i (homeIndex B i x) :=
    stages_open P bp d x (x,y₀) op.1 i
  have ob (i : ℕ) : (b i).1 ∈ openColumn B i (homeIndex B i x) :=
    stages_open P bp d x (x+1,y₀+d) op.2 i
  have x₀ : 0 ≤ x := by
    have kk : 0 ≤ (k:ℝ) := by exact_mod_cast hk
    push_cast at lo; linarith
  have notseam : (x,y) ∉ inspectedSeams P bp top := fun h => safe (Or.inr h)
  have fit (i : ℕ) (hit : i ≤ top) : P=(gridRows B top i:ℝ)*physicalColumnWidth B i :=
    hP.trans (gridRows_fit bp hit)
  have clear (i : ℕ) (hit : i ≤ top) :
      phaseOf P (physicalColumnWidth B i) (a i) ∉ Collar (2/(B:ℝ)) := by
    let c := gridIndex B i x
    obtain ⟨idx,ltc,edge⟩ := grid_index_spec bp hit x₀ active
    have pre : inspectedPrefix P bp top i c (x,y) = liftCyl P (a i) := by
      change liftCyl P (Ticket.execute bp rot d top (Ticket.columns B top)
        (Ticket.inspect B top i ((c:ℤ)+1)) (x,y)) = _
      rw [show (c:ℤ)+1=homeIndex B i x from idx]
      exact congrArg (liftCyl P) (inspections i hit).1
    have hc : c<gridRows B top i := by simpa only [rowCount_grid bp hit] using ltc
    have col : (inspectedPrefix P bp top i c (x,y)).1 ∈
        Ico ((c:ℝ)*physicalColumnWidth B i) ((c:ℝ)*physicalColumnWidth B i+physicalColumnWidth B i) := by
      rw [pre,← show physicalColumnLeft B i (homeIndex B i x)=(c:ℝ)*physicalColumnWidth B i from edge,
        left_plus_width]
      exact ⟨(oa i).1.le,(oa i).2⟩
    have sb : (x,y) ∉ observedLoss P bp top i := fun h =>
      safe (Or.inl (Or.inl (mem_iUnion.2 ⟨i,mem_iUnion.2 ⟨Finset.mem_range.mpr (by omega),h⟩⟩)))
    have cl := actual_opening_clear P bp top i c _ sb notseam hP (fit i hit) hc col
    rwa [pre] at cl
  have g (i : ℕ) (hit : i ≤ top+1) : Gap P (physicalColumnWidth B i) (2/(B:ℝ)) (a i) (b i) := by
    induction i with
    | zero => exact leaf_gap P bp x y₀
    | succ i ih =>
      have it : i ≤ top := by omega
      have pa := oa i
      have pb := ob i
      have sa := home_scheduled bp it x₀ active
      have ga := ih (by omega)
      rw [column_width_succ,arec,brec]
      apply ownedStep_gap P hB bp top i (homeIndex B i x) sa _ (fit i it) (a i) (b i) _ _ ga (clear i it)
      · rw [left_plus_width]; exact pa
      · rw [left_plus_width]; exact pb
  have ag := g (top+1) le_rfl
  rw [column_width_top,← hP] at ag
  change guardedEndpoint P bp top (x,y) = a (top+1) ∧
    guardedEndpoint P bp top (x+1,y) = b (top+1) at ends
  have finX : (a (top+1)).1 ∈ Ico 0 P := by
    have fin := Ticket.ownedStep_source bp rot (actual_source_confined P bp) d
      (show (a top).1 ∈ sourceColumn B top (homeIndex B top x) from ⟨(oa top).1.le,(oa top).2⟩)
    rw [← arec] at fin
    obtain ⟨idx,lim,edge⟩ := grid_index_spec bp (le_refl top) x₀ active
    let c := gridIndex B top x
    let s := physicalColumnWidth B top
    have cn : c < gridRows B top top := by simpa only [rowCount_grid bp (le_refl top)] using lim
    have cx : ((c:ℝ)+1) ≤ gridRows B top top := by exact_mod_cast cn
    have xlo : (c:ℝ)*s ≤ (a (top+1)).1 := by rw [← edge]; exact fin.1
    have xhi : (a (top+1)).1 < (c:ℝ)*s+s := by rw [← edge,left_plus_width]; exact fin.2
    have hs : 0 < s := physicalWidth_pos bp top
    have gain := mul_le_mul_of_nonneg_right cx hs.le
    constructor
    · exact (mul_nonneg (by positivity) hs.le).trans xlo
    · exact (xhi.trans_le (by nlinarith : (c:ℝ)*s+s ≤ (gridRows B top top:ℝ)*s)).trans_eq (fit top (le_refl top)).symm
  have endclear : phaseOf P P (a (top+1)) ∉ Collar (2/(B:ℝ)) := by
    intro hc
    apply safe
    left; right
    change (guardedEndpoint P bp top (x,y)).1 ∈ Ico 0 P ∧
      phaseOf P P (guardedEndpoint P bp top (x,y)) ∈ _
    rw [ends.1]; exact ⟨finX,hc⟩
  unfold guardedBlue
  rw [ends.1,ends.2]
  exact gap_terminal_opposite P _ _ _ ag endclear

end Bressan.Pairs
