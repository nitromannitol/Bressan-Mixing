import Bressan.PairsWord
import Bressan.PairsArea
import Bressan.Pairs

/-! Exceptional sets observed on the concrete chronological word. At a
fixed scale each column is sampled at its own opening. All costs below
are for the original first-particle law, before discarding any particle.
Physical area is in the paper's cursor units, so the total area is P². -/
noncomputable section
namespace Bressan.Pairs
open Set MeasureTheory Bressan.Schedule
variable (P : ℝ) [hP : Fact (0 < P)]

def squareSite (s : ℝ) (hs : 0 < s) (c k : ℕ) : RowCell :=
  ⟨c*s,s,s,k,hs.le,hs⟩

/-- Rectangles are enumerated over the entire period, even when only a
smaller strip is targeted by the schedule. -/
def gridInspection (s : ℝ) (hs : 0 < s) (w : ℝ)
    (pos : ℕ → ℝ × AddCircle P → ℝ × ℝ) : Set (ℝ × AddCircle P) :=
  ⋃ c ∈ Finset.range (rowCount P s), ⋃ k ∈ Finset.range (rowCount P s),
    pos c ⁻¹' ((squareSite s hs c k).region ∩ (squareSite s hs c k).phase ⁻¹' Collar w)

theorem gridInspection_bound (s : ℝ) (hs : 0 < s) (w : ℝ) (hw : 0 ≤ w)
    (pos : ℕ → ℝ × AddCircle P → ℝ × ℝ) (μ : Measure (ℝ × AddCircle P))
    (hm : ∀ c, AEMeasurable (pos c) μ) (hd : ∀ c, μ.map (pos c) ≤ volume) :
    μ (gridInspection P s hs w pos) ≤ ENNReal.ofReal (P*P) * ENNReal.ofReal (4*w) := by
  classical
  let N := rowCount P s
  let site c k := pos c ⁻¹' ((squareSite s hs c k).region ∩ (squareSite s hs c k).phase ⁻¹' Collar w)
  have single (c k : ℕ) : μ (site c k) ≤ ENNReal.ofReal (s*s) * ENNReal.ofReal (4*w) := by
    let C := squareSite s hs c k
    have hmeas : MeasurableSet (C.region ∩ C.phase ⁻¹' Collar w) := by
      apply MeasurableSet.inter (measurableSet_Ico.prod measurableSet_Ico)
      apply (measurableSet_collar w).preimage
      unfold RowCell.phase
      fun_prop
    change μ (pos c ⁻¹' (C.region ∩ C.phase ⁻¹' Collar w)) ≤ _
    rw [← Measure.map_apply_of_aemeasurable (hm c) hmeas]
    calc
      _ ≤ volume _ := hd c _
      _ ≤ _ := C.phase_measure_le _
      _ ≤ _ := by
        change ENNReal.ofReal (s*s)*volume (Collar w) ≤ _
        gcongr; exact volume_collar_le hw
  have fit := rowCount_fit P hs
  have size : ((N:ℝ)*s)*((N:ℝ)*s) ≤ P*P := mul_self_le_mul_self (by positivity) fit
  have budget : (N:ENNReal) * ((N:ENNReal) * ENNReal.ofReal (s*s)) ≤ ENNReal.ofReal (P*P) := by
    have eq : (N:ENNReal) = ENNReal.ofReal (N:ℝ) := by simp
    rw [eq, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = ((N:ℝ)*s)*((N:ℝ)*s) := by ring
      _ ≤ _ := size
  change μ (⋃ c ∈ Finset.range N, ⋃ k ∈ Finset.range N, site c k) ≤ _
  calc
    _ ≤ _ := measure_biUnion_finset_le _ _
    _ ≤ ∑ _c ∈ Finset.range N, ∑ _k ∈ Finset.range N,
        ENNReal.ofReal (s*s) * ENNReal.ofReal (4*w) := by
      refine Finset.sum_le_sum fun c _ => ?_
      exact (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum (fun k _ => single c k))
    _ = ((N:ENNReal) * ((N:ENNReal) * ENNReal.ofReal (s*s))) * ENNReal.ofReal (4*w) := by
      simp [nsmul_eq_mul,mul_assoc]
    _ ≤ _ := by gcongr

def beforeOpening (B : ℤ) (top i c : ℕ) : List Ticket :=
  (Ticket.diary B top).takeWhile (fun t => decide (t ≠ Ticket.opening i ((c:ℤ)+1)))

def inspectedPrefix {B : ℤ} (bp : 0 < B) (top i c : ℕ) :
    ℝ × AddCircle P → ℝ × ℝ :=
  liftCyl P ∘ Ticket.execute bp (actualRotations P bp) ((2*(B:ℝ):ℝ):AddCircle P)
    top (Ticket.columns B top) (beforeOpening B top i c)

theorem physicalWidth_pos {B : ℤ} (bp : 0 < B) (i : ℕ) : 0 < physicalColumnWidth B i := by
  dsimp [physicalColumnWidth]
  exact_mod_cast mul_pos (by norm_num : (0:ℤ)<4) (radius_pos bp i)

def observedLoss {B : ℤ} (bp : 0 < B) (top i : ℕ) : Set (ℝ × AddCircle P) :=
  gridInspection P _ (physicalWidth_pos bp i) (2/(B:ℝ)) (inspectedPrefix P bp top i)

/-- Absolute mass lost at any physical opening scale, inspecting the
concrete prefix from the simplified calendar. No marginal hypothesis is
needed beyond μ ≤ cylinder volume at the initial time. -/
theorem observedLoss_bound {B : ℤ} (bp : 0 < B) (top i : ℕ)
    (μ : Measure (ℝ × AddCircle P)) (hμ : μ ≤ volume) :
    μ (observedLoss P bp top i) ≤ ENNReal.ofReal (P*P) * ENNReal.ofReal (8/(B:ℝ)) := by
  have br : 0 < (B:ℝ) := by exact_mod_cast bp
  have four : 4 * (2/(B:ℝ)) = 8/(B:ℝ) := by ring
  rw [← four]
  apply gridInspection_bound
  · positivity
  · intro c
    exact ((liftCyl_preserving P).measurable.comp (actual_word_preserving P bp _ _ _ _).measurable).aemeasurable
  · intro c
    exact prefix_plane_marginal P bp _ _ _ _ μ hμ

theorem all_observed_losses_bound {B : ℤ} (bp : 0 < B) (top : ℕ)
    (μ : Measure (ℝ × AddCircle P)) (hμ : μ ≤ volume) :
    μ (⋃ i ∈ Finset.range (top+1), observedLoss P bp top i) ≤
      (top+1:ℕ) * (ENNReal.ofReal (P*P) * ENNReal.ofReal (8/(B:ℝ))) := by
  calc
    _ ≤ _ := measure_biUnion_finset_le _ _
    _ ≤ ∑ _i ∈ Finset.range (top+1), (ENNReal.ofReal (P*P) * ENNReal.ofReal (8/(B:ℝ))) :=
      Finset.sum_le_sum (fun i _ => observedLoss_bound P bp top i μ hμ)
    _ = _ := by simp [nsmul_eq_mul]


/-- Grid boundaries contribute zero even under a history depending on the
chosen event. This includes the upper endpoint of the vertical representative. -/
theorem boundary_lines_null {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : α → ℝ × ℝ) (hm : AEMeasurable f μ) (hd : μ.map f ≤ volume) (x y : ℝ) :
    μ {a | (f a).1 = x ∨ (f a).2 = y} = 0 := by
  let V : Set (ℝ × ℝ) := {x} ×ˢ Set.univ
  let H : Set (ℝ × ℝ) := Set.univ ×ˢ {y}
  have hV : MeasurableSet V := (measurableSet_singleton x).prod .univ
  have hH : MeasurableSet H := MeasurableSet.univ.prod (measurableSet_singleton y)
  have vV : volume V = 0 := by
    change (volume.prod volume) ({x} ×ˢ Set.univ) = 0
    simp [Measure.prod_prod]
  have vH : volume H = 0 := by
    change (volume.prod volume) (Set.univ ×ˢ {y}) = 0
    simp [Measure.prod_prod]
  have eq : {a | (f a).1 = x ∨ (f a).2 = y} = f ⁻¹' (V ∪ H) := by
    ext a; simp [V,H]
  rw [eq, ← Measure.map_apply_of_aemeasurable hm (hV.union hH)]
  apply le_zero_iff.mp
  calc
    _ ≤ _ := hd _
    _ ≤ _ := measure_union_le V H
    _ = _ := by rw [vV,vH,add_zero]

def terminalPoint {B : ℤ} (bp : 0 < B) (top : ℕ) :
    ℝ × AddCircle P → ℝ × ℝ := liftCyl P ∘ guardedEndpoint P bp top

def terminalCollar {B : ℤ} (bp : 0 < B) (top : ℕ) : Set (ℝ × AddCircle P) :=
  {a | let z := terminalPoint P bp top a
       z.1 ∈ Ico 0 P ∧ Int.fract (z.2/P) ∈ Collar (2/(B:ℝ))}

theorem terminalCollar_bound {B : ℤ} (bp : 0 < B) (top : ℕ)
    (μ : Measure (ℝ × AddCircle P)) (hμ : μ ≤ volume) :
    μ (terminalCollar P bp top) ≤ ENNReal.ofReal (P*P)*ENNReal.ofReal (8/(B:ℝ)) := by
  let f := terminalPoint P bp top
  let C : RowCell := ⟨0,P,P,0,hP.out.le,hP.out⟩
  have br : 0 < (B:ℝ) := by exact_mod_cast bp
  have hm : Measurable f := (liftCyl_preserving P).measurable.comp
    (guardedEndpoint_preserving P bp top).measurable
  have hd : μ.map f ≤ volume := prefix_plane_marginal P bp _ _ _ _ μ hμ
  have own (a) : (f a).2 ∈ Ioc 0 P := by
    have := (AddCircle.equivIoc P 0 (guardedEndpoint P bp top a).2).property
    exact ⟨this.1, this.2.trans_eq (zero_add P)⟩
  let S := C.region ∩ C.phase ⁻¹' Collar (2/(B:ℝ))
  have sM : MeasurableSet S := by
    apply MeasurableSet.inter (measurableSet_Ico.prod measurableSet_Ico)
    apply (measurableSet_collar _).preimage
    unfold RowCell.phase; fun_prop
  have cover : terminalCollar P bp top ⊆ f ⁻¹' S ∪ {a | (f a).1 = 0 ∨ (f a).2 = P} := by
    rintro a ⟨hx,hf⟩
    by_cases stop : (f a).2 = P
    · exact Or.inr (Or.inr stop)
    · left
      refine ⟨?_,hf⟩
      simpa [C,RowCell.region] using
        (show (f a).1 ∈ Ico 0 P ∧ (f a).2 ∈ Ico 0 P from ⟨hx,(own a).1.le,lt_of_le_of_ne (own a).2 stop⟩)
  have bd := boundary_lines_null μ f hm.aemeasurable hd 0 P
  calc
    _ ≤ _ := measure_mono cover
    _ ≤ _ := measure_union_le _ _
    _ = μ (f ⁻¹' S) := by rw [bd,add_zero]
    _ = μ.map f S := (Measure.map_apply_of_aemeasurable hm.aemeasurable sM).symm
    _ ≤ _ := hd _
    _ ≤ _ := C.phase_measure_le _
    _ ≤ _ := by
      change ENNReal.ofReal (P*P)*volume (Collar (2/(B:ℝ))) ≤ _
      rw [← show 4*(2/(B:ℝ))=8/(B:ℝ) by ring]
      gcongr; exact volume_collar_le (by positivity)

theorem all_observed_and_terminal_bound {B : ℤ} (bp : 0 < B) (top : ℕ)
    (μ : Measure (ℝ × AddCircle P)) (hμ : μ ≤ volume) :
    μ ((⋃ i ∈ Finset.range (top+1), observedLoss P bp top i) ∪ terminalCollar P bp top) ≤
      (top+2:ℕ) * (ENNReal.ofReal (P*P) * ENNReal.ofReal (8/(B:ℝ))) := by
  calc
    _ ≤ _ := measure_union_le _ _
    _ ≤ _ := add_le_add (all_observed_losses_bound P bp top μ hμ) (terminalCollar_bound P bp top μ hμ)
    _ = _ := by push_cast; ring

end Bressan.Pairs
