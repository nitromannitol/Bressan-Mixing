import Bressan.RepairDescent
import Bressan.RepairWord

/-! # A costed local repair attaining the periodic terminal disk condition -/
noncomputable section
namespace Bressan.Repair
open MeasureTheory Set
open scoped ENNReal symmDiff

/-- Samples one repaired leaf containing the chosen point, with both of its
measured colors and its exact physical side. This works at cell boundaries. -/
theorem leaf_at_center (C : Set ProductPlane) (hC : MeasurableSet C) (s : SquareCell)
    (n : ℕ) {p : ProductPlane} (hp : p ∈ s.region)
    (leaves : allLeaves (fun x => 1/8 ≤ x ∧ x ≤ 7/8) (fractions C n s)) :
    ∃ q : SquareCell, q.side=s.side/2^n ∧ p ∈ q.region ∧ q.region ⊆ s.region ∧
      q.side^2/8 ≤ volume.real (C ∩ q.region) ∧ q.side^2/8 ≤ volume.real (Cᶜ ∩ q.region) := by
  induction n generalizing s with
  | zero =>
    refine ⟨s,by simp,hp,Subset.rfl,?_,?_⟩
    · change 1/8 ≤ volume.real (C ∩ s.region)/s.side^2 ∧ _ at leaves
      linarith [(le_div_iff₀ (sq_pos_of_pos s.pos)).mp leaves.1]
    · change _ ∧ volume.real (C ∩ s.region)/s.side^2 ≤ 7/8 at leaves
      have ht := (div_le_iff₀ (sq_pos_of_pos s.pos)).mp leaves.2
      have hu := measureReal_inter_add_sdiff (μ := volume) (s := s.region) hC s.finite_area
      rw [inter_comm s.region C,sdiff_eq,inter_comm s.region Cᶜ,s.area] at hu
      linarith
  | succ n ih =>
    have h := s.children_cover.symm ▸ hp
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    obtain ⟨q,hs,hq,sub,blue,white⟩ := ih (s.child i) hi (leaves i)
    refine ⟨q,?_,hq,sub.trans (s.child_subset i),blue,white⟩
    rw [hs]
    change (s.side/2)/2^n = s.side/2^(n+1)
    ring

private theorem disk_contains_leaf {q : SquareCell} {p : Torus}
    (hc : representative p ∈ q.region) : representative ⁻¹' q.region ⊆ flatDisk p (2*q.side) := by
  intro z hz
  have wrapped (a b : ℝ) : dist (a : UnitAddCircle) (b : UnitAddCircle) ≤ |a-b| := by
    rw [dist_eq_norm, ← QuotientAddGroup.mk_sub]
    exact QuotientAddGroup.norm_mk_le_norm
  have small (u v a : ℝ) (hu : u ∈ Ioc a (a+q.side)) (hv : v ∈ Ioc a (a+q.side)) :
      |u-v| ≤ q.side := abs_le.mpr ⟨by linarith [hu.1,hv.2], by linarith [hu.2,hv.1]⟩
  have dx := (wrapped (representative z).1 (representative p).1).trans (small _ _ _ hz.1 hc.1)
  have dy := (wrapped (representative z).2 (representative p).2).trans (small _ _ _ hz.2 hc.2)
  change dist (wrap (representative z)).1 (wrap (representative p)).1 ≤ _ at dx
  change dist (wrap (representative z)).2 (wrap (representative p)).2 ≤ _ at dy
  rw [wrap_representative,wrap_representative] at dx dy
  change Real.sqrt (dist z.1 p.1^2 + dist z.2 p.2^2) < 2*q.side
  apply (Real.sqrt_lt' (by linarith [q.pos])).2
  nlinarith [sq_le_sq' (by linarith [q.pos, (dist_nonneg : 0 ≤ dist z.1 p.1)]) dx,
    sq_le_sq' (by linarith [q.pos, (dist_nonneg : 0 ≤ dist z.2 p.2)]) dy, sq_pos_of_pos q.pos]

/-- Each letter descends to a Haar-area-preserving bijection of the unit torus. -/
def quotientWord : (W : List Stroke) → staysIn W unitRoot.region → List (Torus ≃ᵐ Torus)
  | [],_ => []
  | u::us,hw => descend u.map (fun x hx => u.fixes x (fun h => hx (hw u (by simp) h))) ::
      quotientWord us (fun v hv => hw v (by simp [hv]))

def torusRun : List (Torus ≃ᵐ Torus) → (Torus ≃ᵐ Torus)
  | [] => MeasurableEquiv.refl _
  | e::es => e.trans (torusRun es)

theorem quotientWord_runs (W : List Stroke) (hw : staysIn W unitRoot.region) :
    torusRun (quotientWord W hw) = descend (run W) (run_fixes hw) := by
  induction W with
  | nil => ext1; funext p; exact (wrap_representative p).symm
  | cons u us ih =>
    have hu : fixesOff u.map unitRoot.region := fun p hx => u.fixes p (fun h => hx (hw u (by simp) h))
    have hs : staysIn us unitRoot.region := fun v hv => hw v (by simp [hv])
    ext1; funext x
    change torusRun (quotientWord us hs) (wrap (u.map (representative x))) = _
    rw [ih hs]
    change wrap (run us (representative (wrap (u.map (representative x))))) = _
    have inside : u.map (representative x) ∈ unitRoot.region := by
      change representative x ∈ u.map ⁻¹' unitRoot.region
      rw [preimage_box hu]
      exact representative_mem x
    rw [representative_wrap inside]
    rfl

/-- If the ideal color on the torus has a sparse bad-leaf tree, a single
finite word attains the stated budget and guarantees the lift's every-disk
condition even after an arbitrary sufficiently small terminal color error. -/
theorem torus_sparse_word (C : Set Torus) (hC : MeasurableSet C) (n : ℕ)
    (hn : 2*(1/(2:ℝ)^n) ≤ 1/2)
    (hb : bad (fractions (wrap ⁻¹' C) n unitRoot) ≤ 1/2) :
    ∃ (W : List Stroke) (hw : staysIn W unitRoot.region),
      price W ≤ 24*n*bad (fractions (wrap ⁻¹' C) n unitRoot) ∧
      ∀ (A : Set Torus), MeasurableSet A →
        volume.real ((torusRun (quotientWord W hw) '' C) ∆ A) ≤ (1/(2:ℝ)^n)^2/32 →
        mixed (project ⁻¹' A) fraction (2*(1/(2:ℝ)^n)) := by
  let h := 1/(2:ℝ)^n
  have hp : 0 < h := by positivity
  let E := wrap ⁻¹' C
  have hE : MeasurableSet E := wrap_preserving.measurable hC
  obtain ⟨W,priceW,hw,leaves⟩ := sparse_word E hE n unitRoot hb
  refine ⟨W,hw,by simpa [unitRoot] using priceW,?_⟩
  let e := run W
  have he : MeasurePreserving e volume volume := run_preserving W
  have fixW : fixesOff e unitRoot.region := run_fixes hw
  let g := descend e fixW
  let I := g '' C
  intro A hA err p
  rw [quotientWord_runs] at err
  change volume.real (I ∆ A) ≤ h^2/32 at err
  let z := project p
  let D := flatDisk z (2*h)
  obtain ⟨q,side,center,sub,blue,white⟩ := leaf_at_center (e '' E)
    (e.measurableSet_image.mpr hE) unitRoot n (representative_mem z) leaves
  change q.side = h at side
  have inc : representative ⁻¹' q.region ⊆ D := by simpa [D,← side] using disk_contains_leaf center
  have sides (F : Set Torus) (hf : MeasurableSet F) :
      volume.real ((g '' F) ∩ representative ⁻¹' q.region) =
        volume.real ((e '' (wrap ⁻¹' F)) ∩ q.region) :=
    congrArg ENNReal.toReal (descend_color_area he fixW F _ q.region_measurable sub hf)
  have hblue : h^2/8 ≤ volume.real (I ∩ representative ⁻¹' q.region) := by
    rw [sides C hC,← side]; exact blue
  have hwhite : h^2/8 ≤ volume.real (Iᶜ ∩ representative ⁻¹' q.region) := by
    change _ ≤ volume.real ((g '' C)ᶜ ∩ _)
    have gcomp : g '' Cᶜ = (g '' C)ᶜ := g.toEquiv.image_compl _
    have ecomp : e '' (wrap ⁻¹' C)ᶜ = (e '' (wrap ⁻¹' C))ᶜ := e.toEquiv.image_compl _
    rw [← gcomp,sides Cᶜ hC.compl,preimage_compl,ecomp,← side]
    exact white
  have target (F G : Set Torus) (hm : h^2/8 ≤ volume.real (F ∩ representative ⁻¹' q.region))
      (hed : volume.real (F ∆ G) ≤ h^2/32) :
      h^2/16 ≤ volume.real (D ∩ G) := by
    rw [inter_comm] at hm
    have h := local_color_loss volume F G (representative ⁻¹' q.region)
    have mono : volume.real (representative ⁻¹' q.region ∩ G) ≤ volume.real (D ∩ G) :=
      measureReal_mono (inter_subset_inter inc Subset.rfl)
    nlinarith [sq_nonneg (1/(2:ℝ)^n)]
  have x₁ := target I A hblue err
  have x₂ := target Iᶜ Aᶜ hwhite (by simpa using err)
  have v₁ := congrArg ENNReal.toReal (lift_disk_measure A hA p hn)
  have v₂ := congrArg ENNReal.toReal (lift_disk_measure Aᶜ hA.compl p hn)
  have cell : fraction * volume.real (Metric.ball p (2*h)) = h^2/16 := by
    unfold fraction Measure.real
    rw [EuclideanSpace.volume_ball_fin_two,ENNReal.toReal_mul,ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal Real.pi_nonneg]
    field_simp [Real.pi_ne_zero]; ring
  change fraction * volume.real (Metric.ball p (2*h)) ≤ _ ∧
    fraction * volume.real (Metric.ball p (2*h)) ≤ _
  rw [cell]
  exact ⟨x₁.trans_eq v₁.symm,x₂.trans_eq v₂.symm⟩

end Bressan.Repair
