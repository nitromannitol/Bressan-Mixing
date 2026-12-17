import TwoThirds.Sec4_ForwardImage
import TwoThirds.Sec4_Preservation

/-!
# Transport modulo the vertical period

Compression gives a pointwise map outside the reserves up to whole vertical
periods. That is enough to transport a periodic color profile on any invariant
domain off the reserves.
-/

noncomputable section

open Set MeasureTheory

namespace TwoThirds

open Superexponential (TwoTorus column stripes)

def Sec4_VerticalPeriodic (H : ℝ) (P : Set TwoTorus) : Prop :=
  ∀ (i : ℤ) (z : TwoTorus), up (i * H) z ∈ P ↔ z ∈ P

theorem Sec4_VerticalPeriodic.inter {H : ℝ} {P Q : Set TwoTorus}
    (hP : Sec4_VerticalPeriodic H P) (hQ : Sec4_VerticalPeriodic H Q) :
    Sec4_VerticalPeriodic H (P ∩ Q) := fun i z => and_congr (hP i z) (hQ i z)

theorem Sec4_VerticalPeriodic.union {H : ℝ} {P Q : Set TwoTorus}
    (hP : Sec4_VerticalPeriodic H P) (hQ : Sec4_VerticalPeriodic H Q) :
    Sec4_VerticalPeriodic H (P ∪ Q) := fun i z => or_congr (hP i z) (hQ i z)

theorem Sec4_VerticalPeriodic.compl {H : ℝ} {P : Set TwoTorus}
    (hP : Sec4_VerticalPeriodic H P) :
    Sec4_VerticalPeriodic H Pᶜ := fun i z => not_congr (hP i z)

theorem Sec4_VerticalPeriodic.diff {H : ℝ} {P Q : Set TwoTorus}
    (hP : Sec4_VerticalPeriodic H P) (hQ : Sec4_VerticalPeriodic H Q) :
    Sec4_VerticalPeriodic H (P \ Q) := hP.inter hQ.compl

theorem Sec4_VerticalPeriodic.iUnion {ι : Sort*} {H : ℝ} {P : ι → Set TwoTorus}
    (hP : ∀ u, Sec4_VerticalPeriodic H (P u)) :
    Sec4_VerticalPeriodic H (⋃ u, P u) := by
  intro i z
  simp only [mem_iUnion]
  exact exists_congr fun u => hP u i z

theorem Sec4_periodic_column (H a b : ℝ) : Sec4_VerticalPeriodic H (column a b) := fun _ _ => Iff.rfl

theorem Sec4_periodic_F {k J t : ℕ} (ht : t ≤ J + Par.Q k) :
    Sec4_VerticalPeriodic (Par.H k t) (Par.F k J) :=
  fun i z => Sec4_preserve_F (Sec4_H_shift_tau ht ⟨i, rfl⟩) z

theorem Sec4_periodic_recutChecker (k t : ℕ) (a : ℝ) (flip : Bool) :
    Sec4_VerticalPeriodic (Par.H k t)
      (Sec4_orient flip (checker (Par.H k t / 2) (Par.rho k t / 2) a)) := by
  intro i z
  rw [← Sec4_H_succ, ← Sec4_rho_succ]
  have hd : Sec4_Mul (Par.H k (t + 1)) (i * Par.H k t) := by
    refine ⟨2 * i, ?_⟩
    rw [Sec4_H_succ]
    push_cast
    ring
  exact Sec4_period_orient (Sec4_period_checker (α := a) hd) flip z

theorem Sec4_periodic_recutRows (k t : ℕ) (flip : Bool) :
    Sec4_VerticalPeriodic (Par.H k t) (Sec4_orient flip (stripes (Par.H k t / 2))) := by
  intro i z
  rw [← Sec4_H_succ]
  have hd : Sec4_Mul (Par.H k (t + 1)) (i * Par.H k t) := by
    refine ⟨2 * i, ?_⟩
    rw [Sec4_H_succ]
    push_cast
    ring
  exact Sec4_period_orient (Sec4_period_rows hd) flip z

theorem Sec4_periodic_prepared (k t : ℕ) :
    Sec4_VerticalPeriodic (Par.H k t) (stripes (Par.e k t)) := by
  intro i z
  have hH : Sec4_Mul (Par.e k t) (Par.H k t) :=
    ((Sec4_e_w k t).trans (Sec4_w_H k t)).trans ⟨2, by push_cast; ring⟩
  exact Sec4_preserve_e (hH.zmul i) z

theorem Sec4_periodic_rowsR (k t : ℕ) :
    Sec4_VerticalPeriodic (Par.H k t) (rowsR (Par.H k t)) := by
  intro i z
  let H := Par.H k t
  let N : ℕ := 2 ^ (t + k)
  have hN : (N : ℝ) * H = 1 := by
    dsimp [N, H]
    rw [Sec4_H_pow, Nat.cast_pow, Nat.cast_ofNat]
    field_simp
  have hH : H ≠ 0 := (Sec4_H_pos k t).ne'
  have h₁ : (up (i * H) z).2 = ((rep z.2 + i * H : ℝ) : UnitAddCircle) := by
    simp [up, coe_rep]
  have h₂ : rep (up (i * H) z).2 / H =
      rep z.2 / H + ((i - ⌊rep z.2 + i * H⌋ * N : ℤ) : ℝ) := by
    rw [h₁, rep_coe, Int.fract]
    push_cast
    field_simp
    linear_combination (⌊rep z.2 + i * H⌋ : ℝ) * hN
  change ((1 / 4 ≤ Int.fract (rep (up (i * H) z).2 / H) ∧
    Int.fract (rep (up (i * H) z).2 / H) < 3 / 4) ↔
    (1 / 4 ≤ Int.fract (rep z.2 / H) ∧ Int.fract (rep z.2 / H) < 3 / 4))
  rw [h₂, Int.fract_add_intCast]

theorem Sec4_agree_mod_period {H : ℝ} {ms : List Move} {g : TwoTorus → TwoTorus}
    {E A B X P Q : Set TwoTorus} (hv : ∀ μ ∈ ms, μ.Valid) (hE : MeasurableSet E)
    (hB : B ⊆ Eᶜ) (hBP : Sec4_VerticalPeriodic H B) (hQP : Sec4_VerticalPeriodic H Q)
    (he : ∀ᵐ z, z ∉ E → (∃ i : ℤ, compose ms z = up (i * H) (g z)) ∧ compose ms z ∉ E)
    (hmove : ∀ᵐ z, z ∉ E → g z ∈ B → z ∈ A ∧ (z ∈ P ↔ g z ∈ Q))
    (hX : AgreeOn X P A) : AgreeOn (compose ms '' X) Q B := by
  have hf := (compose_aeBij' ms hv).1
  have hsub : (Eᶜ : Set TwoTorus) ≤ᵐ[volume] (compose ms) ⁻¹' Eᶜ :=
    he.mono fun z hz he' => (hz he').2
  have hsame := ae_eq_of_ae_subset_of_measure_ge hsub
    (hf.measure_preimage hE.compl.nullMeasurableSet).le hE.compl.nullMeasurableSet (measure_ne_top _ _)
  apply Sec4_agree_forward hv
  filter_upwards [he, hsame, hmove, Edge_ae_of_agree hX] with z he hsame hmove hX hz
  have hz' : z ∈ Eᶜ := by
    change (z ∈ Eᶜ) = (compose ms z ∈ Eᶜ) at hsame
    rw [hsame]
    exact hB hz
  obtain ⟨⟨i, hh⟩, _⟩ := he hz'
  have hzB : g z ∈ B := (hBP i (g z)).mp (hh ▸ hz)
  obtain ⟨hA, hc⟩ := hmove hz' hzB
  rw [hh]
  exact (hX hA).trans (hc.trans (hQP i (g z)).symm)

/-- Preparing two reserves leaves every periodic pattern off their columns unchanged. -/
theorem Sec4_preserve_off_reserve_prep {x y s d H : ℝ} {ms : List Move}
    {X P E : Set TwoTorus} (hv : ∀ μ ∈ ms, μ.Valid) (hE : E ⊆
      (column x (x + s) ∪ column y (y + s))ᶜ)
    (hperiodE : Sec4_VerticalPeriodic H E) (hperiodP : Sec4_VerticalPeriodic H P)
    (hd : Sec4_Mul H d) (he : Sec4_Exterior x (y + s) d ms)
    (hr : AgreeOn (compose ms '' X) {z | up d z ∈ X}
      ((column x (x + s) ∪ column y (y + s))ᶜ ∩ {z | x + s < rep z.1}))
    (hX : AgreeOn X P E) : AgreeOn (compose ms '' X) P E := by
  obtain ⟨i, rfl⟩ := hd
  have hl := (image_outside (compose_aeBij' ms hv) he.1 he.2 X).1
  have hu := Edge_agree_up (i * H) (hperiodE i) hX
  rw [show {z | up (i * H) z ∈ P} = P from Set.ext (hperiodP i)] at hu
  have hsep : ∀ᵐ z : TwoTorus, z.1 ≠ (0 : UnitAddCircle) := by
    rw [ae_iff]
    exact measure_mono_null (fun z hz => Or.inl (by simpa only [mem_setOf_eq, not_not,
      mem_singleton_iff] using hz)) (volume_lines (finite_singleton _) finite_empty)
  apply Edge_agree_of_ae
  filter_upwards [Edge_ae_of_agree hl, Edge_ae_of_agree hr, Edge_ae_of_agree hu,
    Edge_ae_of_agree hX, hsep] with z hl hr hu hx hsep hz
  by_cases hzL : rep z.1 < x
  · have hz0 : 0 < rep z.1 := lt_of_le_of_ne (rep_mem z.1).1 (by
      intro he
      exact hsep (by rw [← coe_rep z.1, ← he]; rfl))
    exact (hl ⟨hz0, hzL⟩).trans (hx hz)
  · have hzR : x + s < rep z.1 := by
      by_contra! hh
      exact hE hz (Or.inl ⟨rep z.1, ⟨le_of_not_gt hzL, hh⟩, coe_rep _⟩)
    exact (hr ⟨hE hz, hzR⟩).trans (hu hz)

theorem Sec4_Exterior.preserve_off_column {x y d H : ℝ} {ms : List Move}
    {X P E : Set TwoTorus} (he : Sec4_Exterior x y d ms) (hv : ∀ μ ∈ ms, μ.Valid)
    (hE : E ⊆ (column x y)ᶜ) (hperiodE : Sec4_VerticalPeriodic H E)
    (hperiodP : Sec4_VerticalPeriodic H P) (hd : Sec4_Mul H d)
    (hX : AgreeOn X P E) : AgreeOn (compose ms '' X) P E := by
  let s := y - x
  have hs : x + s = y := by dsimp [s]; ring
  have hE' : E ⊆ (column x (x + s) ∪ column x (x + s))ᶜ := by simpa only [hs, union_self] using hE
  have he' : Sec4_Exterior x (x + s) d ms := by rwa [hs]
  have hr : AgreeOn (compose ms '' X) {z | up d z ∈ X}
      ((column x (x + s) ∪ column x (x + s))ᶜ ∩ {z | x + s < rep z.1}) := by
    rw [hs]
    exact Edge_agree_mono (image_outside (compose_aeBij' ms hv) he.1 he.2 X).2 inter_subset_right
  exact Sec4_preserve_off_reserve_prep hv hE' hperiodE hperiodP hd he' hr hX

end TwoThirds
