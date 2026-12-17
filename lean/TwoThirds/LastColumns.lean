import TwoThirds.SlideAeBijProof
import TwoThirds.Refine
import TwoThirds.CostArith

/-!
# Joining adjacent columns in the last steps of Section 3

We work with closed columns. Each endpoint line has zero measure, including the
shared representative of 0 and 1 on the torus. All exterior map equalities are
pointwise. The input set need not be measurable.
-/

noncomputable section
open Set MeasureTheory
open scoped symmDiff
namespace TwoThirds.Last

open Superexponential (TwoTorus stripes column)

variable {a b c d : ℝ} {X Y F E : Set TwoTorus}

theorem ae_iff_agree : (∀ᵐ z, z ∈ E → (z ∈ X ↔ z ∈ Y)) ↔ AgreeOn X Y E := by
  rw [ae_iff, AgreeOn]
  have he : {z | ¬ (z ∈ E → (z ∈ X ↔ z ∈ Y))} = (X ∆ Y) ∩ E := by
    ext z
    rw [mem_setOf, mem_inter_iff, mem_symmDiff]
    tauto
  rw [he]

theorem interior (ha : 0 ≤ a) (hb : b ≤ 1) :
    ∀ᵐ z : TwoTorus, z ∈ column a b → a < rep z.1 ∧ rep z.1 < b := by
  rw [ae_iff]
  refine measure_mono_null ?_ (volume_lines (F := {(a : UnitAddCircle), (b : UnitAddCircle)})
    (G := ∅) ((finite_singleton _).insert _) finite_empty)
  intro z hz
  simp only [mem_setOf_eq, not_forall] at hz
  obtain ⟨⟨u, ⟨h₁, h₂⟩, hu⟩, h⟩ := hz
  left
  change z.1 ∈ ({(a : UnitAddCircle), (b : UnitAddCircle)} : Set UnitAddCircle)
  rw [← hu] at h ⊢
  rcases h₁.eq_or_lt with rfl | h₁
  · exact mem_insert _ _
  rcases h₂.eq_or_lt with rfl | h₂
  · exact mem_insert_of_mem _ (mem_singleton _)
  rw [rep_coe_of_mem ⟨by linarith, by linarith⟩] at h
  exact absurd ⟨h₁, h₂⟩ h

theorem inside {z : TwoTorus} (ha : a ≤ rep z.1) (hb : rep z.1 ≤ b) :
    z ∈ column a b := ⟨rep z.1, ⟨ha, hb⟩, coe_rep z.1⟩

theorem outside (ha : 0 ≤ a) (hb : b ≤ 1) {z : TwoTorus}
    (h : (0 < rep z.1 ∧ rep z.1 < a) ∨ b < rep z.1) : z ∉ column a b := by
  rintro ⟨u, ⟨h₁,h₂⟩, hu⟩
  rw [← hu] at h
  by_cases h' : u < 1
  · rw [rep_coe_of_mem ⟨ha.trans h₁,h'⟩] at h
    rcases h with h | h <;> linarith
  rw [show u = 1 by linarith, rep_coe, Int.fract_one] at h
  rcases h with h | h <;> linarith

theorem transport {f : TwoTorus → TwoTorus} (hf : AeBij f)
    (hfix : ∀ z ∉ E, f z = z) (h : AgreeOn X Y E) :
    AgreeOn (f '' X) (f '' Y) E := by
  refine measure_mono_null ?_ (hf.2 _ h)
  rintro z ⟨hz,hzE⟩
  obtain ⟨w,hw,rfl⟩ := image_symmDiff_subset f X Y hz
  have hwE : w ∈ E := by
    by_contra h'
    rw [hfix w h'] at hzE
    exact h' hzE
  exact ⟨w,⟨hw,hwE⟩,rfl⟩

theorem image_append (ms ns : List Move) (X : Set TwoTorus) :
    compose (ms ++ ns) '' X = compose ns '' (compose ms '' X) := by
  rw [← Set.image_comp]
  exact congrArg (fun f => f '' X) (funext (compose_append ms ns))

theorem exterior {ms : List Move} (hv : ∀ μ ∈ ms, μ.Valid)
    (hfix : ∀ z ∉ column a b, compose ms z = z) (ha : 0 ≤ a) (hb : b ≤ 1)
    (hc : 0 ≤ c) (hd : d ≤ 1) (h : d ≤ a ∨ b ≤ c) :
    AgreeOn (compose ms '' X) X (column c d) := by
  have hf := compose_aeBij' ms hv
  obtain ⟨hl,hr⟩ := image_outside (x := a) (y := b) (d := 0) hf
    (fun z h₁ h₂ => hfix z (outside ha hb (.inl ⟨h₁,h₂⟩)))
    (fun z h₁ => by rw [hfix z (outside ha hb (.inr h₁))]; simp [down]) X
  rw [show {z | up 0 z ∈ X} = X by ext z; simp [up]] at hr
  apply ae_iff_agree.mp
  filter_upwards [interior hc hd, ae_iff_agree.mpr hl, ae_iff_agree.mpr hr] with z hz hL hR hz'
  obtain ⟨h₁,h₂⟩ := hz hz'
  rcases h with h | h
  · exact hL ⟨hc.trans_lt h₁,h₂.trans_le h⟩
  · exact hR (h.trans_lt h₁)

/-- A local completion with a given budget. -/
def Done (X F : Set TwoTorus) (a b budget : ℝ) : Prop :=
  ∃ ms : List Move, (∀ μ ∈ ms, μ.Valid) ∧ totalCost ms ≤ budget ∧
    (∀ z ∉ column a b, compose ms z = z) ∧ AgreeOn (compose ms '' X) F (column a b)

theorem Done.id (h : AgreeOn X F (column a b)) : Done X F a b 0 :=
  ⟨[], by simp, le_rfl, fun _ _ => rfl, by rw [show compose [] = _root_.id from rfl, image_id]; exact h⟩

theorem Done.join {p q : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ 1)
    (hl : Done X F a b p) (hr : Done X F b c q) : Done X F a c (p + q) := by
  obtain ⟨ms,vm,cm,fm,am⟩ := hl
  obtain ⟨ns,vn,cn,fn',an⟩ := hr
  have hb := ha.trans hab
  have hb' := hbc.trans hc
  refine ⟨ms ++ ns, fun μ h => (List.mem_append.mp h).elim (vm μ) (vn μ),
    by rw [totalCost_append]; exact add_le_add cm cn, ?_, ?_⟩
  · intro z hz
    have h₁ : z ∉ column a b := fun ⟨u,hu,e⟩ => hz ⟨u,⟨hu.1,hu.2.trans hbc⟩,e⟩
    have h₂ : z ∉ column b c := fun ⟨u,hu,e⟩ => hz ⟨u,⟨hab.trans hu.1,hu.2⟩,e⟩
    rw [compose_append, fm z h₁, fn' z h₂]
  rw [image_append]
  have h₁ := agree_trans (exterior vn fn' hb hc ha hb' (.inl le_rfl)) am
  have h₂ := agree_trans (transport (compose_aeBij' ns vn) fn'
    (exterior vm fm ha hb' hb hc (.inr le_rfl))) an
  apply ae_iff_agree.mp
  filter_upwards [ae_iff_agree.mpr h₁, ae_iff_agree.mpr h₂] with z l r hz
  obtain ⟨u,hu,e⟩ := hz
  rcases le_total u b with h | h
  · exact l ⟨u,⟨hu.1,h⟩,e⟩
  · exact r ⟨u,⟨h,hu.2⟩,e⟩

/-- Normalize one of the two colors with at most one shift. -/
theorem normalize {H : ℝ} {M : ℕ} (hH : H * M = 1) (hp : 0 < H)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (h : AgreeOn X (stripes H) (column a b) ∨ AgreeOn X (stripes H)ᶜ (column a b)) :
    Done X (stripes H) a b H := by
  rcases h with h | h
  · exact ⟨[], by simp, hp.le, fun _ _ => rfl, by rw [show compose [] = id from rfl, image_id]; exact h⟩
  let μ := Move.shift a b (H / 2)
  have hv : μ.Valid := ⟨hab, by linarith⟩
  have hf : ∀ z ∉ column a b, compose [μ] z = z := by
    intro z hz
    simp [μ, compose_cons, compose_nil, Move.map, hz]
  refine ⟨[μ], by simpa using hv, ?_, hf, agree_trans (transport (compose_aeBij' [μ]
    (by simpa using hv)) hf h) ?_⟩
  · rw [totalCost_cons, totalCost_nil, add_zero]
    change 2 * |H / 2| ≤ H
    rw [abs_of_pos (by positivity)]
    linarith
  apply ae_iff_agree.mp
  refine Filter.Eventually.of_forall fun z hz => ?_
  rw [Set.mem_image]
  constructor
  · rintro ⟨w,hw,rfl⟩
    by_cases hw' : w ∈ column a b
    · simp only [μ, compose_cons, compose_nil, Move.map, if_pos hw']
      by_contra hn
      apply hw
      rw [← up_down (H / 2) w]
      exact (up_mem_stripes hH _).mpr hn
    · rw [hf _ hw'] at hz
      exact absurd hz hw'
  · intro hz'
    refine ⟨up (H / 2) z, fun h' => (up_mem_stripes hH z).mp h' hz', ?_⟩
    have hu : up (H / 2) z ∈ column a b := hz
    simp only [μ, compose_cons, compose_nil, Move.map, if_pos hu, down_up]

theorem rows {H V : ℝ} {M n : ℕ} (hM : 1 ≤ M) (hn : 1 ≤ n)
    (hH : H = 1 / (M : ℝ)) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hw : H ≤ V * (b - a))
    (h : AgreeOn X (stripes H) (column a b) ∨ AgreeOn X (stripes H)ᶜ (column a b)) :
    Done X (stripes (H / 2 ^ n)) a b ((13 * V + 12 * n) * (b - a)) := by
  have hM' : 0 < (M : ℝ) := by exact_mod_cast hM
  have hp : 0 < H := hH.symm ▸ one_div_pos.mpr hM'
  have hHM : H * M = 1 := by rw [hH, one_div, inv_mul_cancel₀ hM'.ne']
  obtain ⟨ms,vm,cm,fm,am⟩ := normalize hHM hp ha hab.le hb h
  obtain ⟨ns,vn,cn,fn',an⟩ := lemma_2_3 a (b-a) M n ha (by linarith) (by linarith) hM hn
  rw [← hH] at cn an
  rw [show a + (b-a) = b by ring] at fn' an
  have vn' : ∀ μ ∈ ns, μ.Valid := fun μ hμ => (vn μ hμ).2
  refine ⟨ms ++ ns, fun μ hμ => (List.mem_append.mp hμ).elim (vm μ) (vn' μ),
    by rw [totalCost_append]; linarith, fun z hz => ?_, ?_⟩
  · rw [compose_append, fm z hz, fn' z hz]
  rw [image_append]
  exact agree_trans (transport (compose_aeBij' ns vn') fn' am) an

end TwoThirds.Last
