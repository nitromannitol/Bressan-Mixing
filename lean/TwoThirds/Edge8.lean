import TwoThirds.Edge7

/-! # Lemma 3.1, Step 3: the invariant of tex 296 and the errors of tex 296-298. -/

noncomputable section

open Set MeasureTheory
open scoped symmDiff

namespace TwoThirds

open Superexponential (TwoTorus stripes column)

/-- The invariant of tex 296: on `E`, the set contains exactly one of `z` and `z + (0, s)`
(up to a null set). -/
def Edge_HalfInv (s : ℝ) (X E : Set TwoTorus) : Prop := AgreeOn X {z | up s z ∉ X} E

theorem Edge_up_up (a b : ℝ) (z : TwoTorus) : up a (up b z) = up b (up a z) := by
  show (z.1, z.2 + (b : UnitAddCircle) + (a : UnitAddCircle)) =
    (z.1, z.2 + (a : UnitAddCircle) + (b : UnitAddCircle))
  rw [add_right_comm]

theorem Edge_agree_symm {X Y E : Set TwoTorus} (h : AgreeOn X Y E) : AgreeOn Y X E := by
  unfold AgreeOn at *; rwa [symmDiff_comm]

theorem Edge_agree_compl {X Y E : Set TwoTorus} (h : AgreeOn X Y E) : AgreeOn Xᶜ Yᶜ E := by
  unfold AgreeOn at *; rwa [compl_symmDiff_compl]

theorem Edge_agree_symmDiff {A A' B B' E : Set TwoTorus} (h1 : AgreeOn A A' E)
    (h2 : AgreeOn B B' E) : AgreeOn (A ∆ B) (A' ∆ B') E :=
  measure_mono_null (fun z hz => by
    simp only [mem_symmDiff, mem_inter_iff, mem_union] at hz ⊢; tauto) (measure_union_null h1 h2)

/-- The invariant passes to a set that agrees with `Y` on `E`, for `E` invariant under `up s`. -/
theorem Edge_HalfInv_congr {s : ℝ} {X Y E : Set TwoTorus} (hE : ∀ z, up s z ∈ E ↔ z ∈ E)
    (h : AgreeOn X Y E) (hY : Edge_HalfInv s Y E) : Edge_HalfInv s X E := by
  have h3 : AgreeOn {z | up s z ∉ Y} {z | up s z ∉ X} E :=
    Edge_agree_compl (Edge_agree_symm (Edge_agree_up s hE h))
  exact Edge_agree_trans h (Edge_agree_trans hY h3)

/-- The invariant passes to the set moved down by `t` (the part right of a finish, tex 261). -/
theorem Edge_HalfInv_up {s t : ℝ} {Y E : Set TwoTorus} (hE : ∀ z, up t z ∈ E ↔ z ∈ E)
    (hY : Edge_HalfInv s Y E) : Edge_HalfInv s {z | up t z ∈ Y} E := by
  have h := Edge_agree_up t hE hY
  have e : {z | up t z ∈ {w | up s w ∉ Y}} = {z | up s z ∉ {w | up t w ∈ Y}} := by
    ext z; simp only [mem_setOf_eq]; rw [Edge_up_up]
  rw [e] at h
  exact h

/-- The invariant passes to the preimage under a map `g` that commutes with `up s`, maps `E` into
`E'` and pulls null sets back to null sets: the moves periodic with period `s` (tex 296). -/
theorem Edge_HalfInv_map {s : ℝ} {g : TwoTorus → TwoTorus} {Y E E' : Set TwoTorus}
    (hg : ∀ N : Set TwoTorus, volume N = 0 → volume (g ⁻¹' N) = 0)
    (hc : ∀ w, g (up s w) = up s (g w)) (hE : ∀ w ∈ E, g w ∈ E')
    (hY : Edge_HalfInv s Y E') : Edge_HalfInv s {w | g w ∈ Y} E := by
  refine measure_mono_null (fun w hw => ?_) (hg _ hY)
  refine ⟨?_, hE w hw.2⟩
  have h1 := hw.1
  simp only [mem_symmDiff, mem_setOf_eq, hc w] at h1 ⊢
  exact h1

/-- The invariant passes to the image under an a.e. bijection that is a.e. a map `g` with an
inverse `g'` as in `Edge_HalfInv_map`. -/
theorem Edge_HalfInv_image {s : ℝ} {F g g' : TwoTorus → TwoTorus} {Y E E' : Set TwoTorus}
    (hF : AeBij F) (hFg : F =ᵐ[volume] g) (hgg : ∀ z, g (g' z) = z) (hg'g : ∀ z, g' (g z) = z)
    (hg' : ∀ N : Set TwoTorus, volume N = 0 → volume (g' ⁻¹' N) = 0)
    (hc : ∀ w, g' (up s w) = up s (g' w)) (hE : ∀ w ∈ E, g' w ∈ E')
    (hEs : ∀ z, up s z ∈ E ↔ z ∈ E) (hY : Edge_HalfInv s Y E') : Edge_HalfInv s (F '' Y) E := by
  have hBad : volume {z | ¬ F z = g z} = 0 := ae_iff.1 hFg
  have hI : AgreeOn (F '' Y) {w | g' w ∈ Y} univ := by
    refine measure_mono_null (fun w hw => ?_) (measure_union_null (measure_union_null
      (hF.2 _ hBad) hBad) (hg' _ hBad))
    rw [inter_univ, mem_symmDiff] at hw
    rcases hw with ⟨⟨z, hz, rfl⟩, hn⟩ | ⟨hw1, hn⟩
    · exact Or.inl (Or.inl ⟨z, fun h => hn (by show g' (F z) ∈ Y; rw [h, hg'g]; exact hz), rfl⟩)
    · by_cases hwB : F (g' w) = g (g' w)
      · exact absurd ⟨g' w, hw1, by rw [hwB, hgg]⟩ hn
      · refine Or.inr ?_
        show g' w ∈ {z | ¬ F z = g z}
        exact hwB
  exact Edge_HalfInv_congr hEs (Edge_agree_mono hI (subset_univ _)) (Edge_HalfInv_map hg' hc hE hY)

/-- `A_H` and its complement have the invariant with `s = H/2`, on every set (tex 296: "This
holds" for the initial set on `N` and `N'`). -/
theorem Edge_HalfInv_stripes {H : ℝ} {M : ℕ} (hH : H * M = 1) (E : Set TwoTorus) :
    Edge_HalfInv (H / 2) (stripes H) E ∧ Edge_HalfInv (H / 2) (stripes H)ᶜ E := by
  have e1 : {z | up (H / 2) z ∉ stripes H} = stripes H := by
    ext z; simp only [mem_setOf_eq, up_mem_stripes hH z, not_not]
  have e2 : {z | up (H / 2) z ∉ (stripes H)ᶜ} = (stripes H)ᶜ := by
    ext z; simp only [mem_setOf_eq, mem_compl_iff, up_mem_stripes hH z, not_not]
  refine ⟨?_, ?_⟩
  · unfold Edge_HalfInv; rw [e1]; unfold AgreeOn; simp
  · unfold Edge_HalfInv; rw [e2]; unfold AgreeOn; simp

/-- The errors of tex 296: if the current set `X` and the required set `T` both have the
invariant on `E`, they differ at `z` if and only if they differ at `z + (0, s)`, up to a null
set. So the errors can be corrected by transpositions of `z` and `z + (0, s)`. -/
theorem Edge_errors_periodic {s : ℝ} {X T E : Set TwoTorus} (hX : Edge_HalfInv s X E)
    (hT : Edge_HalfInv s T E) : AgreeOn (X ∆ T) {z | up s z ∈ X ∆ T} E := by
  have h := Edge_agree_symmDiff hX hT
  have e : {z | up s z ∉ X} ∆ {z | up s z ∉ T} = {z | up s z ∈ X ∆ T} := by
    ext z; simp only [mem_symmDiff, mem_setOf_eq]; tauto
  rwa [e] at h

/-- A column is invariant under every vertical move. -/
theorem Edge_up_column (s α β : ℝ) (z : TwoTorus) : up s z ∈ column α β ↔ z ∈ column α β :=
  Iff.rfl

/-- On a column `E`, `X` with the invariant agrees with `T` with the invariant as soon as it
agrees with `T` on the lower half `{z | rep z.2 mod 2s < s}` of every period `2s`: the errors on
the upper halves are the translates of those on the lower halves. -/
theorem Edge_agree_of_lower {s : ℝ} {X T E L : Set TwoTorus} (hX : Edge_HalfInv s X E)
    (hT : Edge_HalfInv s T E) (hE : ∀ z, up s z ∈ E ↔ z ∈ E)
    (hL : ∀ z ∈ E, z ∈ L ∨ up s z ∈ L) (hXT : AgreeOn X T (E ∩ L)) : AgreeOn X T E := by
  have hm : MeasurePreserving (up s) volume volume :=
    (MeasurePreserving.id volume).prod (measurePreserving_add_right volume (s : UnitAddCircle))
  refine measure_mono_null (fun z hz => ?_) (measure_union_null (measure_union_null
    (Edge_errors_periodic hX hT) hXT) (hm.quasiMeasurePreserving.preimage_null hXT))
  by_cases hzL : z ∈ L
  · exact Or.inl (Or.inr ⟨hz.1, hz.2, hzL⟩)
  · have hu : up s z ∈ L := (hL z hz.2).resolve_left hzL
    by_cases he : up s z ∈ X ∆ T
    · exact Or.inr ⟨he, (hE z).2 hz.2, hu⟩
    · exact Or.inl (Or.inl ⟨by rw [mem_symmDiff]; exact Or.inl ⟨hz.1, he⟩, hz.2⟩)

end TwoThirds
