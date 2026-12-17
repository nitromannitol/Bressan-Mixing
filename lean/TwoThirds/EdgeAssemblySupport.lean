import TwoThirds.EdgeInitialTiles
import TwoThirds.EdgeStep3Tiles
import TwoThirds.LastSteps
import TwoThirds.EdgeCallbacks
import TwoThirds.Sec4_Input

/-! # Exterior and period preservation for the edge assembly -/

noncomputable section

open Set MeasureTheory

namespace TwoThirds

open Superexponential (TwoTorus stripes column)

private theorem Edge_assembly_half_coarse {k t : ℕ} {X : Set TwoTorus}
    (hX : X = stripes (Par.H k t) ∨ X = (stripes (Par.H k t))ᶜ) (z : TwoTorus) :
    up (Par.H k t / 2) z ∈ X ↔ z ∉ X := by
  have hN : Par.H k t * ((2 ^ (t + k) : ℕ) : ℝ) = 1 := by
    rw [Sec4_H_pow, Nat.cast_pow, Nat.cast_ofNat]
    field_simp
  rcases hX with rfl | rfl
  · exact up_mem_stripes hN z
  · simp [mem_compl_iff, up_mem_stripes hN z]

theorem Edge_full_coarse {k t : ℕ} {X : Set TwoTorus}
    (hX : X = stripes (Par.H k t) ∨ X = (stripes (Par.H k t))ᶜ) :
    ∀ z, up (Par.H k t) z ∈ X ↔ z ∈ X := by
  intro z
  have h := Edge_assembly_half_coarse hX
  rw [← show Par.H k t / 2 + Par.H k t / 2 = Par.H k t by ring, ← Edge_up_add, h, h, not_not]

theorem Edge_full_final {k J t : ℕ} (ht : t < J) :
    ∀ z, up (Par.H k t) z ∈ Par.F k J ↔ z ∈ Par.F k J := by
  intro z
  have h := Edge_F_shift_H k J t ht
  rw [← show Par.H k t / 2 + Par.H k t / 2 = Par.H k t by ring, ← Edge_up_add, h, h]

theorem Edge_full_shift_col {d a b : ℝ} {X Y Z : Set TwoTorus}
    (h : AgreeOn Z {z | up d z ∈ Y} (column a b))
    (hY : AgreeOn Y X (column a b)) (hx : ∀ z, up d z ∈ X ↔ z ∈ X) :
    AgreeOn Z X (column a b) :=
  Edge_agree_trans h (Edge_agree_trans (Edge_agree_up d (fun _ => Iff.rfl) hY)
    (Edge_agree_of_eq_on fun z _ => hx z))

theorem Edge_bits_full_shift {k t : ℕ} {a b : ℝ} {X Y Z : Set TwoTorus} {bits : ℕ → ℕ → Prop}
    {part : ℕ → Prop}
    (hX : X = stripes (Par.H k t) ∨ X = (stripes (Par.H k t))ᶜ)
    (hper : ∀ i j, bits i (j + 2 ^ (168 + 8 * k)) ↔ bits i j)
    (hY : ∀ i j, part i →
      (bits i j → AgreeOn Y X (Edge_tile (Par.e k t) i j)) ∧
      (¬ bits i j → AgreeOn Y Xᶜ (Edge_tile (Par.e k t) i j)))
    (hshift : AgreeOn Z {z | up (Par.H k t) z ∈ Y} (column a b))
    (htile : ∀ i j, part i → Edge_tile (Par.e k t) i j ⊆ column a b) :
    ∀ i j, part i →
      (bits i j → AgreeOn Z X (Edge_tile (Par.e k t) i j)) ∧
      (¬ bits i j → AgreeOn Z Xᶜ (Edge_tile (Par.e k t) i j)) := by
  let M : ℕ := 2 ^ (168 + 8*k)
  have hH : ((M + M : ℕ) : ℝ) * (Par.e k t / 2) = Par.H k t := by
    rw [Edge_fine_grid_H, Nat.cast_add]
    dsimp [M]
    ring
  have hper' i j : bits i (j + (M + M)) ↔ bits i j := by
    rw [← Nat.add_assoc, hper, hper]
  intro i j hi
  have hs := Edge_agree_mono hshift (htile i j hi)
  have h (A : Set TwoTorus) (hA : ∀ z, up (Par.H k t) z ∈ A ↔ z ∈ A)
      (hq : AgreeOn Y A (Edge_tile (Par.e k t) i (j + (M + M)))) :
      AgreeOn Z A (Edge_tile (Par.e k t) i j) := by
    refine Edge_agree_of_ae ?_
    filter_upwards [Edge_ae_of_agree hs, Edge_ae_up (Par.H k t) (Edge_ae_of_agree hq)] with z hz hz' ht
    rw [hz ht, hz' (Edge_up_tile hH i j ht), hA]
  exact ⟨fun hb => h X (Edge_full_coarse hX) ((hY i _ hi).1 ((hper' i j).2 hb)),
    fun hb => h Xᶜ (fun z => not_congr (Edge_full_coarse hX z)) ((hY i _ hi).2 (fun hh => hb ((hper' i j).1 hh)))⟩

theorem Edge_part_inside {k t : ℕ} {κ : ℝ} {i j : ℕ}
    (h : Edge_partL k t κ (i * (Par.e k t / 2)) ∨ Edge_partR k t κ (i * (Par.e k t / 2))) :
    Edge_tile (Par.e k t) i j ⊆ column (κ + Par.w k t / 2 - Par.rho k t / 4)
      (κ + Par.w k t / 2 + Par.rho k t / 4) := by
  have hw := Edge_w_pos k t
  have hρ := Sec4_rho_pos k t
  intro z hz
  obtain ⟨x, y, hx, hy, rfl⟩ := exists_of_mem_rect hz
  rcases h with h | h
  · exact ⟨x, ⟨h.1.trans hx.1.le, by linarith [hx.2, h.2]⟩, rfl⟩
  · exact ⟨x, ⟨by linarith [h.1, hx.1], hx.2.le.trans h.2⟩, rfl⟩

theorem Edge_any_refine (k J t : ℕ) (ht : t ≤ J) :
    ∃ R : Input → Set TwoTorus → List Move, IsRefine k J (t + Par.Q k) R := by
  classical
  let R (S : Input) (X : Set TwoTorus) : List Move :=
    if h : IsInput k (t + Par.Q k) S ∧ Agrees k J (t + Par.Q k) S X then
      (refine_direct (Nat.add_le_add_right ht (Par.Q k)) h.1 h.2).choose else []
  refine ⟨R, ?_⟩
  intro S X hS hX
  simpa only [R, dif_pos (And.intro hS hX)] using
    (refine_direct (Nat.add_le_add_right ht (Par.Q k)) hS hX).choose_spec

/-- Recombine the three translated exterior strips and the four corrected
ordinary subcolumns. The seam is a null vertical line. -/
theorem Edge_final_target {k t : ℕ} {κ : ℝ} {X0 X : Set TwoTorus} {f : TwoTorus → TwoTorus}
    (hf : AeBij f) (hX0 : X0 = stripes (Par.H k t) ∨ X0 = (stripes (Par.H k t))ᶜ) :
    let w := Par.w k t
    let H := Par.H k t
    let ρ := Par.rho k t
    let κ' := κ + ρ
    let a := κ + w / 2 - ρ / 4
    let b := κ + w / 2 + ρ / 4
    let c := κ' + w / 2 - ρ / 4
    let d := κ' + w / 2 + ρ / 4
    0 ≤ a → d ≤ 1 → 64 * w ≤ ρ →
    AgreeOn X X0 (column a b) → AgreeOn X X0ᶜ (column c d) →
    AgreeOn (f '' X) X0 (column a (κ - w)) →
    AgreeOn (f '' X) X0ᶜ (column (κ + 2 * w) b) →
    AgreeOn (f '' X) X0 (column c (κ' - w)) →
    AgreeOn (f '' X) X0ᶜ (column (κ' + 2 * w) d) →
    (∀ z : TwoTorus, 0 < rep z.1 → rep z.1 < a → f z = z) →
    AgreeOn (f '' X) {z | up (3 * H / 2) z ∈ X} {z | b < rep z.1 ∧ rep z.1 < c} →
    (∀ z : TwoTorus, d < rep z.1 → f z = down (3 * H) z) →
    AgreeOn (f '' X) (edgeTarget (κ + w / 2) (κ' + w / 2) w H X)
      (column (κ - w) (κ + 2 * w) ∪ column (κ' - w) (κ' + 2 * w))ᶜ := by
  dsimp only
  intro ha hd hρ hX hX' hL hR hL' hR' hfl hfm hfr
  let w := Par.w k t
  let ρ := Par.rho k t
  let H := Par.H k t
  let κ' := κ + ρ
  let a := κ + w / 2 - ρ / 4
  let b := κ + w / 2 + ρ / 4
  let c := κ' + w / 2 - ρ / 4
  let d := κ' + w / 2 + ρ / 4
  let A : Set TwoTorus := {z | 0 < rep z.1 ∧ rep z.1 < a}
  let B : Set TwoTorus := {z | b < rep z.1 ∧ rep z.1 < c}
  let D : Set TwoTorus := {z | d < rep z.1}
  have hw : 0 < w := Edge_w_pos k t
  have hA : AgreeOn (f '' X) X A := by
    simpa only [Edge_up_zero] using Edge_image_on_shift_region (d := 0) hf
      (E := A) ((measurable_rep.comp measurable_fst) measurableSet_Ioo) (fun _ _ => Iff.rfl)
      (fun z hz => by rw [Edge_down_zero]; exact hfl z hz.1 hz.2)
  have hB : AgreeOn (f '' X) {z | up (3 * H / 2) z ∈ X} B := hfm
  have hD : AgreeOn (f '' X) {z | up (3 * H) z ∈ X} D :=
    Edge_image_on_shift_region hf (E := D) ((measurable_rep.comp measurable_fst) measurableSet_Ioi)
      (fun _ _ => Iff.rfl) (fun z hz => hfr z hz)
  have shiftMid (z : TwoTorus) : up (3 * H / 2) z ∈ X0 ↔ z ∉ X0 := by
    rw [show 3 * H / 2 = H / 2 + H by ring, ← Edge_up_add, Edge_full_coarse hX0,
      Edge_assembly_half_coarse hX0]
  have shiftEnd (z : TwoTorus) : up (3 * H) z ∈ X0ᶜ ↔ z ∈ X0ᶜ := by
    rw [show 3 * H = (H + H) + H by ring, ← Edge_up_add, ← Edge_up_add,
      mem_compl_iff, mem_compl_iff, Edge_full_coarse hX0, Edge_full_coarse hX0, Edge_full_coarse hX0]
  have hLb : κ - w ≤ b := by dsimp [b]; linarith
  have haR : a ≤ κ + 2 * w := by dsimp [a]; linarith
  have hL'd : κ' - w ≤ d := by dsimp [d]; linarith
  have hcR' : c ≤ κ' + 2 * w := by dsimp [c]; linarith
  have hlOn : AgreeOn (f '' X) X (column a (κ - w)) :=
    Edge_agree_trans hL (Edge_agree_symm (Edge_agree_mono hX (Edge_grid_column_mono le_rfl hLb)))
  have hm₁ : AgreeOn (f '' X) {z | up (3 * H / 2) z ∈ X} (column (κ + 2*w) b) :=
    Edge_agree_trans hR (Edge_agree_symm (Edge_agree_trans
      (Edge_agree_mono (Edge_agree_up (3 * H / 2) (fun z => Iff.rfl) hX)
        (Edge_grid_column_mono haR le_rfl))
      (Edge_agree_of_eq_on fun z _ => shiftMid z)))
  have hm₂ : AgreeOn (f '' X) {z | up (3 * H / 2) z ∈ X} (column c (κ' - w)) :=
    Edge_agree_trans hL' (Edge_agree_symm (Edge_agree_trans
      (Edge_agree_mono (Edge_agree_up (3 * H / 2) (fun z => Iff.rfl) hX')
        (Edge_grid_column_mono le_rfl hL'd))
      (Edge_agree_of_eq_on fun z _ => by rw [mem_setOf_eq, mem_compl_iff, shiftMid, not_not])))
  have hrOn : AgreeOn (f '' X) {z | up (3 * H) z ∈ X} (column (κ' + 2*w) d) :=
    Edge_agree_trans hR' (Edge_agree_symm (Edge_agree_trans
      (Edge_agree_mono (Edge_agree_up (3 * H) (fun z => Iff.rfl) hX')
        (Edge_grid_column_mono hcR' le_rfl))
      (Edge_agree_of_eq_on fun z _ => shiftEnd z)))
  have eh (z : TwoTorus) : z ∈ edgeTarget (κ + w / 2) (κ' + w / 2) w H X ↔
      (rep z.1 < κ - w ∧ z ∈ X) ∨
      (κ + 2 * w < rep z.1 ∧ rep z.1 < κ' - w ∧ up (3 * H / 2) z ∈ X) ∨
      (κ' + 2 * w < rep z.1 ∧ up (3 * H) z ∈ X) := by
    simp only [edgeTarget, mem_setOf_eq]
    rw [show κ + w / 2 - 3 * w / 2 = κ - w by ring,
      show κ + w / 2 + 3 * w / 2 = κ + 2 * w by ring,
      show κ' + w / 2 - 3 * w / 2 = κ' - w by ring,
      show κ' + w / 2 + 3 * w / 2 = κ' + 2 * w by ring]
  have hs : ∀ᵐ z : TwoTorus, 0 < rep z.1 := by
    rw [ae_iff]
    refine measure_mono_null (fun z hz => ?_) (volume_lines (finite_singleton (0 : UnitAddCircle))
      (G := ∅) finite_empty)
    left
    have he : rep z.1 = 0 := le_antisymm (not_lt.1 hz) (rep_mem z.1).1
    exact mem_singleton_iff.2 (by rw [← coe_rep z.1, he, AddCircle.coe_zero])
  refine Edge_agree_of_ae ?_
  filter_upwards [hs, Edge_ae_of_agree hA, Edge_ae_of_agree hB, Edge_ae_of_agree hD, Edge_ae_of_agree hlOn,
    Edge_ae_of_agree hm₁, Edge_ae_of_agree hm₂, Edge_ae_of_agree hrOn]
    with z hz hza hzb hzd hzl hz₁ hz₂ hzr hout
  have hcol {α β : ℝ} (h₁ : α ≤ rep z.1) (h₂ : rep z.1 ≤ β) : z ∈ column α β :=
    ⟨rep z.1, ⟨h₁, h₂⟩, coe_rep _⟩
  have hn₁ : ¬ (κ - w ≤ rep z.1 ∧ rep z.1 ≤ κ + 2 * w) := fun h =>
    hout (Or.inl (hcol h.1 h.2))
  have hn₂ : ¬ (κ' - w ≤ rep z.1 ∧ rep z.1 ≤ κ' + 2 * w) := fun h =>
    hout (Or.inr (hcol h.1 h.2))
  rw [eh]
  by_cases hl : rep z.1 < κ - w
  · have h₂ : ¬ κ + 2 * w < rep z.1 := by linarith
    have h₃ : ¬ κ' + 2 * w < rep z.1 := by dsimp [κ']; linarith
    simp only [hl, h₂, h₃, true_and, false_and, or_false]
    by_cases ha' : rep z.1 < a
    · exact hza ⟨hz, ha'⟩
    · exact hzl (hcol (not_lt.1 ha') hl.le)
  · have hm : κ + 2 * w < rep z.1 := lt_of_not_ge (fun hm => hn₁ ⟨not_lt.1 hl, hm⟩)
    by_cases h' : rep z.1 < κ' - w
    · have h₃ : ¬ κ' + 2 * w < rep z.1 := by linarith
      simp only [hl, hm, h', h₃, true_and, false_and, false_or, or_false]
      by_cases hb' : rep z.1 ≤ b
      · exact hz₁ (hcol hm.le hb')
      by_cases hc' : c ≤ rep z.1
      · exact hz₂ (hcol hc' h'.le)
      · exact hzb ⟨lt_of_not_ge hb', lt_of_not_ge hc'⟩
    · have hr : κ' + 2 * w < rep z.1 := lt_of_not_ge (fun hr => hn₂ ⟨not_lt.1 h', hr⟩)
      simp only [hl, h', hr, true_and, false_and, and_false, false_or]
      by_cases hd' : d < rep z.1
      · exact hzd hd'
      · exact hzr (hcol hr.le (not_lt.1 hd'))

end TwoThirds
