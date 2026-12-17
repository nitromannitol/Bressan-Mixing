import TwoThirds.CompressChase3
import TwoThirds.CompressPacking3

/-!
# Lemma 3.2: the slot strips through all packing rounds (`.tex` lines 366, 368)

* Points off the horizontal lines at the multiples of `B` (`Compress_offB`); the moves of the
  packing keep them there.
* The slot strips after `r` rounds (`Compress_slotsR`), one round and its inverse
  (`Compress_stepR`, `Compress_invR`), and all rounds undone (`Compress_packInvAll`).
* `Compress_chase`: the packing maps the slot strip `(α - g - a, α - g) × [0, 1]` onto the slot
  strips after `σ` rounds, off the lines; `Compress_packInvAll` is its inverse.
-/

noncomputable section

open Set MeasureTheory

namespace TwoThirds

open Superexponential (TwoTorus column)

/-- The point `w` is off the horizontal lines at the multiples of `B`. -/
def Compress_offB (B : ℝ) (w : TwoTorus) : Prop := ∀ n : ℤ, w.2 ≠ ((n * B : ℝ) : UnitAddCircle)

theorem Compress_offB_add {B : ℝ} {w v : TwoTorus} {m : ℤ}
    (hv : v.2 = ((m * B : ℝ) : UnitAddCircle)) (hw : Compress_offB B w) :
    Compress_offB B (w + v) ∧ Compress_offB B (w - v) := by
  constructor
  · intro n h
    rw [Prod.snd_add, hv] at h
    apply hw (n - m)
    rw [eq_sub_of_add_eq h, ← AddCircle.coe_sub]
    congr 1
    push_cast
    ring
  · intro n h
    rw [Prod.snd_sub, hv] at h
    apply hw (n + m)
    rw [eq_add_of_sub_eq h, ← AddCircle.coe_add]
    congr 1
    push_cast
    ring

theorem Compress_offB_ex {B : ℝ} {P Q : Set TwoTorus} {v w : TwoTorus} {m : ℤ}
    (hv : v.2 = ((m * B : ℝ) : UnitAddCircle)) (hw : Compress_offB B w) :
    Compress_offB B (exchange P Q v w) := by
  by_cases h1 : w ∈ P
  · rw [ex_left h1]
    exact (Compress_offB_add hv hw).1
  by_cases h2 : w ∈ Q
  · rw [ex_right h1 h2]
    exact (Compress_offB_add hv hw).2
  · rw [ex_none h1 h2]
    exact hw

/-- Off the lines at the multiples of `B`, the representative is not a multiple of `B`. -/
theorem Compress_offB_rep {B c : ℝ} {κ : ℕ} (hK : (2 : ℝ) ^ κ * B = 1) {w : TwoTorus}
    (hw : Compress_offB B w) (n : ℤ) (hc : c = n * B) : rep w.2 ≠ c := by
  intro h
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective (s := AddSubgroup.zmultiples (1 : ℝ)) w.2
  have hx : ((a : ℝ) : UnitAddCircle) = w.2 := ha
  rw [← hx, rep_coe] at h
  apply hw (⌊a⌋ * 2 ^ κ + n)
  rw [← hx]
  congr 1
  have := Int.floor_add_fract a
  push_cast
  linear_combination (-1 : ℝ) * this + h + hc - (⌊a⌋ : ℝ) * hK

/-- The slot strips after `r` rounds. -/
def Compress_slotsR (α g B a : ℝ) (κ σ r : ℕ) : Set TwoTorus :=
  Compress_slots α g B a (2 ^ r) (B * 2 ^ r) (Compress_ksAll (2 ^ (κ - r)) (2 ^ σ) (2 ^ (σ - r)))

/-- Round `r + 1` of the packing (as in `Compress_packAll`). -/
def Compress_stepR (α g B s H : ℝ) (κ σ r : ℕ) : TwoTorus → TwoTorus :=
  Compress_packStep α g (B * 2 ^ r) 0 (s * 2 ^ r) (H - s * 2 ^ r)
    (Compress_ks (2 ^ (κ - r)) (2 ^ σ) (2 ^ (σ - r)))

/-- Round `r + 1` of the packing undone, at the same offset. -/
def Compress_invR (α g B s H : ℝ) (κ σ r : ℕ) : TwoTorus → TwoTorus :=
  Compress_packInv α g (B * 2 ^ r) 0 (s * 2 ^ r) H (Compress_ks (2 ^ (κ - r)) (2 ^ σ) (2 ^ (σ - r)))

/-- The first `R` rounds of the packing undone, the last first. -/
def Compress_packInvAll (α g B s H : ℝ) (κ σ : ℕ) : ℕ → TwoTorus → TwoTorus
  | 0 => id
  | r + 1 => Compress_packInvAll α g B s H κ σ r ∘ Compress_invR α g B s H κ σ r

/-- One round: images of the slot strips, inverses, and the lines. -/
theorem Compress_round_slots {α g B a s H : ℝ} {κ η σ : ℕ} (hB : 0 < B) (haB : a ≤ B)
    (hg : 0 ≤ g) (hK : (2 : ℝ) ^ κ * B = 1) (hH : (2 : ℝ) ^ η * B = H)
    (hs : (2 : ℝ) ^ σ * B = s) (hση : 2 * σ + 1 ≤ η) (hηκ : η ≤ κ) (hα₀ : 0 ≤ α - g - s)
    (hα₁ : α + s ≤ 1) (r : ℕ) (hr : r < σ) :
    (∀ z ∈ Compress_slotsR α g B a κ σ r,
        Compress_stepR α g B s H κ σ r z ∈ Compress_slotsR α g B a κ σ (r + 1)) ∧
      (∀ w ∈ Compress_slotsR α g B a κ σ (r + 1), Compress_offB B w →
        Compress_invR α g B s H κ σ r w ∈ Compress_slotsR α g B a κ σ r) ∧
      (∀ z, Compress_invR α g B s H κ σ r (Compress_stepR α g B s H κ σ r z) = z) ∧
      (∀ z, Compress_stepR α g B s H κ σ r (Compress_invR α g B s H κ σ r z) = z) ∧
      ∀ w, Compress_offB B w → Compress_offB B (Compress_stepR α g B s H κ σ r w) ∧
        Compress_offB B (Compress_invR α g B s H κ σ r w) := by
  have hp : ∀ a b : ℕ, b ≤ a → (2 : ℝ) ^ a = 2 ^ (a - b) * 2 ^ b := fun a b h => by
    rw [← pow_add, Nat.sub_add_cancel h]
  have h2r : (0 : ℝ) < 2 ^ r := by positivity
  have hu : 0 < B * 2 ^ r := mul_pos hB h2r
  have hu2 : 2 * (B * 2 ^ r) ≤ s := by
    have h1 : (2 : ℝ) ^ (r + 1) ≤ 2 ^ σ := pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 := mul_le_mul_of_nonneg_left h1 hB.le
    rw [pow_succ] at h2
    rw [← hs]
    linarith
  have eK : 2 ^ (κ - r) = 2 * 2 ^ (κ - (r + 1)) := by
    rw [← pow_succ']
    congr 1
    omega
  have eQ : 2 ^ (σ - r) = 2 * 2 ^ (σ - (r + 1)) := by
    rw [← pow_succ']
    congr 1
    omega
  have hK' : ((2 * 2 ^ (κ - (r + 1)) : ℕ) : ℝ) * (B * 2 ^ r) = 1 := by
    push_cast
    rw [← hK, hp κ (r + 1) (by omega), pow_succ]
    ring
  have hHv : ((2 ^ (η - (r + 1)) : ℕ) : ℝ) * (2 * (B * 2 ^ r)) = H := by
    push_cast
    rw [← hH, hp η (r + 1) (by omega), pow_succ]
    ring
  have hP : ((2 ^ σ : ℕ) : ℝ) * (B * 2 ^ r) = s * 2 ^ r := by
    push_cast
    rw [← hs]
    ring
  have hNB : ((2 ^ r : ℕ) : ℝ) * B = B * 2 ^ r := by
    push_cast
    ring
  have hQP : 2 * 2 ^ (σ - (r + 1)) ≤ 2 ^ σ := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hPHv : 2 ^ σ ∣ 2 ^ (η - (r + 1)) := Nat.pow_dvd_pow 2 (by omega)
  have hHvK : 2 ^ (η - (r + 1)) ∣ 2 ^ (κ - (r + 1)) := Nat.pow_dvd_pow 2 (by omega)
  have hP0 : 0 < 2 ^ σ := by positivity
  have hα₀' : 0 ≤ α - g - 2 * (B * 2 ^ r) := by linarith
  have hα₁' : α + B * 2 ^ r ≤ 1 := by linarith
  have hper : ∀ w, up (-H) w ∈ Compress_rows α (B * 2 ^ r) 0 (B * 2 ^ r)
      (Compress_ks (2 ^ (κ - r)) (2 ^ σ) (2 ^ (σ - r))) ↔ w ∈ Compress_rows α (B * 2 ^ r) 0
        (B * 2 ^ r) (Compress_ks (2 ^ (κ - r)) (2 ^ σ) (2 ^ (σ - r))) := fun w => by
    have := Compress_ks_per (u := B * 2 ^ r) (H := H) (K := 2 ^ (κ - r)) (Hu := 2 ^ (η - r))
      (P := 2 ^ σ) (Q := 2 ^ (σ - r))
      (by push_cast; rw [← hK, hp κ r (by omega)]; ring)
      (by push_cast; rw [← hH, hp η r (by omega)]; ring)
      (by rw [← pow_succ']; exact Nat.pow_dvd_pow 2 (by omega))
      (Nat.pow_dvd_pow 2 (by omega)) α 0 (-1) w
    simpa using this
  obtain ⟨i1, i2⟩ := Compress_packInv_spec (y₀ := 0) (d := s * 2 ^ r) hu hg hα₀' hα₁' hper
  have hv2 : (pt (2 * (B * 2 ^ r) + g) 0).2 = ((((0 : ℤ) : ℝ) * B : ℝ) : UnitAddCircle) := by
    simp [pt]
  have hv1 : (pt (B * 2 ^ r + g) 0 +
      ((0 : UnitAddCircle), ((H - s * 2 ^ r : ℝ) : UnitAddCircle))).2 =
        ((((2 ^ η - 2 ^ σ * 2 ^ r : ℤ) : ℝ) * B : ℝ) : UnitAddCircle) := by
    simp only [pt, Prod.snd_add, AddCircle.coe_zero, zero_add]
    congr 1
    push_cast
    rw [← hH, ← hs]
    ring
  refine ⟨fun z hz => ?_, fun w hw hl => ?_, i1, i2, fun w hw => ?_⟩
  · unfold Compress_slotsR at hz ⊢
    unfold Compress_stepR
    rw [eK, eQ] at hz ⊢
    rw [pow_succ' (2 : ℕ) r, show B * 2 ^ (r + 1) = 2 * (B * 2 ^ r) by ring]
    exact Compress_slots_fwd hB haB hg hu hNB hK' hHv hP hP0 hQP hPHv hHvK hα₀' hα₁' hz
  · unfold Compress_slotsR at hw ⊢
    unfold Compress_invR
    rw [eK, eQ]
    rw [pow_succ' (2 : ℕ) r, show B * 2 ^ (r + 1) = 2 * (B * 2 ^ r) by ring] at hw
    exact Compress_slots_bwd hB haB hg hu hNB hK' hHv hP hQP hPHv hHvK hα₀' hα₁' hw
      (fun k => Compress_offB_rep hK hl ((2 * (k : ℤ) + 1) * 2 ^ r) (by push_cast; ring))
  · unfold Compress_stepR Compress_invR Compress_packStep Compress_packInv
    simp only [Function.comp_apply]
    exact ⟨Compress_offB_ex hv2 (Compress_offB_ex hv1 hw),
      Compress_offB_ex hv1 (Compress_offB_ex hv2 hw)⟩

/-- All rounds: the packing maps the slot strips into those after `R` rounds, its inverse maps
them back off the lines, and the lines are kept. -/
theorem Compress_chase {α g B a s H : ℝ} {κ η σ : ℕ} (hB : 0 < B) (haB : a ≤ B)
    (hg : 0 ≤ g) (hK : (2 : ℝ) ^ κ * B = 1) (hH : (2 : ℝ) ^ η * B = H)
    (hs : (2 : ℝ) ^ σ * B = s) (hση : 2 * σ + 1 ≤ η) (hηκ : η ≤ κ) (hα₀ : 0 ≤ α - g - s)
    (hα₁ : α + s ≤ 1) (R : ℕ) (hR : R ≤ σ) :
    (∀ z ∈ Compress_slotsR α g B a κ σ 0,
        Compress_packAll α g B s H κ σ R z ∈ Compress_slotsR α g B a κ σ R) ∧
      (∀ w ∈ Compress_slotsR α g B a κ σ R, Compress_offB B w →
        Compress_packInvAll α g B s H κ σ R w ∈ Compress_slotsR α g B a κ σ 0) ∧
      (∀ z, Compress_packInvAll α g B s H κ σ R (Compress_packAll α g B s H κ σ R z) = z) ∧
      (∀ z, Compress_packAll α g B s H κ σ R (Compress_packInvAll α g B s H κ σ R z) = z) ∧
      ∀ w, Compress_offB B w → Compress_offB B (Compress_packAll α g B s H κ σ R w) ∧
        Compress_offB B (Compress_packInvAll α g B s H κ σ R w) := by
  induction R with
  | zero => exact ⟨fun z h => h, fun w h _ => h, fun z => rfl, fun z => rfl, fun w h => ⟨h, h⟩⟩
  | succ r ih =>
    obtain ⟨f1, b1, j1, j2, o1⟩ := ih (by omega)
    obtain ⟨F, Bk, I1, I2, O⟩ :=
      Compress_round_slots hB haB hg hK hH hs hση hηκ hα₀ hα₁ r (by omega)
    refine ⟨fun z hz => F _ (f1 z hz), fun w hw hl => b1 _ (Bk w hw hl) (O w hl).2,
      fun z => ?_, fun z => ?_, fun w hw => ⟨(O _ (o1 w hw).1).1, (o1 _ (O w hw).2).2⟩⟩
    · show Compress_packInvAll α g B s H κ σ r (Compress_invR α g B s H κ σ r
        (Compress_stepR α g B s H κ σ r (Compress_packAll α g B s H κ σ r z))) = z
      rw [I1, j1]
    · show Compress_stepR α g B s H κ σ r (Compress_packAll α g B s H κ σ r
        (Compress_packInvAll α g B s H κ σ r (Compress_invR α g B s H κ σ r z))) = z
      rw [j2, I2]

/-- Off the lines, a point is in the slot strip exactly when its image under the packing is in the
slot strips after `σ` rounds. -/
theorem Compress_chase_iff {α g B a s H : ℝ} {κ η σ : ℕ} (hB : 0 < B) (haB : a ≤ B)
    (hg : 0 ≤ g) (hK : (2 : ℝ) ^ κ * B = 1) (hH : (2 : ℝ) ^ η * B = H)
    (hs : (2 : ℝ) ^ σ * B = s) (hση : 2 * σ + 1 ≤ η) (hηκ : η ≤ κ) (hα₀ : 0 ≤ α - g - s)
    (hα₁ : α + s ≤ 1) {z : TwoTorus} (hz : Compress_offB B z) :
    z ∈ Compress_slotsR α g B a κ σ 0 ↔
      Compress_packAll α g B s H κ σ σ z ∈ Compress_slotsR α g B a κ σ σ := by
  obtain ⟨f, b, i1, -, o⟩ := Compress_chase hB haB hg hK hH hs hση hηκ hα₀ hα₁ σ le_rfl
  refine ⟨f z, fun h => ?_⟩
  have := b _ h (o z hz).1
  rwa [i1] at this

end TwoThirds
