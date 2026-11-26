import Bressan.SpeedRefinementShear

/-! # The color identity of the first refinement

After the translations of the half columns by `±1/4`, every square of side `1/n` has exactly one
blue vertical half: the left half in the rows between the heights `1/4` and `3/4`, and the right
half in the other rows. A clockwise quarter turn of the squares of the middle rows and a
counterclockwise quarter turn of the other squares move the blue halves to the bottom, which gives
`A_{1/n}` up to the grid lines. The identity is checked here on the inverse maps, point by point, off
the null set of the grid lines. The clockwise quarter turns of the middle rows are three
counterclockwise ones. -/
noncomputable section
open Set MeasureTheory
namespace Bressan.Speed.Refinement
open Bressan.Repair Bressan.Chord

/-- The rows between the heights `1/4` and `3/4`. -/
def middle (n j : ℕ) : Bool := decide (n ≤ 4*j ∧ 4*j < 3*n)

theorem fract_eq_sub {y : ℝ} (m : ℤ) (h0 : (m:ℝ) ≤ y) (h1 : y < m + 1) :
    Int.fract y = y - m := by
  unfold Int.fract
  rw [Int.floor_eq_iff.2 ⟨h0, h1⟩]

theorem mem_quotientStripes_iff (h : ℝ) {z : Torus} {y : ℝ} (hz : z.2 = (y : UnitAddCircle)) :
    z ∈ quotientStripes h ↔ Bands.stripe (h/2) (Int.fract y) := by
  change Bands.stripe (h/2) (AddCircle.equivIco 1 0 z.2 : ℝ) ↔ _
  rw [hz, AddCircle.coe_equivIco_mk_apply, div_one, mul_one]

theorem stripe_half_iff {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) : Bands.stripe (1/2) t ↔ t < 1/2 := by
  unfold Bands.stripe
  rw [show t / (1/2) = 2 * t by ring]
  by_cases ht : t < 1/2
  · have : ⌊2 * t⌋ = 0 := Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [this]
    exact ⟨fun _ => ht, fun _ => by simp⟩
  · have : ⌊2 * t⌋ = 1 := Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [this]
    exact ⟨fun h => absurd h (by simp), fun h => absurd h ht⟩

theorem stripe_fine_iff {n : ℕ} (hn : 0 < n) (j : ℕ) {v : ℝ} (hv : v ∈ Ioo 0 (1/(n:ℝ)))
    (hv2 : v ≠ (1/(n:ℝ))/2) :
    Bands.stripe ((1/(n:ℝ))/2) ((j:ℝ)/n + v) ↔ v < (1/(n:ℝ))/2 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hnv : (n:ℝ) * v < 1 := by
    have := hv.2
    rw [lt_div_iff₀ hn'] at this
    linarith
  have hnv0 : 0 < (n:ℝ) * v := mul_pos hn' hv.1
  have key : v < (1/(n:ℝ))/2 ↔ (n:ℝ) * v < 1/2 := by
    rw [div_div, lt_div_iff₀ (by positivity)]
    constructor <;> intro h <;> linarith
  have hne : (n:ℝ) * v ≠ 1/2 := by
    intro h
    apply hv2
    field_simp
    linarith
  unfold Bands.stripe
  rw [show ((j:ℝ)/n + v) / ((1/(n:ℝ))/2) = 2 * j + 2 * (n * v) by field_simp, key]
  by_cases ht : (n:ℝ) * v < 1/2
  · have : ⌊2 * (j:ℝ) + 2 * (n * v)⌋ = 2 * j :=
      Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [this]
    exact ⟨fun _ => ht, fun _ => even_two_mul _⟩
  · have ht' : 1/2 < (n:ℝ) * v := lt_of_le_of_ne (not_lt.1 ht) (Ne.symm hne)
    have : ⌊2 * (j:ℝ) + 2 * (n * v)⌋ = 2 * j + 1 :=
      Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [this]
    have odd : ¬ Even (2 * (j:ℤ) + 1) := Int.not_even_iff_odd.2 (odd_two_mul_add_one _)
    exact ⟨fun h => absurd h odd, fun h => absurd h ht⟩

theorem step_local {n : ℕ} (hn : 0 < n) (k : ℕ) {w : ℝ} (hw : w ∈ Ioo 0 (1/(n:ℝ))) :
    step n ((k:ℝ)/n + w) = if w < (1/(n:ℝ))/2 then 1/4 else -1/4 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hnw : (n:ℝ) * w < 1 := by
    have := hw.2
    rw [lt_div_iff₀ hn'] at this
    linarith
  have hnw0 : 0 < (n:ℝ) * w := mul_pos hn' hw.1
  have key : w < (1/(n:ℝ))/2 ↔ (n:ℝ) * w < 1/2 := by
    rw [div_div, lt_div_iff₀ (by positivity)]
    constructor <;> intro h <;> linarith
  have e : (n:ℝ) * ((k:ℝ)/n + w) = n * w + ((k:ℤ):ℝ) := by
    push_cast
    field_simp
    ring
  unfold step
  rw [e, Int.fract_add_intCast, Int.fract_eq_self.2 ⟨hnw0.le, hnw⟩]
  by_cases h : (n:ℝ) * w < 1/2
  · rw [if_pos h, if_pos (key.2 h)]
  · rw [if_neg h, if_neg (fun h' => h (key.1 h'))]

theorem pt_mem_fine {n : ℕ} (hn : 0 < n) (k : ℕ) {j : ℕ} (hj : j < n) (u : ℝ) {v : ℝ}
    (hv : v ∈ Ioo 0 (1/(n:ℝ))) (hv2 : v ≠ (1/(n:ℝ))/2) :
    pt n k j u v ∈ quotientStripes (1/(n:ℝ)) ↔ v < (1/(n:ℝ))/2 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hj1 : (j:ℝ)/n + 1/n ≤ 1 := by
    rw [← add_div, div_le_one hn']
    exact_mod_cast hj
  rw [mem_quotientStripes_iff (1/(n:ℝ)) (y := (j:ℝ)/n + v) rfl,
    Int.fract_eq_self.2 ⟨by have := hv.1; positivity, by linarith [hv.2]⟩, stripe_fine_iff hn j hv hv2]

theorem shearBack_mem {n : ℕ} (hn : 0 < n) {k j : ℕ} (hk : k < n) (hj : j < n) {u v : ℝ}
    (hu : u ∈ Ioo 0 (1/(n:ℝ))) (hv : v ∈ Ioo 0 (1/(n:ℝ))) :
    shearBack n (pt n k j u v) ∈ quotientStripes 1 ↔
      Int.fract ((j:ℝ)/n + v - (if u < (1/(n:ℝ))/2 then 1/4 else -1/4)) < 1/2 := by
  have hz : (shearBack n (pt n k j u v)).2 =
      ((((j:ℝ)/n + v) - step n ((k:ℝ)/n + u) : ℝ) : UnitAddCircle) := by
    simp only [shearBack, representative_pt hn hk hj hu hv]
    rw [AddCircle.coe_sub]
    rfl
  rw [mem_quotientStripes_iff 1 hz, stripe_half_iff (Int.fract_nonneg _) (Int.fract_lt_one _),
    step_local hn k hu]

theorem middle_bounds {n j : ℕ} (hn4 : 4 ∣ n) (hn : 0 < n) (hm : middle n j = true) :
    1/4 ≤ (j:ℝ)/n ∧ (j:ℝ)/n + 1/n ≤ 3/4 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  simp only [middle, decide_eq_true_eq] at hm
  have h2 : 4 * (j + 1) ≤ 3 * n := by obtain ⟨m, rfl⟩ := hn4; omega
  have c1 : (n:ℝ) ≤ 4 * j := by exact_mod_cast hm.1
  have c2 : 4 * ((j:ℝ) + 1) ≤ 3 * n := by exact_mod_cast h2
  constructor
  · rw [le_div_iff₀ hn']; linarith
  · rw [← add_div, div_le_iff₀ hn']; linarith

theorem outer_bounds {n j : ℕ} (hn4 : 4 ∣ n) (hn : 0 < n) (hm : ¬ middle n j = true) :
    (j:ℝ)/n + 1/n ≤ 1/4 ∨ 3/4 ≤ (j:ℝ)/n := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  simp only [middle, decide_eq_true_eq, not_and, not_lt] at hm
  by_cases h : n ≤ 4 * j
  · right
    have c : 3 * (n:ℝ) ≤ 4 * j := by exact_mod_cast hm h
    rw [le_div_iff₀ hn']; linarith
  · left
    have h2 : 4 * (j + 1) ≤ n := by obtain ⟨m, rfl⟩ := hn4; omega
    have c : 4 * ((j:ℝ) + 1) ≤ n := by exact_mod_cast h2
    rw [← add_div, div_le_iff₀ hn']; linarith

/-- The inverse of the ideal first refinement carries `A_{1/n}` to `A_1`, at every point of the
torus off the grid lines: three counterclockwise quarter turns of the squares of the middle rows,
one counterclockwise quarter turn of every square, and the inverse of the shear. -/
theorem refine_identity {n : ℕ} (hn4 : 4 ∣ n) (hn : 0 < n) {k j : ℕ} (hk : k < n) (hj : j < n)
    {u v : ℝ} (hu : u ∈ Ioo 0 (1/(n:ℝ))) (hv : v ∈ Ioo 0 (1/(n:ℝ))) (hv2 : v ≠ (1/(n:ℝ))/2) :
    shearBack n (gridTurn n (fun _ => true) (gridTurn n (middle n) (gridTurn n (middle n)
      (pt n k j u v)))) ∈ quotientStripes 1 ↔ pt n k j u v ∈ quotientStripes (1/(n:ℝ)) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hJ0 : 0 ≤ (j:ℝ)/n := by positivity
  have hJ1 : (j:ℝ)/n + 1/n ≤ 1 := by
    rw [← add_div, div_le_one hn']
    exact_mod_cast hj
  have flip : ∀ w ∈ Ioo 0 (1/(n:ℝ)), 1/(n:ℝ) - w ∈ Ioo 0 (1/(n:ℝ)) :=
    fun w hw => ⟨by linarith [hw.2], by linarith [hw.1]⟩
  have hall : (fun _ : ℕ => true) j = true := rfl
  rw [pt_mem_fine hn k hj u hv hv2]
  by_cases hm : middle n j = true
  · obtain ⟨b1, b2⟩ := middle_bounds hn4 hn hm
    rw [gridTurn_pt hn hk hj _ hu hv, if_pos hm, gridTurn_pt hn hk hj _ (flip v hv) hu, if_pos hm,
      gridTurn_pt hn hk hj _ (flip u hu) (flip v hv), if_pos hall, sub_sub_cancel,
      shearBack_mem hn hk hj hv (flip u hu)]
    rcases lt_or_gt_of_ne hv2 with h | h
    · rw [if_pos h, fract_eq_sub 0 (by push_cast; linarith [hu.2]) (by push_cast; linarith [hu.1])]
      push_cast
      constructor
      · intro _; exact h
      · intro _; linarith [hu.1, hu.2]
    · rw [if_neg (not_lt.2 h.le),
        fract_eq_sub 0 (by push_cast; linarith [hu.2]) (by push_cast; linarith [hu.1])]
      push_cast
      constructor
      · intro h'; linarith [hu.1, hu.2]
      · intro h'; linarith
  · rw [gridTurn_pt hn hk hj _ hu hv, if_neg hm, gridTurn_pt hn hk hj _ hu hv, if_neg hm,
      gridTurn_pt hn hk hj _ hu hv, if_pos hall, shearBack_mem hn hk hj (flip v hv) hu]
    rcases lt_or_gt_of_ne hv2 with h | h
    · rw [if_neg (by linarith)]
      rcases outer_bounds hn4 hn hm with b | b
      · rw [fract_eq_sub 0 (by push_cast; linarith [hu.1]) (by push_cast; linarith [hu.2])]
        push_cast
        constructor
        · intro _; exact h
        · intro _; linarith [hu.2]
      · rw [fract_eq_sub 1 (by push_cast; linarith [hu.1]) (by push_cast; linarith [hu.2])]
        push_cast
        constructor
        · intro _; exact h
        · intro _; linarith [hu.2]
    · rw [if_pos (by linarith)]
      rcases outer_bounds hn4 hn hm with b | b
      · rw [fract_eq_sub (-1) (by push_cast; linarith [hu.1]) (by push_cast; linarith [hu.2])]
        push_cast
        constructor
        · intro h'; linarith [hu.1]
        · intro h'; linarith
      · rw [fract_eq_sub 0 (by push_cast; linarith [hu.1]) (by push_cast; linarith [hu.2])]
        push_cast
        constructor
        · intro h'; linarith [hu.1]
        · intro h'; linarith

/-! ## The grid lines -/

/-- The points of the torus with a coordinate in `(1/(2n)) ℤ`. -/
def gridLines (n : ℕ) : Set Torus :=
  representative ⁻¹' ((range (fun m : ℤ => (m:ℝ)/(2*n)) ×ˢ univ) ∪
    (univ ×ˢ range (fun m : ℤ => (m:ℝ)/(2*n))))

theorem gridLines_null (n : ℕ) : volume (gridLines n) = 0 := by
  apply representative_preserving.quasiMeasurePreserving.preimage_null
  have hD : volume (range (fun m : ℤ => (m:ℝ)/(2*n))) = 0 :=
    (countable_range _).measure_zero _
  have h0 : volume ((range (fun m : ℤ => (m:ℝ)/(2*n)) ×ˢ (univ : Set ℝ)) ∪
      ((univ : Set ℝ) ×ˢ range (fun m : ℤ => (m:ℝ)/(2*n)))) = 0 := by
    apply measure_union_null
    · rw [Measure.volume_eq_prod, Measure.prod_prod, hD, zero_mul]
    · rw [Measure.volume_eq_prod, Measure.prod_prod, hD, mul_zero]
  exact nonpos_iff_eq_zero.1 ((Measure.restrict_apply_le _ _).trans h0.le)

theorem local_coordinate {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : a ∈ Ioc 0 1)
    (hD : ∀ m : ℤ, (m:ℝ)/(2*n) ≠ a) :
    ⌊(n:ℝ) * a⌋₊ < n ∧ a - (⌊(n:ℝ) * a⌋₊ : ℝ)/n ∈ Ioo 0 (1/(n:ℝ)) ∧
      a - (⌊(n:ℝ) * a⌋₊ : ℝ)/n ≠ (1/(n:ℝ))/2 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hna : 0 ≤ (n:ℝ) * a := by have := ha.1; positivity
  set k := ⌊(n:ℝ) * a⌋₊ with hk
  have k1 : (k:ℝ) ≤ n * a := Nat.floor_le hna
  have k2 : (n:ℝ) * a < k + 1 := Nat.lt_floor_add_one _
  have a1 : a ≠ 1 := by
    intro h
    apply hD (2 * n)
    rw [h]; push_cast; field_simp
  have a1' : a < 1 := lt_of_le_of_ne ha.2 a1
  have ek : (k:ℝ)/n * n = k := by field_simp
  refine ⟨(Nat.floor_lt hna).2 (by nlinarith), ⟨?_, ?_⟩, ?_⟩
  · have hle : (k:ℝ)/n ≤ a := by rw [div_le_iff₀ hn']; linarith
    have hne : (k:ℝ)/n ≠ a := by
      intro h
      apply hD (2 * k)
      rw [← h]; push_cast; field_simp
    have := lt_of_le_of_ne hle hne
    linarith
  · have : a < ((k:ℝ) + 1)/n := by rw [lt_div_iff₀ hn']; linarith
    rw [add_div] at this
    linarith
  · intro h
    apply hD (2 * k + 1)
    have : a = (k:ℝ)/n + (1/(n:ℝ))/2 := by linarith
    rw [this]; push_cast; field_simp

theorem exists_pt {n : ℕ} (hn : 0 < n) {x : Torus} (hx : x ∉ gridLines n) :
    ∃ k j : ℕ, ∃ u v : ℝ, k < n ∧ j < n ∧ u ∈ Ioo 0 (1/(n:ℝ)) ∧ v ∈ Ioo 0 (1/(n:ℝ)) ∧
      v ≠ (1/(n:ℝ))/2 ∧ x = pt n k j u v := by
  have hmem := representative_mem x
  have ha : (representative x).1 ∈ Ioc 0 1 := by simpa [unitRoot] using hmem.1
  have hb : (representative x).2 ∈ Ioc 0 1 := by simpa [unitRoot] using hmem.2
  have hDa : ∀ m : ℤ, (m:ℝ)/(2*n) ≠ (representative x).1 :=
    fun m h => hx (Or.inl ⟨⟨m, h⟩, mem_univ _⟩)
  have hDb : ∀ m : ℤ, (m:ℝ)/(2*n) ≠ (representative x).2 :=
    fun m h => hx (Or.inr ⟨mem_univ _, ⟨m, h⟩⟩)
  obtain ⟨hk, hu, -⟩ := local_coordinate hn ha hDa
  obtain ⟨hj, hv, hv2⟩ := local_coordinate hn hb hDb
  refine ⟨_, _, _, _, hk, hj, hu, hv, hv2, ?_⟩
  unfold pt
  rw [add_sub_cancel, add_sub_cancel]
  exact (wrap_representative x).symm

end Bressan.Speed.Refinement
