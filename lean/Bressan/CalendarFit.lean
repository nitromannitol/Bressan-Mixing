import Bressan.BandsTileBounds

/-! # Physical unit-square geometry of the primitive calendar -/
noncomputable section
namespace Bressan.Bands

def physical (D x : ℤ) : ℝ := (x:ℝ)/(D:ℝ)

/-- All the coordinates required by a local implementation, after converting
the calendar's integer lattice to the actual unit torus. -/
def Tile.Fits (D : ℤ) : Tile → Prop
  | .shear a b _ => 0 ≤ physical D a ∧ physical D a < physical D b ∧ physical D b ≤ 1
  | .quarter a c s => 0 ≤ physical D a ∧ 0 ≤ physical D c ∧ 0 < physical D s ∧
      physical D a + physical D s ≤ 1 ∧ physical D c + physical D s ≤ 1
  | .half a b c d =>
      0 ≤ physical D a ∧ physical D a < physical D b ∧ physical D b ≤ 1 ∧
      0 ≤ physical D c ∧ physical D c < physical D d ∧ physical D d ≤ 1

theorem Tile.valid_fits {D : ℤ} (hD : 0 < D) (t : Tile) (ht : t.valid D) : t.Fits D := by
  have pos : 0 < (D:ℝ) := by exact_mod_cast hD
  have lo {a : ℤ} (h : 0 ≤ a) : 0 ≤ physical D a :=
    div_nonneg (by exact_mod_cast h) pos.le
  have hi {a : ℤ} (h : a ≤ D) : physical D a ≤ 1 :=
    (div_le_one pos).mpr (by exact_mod_cast h)
  have lt {a b : ℤ} (h : a<b) : physical D a < physical D b :=
    div_lt_div_of_pos_right (by exact_mod_cast h) pos
  have addhi {a s : ℤ} (h : a+s ≤ D) : physical D a + physical D s ≤ 1 := by
    simpa [physical,add_div] using hi h
  cases t with
  | shear a b k => exact ⟨lo ht.1,lt ht.2.1,hi ht.2.2⟩
  | quarter a c s => exact ⟨lo ht.1,lo ht.2.1,div_pos (by exact_mod_cast ht.2.2.1) pos,
      addhi ht.2.2.2.1,addhi ht.2.2.2.2⟩
  | half a b c d => exact ⟨lo ht.1,lt ht.2.1,hi ht.2.2.1,lo ht.2.2.2.1,
      lt ht.2.2.2.2.1,hi ht.2.2.2.2.2⟩

theorem tileDiary_fits {B : ℤ} (hB : 8≤B) (top : ℕ) {t : Tile} (ht : t∈tileDiary B top) :
    t.Fits (P B top) :=
  t.valid_fits (wpos (by omega : 0<B) (top+1)) (actual_tile_valid hB top ht)

/-- The normalized cost of an anisotropic rectangle is its longest side
squared times the same constant used to price a local primitive. -/
theorem half_price_physical {D : ℤ} (hD : 0 < D) (C : ℝ) (a b c d : ℤ) :
    (Tile.half a b c d).price D C =
      C*(max (physical D b-physical D a) (physical D d-physical D c))^2 := by
  have pos : 0 < (D:ℝ) := by exact_mod_cast hD
  simp only [Tile.price,physical]
  rw [← sub_div,← sub_div]
  by_cases h : b-a ≤ d-c
  · have hr : (b:ℝ)-a ≤ (d:ℝ)-c := by exact_mod_cast h
    rw [max_eq_right h,max_eq_right (div_le_div_of_nonneg_right hr pos.le)]
    push_cast; rfl
  · have ht : d-c ≤ b-a := le_of_not_ge h
    have hr : (d:ℝ)-c ≤ (b:ℝ)-a := by exact_mod_cast ht
    rw [max_eq_left ht,max_eq_left (div_le_div_of_nonneg_right hr pos.le)]
    push_cast; rfl

end Bressan.Bands
