import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic

/-! Particle estimates for the rotating columns. Coordinates at a rotation
are in units of its square side (four times its radius). The vertical
coordinate is a real lift. The color tests are periodic of period one. -/

noncomputable section
namespace Bressan.Pairs
open Set MeasureTheory

/-- The two open half-periods, excluding seams. -/
def Low (y : ℝ) : Prop := 0 < Int.fract y ∧ Int.fract y < 1/2
def High (y : ℝ) : Prop := 1/2 < Int.fract y ∧ Int.fract y < 1

def Opposite (y z : ℝ) : Prop := (Low y ∧ High z) ∨ (High y ∧ Low z)

def Collar (w : ℝ) : Set ℝ :=
  (Icc 0 w ∪ Icc (1/2-w) (1/2+w)) ∪ Icc (1-w) 1

/-- Signed separation in the chosen lift, with error at most w. -/
def NearHalf (y z w : ℝ) : Prop :=
  ∃ err : ℝ, |err| ≤ w ∧ (z-y = 1/2 + err ∨ z-y = -(1/2) + err)

private theorem fract_at (z a : ℝ) (k : ℤ) (hz : z = a + k)
    (h : 0 ≤ a ∧ a < 1) : Int.fract z = a := by
  rw [hz, Int.fract_add_intCast, Int.fract_eq_self.mpr h]

private theorem plus_half_opposite {y z w err : ℝ} (he : |err| ≤ w)
    (hz : z-y = 1/2 + err) (hc : Int.fract y ∉ Collar w) : Opposite y z := by
  rcases abs_le.mp he with ⟨hem, hep⟩
  have hy := Int.fract_add_floor y
  have fy0 := Int.fract_nonneg y
  have fy1 := Int.fract_lt_one y
  simp only [Collar, mem_union, mem_Icc, not_or] at hc
  rcases hc with ⟨⟨hleft, hmid⟩, hright⟩
  have hl : w < Int.fract y := lt_of_not_ge (fun h => hleft ⟨fy0,h⟩)
  have hr : Int.fract y < 1-w := lt_of_not_ge (fun h => hright ⟨h,fy1.le⟩)
  by_cases h : Int.fract y < 1/2-w
  · have hf := fract_at z (Int.fract y + 1/2 + err) ⌊y⌋ (by linarith)
                   ⟨by linarith, by linarith⟩
    left
    unfold Low High
    rw [hf]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · have hh : 1/2+w < Int.fract y := lt_of_not_ge (fun h' => hmid ⟨le_of_not_gt h,h'⟩)
    have hf := fract_at z (Int.fract y - 1/2 + err) (⌊y⌋+1)
                   (by push_cast; linarith) ⟨by linarith, by linarith⟩
    right
    unfold Low High
    rw [hf]
    exact ⟨⟨by linarith, fy1⟩, ⟨by linarith, by linarith⟩⟩

theorem opposite_outside_collar {y z w : ℝ} (h : NearHalf y z w)
    (hc : Int.fract y ∉ Collar w) : Opposite y z := by
  rcases h with ⟨err, he, h | h⟩
  · exact plus_half_opposite he h hc
  · have h' := plus_half_opposite (z := z+1) he (by linarith) hc
    simpa [Opposite, Low, High] using h'

theorem volume_collar_le {w : ℝ} (hw : 0 ≤ w) :
    volume (Collar w) ≤ ENNReal.ofReal (4*w) := by
  unfold Collar
  calc
    _ ≤ volume (Icc 0 w ∪ Icc (1/2-w) (1/2+w)) + volume (Icc (1-w) 1) :=
      measure_union_le _ _
    _ ≤ (volume (Icc 0 w) + volume (Icc (1/2-w) (1/2+w))) + volume (Icc (1-w) 1) :=
      add_le_add_left (measure_union_le _ _) _
    _ = _ := by
      rw [Real.volume_Icc, Real.volume_Icc, Real.volume_Icc]
      rw [← ENNReal.ofReal_add (by linarith) (by linarith),
          ← ENNReal.ofReal_add (by linarith) (by linarith)]
      congr 1
      ring

/-- The actual quarter-turn on a lifted unit-width column. -/
def turn (p : ℝ × ℝ) : ℝ × ℝ := (1 - Int.fract p.2, (⌊p.2⌋ : ℝ) + p.1)

/-- Apply the positive correction to the right half, then express the point
in the parent chart. The child starts at horizontal coordinate offset. -/
def promote (B offset : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (offset + (turn p).1 / B,
    ((turn p).2 + (if (1/2 : ℝ) < (turn p).1 then B/2 else 0))/B)

theorem turn_vertical_error {p q : ℝ × ℝ} (hp : p.1 ∈ Icc 0 1)
    (hq : q.1 ∈ Icc 0 1) (hd : |q.2-p.2| ≤ 1) :
    |(turn q).2 - (turn p).2| ≤ 2 := by
  have lo := Int.floor_mono (show p.2-1 ≤ q.2 by linarith [(abs_le.mp hd).1])
  have hi := Int.floor_mono (show q.2 ≤ p.2+1 by linarith [(abs_le.mp hd).2])
  rw [Int.floor_sub_one] at lo
  rw [Int.floor_add_one] at hi
  have hlo : (⌊p.2⌋ : ℝ) - 1 ≤ (⌊q.2⌋ : ℝ) := by exact_mod_cast lo
  have hhi : (⌊q.2⌋ : ℝ) ≤ (⌊p.2⌋ : ℝ) + 1 := by exact_mod_cast hi
  change |((⌊q.2⌋ : ℝ) + q.1) - ((⌊p.2⌋ : ℝ) + p.1)| ≤ 2
  exact abs_le.mpr ⟨by linarith [hp.2, hq.1], by linarith [hp.1, hq.2]⟩

theorem promote_separation {B off : ℝ} (hB : 4 ≤ B) {p q : ℝ × ℝ}
    (hp : p.1 ∈ Icc 0 1) (hq : q.1 ∈ Icc 0 1)
    (h : NearHalf p.2 q.2 (2/B)) (hc : Int.fract p.2 ∉ Collar (2/B)) :
    NearHalf (promote B off p).2 (promote B off q).2 (2/B) := by
  have hB' : 0 < B := by linarith
  have hw : 2/B ≤ 1/2 := (div_le_iff₀ hB').mpr (by linarith)
  have hd : |q.2-p.2| ≤ 1 := by
    rcases h with ⟨err, he, h | h⟩ <;> rw [h] <;>
      exact abs_le.mpr ⟨by linarith [(abs_le.mp he).1], by linarith [(abs_le.mp he).2]⟩
  refine ⟨((turn q).2-(turn p).2)/B, ?_, ?_⟩
  · rw [abs_div, abs_of_pos hB']
    exact div_le_div_of_nonneg_right (turn_vertical_error hp hq hd) hB'.le
  · obtain (⟨hpl,hqh⟩ | ⟨hph,hql⟩) := opposite_outside_collar h hc
    · have H : (1/2 : ℝ) < (turn p).1 := by change 1/2 < 1-Int.fract p.2; linarith [hpl.2]
      have K : ¬ (1/2 : ℝ) < (turn q).1 := by change ¬ 1/2 < 1-Int.fract q.2; linarith [hqh.1]
      right
      simp only [promote, if_pos H, if_neg K, add_zero]
      field_simp; ring
    · have H : ¬ (1/2 : ℝ) < (turn p).1 := by change ¬ 1/2 < 1-Int.fract p.2; linarith [hph.1]
      have K : (1/2 : ℝ) < (turn q).1 := by change 1/2 < 1-Int.fract q.2; linarith [hql.2]
      left
      simp only [promote, if_neg H, if_pos K, add_zero]
      field_simp; ring

/-- Horizontal placement of the child column in its parent. -/
def ValidOffset (B off : ℝ) : Prop := 0 ≤ off ∧ off + 1/B ≤ 1

theorem promote_horizontal {B off : ℝ} (hB : 0 < B) (ho : ValidOffset B off)
    (p : ℝ × ℝ) : (promote B off p).1 ∈ Icc 0 1 := by
  have h₀ := Int.fract_nonneg p.2
  have h₁ := Int.fract_lt_one p.2
  change 0 ≤ off + (1-Int.fract p.2)/B ∧ off + (1-Int.fract p.2)/B ≤ 1
  constructor
  · exact add_nonneg ho.1 (div_nonneg (by linarith) hB.le)
  · exact (add_le_add_right (div_le_div_of_nonneg_right (by linarith : 1-Int.fract p.2 ≤ 1) hB.le) off).trans ho.2

/-- The sequence of explicit quarter-turns and positive kicks. The chart
offsets may vary with the original leaf pair. -/
def trajectory (B : ℝ) (off : ℕ → ℝ) (p : ℝ × ℝ) : ℕ → ℝ × ℝ
  | 0 => p
  | n+1 => promote B (off n) (trajectory B off p n)

theorem leaf_separation {B y : ℝ} (hB : 0 < B) : NearHalf y (y+1/2) (2/B) := by
  refine ⟨0, by simpa using (div_nonneg (by norm_num : (0:ℝ) ≤ 2) hB.le), Or.inl ?_⟩
  ring

theorem trajectory_separation {B : ℝ} (hB : 4 ≤ B) (off : ℕ → ℝ)
    {p q : ℝ × ℝ} (hp : p.1 ∈ Icc 0 1) (hq : q.1 ∈ Icc 0 1)
    (hleaf : NearHalf p.2 q.2 (2/B)) (J : ℕ)
    (ho : ∀ i < J, ValidOffset B (off i))
    (hc : ∀ i < J, Int.fract (trajectory B off p i).2 ∉ Collar (2/B)) :
    NearHalf (trajectory B off p J).2 (trajectory B off q J).2 (2/B) := by
  have hB' : 0 < B := by linarith
  induction J with
  | zero => exact hleaf
  | succ J ih =>
    have inside (v : ℝ × ℝ) (hv : v.1 ∈ Icc 0 1) : (trajectory B off v J).1 ∈ Icc 0 1 := by
      cases J with
      | zero => exact hv
      | succ j => exact promote_horizontal hB' (ho j (by omega)) _
    exact promote_separation hB (inside p hp) (inside q hq)
      (ih (fun i hi => ho i (by omega)) (fun i hi => hc i (by omega))) (hc J (by omega))

theorem opposite_colors {y z : ℝ} (h : Opposite y z) : ¬ (Low y ↔ Low z) := by
  rintro eq
  rcases h with ⟨hy,hz⟩ | ⟨hy,hz⟩
  · exact (not_lt_of_ge hz.1.le) (eq.mp hy).2
  · exact (not_lt_of_ge hy.1.le) (eq.mpr hz).2

theorem terminal_colors {B : ℝ} (hB : 4 ≤ B) (off : ℕ → ℝ)
    {p q : ℝ × ℝ} (hp : p.1 ∈ Icc 0 1) (hq : q.1 ∈ Icc 0 1)
    (hleaf : NearHalf p.2 q.2 (2/B)) (J : ℕ)
    (ho : ∀ i < J, ValidOffset B (off i))
    (hc : ∀ i ≤ J, Int.fract (trajectory B off p i).2 ∉ Collar (2/B)) :
    ¬ (Low (trajectory B off p J).2 ↔ Low (trajectory B off q J).2) := by
  exact opposite_colors (opposite_outside_collar
    (trajectory_separation hB off hp hq hleaf J ho (fun i hi => hc i hi.le)) (hc J le_rfl))

theorem measurableSet_collar (w : ℝ) : MeasurableSet (Collar w) :=
  (measurableSet_Icc.union measurableSet_Icc).union measurableSet_Icc

/-- Count failed pairs using the first marginal of the normalized row phase.
The marginal is evaluated before discarding any particles at earlier stages. -/
theorem failed_pairs_mass {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {B : ℝ} (hB : 4 ≤ B) (J : ℕ) (off : α → ℕ → ℝ) (p q : α → ℝ × ℝ)
    (hp : ∀ a, (p a).1 ∈ Icc 0 1) (hq : ∀ a, (q a).1 ∈ Icc 0 1)
    (hleaf : ∀ a, NearHalf (p a).2 (q a).2 (2/B))
    (hoff : ∀ a i, i < J → ValidOffset B (off a i))
    (hphase : ∀ i ≤ J, AEMeasurable (fun a => Int.fract (trajectory B (off a) (p a) i).2) μ)
    (hdom : ∀ i ≤ J, μ.map (fun a => Int.fract (trajectory B (off a) (p a) i).2) ≤ volume) :
    μ {a | Low (trajectory B (off a) (p a) J).2 ↔ Low (trajectory B (off a) (q a) J).2}
      ≤ (J+1 : ℕ) * ENNReal.ofReal (8/B) := by
  classical
  let bad (i : ℕ) := {a | Int.fract (trajectory B (off a) (p a) i).2 ∈ Collar (2/B)}
  have sub : {a | Low (trajectory B (off a) (p a) J).2 ↔ Low (trajectory B (off a) (q a) J).2}
      ⊆ ⋃ i ∈ Finset.range (J+1), bad i := by
    intro a ha
    by_contra hn
    apply terminal_colors hB (off a) (hp a) (hq a) (hleaf a) J (hoff a) _ ha
    intro i hi hb
    exact hn (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨Finset.mem_range.mpr (by omega), hb⟩⟩)
  have bound (i : ℕ) (hi : i ∈ Finset.range (J+1)) : μ (bad i) ≤ ENNReal.ofReal (8/B) := by
    have hj : i ≤ J := by simpa using hi
    let f := fun a => Int.fract (trajectory B (off a) (p a) i).2
    change μ (f ⁻¹' Collar (2/B)) ≤ _
    rw [← Measure.map_apply_of_aemeasurable (hphase i hj) (measurableSet_collar _)]
    calc
      _ ≤ volume (Collar (2/B)) := hdom i hj _
      _ ≤ ENNReal.ofReal (4*(2/B)) := volume_collar_le (by positivity)
      _ = _ := by congr 1; ring
  calc
    _ ≤ _ := measure_mono sub
    _ ≤ _ := measure_biUnion_finset_le _ _
    _ ≤ ∑ _i ∈ Finset.range (J+1), ENNReal.ofReal (8/B) := Finset.sum_le_sum bound
    _ = _ := by simp [nsmul_eq_mul]


/-- Coordinates before and after a physical column event. -/
def chart (left side : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((p.1-left)/side, p.2/side)

def physicalTurn (left side : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let row := (⌊p.2/side⌋ : ℝ)*side
  (left+side-(p.2-row), row+(p.1-left))

def physicalKick (B left side : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1, p.2 + if left+side/2 < p.1 then B*side/2 else 0)

theorem chart_turn (left : ℝ) {side : ℝ} (hs : 0 < side) (p : ℝ × ℝ) :
    chart left side (physicalTurn left side p) = turn (chart left side p) := by
  apply Prod.ext
  · change (left+side-(p.2-(⌊p.2/side⌋ : ℝ)*side)-left)/side = 1-Int.fract (p.2/side)
    rw [Int.fract]
    field_simp
    ring
  · change ((⌊p.2/side⌋ : ℝ)*side+(p.1-left))/side = (⌊p.2/side⌋ : ℝ)+(p.1-left)/side
    field_simp

/-- Exact conjugacy of a physical square rotation and its ensuing positive
translation with the operation iterated by trajectory_separation. -/
theorem chart_physical_event {B side : ℝ} (hB : 0 < B) (hs : 0 < side)
    (parent left : ℝ) (p : ℝ × ℝ) :
    chart parent (B*side) (physicalKick B left side (physicalTurn left side p)) =
      promote B ((left-parent)/(B*side)) (chart left side p) := by
  have C := chart_turn left hs p
  let t := physicalTurn left side p
  change chart parent (B*side) (physicalKick B left side t) = _
  change chart left side t = _ at C
  unfold promote
  rw [← C]
  have test : (1/2 : ℝ) < (t.1-left)/side ↔ left+side/2 < t.1 := by
    rw [lt_div_iff₀ hs]
    constructor <;> intro H <;> linarith
  apply Prod.ext
  · change (t.1-parent)/(B*side) = (left-parent)/(B*side) + ((t.1-left)/side)/B
    field_simp; ring
  · change (t.2 + (if left+side/2<t.1 then B*side/2 else 0))/(B*side) =
      (t.2/side + (if 1/2 < (t.1-left)/side then B/2 else 0))/B
    simp only [test]
    split_ifs <;> field_simp <;> ring

theorem child_offset {B k : ℕ} (hk : k < B) : ValidOffset (B:ℝ) ((k:ℝ)/B) := by
  have hB : 0 < (B:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hk)
  have hk' : (k:ℝ)+1 ≤ B := by exact_mod_cast hk
  exact ⟨by positivity, by rw [← add_div, div_le_iff₀ hB]; simpa using hk'⟩

theorem first_leaf_pulse {B : ℝ} (hB : 0 < B) (y : ℝ) :
    NearHalf (y/(4*B)) ((y+2*B)/(4*B)) (2/B) := by
  have he : (y+2*B)/(4*B) = y/(4*B)+1/2 := by field_simp; ring
  rw [he]
  exact leaf_separation hB

end Bressan.Pairs
