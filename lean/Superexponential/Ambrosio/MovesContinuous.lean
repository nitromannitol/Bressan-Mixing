import Superexponential.Ambrosio.Moves

/-!
# The moves are continuous in measure

`movesContinuousInMeasure : MovesContinuousInMeasure`. Each move is an isometry of the torus (with
the max of the two circle distances) on each of its two pieces. Hence the points `z` at which the
move fails to be `η`-continuous at scale `ρ ≤ η` lie within `ρ` of the boundary of a piece: the
two vertical circles at the ends of the column for a shift, and the circle of radius `ℓ / 2` about
the center, in the torus metric, for a turn. These sets have area at most `8ρ`.
-/

noncomputable section

open Set MeasureTheory

namespace Superexponential.Ambrosio.Moves

/-! ### From isometry on pieces to the boundary -/

theorem subset_of_isometry_on_pieces {f : TwoTorus → TwoTorus} {S : Set TwoTorus}
    (hS : ∀ z w, (z ∈ S ↔ w ∈ S) → dist (f z) (f w) = dist z w) {ρ η : ℝ} (h : ρ ≤ η) :
    {z | ∃ w, dist z w < ρ ∧ η ≤ dist (f z) (f w)} ⊆
      {z | ∃ w, dist z w < ρ ∧ ¬(z ∈ S ↔ w ∈ S)} := by
  rintro z ⟨w, hd, hη⟩
  refine ⟨w, hd, fun hiff => ?_⟩
  have := hS z w hiff
  linarith

/-! ### Areas of thin annuli on the circle -/

theorem volume_circle_le_one (U : Set UnitAddCircle) : volume U ≤ 1 := by
  calc volume U ≤ volume (univ : Set UnitAddCircle) := measure_mono (subset_univ _)
    _ = 1 := by simp [AddCircle.measure_univ]

theorem volume_annulus_le (x : UnitAddCircle) {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    volume (Metric.closedBall x r₂ \ Metric.closedBall x r₁) ≤ ENNReal.ofReal (2 * (r₂ - r₁)) := by
  rw [measure_sdiff (Metric.closedBall_subset_closedBall h)
    Metric.isClosed_closedBall.measurableSet.nullMeasurableSet
    ((measure_mono (subset_univ _)).trans_lt (by simp [AddCircle.measure_univ])).ne,
    AddCircle.volume_closedBall, AddCircle.volume_closedBall]
  by_cases hb : 0 ≤ min 1 (2 * r₁)
  · rw [← ENNReal.ofReal_sub _ hb]
    apply ENNReal.ofReal_le_ofReal
    rcases le_total 1 (2 * r₂) with h2 | h2 <;> rcases le_total 1 (2 * r₁) with h1 | h1 <;>
      simp [*] <;> linarith
  · rw [ENNReal.ofReal_of_nonpos (not_le.1 hb).le, tsub_zero]
    apply ENNReal.ofReal_le_ofReal
    have : 2 * r₁ < 0 := by
      by_contra hn
      exact hb (le_min zero_le_one (not_lt.1 hn))
    linarith [min_le_right 1 (2 * r₂)]

/-! ### The boundary of a column -/

theorem arc_boundary {α β ρ : ℝ} {x y : UnitAddCircle}
    (hxy : dist x y < ρ)
    (hne : ¬(x ∈ (fun t : ℝ => (t : UnitAddCircle)) '' Icc α β ↔
      y ∈ (fun t : ℝ => (t : UnitAddCircle)) '' Icc α β)) :
    dist x (α : UnitAddCircle) < ρ ∨ dist x (β : UnitAddCircle) < ρ := by
  by_cases hx : x ∈ (fun t : ℝ => (t : UnitAddCircle)) '' Icc α β
  · have hy : y ∉ (fun t : ℝ => (t : UnitAddCircle)) '' Icc α β := fun h => hne ⟨fun _ => h, fun _ => hx⟩
    obtain ⟨t, ht, rfl⟩ := hx
    obtain ⟨u, hu, rfl⟩ := dist_coe_lt_iff.1 (by rwa [dist_comm] at hxy)
    have hu' : u ∉ Icc α β := fun h => hy ⟨u, h, rfl⟩
    rw [abs_lt] at hu
    rcases not_and_or.1 hu' with h | h
    · left
      exact dist_coe_lt_iff.2 ⟨t, by rw [abs_lt]; constructor <;> linarith [ht.1, not_le.1 h], rfl⟩
    · right
      exact dist_coe_lt_iff.2 ⟨t, by rw [abs_lt]; constructor <;> linarith [ht.2, not_le.1 h], rfl⟩
  · have hy : y ∈ (fun t : ℝ => (t : UnitAddCircle)) '' Icc α β := by
      by_contra h; exact hne ⟨fun a => absurd a hx, fun a => absurd a h⟩
    obtain ⟨t, ht, rfl⟩ := hy
    obtain ⟨u, hu, rfl⟩ := dist_coe_lt_iff.1 hxy
    have hu' : u ∉ Icc α β := fun h => hx ⟨u, h, rfl⟩
    rw [abs_lt] at hu
    rcases not_and_or.1 hu' with h | h
    · left
      exact dist_coe_lt_iff.2 ⟨u, by rw [abs_lt]; constructor <;> linarith [ht.1, not_le.1 h], rfl⟩
    · right
      exact dist_coe_lt_iff.2 ⟨u, by rw [abs_lt]; constructor <;> linarith [ht.2, not_le.1 h], rfl⟩

theorem shift_dist (α β s : ℝ) (z w : TwoTorus) (h : z ∈ column α β ↔ w ∈ column α β) :
    dist ((Move.shift α β s).map z) ((Move.shift α β s).map w) = dist z w := by
  classical
  by_cases hz : z ∈ column α β
  · have hw := h.1 hz
    simp only [Move.map, hz, hw, if_true]
    rw [Prod.dist_eq, Prod.dist_eq, dist_add_right]
  · have hw : w ∉ column α β := fun a => hz (h.2 a)
    simp [Move.map, hz, hw]

theorem shift_bad_volume (α β ρ : ℝ) (hρ : 0 < ρ) :
    volume {z : TwoTorus | ∃ w, dist z w < ρ ∧ ¬(z ∈ column α β ↔ w ∈ column α β)} ≤
      ENNReal.ofReal (4 * ρ) := by
  let U : Set UnitAddCircle := Metric.closedBall (α : UnitAddCircle) ρ ∪
    Metric.closedBall (β : UnitAddCircle) ρ
  have sub : {z : TwoTorus | ∃ w, dist z w < ρ ∧ ¬(z ∈ column α β ↔ w ∈ column α β)} ⊆
      U ×ˢ (univ : Set UnitAddCircle) := by
    rintro z ⟨w, hd, hne⟩
    refine ⟨?_, trivial⟩
    have h1 : dist z.1 w.1 < ρ := lt_of_le_of_lt (by rw [Prod.dist_eq]; exact le_max_left _ _) hd
    rcases arc_boundary h1 hne with h | h
    · exact Or.inl h.le
    · exact Or.inr h.le
  refine (measure_mono sub).trans ?_
  have hu : volume (univ : Set UnitAddCircle) = 1 := by simp [AddCircle.measure_univ]
  rw [Measure.volume_eq_prod, Measure.prod_prod, hu, mul_one]
  refine (measure_union_le _ _).trans ?_
  have hb := fun x : UnitAddCircle => by
    have := AddCircle.volume_closedBall (T := 1) (x := x) ρ
    exact this.le.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _))
  calc _ ≤ ENNReal.ofReal (2 * ρ) + ENNReal.ofReal (2 * ρ) := add_le_add (hb _) (hb _)
    _ = ENNReal.ofReal (4 * ρ) := by
        rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; ring_nf

/-! ### The boundary of a square -/

theorem turn_dist (a₁ a₂ ℓ : ℝ) (ccw : Bool) (z w : TwoTorus)
    (h : z ∈ square a₁ a₂ ℓ ↔ w ∈ square a₁ a₂ ℓ) :
    dist ((Move.turn a₁ a₂ ℓ ccw).map z) ((Move.turn a₁ a₂ ℓ ccw).map w) = dist z w := by
  classical
  by_cases hz : z ∈ square a₁ a₂ ℓ
  · have hw := h.1 hz
    simp only [Move.map, hz, hw, if_true]
    exact quarterTurn_dist _ _ _ _
  · have hw : w ∉ square a₁ a₂ ℓ := fun a => hz (h.2 a)
    simp [Move.map, hz, hw]

theorem turn_bad_volume (a₁ a₂ ℓ ρ : ℝ) (hρ : 0 < ρ) :
    volume {z : TwoTorus | ∃ w, dist z w < ρ ∧
      ¬(z ∈ square a₁ a₂ ℓ ↔ w ∈ square a₁ a₂ ℓ)} ≤ ENNReal.ofReal (8 * ρ) := by
  set c := center a₁ a₂ ℓ with hc
  set r := ℓ / 2 with hr
  let A : Set UnitAddCircle := Metric.closedBall c.1 (r + ρ) \ Metric.closedBall c.1 (r - ρ)
  let B : Set UnitAddCircle := Metric.closedBall c.2 (r + ρ) \ Metric.closedBall c.2 (r - ρ)
  have sub : {z : TwoTorus | ∃ w, dist z w < ρ ∧ ¬(z ∈ square a₁ a₂ ℓ ↔ w ∈ square a₁ a₂ ℓ)} ⊆
      A ×ˢ Metric.closedBall c.2 (r + ρ) ∪ Metric.closedBall c.1 (r + ρ) ×ˢ B := by
    rintro z ⟨w, hd, hne⟩
    rw [square_eq_ball, Metric.mem_ball, Metric.mem_ball] at hne
    have hD : r - ρ < dist z c ∧ dist z c < r + ρ := by
      have h1 := dist_triangle z w c
      have h2 := dist_triangle w z c
      rw [dist_comm w z] at h2
      by_cases hz : dist z c < r
      · have hw : ¬ dist w c < r := fun a => hne ⟨fun _ => a, fun _ => hz⟩
        constructor <;> linarith [not_lt.1 hw]
      · have hw : dist w c < r := by
          by_contra a; exact hne ⟨fun h => absurd h hz, fun h => absurd h a⟩
        constructor <;> linarith [not_lt.1 hz]
    rw [Prod.dist_eq] at hD
    obtain ⟨hD1, hD2⟩ := hD
    rw [max_lt_iff] at hD2
    rcases lt_max_iff.1 hD1 with h | h
    · left
      exact ⟨⟨(Metric.mem_closedBall.2 hD2.1.le), fun a => absurd (Metric.mem_closedBall.1 a) (not_le.2 h)⟩,
        Metric.mem_closedBall.2 hD2.2.le⟩
    · right
      exact ⟨Metric.mem_closedBall.2 hD2.1.le, ⟨Metric.mem_closedBall.2 hD2.2.le,
        fun a => absurd (Metric.mem_closedBall.1 a) (not_le.2 h)⟩⟩
  refine (measure_mono sub).trans ((measure_union_le _ _).trans ?_)
  rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.prod_prod]
  have hA := volume_annulus_le c.1 (show r - ρ ≤ r + ρ by linarith)
  have hB := volume_annulus_le c.2 (show r - ρ ≤ r + ρ by linarith)
  have e : 2 * (r + ρ - (r - ρ)) = 4 * ρ := by ring
  rw [e] at hA hB
  calc _ ≤ ENNReal.ofReal (4 * ρ) * 1 + 1 * ENNReal.ofReal (4 * ρ) :=
        add_le_add (mul_le_mul' hA (volume_circle_le_one _)) (mul_le_mul' (volume_circle_le_one _) hB)
    _ = ENNReal.ofReal (8 * ρ) := by
        rw [mul_one, one_mul, ← two_mul, show (2 : ENNReal) = ENNReal.ofReal 2 by simp,
          ← ENNReal.ofReal_mul (by norm_num)]
        ring_nf

end Superexponential.Ambrosio.Moves

namespace Superexponential.Ambrosio

open Moves in
/-- **The moves are continuous in measure** (`MovesContinuousInMeasure`). -/
theorem movesContinuousInMeasure : MovesContinuousInMeasure := by
  intro m hm η hη
  refine ⟨η / 8, by positivity, ?_⟩
  have hρ : 0 < η / 8 := by positivity
  cases m with
  | shift α β s =>
    refine (measure_mono (subset_of_isometry_on_pieces (shift_dist α β s)
      (by linarith : η / 8 ≤ η))).trans ((shift_bad_volume α β _ hρ).trans ?_)
    exact ENNReal.ofReal_le_ofReal (by linarith)
  | turn a₁ a₂ ℓ ccw =>
    refine (measure_mono (subset_of_isometry_on_pieces (turn_dist a₁ a₂ ℓ ccw)
      (by linarith : η / 8 ≤ η))).trans ((turn_bad_volume a₁ a₂ ℓ _ hρ).trans ?_)
    exact ENNReal.ofReal_le_ofReal (by linarith)

end Superexponential.Ambrosio
