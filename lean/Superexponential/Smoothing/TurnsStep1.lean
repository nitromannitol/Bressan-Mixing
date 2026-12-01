import Superexponential.Smoothing.TurnsBasic

/-! # A turn increases the logarithm of the truncated distance little on average

Step 1 of the proof of Lemma 4 of the paper *Mixing by turns and shears*. A turn agrees with an
isometry on its rectangle `Z` and fixes the rest of the torus, so it changes the distance of a pair
only if it moves exactly one of the two points, by at most the diagonal of `Z`. Few points lie close
to the boundary of `Z`, so for every measure with marginals at most Lebesgue measure the average
increase of `log d_ε` is at most `10` times the cost of the turn.

The area estimate near the boundary differs from the layer-cake argument of the paper. A turn
moves each point of `Z` by at most `c = 3s/2`, where `s` is the longer side. The logarithm of
`1 + c/δ`, for `δ` the distance to the boundary of the open rectangle, is at most the sum of the
corresponding logarithms for the distances to the boundaries of the two sides, and each of these is
integrated with `∫₀^a log (1 + c/u) du ≤ a log (1 + c/a) + a`. Concavity of the logarithm gives
`t log (1 + 3s/t) ≤ s log 4` for `0 < t ≤ s`, and `log 4 < 3/2`.

Adapted from `lean/Bressan/TurnsStep1.lean`,
in the formalization of the earlier papers in this repository.
-/
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace Superexponential.Smoothing.Turns

namespace Step1

/-! ### Representatives of points of the circle -/

/-- The representative in `[a, a + 1)` of a point of `ℝ/ℤ`. -/
def rep (a : ℝ) (θ : UnitAddCircle) : ℝ := (AddCircle.equivIco 1 a θ : ℝ)

theorem rep_mem (a : ℝ) (θ : UnitAddCircle) : rep a θ ∈ Ico a (a + 1) :=
  (AddCircle.equivIco 1 a θ).2

theorem coe_rep (a : ℝ) (θ : UnitAddCircle) : ((rep a θ : ℝ) : UnitAddCircle) = θ :=
  AddCircle.coe_equivIco

theorem rep_coe {a x : ℝ} (hx : x ∈ Ico a (a + 1)) : rep a (x : UnitAddCircle) = x := by
  simp only [rep, AddCircle.equivIco_coe_eq hx]

theorem measurable_rep (a : ℝ) : Measurable (rep a) :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIco 1 a).measurable

/-- A point of the torus lies in `rect a₁ a₂ s₁ s₂`, for sides at most `1`, if and only if its
representatives in `[a₁, a₁ + 1)` and in `[a₂, a₂ + 1)` lie in the open sides. -/
theorem mem_rect_iff {a₁ a₂ s₁ s₂ : ℝ} (h₁ : s₁ ≤ 1) (h₂ : s₂ ≤ 1) (z : TwoTorus) :
    z ∈ rect a₁ a₂ s₁ s₂ ↔ rep a₁ z.1 ∈ Ioo a₁ (a₁ + s₁) ∧ rep a₂ z.2 ∈ Ioo a₂ (a₂ + s₂) := by
  constructor
  · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    have hx' : x ∈ Ico a₁ (a₁ + 1) := ⟨hx.1.le, by linarith [hx.2]⟩
    have hy' : y ∈ Ico a₂ (a₂ + 1) := ⟨hy.1.le, by linarith [hy.2]⟩
    show rep a₁ (x : UnitAddCircle) ∈ _ ∧ rep a₂ (y : UnitAddCircle) ∈ _
    rw [rep_coe hx', rep_coe hy']
    exact ⟨hx, hy⟩
  · rintro ⟨hx, hy⟩
    exact ⟨(rep a₁ z.1, rep a₂ z.2), ⟨hx, hy⟩, Prod.ext (coe_rep _ _) (coe_rep _ _)⟩

theorem measurableSet_rect {a₁ a₂ s₁ s₂ : ℝ} (h₁ : s₁ ≤ 1) (h₂ : s₂ ≤ 1) :
    MeasurableSet (rect a₁ a₂ s₁ s₂) := by
  have e : rect a₁ a₂ s₁ s₂ = (fun z : TwoTorus => rep a₁ z.1) ⁻¹' Ioo a₁ (a₁ + s₁) ∩
      (fun z : TwoTorus => rep a₂ z.2) ⁻¹' Ioo a₂ (a₂ + s₂) :=
    Set.ext (mem_rect_iff h₁ h₂)
  rw [e]
  exact ((measurable_rep a₁).comp measurable_fst measurableSet_Ioo).inter
    ((measurable_rep a₂).comp measurable_snd measurableSet_Ioo)

/-! ### The distance of the torus -/

theorem tdist_eq_dist (z w : TwoTorus) :
    tdist z w = dist (WithLp.toLp 2 z) (WithLp.toLp 2 w) := by
  rw [WithLp.prod_dist_eq_of_L2]; rfl

theorem tdist_triangle (x y z : TwoTorus) : tdist x z ≤ tdist x y + tdist y z := by
  simp only [tdist_eq_dist]; exact dist_triangle _ _ _

theorem tdist_comm (z w : TwoTorus) : tdist z w = tdist w z := by
  simp only [tdist_eq_dist]; exact dist_comm _ _

theorem truncDist_comm (ε : ℝ) (z w : TwoTorus) : truncDist ε z w = truncDist ε w z := by
  rw [truncDist, truncDist, tdist_comm]

theorem tdist_nonneg (z w : TwoTorus) : 0 ≤ tdist z w := Real.sqrt_nonneg _

theorem dist_fst_le_tdist (z w : TwoTorus) : dist z.1 w.1 ≤ tdist z w := by
  calc dist z.1 w.1 = √(dist z.1 w.1 ^ 2) := (Real.sqrt_sq dist_nonneg).symm
    _ ≤ tdist z w := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

theorem dist_snd_le_tdist (z w : TwoTorus) : dist z.2 w.2 ≤ tdist z w := by
  calc dist z.2 w.2 = √(dist z.2 w.2 ^ 2) := (Real.sqrt_sq dist_nonneg).symm
    _ ≤ tdist z w := Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

/-- The rotations of the torus are isometries. -/
theorem tdist_rotate (k : TurnKind) (p z w : TwoTorus) :
    tdist (k.rotate p z) (k.rotate p w) = tdist z w := by
  cases k <;> simp only [TurnKind.rotate, tdist, dist_eq_norm]
  · rw [show p.1 + p.1 - z.1 - (p.1 + p.1 - w.1) = -(z.1 - w.1) by abel,
      show p.2 + p.2 - z.2 - (p.2 + p.2 - w.2) = -(z.2 - w.2) by abel, norm_neg, norm_neg]
  · rw [show p.1 - (z.2 - p.2) - (p.1 - (w.2 - p.2)) = -(z.2 - w.2) by abel,
      show p.2 + (z.1 - p.1) - (p.2 + (w.1 - p.1)) = z.1 - w.1 by abel, norm_neg, add_comm]
  · rw [show p.1 + (z.2 - p.2) - (p.1 + (w.2 - p.2)) = z.2 - w.2 by abel,
      show p.2 - (z.1 - p.1) - (p.2 - (w.1 - p.1)) = -(z.1 - w.1) by abel, norm_neg, add_comm]

theorem dist_coe_le (u v : ℝ) : dist (u : UnitAddCircle) (v : UnitAddCircle) ≤ |u - v| := by
  rw [dist_eq_norm, ← QuotientAddGroup.mk_sub]
  exact QuotientAddGroup.norm_mk_le_norm

/-- A turn of `rect a₁ a₂ s₁ s₂` moves each point of the rectangle by at most `3/2` times the
longer side. -/
theorem tdist_rotate_self_le (k : TurnKind) {a₁ a₂ s₁ s₂ x y : ℝ}
    (hx : x ∈ Ioo a₁ (a₁ + s₁)) (hy : y ∈ Ioo a₂ (a₂ + s₂)) :
    tdist (k.rotate (((a₁ + s₁ / 2 : ℝ) : UnitAddCircle), ((a₂ + s₂ / 2 : ℝ) : UnitAddCircle))
      ((x : UnitAddCircle), (y : UnitAddCircle))) ((x : UnitAddCircle), (y : UnitAddCircle)) ≤
      3 / 2 * max s₁ s₂ := by
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  have m1 := le_max_left s₁ s₂
  have m2 := le_max_right s₁ s₂
  have hs : 0 ≤ max s₁ s₂ := by linarith
  set s := max s₁ s₂
  set P₁ := a₁ + s₁ / 2 with hP₁
  set P₂ := a₂ + s₂ / 2 with hP₂
  have key : dist (k.rotate ((P₁ : UnitAddCircle), (P₂ : UnitAddCircle))
      ((x : UnitAddCircle), (y : UnitAddCircle))).1 (x : UnitAddCircle) ≤ s ∧
      dist (k.rotate ((P₁ : UnitAddCircle), (P₂ : UnitAddCircle))
      ((x : UnitAddCircle), (y : UnitAddCircle))).2 (y : UnitAddCircle) ≤ s := by
    cases k
    · exact ⟨(dist_coe_le (P₁ + P₁ - x) x).trans (abs_le.2 ⟨by linarith, by linarith⟩),
        (dist_coe_le (P₂ + P₂ - y) y).trans (abs_le.2 ⟨by linarith, by linarith⟩)⟩
    · exact ⟨(dist_coe_le (P₁ - (y - P₂)) x).trans (abs_le.2 ⟨by linarith, by linarith⟩),
        (dist_coe_le (P₂ + (x - P₁)) y).trans (abs_le.2 ⟨by linarith, by linarith⟩)⟩
    · exact ⟨(dist_coe_le (P₁ + (y - P₂)) x).trans (abs_le.2 ⟨by linarith, by linarith⟩),
        (dist_coe_le (P₂ - (x - P₁)) y).trans (abs_le.2 ⟨by linarith, by linarith⟩)⟩
  obtain ⟨k1, k2⟩ := key
  have d1 := dist_nonneg (x := (k.rotate ((P₁ : UnitAddCircle), (P₂ : UnitAddCircle))
      ((x : UnitAddCircle), (y : UnitAddCircle))).1) (y := (x : UnitAddCircle))
  have d2 := dist_nonneg (x := (k.rotate ((P₁ : UnitAddCircle), (P₂ : UnitAddCircle))
      ((x : UnitAddCircle), (y : UnitAddCircle))).2) (y := (y : UnitAddCircle))
  calc _ ≤ √((3 / 2 * s) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    _ = 3 / 2 * s := Real.sqrt_sq (by positivity)

/-- For every real `u` and every point `θ` of `ℝ/ℤ`, some real `r` with `|r| = dist u θ` has
`u + r` over `θ`. -/
theorem exists_coe_add_eq (u : ℝ) (θ : UnitAddCircle) :
    ∃ r : ℝ, ((u + r : ℝ) : UnitAddCircle) = θ ∧ |r| = dist (u : UnitAddCircle) θ := by
  have hr := rep_mem (-1/2) (θ - u)
  have hcr := coe_rep (-1/2) (θ - u)
  generalize rep (-1/2) (θ - u) = r at hr hcr
  refine ⟨r, ?_, ?_⟩
  · rw [AddCircle.coe_add, hcr]; abel
  · rw [dist_comm, dist_eq_norm, ← hcr]
    symm
    apply (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2
    rw [abs_le, abs_one]
    constructor <;> linarith [hr.1, hr.2]

/-- The points of the torus at distance from `(x, y)` less than the distance from `(x, y)` to the
boundary of the open rectangle lie in `rect a₁ a₂ s₁ s₂`. -/
theorem mem_rect_of_tdist_lt {a₁ a₂ s₁ s₂ x y : ℝ} {w : TwoTorus}
    (h : tdist ((x : UnitAddCircle), (y : UnitAddCircle)) w <
      min (min (x - a₁) (a₁ + s₁ - x)) (min (y - a₂) (a₂ + s₂ - y))) :
    w ∈ rect a₁ a₂ s₁ s₂ := by
  have h1 := (dist_fst_le_tdist _ _).trans_lt (h.trans_le (min_le_left _ _))
  have h2 := (dist_snd_le_tdist _ _).trans_lt (h.trans_le (min_le_right _ _))
  obtain ⟨r, hr, hr'⟩ := exists_coe_add_eq x w.1
  obtain ⟨r', hr2, hr2'⟩ := exists_coe_add_eq y w.2
  simp only at h1 h2
  rw [← hr', lt_min_iff] at h1
  rw [← hr2', lt_min_iff] at h2
  obtain ⟨h1a, h1b⟩ := h1
  obtain ⟨h2a, h2b⟩ := h2
  have := abs_lt.1 (show |r| < x - a₁ from h1a)
  have := abs_lt.1 (show |r| < a₁ + s₁ - x from h1b)
  have := abs_lt.1 (show |r'| < y - a₂ from h2a)
  have := abs_lt.1 (show |r'| < a₂ + s₂ - y from h2b)
  exact ⟨(x + r, y + r'), ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
    Prod.ext hr hr2⟩

/-! ### The pointwise bound -/

/-- The logarithm `log (1 + c / δ)` for `δ` the distance from `x` to the boundary of the interval
`(a, a + l)`. -/
def edgeLog (a l c x : ℝ) : ℝ := Real.log (1 + c / min (x - a) (a + l - x))

theorem log_one_add_div_nonneg {c u : ℝ} (hc : 0 ≤ c) (hu : 0 ≤ u) :
    0 ≤ Real.log (1 + c / u) :=
  Real.log_nonneg (by have := div_nonneg hc hu; linarith)

theorem edgeLog_nonneg {a l c x : ℝ} (hc : 0 ≤ c) (hx : x ∈ Ioo a (a + l)) :
    0 ≤ edgeLog a l c x :=
  log_one_add_div_nonneg hc (le_min (by linarith [hx.1]) (by linarith [hx.2]))

theorem measurable_edgeLog (a l c : ℝ) : Measurable (edgeLog a l c) := by
  unfold edgeLog
  fun_prop

/-- The bound for the increase of `log d_ε` under a turn of `rect a₁ a₂ s₁ s₂` that moves points
by at most `c`: zero outside the rectangle. -/
def bound (a₁ a₂ s₁ s₂ c : ℝ) (z : TwoTorus) : ℝ :=
  (rect a₁ a₂ s₁ s₂).indicator
    (fun z => edgeLog a₁ s₁ c (rep a₁ z.1) + edgeLog a₂ s₂ c (rep a₂ z.2)) z

theorem bound_nonneg {a₁ a₂ s₁ s₂ c : ℝ} (h₁ : s₁ ≤ 1) (h₂ : s₂ ≤ 1) (hc : 0 ≤ c)
    (z : TwoTorus) : 0 ≤ bound a₁ a₂ s₁ s₂ c z := by
  unfold bound
  by_cases hz : z ∈ rect a₁ a₂ s₁ s₂
  · rw [Set.indicator_of_mem hz]
    obtain ⟨hx, hy⟩ := (mem_rect_iff h₁ h₂ z).1 hz
    exact add_nonneg (edgeLog_nonneg hc hx) (edgeLog_nonneg hc hy)
  · rw [Set.indicator_of_notMem hz]

theorem measurable_bound {a₁ a₂ s₁ s₂ c : ℝ} (h₁ : s₁ ≤ 1) (h₂ : s₂ ≤ 1) :
    Measurable (bound a₁ a₂ s₁ s₂ c) :=
  (((measurable_edgeLog a₁ s₁ c).comp ((measurable_rep a₁).comp measurable_fst)).add
    ((measurable_edgeLog a₂ s₂ c).comp ((measurable_rep a₂).comp measurable_snd))).indicator
    (measurableSet_rect h₁ h₂)

/-- If a point `z'` lies within `c` of the point `(x, y)` of the open rectangle and `w` lies
outside the rectangle, then `log (d_ε(z', w) / d_ε((x, y), w))` is at most the sum of the
logarithms `log (1 + c / δ)` for the distances `δ` from `x` and from `y` to the boundaries of the
sides. -/
theorem log_ratio_le {ε c a₁ a₂ s₁ s₂ x y : ℝ} (hε : 0 < ε) (hc : 0 ≤ c)
    (hx : x ∈ Ioo a₁ (a₁ + s₁)) (hy : y ∈ Ioo a₂ (a₂ + s₂)) {z' w : TwoTorus}
    (hz' : tdist z' ((x : UnitAddCircle), (y : UnitAddCircle)) ≤ c)
    (hw : w ∉ rect a₁ a₂ s₁ s₂) :
    Real.log (truncDist ε z' w / truncDist ε ((x : UnitAddCircle), (y : UnitAddCircle)) w) ≤
      edgeLog a₁ s₁ c x + edgeLog a₂ s₂ c y := by
  set z : TwoTorus := ((x : UnitAddCircle), (y : UnitAddCircle))
  set m₁ := min (x - a₁) (a₁ + s₁ - x)
  set m₂ := min (y - a₂) (a₂ + s₂ - y)
  set δ := min m₁ m₂
  have hm₁ : 0 < m₁ := lt_min (by linarith [hx.1]) (by linarith [hx.2])
  have hm₂ : 0 < m₂ := lt_min (by linarith [hy.1]) (by linarith [hy.2])
  have hδ : 0 < δ := lt_min hm₁ hm₂
  have hzw : δ ≤ tdist z w := not_lt.1 fun h => hw (mem_rect_of_tdist_lt h)
  set T := truncDist ε z w
  have hT1 : tdist z w ≤ T := le_max_left _ _
  have hT2 : ε ≤ T := le_max_right _ _
  have hTδ : δ ≤ T := hzw.trans hT1
  have hT : 0 < T := hδ.trans_le hTδ
  have hnum : truncDist ε z' w ≤ T + c := by
    refine max_le ?_ (by linarith)
    calc tdist z' w ≤ tdist z' z + tdist z w := tdist_triangle _ _ _
      _ ≤ T + c := by linarith
  have hpos : 0 < truncDist ε z' w := hε.trans_le (le_max_right _ _)
  have hcδ : c ≤ c / δ * T := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
    exact mul_le_mul_of_nonneg_left hTδ hc
  have hratio : truncDist ε z' w / T ≤ 1 + c / δ := by
    rw [div_le_iff₀ hT]
    nlinarith
  calc Real.log (truncDist ε z' w / T) ≤ Real.log (1 + c / δ) :=
        Real.log_le_log (div_pos hpos hT) hratio
    _ ≤ edgeLog a₁ s₁ c x + edgeLog a₂ s₂ c y := by
      have e1 : 0 ≤ edgeLog a₁ s₁ c x := edgeLog_nonneg hc hx
      have e2 : 0 ≤ edgeLog a₂ s₂ c y := edgeLog_nonneg hc hy
      rcases min_choice m₁ m₂ with h | h
      · have : Real.log (1 + c / δ) = edgeLog a₁ s₁ c x := by
          simp only [δ, h, edgeLog, m₁]
        linarith
      · have : Real.log (1 + c / δ) = edgeLog a₂ s₂ c y := by
          simp only [δ, h, edgeLog, m₂]
        linarith

theorem turn_map_of_mem {a₁ a₂ s₁ s₂ : ℝ} {k : TurnKind} {z : TwoTorus}
    (hz : z ∈ rect a₁ a₂ s₁ s₂) :
    (Move.turn a₁ a₂ s₁ s₂ k).map z =
      k.rotate (((a₁ + s₁ / 2 : ℝ) : UnitAddCircle), ((a₂ + s₂ / 2 : ℝ) : UnitAddCircle)) z := by
  simp only [Move.map, if_pos hz]

theorem turn_map_of_not_mem {a₁ a₂ s₁ s₂ : ℝ} {k : TurnKind} {z : TwoTorus}
    (hz : z ∉ rect a₁ a₂ s₁ s₂) : (Move.turn a₁ a₂ s₁ s₂ k).map z = z := by
  simp only [Move.map, if_neg hz]

/-- If a turn moves `z` but not `w`, then `log (d_ε(φ z, w) / d_ε(z, w))` is at most the bound
at `z`. -/
theorem log_ratio_le_bound {ε a₁ a₂ s₁ s₂ : ℝ} (hε : 0 < ε) {k : TurnKind}
    (hs₁ : s₁ ∈ Ioc (0:ℝ) 1) (hs₂ : s₂ ∈ Ioc (0:ℝ) 1) {z w : TwoTorus}
    (hz : z ∈ rect a₁ a₂ s₁ s₂) (hw : w ∉ rect a₁ a₂ s₁ s₂) :
    Real.log (truncDist ε ((Move.turn a₁ a₂ s₁ s₂ k).map z) w / truncDist ε z w) ≤
      bound a₁ a₂ s₁ s₂ (3 / 2 * max s₁ s₂) z := by
  have hc : 0 ≤ 3 / 2 * max s₁ s₂ := by
    have := le_max_left s₁ s₂; have := hs₁.1; positivity
  obtain ⟨hx, hy⟩ := (mem_rect_iff hs₁.2 hs₂.2 z).1 hz
  have hz' : z = ((rep a₁ z.1 : UnitAddCircle), (rep a₂ z.2 : UnitAddCircle)) :=
    Prod.ext (coe_rep _ _).symm (coe_rep _ _).symm
  rw [turn_map_of_mem hz, bound, Set.indicator_of_mem hz]
  generalize rep a₁ z.1 = x at hx hz'
  generalize rep a₂ z.2 = y at hy hz'
  subst hz'
  exact log_ratio_le hε hc hx hy (tdist_rotate_self_le k hx hy) hw

/-- The pointwise bound: the increase of `log d_ε` under a turn is at most the sum of the bounds
at the two points. -/
theorem log_ratio_le_bound_add {ε a₁ a₂ s₁ s₂ : ℝ} (hε : 0 < ε) {k : TurnKind}
    (hs₁ : s₁ ∈ Ioc (0:ℝ) 1) (hs₂ : s₂ ∈ Ioc (0:ℝ) 1) (z w : TwoTorus) :
    Real.log (truncDist ε ((Move.turn a₁ a₂ s₁ s₂ k).map z)
      ((Move.turn a₁ a₂ s₁ s₂ k).map w) / truncDist ε z w) ≤
      bound a₁ a₂ s₁ s₂ (3 / 2 * max s₁ s₂) z + bound a₁ a₂ s₁ s₂ (3 / 2 * max s₁ s₂) w := by
  have hc : 0 ≤ 3 / 2 * max s₁ s₂ := by
    have := le_max_left s₁ s₂; have := hs₁.1; positivity
  have b1 := bound_nonneg (a₁ := a₁) (a₂ := a₂) hs₁.2 hs₂.2 hc z
  have b2 := bound_nonneg (a₁ := a₁) (a₂ := a₂) hs₁.2 hs₂.2 hc w
  have hT (z w : TwoTorus) : 0 < truncDist ε z w := hε.trans_le (le_max_right _ _)
  by_cases hz : z ∈ rect a₁ a₂ s₁ s₂ <;> by_cases hw : w ∈ rect a₁ a₂ s₁ s₂
  · rw [turn_map_of_mem hz, turn_map_of_mem hw, truncDist, tdist_rotate, ← truncDist,
      div_self (hT z w).ne', Real.log_one]
    linarith
  · have := log_ratio_le_bound hε (k := k) hs₁ hs₂ hz hw
    rw [turn_map_of_not_mem hw]
    linarith
  · have := log_ratio_le_bound hε (k := k) hs₁ hs₂ hw hz
    rw [turn_map_of_not_mem hz, truncDist_comm ε z, truncDist_comm ε z w]
    linarith
  · rw [turn_map_of_not_mem hz, turn_map_of_not_mem hw, div_self (hT z w).ne', Real.log_one]
    linarith

/-! ### The area estimate -/

theorem log_one_add_div_eq {c u : ℝ} (hc : 0 < c) (hu : 0 < u) :
    Real.log (1 + c / u) = Real.log (u + c) - Real.log u := by
  rw [← Real.log_div (by positivity) hu.ne', add_div, div_self hu.ne']

theorem intervalIntegrable_log_add (a c : ℝ) :
    IntervalIntegrable (fun u => Real.log (u + c)) volume 0 a := by
  have := (intervalIntegral.intervalIntegrable_log' (a := 0 + c) (b := a + c)).comp_add_right c
  simpa using this

theorem intervalIntegrable_log_one_add_div {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) :
    IntervalIntegrable (fun u => Real.log (1 + c / u)) volume 0 a := by
  have h2 := (intervalIntegrable_log_add a c).sub (intervalIntegral.intervalIntegrable_log' (a := 0) (b := a))
  refine h2.congr_ae ?_
  rw [Set.uIoc_of_le ha]
  exact (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun u hu =>
    (log_one_add_div_eq hc hu.1).symm)

/-- `∫₀^a log (1 + c/u) du ≤ a log (1 + c/a) + a`. -/
theorem integral_log_one_add_div_le {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∫ u in (0:ℝ)..a, Real.log (1 + c / u) ≤ a * Real.log (1 + c / a) + a := by
  have e : ∫ u in (0:ℝ)..a, Real.log (1 + c / u) =
      ∫ u in (0:ℝ)..a, (Real.log (u + c) - Real.log u) := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun u hu => ?_)
    rw [Set.uIoc_of_le ha.le] at hu
    exact log_one_add_div_eq hc hu.1
  rw [e, intervalIntegral.integral_sub (intervalIntegrable_log_add a c)
    intervalIntegral.intervalIntegrable_log',
    intervalIntegral.integral_comp_add_right (fun u => Real.log u) c, integral_log, integral_log]
  simp only [zero_add, Real.log_zero, mul_zero, sub_zero, add_zero]
  rw [log_one_add_div_eq hc ha]
  have hlog : Real.log (a + c) - Real.log c ≤ a / c := by
    rw [← Real.log_div (by positivity) hc.ne']
    have := Real.log_le_sub_one_of_pos (show 0 < (a + c) / c by positivity)
    have e : (a + c) / c - 1 = a / c := by rw [add_div, div_self hc.ne']; ring
    linarith
  have h1 := mul_le_mul_of_nonneg_left hlog hc.le
  have h2 : c * (a / c) = a := by field_simp
  nlinarith

/-- The integral of `log (1 + c / δ)` over an interval of length `l`, for `δ` the distance to the
boundary of the interval. -/
theorem lintegral_edgeLog_le {a l c : ℝ} (hl : 0 < l) (hc : 0 < c) :
    ∫⁻ x in Ioo a (a + l), ENNReal.ofReal (edgeLog a l c x) ≤
      ENNReal.ofReal (l * Real.log (1 + 2 * c / l) + l) := by
  have hgi : IntervalIntegrable (fun u => Real.log (1 + c / u)) volume 0 (l / 2) :=
    intervalIntegrable_log_one_add_div (by positivity) hc
  have hJ := integral_log_one_add_div_le (a := l / 2) (by positivity) hc
  have hJ0 : 0 ≤ ∫ u in (0:ℝ)..l / 2, Real.log (1 + c / u) :=
    intervalIntegral.integral_nonneg (by positivity) fun u hu => log_one_add_div_nonneg hc.le hu.1
  have hleft : ∫⁻ x in Ioc a (a + l / 2), ENNReal.ofReal (edgeLog a l c x) =
      ENNReal.ofReal (∫ u in (0:ℝ)..l / 2, Real.log (1 + c / u)) := by
    have hi : IntervalIntegrable (fun x => Real.log (1 + c / (x - a))) volume a (a + l / 2) := by
      have := hgi.comp_sub_right a
      rwa [zero_add, add_comm] at this
    have heq : EqOn (fun x => ENNReal.ofReal (edgeLog a l c x))
        (fun x => ENNReal.ofReal (Real.log (1 + c / (x - a)))) (Ioc a (a + l / 2)) := by
      intro x hx
      dsimp only
      rw [edgeLog, min_eq_left (by linarith [hx.2])]
    rw [setLIntegral_congr_fun measurableSet_Ioc heq,
      ← ofReal_integral_eq_lintegral_ofReal
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).1 hi)
        ((ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun x hx =>
          log_one_add_div_nonneg hc.le (by linarith [hx.1]))),
      ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_comp_sub_right (fun u => Real.log (1 + c / u)), sub_self,
      add_sub_cancel_left]
  have hright : ∫⁻ x in Ioc (a + l / 2) (a + l), ENNReal.ofReal (edgeLog a l c x) =
      ENNReal.ofReal (∫ u in (0:ℝ)..l / 2, Real.log (1 + c / u)) := by
    have hi : IntervalIntegrable (fun x => Real.log (1 + c / (a + l - x))) volume
        (a + l / 2) (a + l) := by
      have := (hgi.comp_sub_left (a + l)).symm
      rwa [sub_zero, show a + l - l / 2 = a + l / 2 by ring] at this
    have heq : EqOn (fun x => ENNReal.ofReal (edgeLog a l c x))
        (fun x => ENNReal.ofReal (Real.log (1 + c / (a + l - x)))) (Ioc (a + l / 2) (a + l)) := by
      intro x hx
      dsimp only
      rw [edgeLog, min_eq_right (by linarith [hx.1])]
    rw [setLIntegral_congr_fun measurableSet_Ioc heq,
      ← ofReal_integral_eq_lintegral_ofReal
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).1 hi)
        ((ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun x hx =>
          log_one_add_div_nonneg hc.le (by linarith [hx.2]))),
      ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_comp_sub_left (fun u => Real.log (1 + c / u)), sub_self,
      show a + l - (a + l / 2) = l / 2 by ring]
  calc ∫⁻ x in Ioo a (a + l), ENNReal.ofReal (edgeLog a l c x)
      ≤ ∫⁻ x in Ioc a (a + l / 2) ∪ Ioc (a + l / 2) (a + l), ENNReal.ofReal (edgeLog a l c x) :=
        lintegral_mono_set fun x hx => by
          rcases le_or_gt x (a + l / 2) with h | h
          · exact Or.inl ⟨hx.1, h⟩
          · exact Or.inr ⟨h, hx.2.le⟩
    _ ≤ _ := lintegral_union_le _ _ _
    _ = ENNReal.ofReal (2 * ∫ u in (0:ℝ)..l / 2, Real.log (1 + c / u)) := by
        rw [hleft, hright, ← ENNReal.ofReal_add hJ0 hJ0]; congr 1; ring
    _ ≤ ENNReal.ofReal (l * Real.log (1 + 2 * c / l) + l) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have e : c / (l / 2) = 2 * c / l := by field_simp
        rw [e] at hJ
        linarith

/-- The integral over the circle of a function of the representative in `[a, a + 1)` that vanishes
outside `(a, a + l)`, for `l ≤ 1`. -/
theorem lintegral_indicator_rep {a l : ℝ} (hl : l ≤ 1) (h : ℝ → ℝ≥0∞) :
    ∫⁻ θ : UnitAddCircle, (Ioo a (a + l)).indicator h (rep a θ) =
      ∫⁻ x in Ioo a (a + l), h x := by
  have heq : EqOn (fun x : ℝ => (Ioo a (a + l)).indicator h (rep a (x : UnitAddCircle)))
      ((Ioo a (a + l)).indicator h) (Ioc a (a + 1)) := by
    intro x hx
    dsimp only
    rcases eq_or_lt_of_le hx.2 with h1 | h1
    · rw [h1, AddCircle.coe_add_period, rep_coe ⟨le_rfl, by linarith⟩,
        Set.indicator_of_notMem (fun h => lt_irrefl a h.1),
        Set.indicator_of_notMem (fun h => by linarith [h.2])]
    · rw [rep_coe ⟨hx.1.le, h1⟩]
  rw [← UnitAddCircle.lintegral_preimage a
      (fun θ => (Ioo a (a + l)).indicator h (rep a θ)),
    setLIntegral_congr_fun measurableSet_Ioc heq, lintegral_indicator measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.2 (show Ioo a (a + l) ⊆ Ioc a (a + 1) from
      fun x hx => ⟨hx.1, by linarith [hx.2]⟩)]

/-- The integral over the torus of the bound. -/
theorem lintegral_bound_le {a₁ a₂ s₁ s₂ c : ℝ} (hs₁ : s₁ ∈ Ioc (0:ℝ) 1)
    (hs₂ : s₂ ∈ Ioc (0:ℝ) 1) (hc : 0 < c) :
    ∫⁻ z, ENNReal.ofReal (bound a₁ a₂ s₁ s₂ c z) ≤
      ENNReal.ofReal ((s₁ * Real.log (1 + 2 * c / s₁) + s₁) * s₂ +
        s₁ * (s₂ * Real.log (1 + 2 * c / s₂) + s₂)) := by
  set A : UnitAddCircle → ℝ≥0∞ := fun θ =>
    (Ioo a₁ (a₁ + s₁)).indicator (fun x => ENNReal.ofReal (edgeLog a₁ s₁ c x)) (rep a₁ θ) with hA_def
  set B : UnitAddCircle → ℝ≥0∞ := fun θ => (Ioo a₂ (a₂ + s₂)).indicator 1 (rep a₂ θ) with hB_def
  set C : UnitAddCircle → ℝ≥0∞ := fun θ => (Ioo a₁ (a₁ + s₁)).indicator 1 (rep a₁ θ) with hC_def
  set D : UnitAddCircle → ℝ≥0∞ := fun θ =>
    (Ioo a₂ (a₂ + s₂)).indicator (fun y => ENNReal.ofReal (edgeLog a₂ s₂ c y)) (rep a₂ θ) with hD_def
  have hA : Measurable A :=
    ((measurable_edgeLog a₁ s₁ c).ennreal_ofReal.indicator measurableSet_Ioo).comp (measurable_rep a₁)
  have hB : Measurable B := (measurable_one.indicator measurableSet_Ioo).comp (measurable_rep a₂)
  have hC : Measurable C := (measurable_one.indicator measurableSet_Ioo).comp (measurable_rep a₁)
  have hD : Measurable D :=
    ((measurable_edgeLog a₂ s₂ c).ennreal_ofReal.indicator measurableSet_Ioo).comp (measurable_rep a₂)
  have hAB : Measurable fun z : TwoTorus => A z.1 * B z.2 :=
    (hA.comp measurable_fst).mul (hB.comp measurable_snd)
  have hpt : ∀ z : TwoTorus, ENNReal.ofReal (bound a₁ a₂ s₁ s₂ c z) ≤
      A z.1 * B z.2 + C z.1 * D z.2 := by
    intro z
    by_cases hz : z ∈ rect a₁ a₂ s₁ s₂
    · obtain ⟨hx, hy⟩ := (mem_rect_iff hs₁.2 hs₂.2 z).1 hz
      simp only [bound, A, B, C, D, Set.indicator_of_mem hz, Set.indicator_of_mem hx,
        Set.indicator_of_mem hy, Pi.one_apply, mul_one, one_mul]
      exact ENNReal.ofReal_add_le
    · simp only [bound, Set.indicator_of_notMem hz, ENNReal.ofReal_zero]
      positivity
  have n1 : 0 ≤ s₁ * Real.log (1 + 2 * c / s₁) + s₁ :=
    add_nonneg (mul_nonneg hs₁.1.le (log_one_add_div_nonneg (by positivity) hs₁.1.le)) hs₁.1.le
  have n2 : 0 ≤ s₂ * Real.log (1 + 2 * c / s₂) + s₂ :=
    add_nonneg (mul_nonneg hs₂.1.le (log_one_add_div_nonneg (by positivity) hs₂.1.le)) hs₂.1.le
  calc ∫⁻ z, ENNReal.ofReal (bound a₁ a₂ s₁ s₂ c z)
      ≤ ∫⁻ z : TwoTorus, (A z.1 * B z.2 + C z.1 * D z.2) := lintegral_mono hpt
    _ = (∫⁻ z : TwoTorus, A z.1 * B z.2) + ∫⁻ z : TwoTorus, C z.1 * D z.2 :=
        lintegral_add_left hAB _
    _ = (∫⁻ θ, A θ) * (∫⁻ θ, B θ) + (∫⁻ θ, C θ) * (∫⁻ θ, D θ) := by
        rw [Measure.volume_eq_prod, lintegral_prod_mul hA.aemeasurable hB.aemeasurable,
          lintegral_prod_mul hC.aemeasurable hD.aemeasurable]
    _ ≤ ENNReal.ofReal (s₁ * Real.log (1 + 2 * c / s₁) + s₁) * ENNReal.ofReal s₂ +
        ENNReal.ofReal s₁ * ENNReal.ofReal (s₂ * Real.log (1 + 2 * c / s₂) + s₂) := by
        simp only [A, B, C, D]
        rw [lintegral_indicator_rep hs₁.2, lintegral_indicator_rep hs₂.2,
          lintegral_indicator_rep hs₁.2, lintegral_indicator_rep hs₂.2]
        simp only [Pi.one_apply, setLIntegral_one, Real.volume_Ioo, add_sub_cancel_left]
        gcongr
        · exact lintegral_edgeLog_le hs₁.1 hc
        · exact lintegral_edgeLog_le hs₂.1 hc
    _ = _ := by
        rw [← ENNReal.ofReal_mul n1, ← ENNReal.ofReal_mul hs₁.1.le,
          ← ENNReal.ofReal_add (mul_nonneg n1 hs₂.1.le) (mul_nonneg hs₁.1.le n2)]

/-- `t log (1 + b s / t) ≤ s log (1 + b)` for `0 < t ≤ s` and `b ≥ 0`, by concavity of the
logarithm. -/
theorem mul_log_one_add_div_le {t s b : ℝ} (ht : 0 < t) (hts : t ≤ s) (hb : 0 ≤ b) :
    t * Real.log (1 + b * s / t) ≤ s * Real.log (1 + b) := by
  have hs : 0 < s := ht.trans_le hts
  have h0 : 0 ≤ 1 - t / s := by rw [sub_nonneg, div_le_one hs]; exact hts
  have hc := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.2 (show (0:ℝ) < 1 by norm_num))
    (Set.mem_Ioi.2 (show 0 < 1 + b * s / t by positivity)) h0
    (show 0 ≤ t / s by positivity) (by ring)
  simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add] at hc
  have e : (1 - t / s) * 1 + t / s * (1 + b * s / t) = 1 + b := by
    field_simp
    ring
  rw [e] at hc
  have := mul_le_mul_of_nonneg_left hc hs.le
  calc t * Real.log (1 + b * s / t) = s * (t / s * Real.log (1 + b * s / t)) := by
        field_simp
    _ ≤ s * Real.log (1 + b) := this

end Step1

/-- Step 1 of the proof of Lemma 4: a turn with longer side `s` increases `log d_ε` by at most
`10 s²` on average over every measure with marginals at most Lebesgue measure. -/
theorem turn_bound {ε : ℝ} (hε : 0 < ε) {a₁ a₂ s₁ s₂ : ℝ} {k : TurnKind}
    (hv : (Move.turn a₁ a₂ s₁ s₂ k).Valid) {μ : Measure (TwoTorus × TwoTorus)} (hμ : MarginalsLe μ) :
    ∫ p, Real.log (truncDist ε ((Move.turn a₁ a₂ s₁ s₂ k).map p.1)
      ((Move.turn a₁ a₂ s₁ s₂ k).map p.2) / truncDist ε p.1 p.2) ∂μ ≤ 10 * max s₁ s₂ ^ 2 := by
  obtain ⟨hs₁, hs₂, -⟩ := hv
  have m1 := le_max_left s₁ s₂
  have m2 := le_max_right s₁ s₂
  set s := max s₁ s₂ with hs_def
  have hs : 0 < s := hs₁.1.trans_le m1
  set G := Step1.bound a₁ a₂ s₁ s₂ (3 / 2 * s) with hG_def
  have hG0 : ∀ z, 0 ≤ G z := Step1.bound_nonneg hs₁.2 hs₂.2 (by positivity)
  have hGm : Measurable G := Step1.measurable_bound hs₁.2 hs₂.2
  -- the integral of the bound over the torus
  have hGint : ∫⁻ z, ENNReal.ofReal (G z) ≤ ENNReal.ofReal (5 * s ^ 2) := by
    refine (Step1.lintegral_bound_le hs₁ hs₂ (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
    have h2c : 2 * (3 / 2 * s) = 3 * s := by ring
    rw [h2c]
    have k1 := Step1.mul_log_one_add_div_le hs₁.1 m1 (show (0:ℝ) ≤ 3 by norm_num)
    have k2 := Step1.mul_log_one_add_div_le hs₂.1 m2 (show (0:ℝ) ≤ 3 by norm_num)
    have hlog : Real.log (1 + 3) < 3 / 2 := by
      rw [show (1:ℝ) + 3 = 2 ^ 2 by norm_num, Real.log_pow]
      have := Real.log_two_lt_d9
      norm_num at this ⊢
      linarith
    have hl0 : 0 ≤ Real.log (1 + 3) := Real.log_nonneg (by norm_num)
    have q1 := mul_le_mul_of_nonneg_right k1 hs₂.1.le
    have q2 := mul_le_mul_of_nonneg_left k2 hs₁.1.le
    have q3 : s * Real.log (1 + 3) * s₂ ≤ s * Real.log (1 + 3) * s :=
      mul_le_mul_of_nonneg_left m2 (by positivity)
    have q4 : s₁ * (s * Real.log (1 + 3)) ≤ s * (s * Real.log (1 + 3)) :=
      mul_le_mul_of_nonneg_right m1 (by positivity)
    have q5 : s₁ * s₂ ≤ s * s := mul_le_mul m1 m2 hs₂.1.le hs.le
    have q6 : s * s * Real.log (1 + 3) ≤ s * s * (3 / 2) :=
      mul_le_mul_of_nonneg_left hlog.le (by positivity)
    clear_value s
    linear_combination q1 + q3 + q2 + q4 + 2 * q5 + 2 * q6
  -- the marginals of `μ` are at most Lebesgue measure
  have hfst : μ.map Prod.fst ≤ volume := by
    refine Measure.le_iff.2 fun F hF => ?_
    rw [Measure.map_apply measurable_fst hF, ← Set.prod_univ]
    exact (hμ F hF).1
  have hsnd : μ.map Prod.snd ≤ volume := by
    refine Measure.le_iff.2 fun F hF => ?_
    rw [Measure.map_apply measurable_snd hF, ← Set.univ_prod]
    exact (hμ F hF).2
  set f : TwoTorus × TwoTorus → ℝ := fun p => Real.log (truncDist ε
    ((Move.turn a₁ a₂ s₁ s₂ k).map p.1) ((Move.turn a₁ a₂ s₁ s₂ k).map p.2) /
      truncDist ε p.1 p.2) with hf_def
  have hpt : ∀ p, f p ≤ G p.1 + G p.2 := fun p =>
    Step1.log_ratio_le_bound_add hε hs₁ hs₂ p.1 p.2
  by_cases hfi : Integrable f μ
  swap
  · rw [integral_undef hfi]; positivity
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hfi]
  have key : ∫⁻ p, ENNReal.ofReal (f p) ∂μ ≤ ENNReal.ofReal (10 * s ^ 2) := by
    calc ∫⁻ p, ENNReal.ofReal (f p) ∂μ
        ≤ ∫⁻ p, (ENNReal.ofReal (G p.1) + ENNReal.ofReal (G p.2)) ∂μ := by
          refine lintegral_mono fun p => ?_
          rw [← ENNReal.ofReal_add (hG0 _) (hG0 _)]
          exact ENNReal.ofReal_le_ofReal (hpt p)
      _ = (∫⁻ p, ENNReal.ofReal (G p.1) ∂μ) + ∫⁻ p, ENNReal.ofReal (G p.2) ∂μ :=
          lintegral_add_left (hGm.ennreal_ofReal.comp measurable_fst) _
      _ = (∫⁻ z, ENNReal.ofReal (G z) ∂(μ.map Prod.fst)) +
            ∫⁻ z, ENNReal.ofReal (G z) ∂(μ.map Prod.snd) := by
          rw [lintegral_map hGm.ennreal_ofReal measurable_fst,
            lintegral_map hGm.ennreal_ofReal measurable_snd]
      _ ≤ (∫⁻ z, ENNReal.ofReal (G z)) + ∫⁻ z, ENNReal.ofReal (G z) :=
          add_le_add (lintegral_mono' hfst le_rfl) (lintegral_mono' hsnd le_rfl)
      _ ≤ ENNReal.ofReal (5 * s ^ 2) + ENNReal.ofReal (5 * s ^ 2) := add_le_add hGint hGint
      _ = ENNReal.ofReal (10 * s ^ 2) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  have h1 := ENNReal.toReal_le_of_le_ofReal (by positivity) key
  have h2 : 0 ≤ (∫⁻ p, ENNReal.ofReal (-f p) ∂μ).toReal := ENNReal.toReal_nonneg
  linarith

end Superexponential.Smoothing.Turns
