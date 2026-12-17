import TwoThirds.Statements
import Bressan.PairsEvents

/-!
# Basic facts on the moves of Section 2

Sequences of moves and their costs, points and rectangles of the torus, the half turn (it maps
its rectangle onto itself, is an involution, fixes every other point and preserves area), null
sets of lines, and the exchange of the two coordinates.
-/

noncomputable section

open Set MeasureTheory

namespace TwoThirds

open Superexponential (TwoTorus)

/-! ## Sequences of moves -/

theorem compose_nil (z : TwoTorus) : compose [] z = z := rfl

theorem compose_cons (μ : Move) (ms : List Move) (z : TwoTorus) :
    compose (μ :: ms) z = compose ms (μ.map z) := rfl

theorem compose_append (l₁ l₂ : List Move) (z : TwoTorus) :
    compose (l₁ ++ l₂) z = compose l₂ (compose l₁ z) := by
  simp [compose, List.foldl_append]

theorem totalCost_nil : totalCost [] = 0 := rfl

theorem totalCost_cons (μ : Move) (ms : List Move) :
    totalCost (μ :: ms) = μ.cost + totalCost ms := by
  simp [totalCost]

theorem totalCost_append (l₁ l₂ : List Move) :
    totalCost (l₁ ++ l₂) = totalCost l₁ + totalCost l₂ := by
  simp [totalCost]

/-! ## Points and representatives -/

theorem coe_eq_coe_iff {a b : ℝ} : (a : UnitAddCircle) = b ↔ ∃ n : ℤ, a - b = n := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩; exact ⟨n, by rw [← hn, zsmul_eq_mul, mul_one]⟩
  · rintro ⟨n, hn⟩; exact ⟨n, by rw [hn, zsmul_eq_mul, mul_one]⟩

theorem pt_add (a b c d : ℝ) : pt (a + c) (b + d) = pt a b + pt c d := by
  simp [pt]

theorem pt_sub (a b c d : ℝ) : pt (a - c) (b - d) = pt a b - pt c d := by
  simp [pt]

theorem pt_eq_iff {a b c d : ℝ} :
    pt a b = pt c d ↔ (∃ n : ℤ, a - c = n) ∧ ∃ n : ℤ, b - d = n := by
  simp only [pt, Prod.mk.injEq, coe_eq_coe_iff]

theorem rep_coe (a : ℝ) : rep (a : UnitAddCircle) = Int.fract a := by
  rw [rep, AddCircle.coe_equivIco_mk_apply, div_one, mul_one]

theorem rep_coe_of_mem {a : ℝ} (ha : a ∈ Ico (0 : ℝ) 1) : rep (a : UnitAddCircle) = a := by
  rw [rep_coe, Int.fract_eq_self.2 ha]

theorem rep_mem (u : UnitAddCircle) : rep u ∈ Ico (0 : ℝ) 1 := by
  obtain ⟨h₁, h₂⟩ := (AddCircle.equivIco 1 0 u).2
  unfold rep
  exact ⟨h₁, by linarith⟩

theorem coe_rep (u : UnitAddCircle) : ((rep u : ℝ) : UnitAddCircle) = u := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective u
  rw [rep_coe, coe_eq_coe_iff]
  exact ⟨-⌊a⌋, by rw [Int.fract]; push_cast; ring⟩

/-! ## Rectangles -/

theorem pt_mem_rect {x y w h a b : ℝ} (h₁ : x < a) (h₂ : a < x + w) (h₃ : y < b)
    (h₄ : b < y + h) : pt a b ∈ rect x y w h := ⟨(a, b), ⟨⟨h₁, h₂⟩, h₃, h₄⟩, rfl⟩

theorem exists_of_mem_rect {x y w h : ℝ} {z : TwoTorus} (hz : z ∈ rect x y w h) :
    ∃ a b, a ∈ Ioo x (x + w) ∧ b ∈ Ioo y (y + h) ∧ z = pt a b := by
  obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩ := hz
  exact ⟨a, b, ha, hb, rfl⟩

theorem exists_of_mem_closedRect {x y w h : ℝ} {z : TwoTorus} (hz : z ∈ closedRect x y w h) :
    ∃ a b, a ∈ Icc x (x + w) ∧ b ∈ Icc y (y + h) ∧ z = pt a b := by
  obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩ := hz
  exact ⟨a, b, ha, hb, rfl⟩

/-- For sides at most one, membership in `rect x y w h` in terms of the representatives. -/
theorem mem_rect_iff {x y w h : ℝ} (hw : w ≤ 1) (hh : h ≤ 1) (z : TwoTorus) :
    z ∈ rect x y w h ↔ rep (z.1 - (x : UnitAddCircle)) ∈ Ioo 0 w ∧
      rep (z.2 - (y : UnitAddCircle)) ∈ Ioo 0 h := by
  constructor
  · intro hz
    obtain ⟨a, b, ⟨h₁, h₂⟩, ⟨h₃, h₄⟩, rfl⟩ := exists_of_mem_rect hz
    simp only [pt, ← AddCircle.coe_sub]
    rw [rep_coe_of_mem (a := a - x) ⟨by linarith, by linarith⟩,
      rep_coe_of_mem (a := b - y) ⟨by linarith, by linarith⟩]
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · rintro ⟨hu, hv⟩
    refine ⟨(x + rep (z.1 - (x : UnitAddCircle)), y + rep (z.2 - (y : UnitAddCircle))),
      ⟨⟨by linarith [hu.1], by linarith [hu.2]⟩, by linarith [hv.1], by linarith [hv.2]⟩, ?_⟩
    simp only [pt, AddCircle.coe_add, coe_rep]
    ext <;> simp

theorem rect_subset_closedRect {x x' y w w' h : ℝ} (h₁ : x ≤ x') (h₂ : x' + w' ≤ x + w) :
    rect x' y w' h ⊆ closedRect x y w h := by
  intro z hz
  obtain ⟨a, b, ⟨ha₁, ha₂⟩, ⟨hb₁, hb₂⟩, rfl⟩ := exists_of_mem_rect hz
  exact ⟨(a, b), ⟨⟨by linarith, by linarith⟩, hb₁.le, hb₂.le⟩, rfl⟩

theorem closedRect_mono {x x' y w w' h : ℝ} (h₁ : x ≤ x') (h₂ : x' + w' ≤ x + w) :
    closedRect x' y w' h ⊆ closedRect x y w h := by
  intro z hz
  obtain ⟨a, b, ⟨ha₁, ha₂⟩, hb, rfl⟩ := exists_of_mem_closedRect hz
  exact ⟨(a, b), ⟨⟨by linarith, by linarith⟩, hb⟩, rfl⟩

/-- Two rectangles at the same heights whose horizontal sides lie in a common interval of length
one, one to the left of the other, are disjoint in the torus. -/
theorem rect_disjoint {x x' y w w' h : ℝ} (h₁ : x + w ≤ x') (h₂ : x' + w' ≤ x + 1) :
    Disjoint (rect x y w h) (rect x' y w' h) := by
  rw [Set.disjoint_left]
  intro z hz hz'
  obtain ⟨a, b, ⟨ha₁, ha₂⟩, -, rfl⟩ := exists_of_mem_rect hz
  obtain ⟨a', b', ⟨ha₁', ha₂'⟩, -, he⟩ := exists_of_mem_rect hz'
  obtain ⟨⟨n, hn⟩, -⟩ := pt_eq_iff.1 he
  have h0 : (n : ℝ) < 0 := by rw [← hn]; linarith
  have h1 : (-1 : ℝ) < n := by rw [← hn]; linarith
  have : n < 0 := by exact_mod_cast h0
  have : -1 < n := by exact_mod_cast h1
  omega

theorem add_mem_rect {x y w h : ℝ} (c : ℝ) {z : TwoTorus} (hz : z ∈ rect x y w h) :
    z + pt c 0 ∈ rect (x + c) y w h := by
  obtain ⟨a, b, ⟨h₁, h₂⟩, ⟨h₃, h₄⟩, rfl⟩ := exists_of_mem_rect hz
  rw [← pt_add, add_zero]
  exact pt_mem_rect (by linarith) (by linarith) h₃ h₄

theorem sub_mem_rect {x y w h : ℝ} (c : ℝ) {z : TwoTorus} (hz : z ∈ rect x y w h) :
    z - pt c 0 ∈ rect (x - c) y w h := by
  obtain ⟨a, b, ⟨h₁, h₂⟩, ⟨h₃, h₄⟩, rfl⟩ := exists_of_mem_rect hz
  rw [← pt_sub, sub_zero]
  exact pt_mem_rect (by linarith) (by linarith) h₃ h₄

theorem isOpen_rect (x y w h : ℝ) : IsOpen (rect x y w h) :=
  (QuotientAddGroup.isOpenMap_coe.prodMap QuotientAddGroup.isOpenMap_coe) _
    (isOpen_Ioo.prod isOpen_Ioo)

/-! ## The half turn -/

theorem half_apply (x y w h a b : ℝ) (h₁ : x < a) (h₂ : a < x + w) (h₃ : y < b)
    (h₄ : b < y + h) :
    (Move.half x y w h).map (pt a b) = pt (2 * x + w - a) (2 * y + h - b) := by
  simp only [Move.map, if_pos (pt_mem_rect h₁ h₂ h₃ h₄), pt_sub]

theorem half_apply_of_not_mem {x y w h : ℝ} {z : TwoTorus} (hz : z ∉ rect x y w h) :
    (Move.half x y w h).map z = z := by
  simp only [Move.map, if_neg hz]

/-- The half turn fixes every point outside the closed rectangle. -/
theorem half_apply_of_not_mem_closedRect {x y w h : ℝ} {z : TwoTorus}
    (hz : z ∉ closedRect x y w h) : (Move.half x y w h).map z = z :=
  half_apply_of_not_mem fun h' => hz (rect_subset_closedRect le_rfl le_rfl h')

theorem half_mem {x y w h : ℝ} {z : TwoTorus} (hz : z ∈ rect x y w h) :
    (Move.half x y w h).map z ∈ rect x y w h := by
  obtain ⟨a, b, ⟨h₁, h₂⟩, ⟨h₃, h₄⟩, rfl⟩ := exists_of_mem_rect hz
  rw [half_apply x y w h a b h₁ h₂ h₃ h₄]
  exact pt_mem_rect (by linarith) (by linarith) (by linarith) (by linarith)

/-- The half turn is an involution. -/
theorem half_half (x y w h : ℝ) (z : TwoTorus) :
    (Move.half x y w h).map ((Move.half x y w h).map z) = z := by
  by_cases hz : z ∈ rect x y w h
  · obtain ⟨a, b, ⟨h₁, h₂⟩, ⟨h₃, h₄⟩, rfl⟩ := exists_of_mem_rect hz
    rw [half_apply x y w h a b h₁ h₂ h₃ h₄, half_apply x y w h (2 * x + w - a) (2 * y + h - b)
      (by linarith) (by linarith) (by linarith) (by linarith)]
    congr 1 <;> ring
  · rw [half_apply_of_not_mem hz, half_apply_of_not_mem hz]

/-- The half turn maps its rectangle onto itself. -/
theorem half_image (x y w h : ℝ) :
    (Move.half x y w h).map '' rect x y w h = rect x y w h :=
  Subset.antisymm (image_subset_iff.2 fun _ hz => half_mem hz)
    fun z hz => ⟨_, half_mem hz, half_half x y w h z⟩

/-- The half turn preserves the Haar measure of the torus. -/
theorem half_measurePreserving (x y w h : ℝ) :
    MeasurePreserving (Move.half x y w h).map volume volume := by
  classical
  have hf : MeasurePreserving (fun z : TwoTorus => pt (2 * x + w) (2 * y + h) - z)
      volume volume :=
    (Measure.measurePreserving_sub_left volume ((2 * x + w : ℝ) : UnitAddCircle)).prod
      (Measure.measurePreserving_sub_left volume ((2 * y + h : ℝ) : UnitAddCircle))
  have e : (Move.half x y w h).map = (rect x y w h).piecewise
      (fun z : TwoTorus => pt (2 * x + w) (2 * y + h) - z) id := by
    funext z
    by_cases hz : z ∈ rect x y w h <;>
      simp only [Move.map, Set.piecewise, hz, if_true, if_false, id_eq]
  rw [e]
  refine Bressan.Pairs.localize_preserving hf (isOpen_rect x y w h).measurableSet ?_
  ext z
  constructor
  · intro hz
    have hz' : pt (2 * x + w) (2 * y + h) - z ∈ rect x y w h := hz
    have h' := half_mem hz'
    simp only [Move.map, if_pos hz', sub_sub_cancel] at h'
    exact h'
  · intro hz
    have h' := half_mem hz
    simp only [Move.map, if_pos hz] at h'
    exact h'

theorem measurePreserving_compose {ms : List Move} (hh : ∀ μ ∈ ms, μ.IsHalf) :
    MeasurePreserving (compose ms) volume volume := by
  induction ms with
  | nil => exact MeasurePreserving.id volume
  | cons μ ms ih =>
    have e : compose (μ :: ms) = compose ms ∘ μ.map := rfl
    rw [e]
    refine (ih fun ν hν => hh ν (List.mem_cons_of_mem _ hν)).comp ?_
    have hμ := hh μ List.mem_cons_self
    rcases μ with ⟨_, _, _⟩ | ⟨x, y, w, h⟩ | ⟨_, _, _, _, _, _⟩
    · exact (hμ : False).elim
    · exact half_measurePreserving x y w h
    · exact (hμ : False).elim

/-! ## Null sets and almost-everywhere equalities -/

theorem volume_singleton_circle (u : UnitAddCircle) : volume ({u} : Set UnitAddCircle) = 0 := by
  rw [← Metric.closedBall_zero, AddCircle.volume_closedBall]
  simp

theorem volume_finite_circle {F : Set UnitAddCircle} (hF : F.Finite) : volume F = 0 := by
  rw [← Set.biUnion_of_singleton F, measure_biUnion_null_iff hF.countable]
  exact fun u _ => volume_singleton_circle u

/-- Finitely many vertical and horizontal lines form a null set. -/
theorem volume_lines {F G : Set UnitAddCircle} (hF : F.Finite) (hG : G.Finite) :
    volume ({z : TwoTorus | z.1 ∈ F} ∪ {z | z.2 ∈ G}) = 0 := by
  refine measure_union_null ?_ ?_
  · have e : {z : TwoTorus | z.1 ∈ F} = F ×ˢ univ := by ext; simp
    rw [e, Measure.volume_eq_prod, Measure.prod_prod, volume_finite_circle hF, zero_mul]
  · have e : {z : TwoTorus | z.2 ∈ G} = univ ×ˢ G := by ext; simp
    rw [e, Measure.volume_eq_prod, Measure.prod_prod, volume_finite_circle hG, mul_zero]

/-- Almost-everywhere equalities compose along measure-preserving maps. -/
theorem ae_comp3 {f₁ f₂ f₃ g₁ g₂ g₃ : TwoTorus → TwoTorus}
    (m₁ : MeasurePreserving f₁ volume volume) (m₂ : MeasurePreserving f₂ volume volume)
    (h₁ : f₁ =ᵐ[volume] g₁) (h₂ : f₂ =ᵐ[volume] g₂) (h₃ : f₃ =ᵐ[volume] g₃) :
    f₃ ∘ f₂ ∘ f₁ =ᵐ[volume] g₃ ∘ g₂ ∘ g₁ :=
  ((m₂.comp m₁).quasiMeasurePreserving.ae_eq_comp h₃).trans
    (((m₁.quasiMeasurePreserving.ae_eq_comp h₂).trans (h₁.fun_comp g₂)).fun_comp g₃)

/-! ## Exchanging the coordinates -/

/-- A half turn with the coordinates exchanged; other moves are unchanged. -/
def Move.flip : Move → Move
  | .half x y w h => .half y x h w
  | μ => μ

theorem mem_rect_swap {x y w h : ℝ} {z : TwoTorus} :
    z ∈ rect y x h w ↔ z.swap ∈ rect x y w h := by
  constructor
  · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
    exact ⟨(b, a), ⟨hb, ha⟩, rfl⟩
  · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, e⟩
    exact ⟨(b, a), ⟨hb, ha⟩, by rw [← Prod.swap_swap z, ← e]; rfl⟩

theorem mem_closedRect_swap {x y w h : ℝ} {z : TwoTorus} :
    z ∈ closedRect y x h w ↔ z.swap ∈ closedRect x y w h := by
  constructor
  · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
    exact ⟨(b, a), ⟨hb, ha⟩, rfl⟩
  · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, e⟩
    exact ⟨(b, a), ⟨hb, ha⟩, by rw [← Prod.swap_swap z, ← e]; rfl⟩

theorem half_swap (x y w h : ℝ) (z : TwoTorus) :
    (Move.half y x h w).map z = ((Move.half x y w h).map z.swap).swap := by
  by_cases hz : z ∈ rect y x h w
  · simp only [Move.map, if_pos hz, if_pos (mem_rect_swap.1 hz)]
    rfl
  · simp only [Move.map, if_neg hz, if_neg (mt mem_rect_swap.2 hz), Prod.swap_swap]

theorem compose_flip {ms : List Move} (hh : ∀ μ ∈ ms, μ.IsHalf) (z : TwoTorus) :
    compose (ms.map Move.flip) z = (compose ms z.swap).swap := by
  induction ms generalizing z with
  | nil => exact (Prod.swap_swap z).symm
  | cons μ ms ih =>
    have hμ := hh μ List.mem_cons_self
    rcases μ with ⟨_, _, _⟩ | ⟨x, y, w, h⟩ | ⟨_, _, _, _, _, _⟩
    · exact (hμ : False).elim
    · rw [List.map_cons, compose_cons, compose_cons,
        ih (fun ν hν => hh ν (List.mem_cons_of_mem _ hν))]
      rw [show (Move.half x y w h).flip = Move.half y x h w from rfl, half_swap x y w h z,
        Prod.swap_swap]
    · exact (hμ : False).elim

theorem flip_cost (μ : Move) : μ.flip.cost = μ.cost := by
  rcases μ with _ | ⟨x, y, w, h⟩ | _
  · rfl
  · simp only [Move.flip, Move.cost, max_comm]
  · rfl

theorem totalCost_flip (ms : List Move) : totalCost (ms.map Move.flip) = totalCost ms := by
  have e : Move.cost ∘ Move.flip = Move.cost := funext flip_cost
  simp only [totalCost, List.map_map, e]

theorem flip_valid {μ : Move} (h : μ.IsHalf ∧ μ.Valid) : μ.flip.IsHalf ∧ μ.flip.Valid := by
  rcases μ with _ | ⟨x, y, w, h'⟩ | _
  · exact (h.1 : False).elim
  · obtain ⟨-, hw, hw', hh, hh'⟩ := h
    exact ⟨trivial, hh, hh', hw, hw'⟩
  · exact (h.1 : False).elim

end TwoThirds
