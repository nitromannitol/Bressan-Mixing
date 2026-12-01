import Superexponential.Smoothing.TurnsBasic
import Superexponential.Smoothing.BandsTileEndpoint
import Superexponential.Smoothing.BandsTileBounds

/-! # The tiles of the construction of the paper on Conjecture 1 as turns and shears

The construction of the paper on Conjecture 1 is a list of tiles, with coordinates in integer
units `1/D`. Each tile is a move of the torus: a half tile is the half turn of a rectangle,
a quarter tile is the rotation by `π/2` of a square, and a shear tile is the vertical shear of a
strip. Three equal rotations by `π/2` of a square make its rotation by `-π/2`.

Adapted from `lean/Bressan/TurnsConstructionMoves.lean`,
in the formalization of the earlier papers in this repository. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal Classical
namespace Superexponential.Smoothing.Turns
open Superexponential.Smoothing.Repair (wrap representative)
open Superexponential.Smoothing.Bands (Tile)

/-! ### Vertical shears of strips -/

/-- The function equal to `k` at the points whose fractional part lies in `(α, β)`, and to `0`
elsewhere. -/
def stripShear (α β k x : ℝ) : ℝ := if Int.fract x ∈ Ioo α β then k else 0

theorem stripShear_periodic (α β k : ℝ) : Function.Periodic (stripShear α β k) 1 := by
  intro x
  simp only [stripShear, Int.fract_add_one]

private theorem edist_sub_sub_le_tc (a b c d : ℝ) :
    edist (a - b) (c - d) ≤ edist a c + edist b d := by
  rw [edist_dist, edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, Real.dist_eq,
    ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  rw [show a - b - (c - d) = (a - c) - (b - d) by ring]
  exact abs_sub _ _

private theorem eVariationOn_sub_le_tc (f g : ℝ → ℝ) (s : Set ℝ) :
    eVariationOn (fun x => f x - g x) s ≤ eVariationOn f s + eVariationOn g s := by
  apply iSup_le
  rintro ⟨n, u, hu, us⟩
  calc ∑ i ∈ Finset.range n, edist (f (u (i+1)) - g (u (i+1))) (f (u i) - g (u i))
      ≤ ∑ i ∈ Finset.range n, (edist (f (u (i+1))) (f (u i)) + edist (g (u (i+1))) (g (u i))) :=
        Finset.sum_le_sum fun i _ => edist_sub_sub_le_tc _ _ _ _
    _ = _ := Finset.sum_add_distrib
    _ ≤ _ := add_le_add (eVariationOn.sum_le hu us) (eVariationOn.sum_le hu us)

private theorem variation_le_one_tc {f : ℝ → ℝ} (hf : Monotone f) (h0 : 0 ≤ f 0) (h1 : f 1 ≤ 1) :
    eVariationOn f (Icc 0 1) ≤ 1 := by
  have h := (hf.monotoneOn (Icc (0:ℝ) 1)).eVariationOn_le (a := 0) (b := 1)
    ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  rw [inter_self] at h
  exact h.trans (ENNReal.ofReal_le_one.mpr (by linarith))

/-- The function of the vertical shear of a strip `(α, β)` has total variation at most `2|k|`
over a period. -/
theorem stripShear_variation {α β k : ℝ} (h0 : 0 ≤ α) (hab : α < β) (h1 : β ≤ 1) :
    eVariationOn (stripShear α β k) (Icc 0 1) ≤ ENNReal.ofReal (2 * |k|) := by
  let u : ℝ → ℝ := fun x => if α < x then 1 else 0
  let v : ℝ → ℝ := fun x => if β ≤ x then 1 else 0
  have eq : EqOn (stripShear α β k) ((fun y => k • y) ∘ fun x => u x - v x) (Icc 0 1) := by
    rintro x ⟨hx0, hx1⟩
    simp only [Function.comp, smul_eq_mul, u, v, stripShear]
    rcases hx1.lt_or_eq with hx1 | rfl
    · rw [Int.fract_eq_self.mpr ⟨hx0, hx1⟩]
      by_cases ha : α < x <;> by_cases hb : β ≤ x <;> simp [ha, hb, mem_Ioo]
      all_goals (exfalso; linarith)
    · simp [mem_Ioo, show α < 1 by linarith, h1, not_lt.mpr h0]
  have mu : Monotone u := by
    intro x y hxy
    simp only [u]
    split_ifs with ha hb <;> first | (exfalso; exact hb (by linarith)) | norm_num
  have mv : Monotone v := by
    intro x y hxy
    simp only [v]
    split_ifs with ha hb <;> first | (exfalso; exact hb (by linarith)) | norm_num
  have vu : eVariationOn u (Icc 0 1) ≤ 1 :=
    variation_le_one_tc mu (by simp only [u]; split_ifs <;> norm_num)
      (by simp only [u]; split_ifs <;> norm_num)
  have vv : eVariationOn v (Icc 0 1) ≤ 1 :=
    variation_le_one_tc mv (by simp only [v]; split_ifs <;> norm_num)
      (by simp only [v]; split_ifs; norm_num)
  rw [eVariationOn.congr eq]
  calc eVariationOn ((fun y => k • y) ∘ fun x => u x - v x) (Icc 0 1)
      ≤ ‖k‖₊ * eVariationOn (fun x => u x - v x) (Icc 0 1) :=
        ((lipschitzWith_smul k).lipschitzOnWith (s := univ)).comp_eVariationOn_le (mapsTo_univ _ _)
    _ ≤ ‖k‖₊ * (1 + 1) := by
        gcongr
        exact (eVariationOn_sub_le_tc u v _).trans (add_le_add vu vv)
    _ = ENNReal.ofReal (2 * |k|) := by
        rw [ENNReal.ofReal_mul' (abs_nonneg k), ← Real.enorm_eq_ofReal_abs, mul_comm]
        norm_num
        rfl

theorem stripShear_boundedVariation {α β k : ℝ} (h0 : 0 ≤ α) (hab : α < β) (h1 : β ≤ 1) :
    BoundedVariationOn (stripShear α β k) (Icc 0 1) :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (stripShear_variation h0 hab h1)

theorem stripShear_cost {α β k : ℝ} (h0 : 0 ≤ α) (hab : α < β) (h1 : β ≤ 1) :
    (Move.shear (stripShear α β k)).shearCost ≤ 2 * |k| :=
  ENNReal.toReal_le_of_le_ofReal (by positivity) (stripShear_variation h0 hab h1)

/-! ### Turns of rectangles inside the unit square -/

theorem mem_unitRoot_tc {p : ℝ × ℝ} :
    p ∈ Repair.unitRoot.region ↔ (0 < p.1 ∧ p.1 ≤ 1) ∧ (0 < p.2 ∧ p.2 ≤ 1) := by
  simp [Repair.unitRoot, Repair.SquareCell.region]

theorem fst_representative_tc (x : TwoTorus) :
    (representative x).1 = (AddCircle.equivIoc 1 0 x.1 : ℝ) := rfl

theorem coe_fst_representative_tc (x : TwoTorus) :
    (((representative x).1 : ℝ) : UnitAddCircle) = x.1 :=
  congrArg Prod.fst (Repair.wrap_representative x)

theorem coe_snd_representative_tc (x : TwoTorus) :
    (((representative x).2 : ℝ) : UnitAddCircle) = x.2 :=
  congrArg Prod.snd (Repair.wrap_representative x)

/-- An open rectangle inside the unit square contains a point of the torus exactly when it
contains its representative in `(0, 1]²`. -/
theorem mem_rect_iff_tc {a₁ a₂ s₁ s₂ : ℝ} (h1 : 0 ≤ a₁) (h1' : a₁ + s₁ ≤ 1) (h2 : 0 ≤ a₂)
    (h2' : a₂ + s₂ ≤ 1) (x : TwoTorus) :
    x ∈ rect a₁ a₂ s₁ s₂ ↔ representative x ∈ Ioo a₁ (a₁ + s₁) ×ˢ Ioo a₂ (a₂ + s₂) := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    have hreg : q ∈ Repair.unitRoot.region := by
      rw [mem_unitRoot_tc]
      obtain ⟨⟨q1, q1'⟩, ⟨q2, q2'⟩⟩ := hq
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    change representative (wrap q) ∈ _
    rw [Repair.representative_wrap hreg]
    exact hq
  · intro h
    exact ⟨representative x, h, Repair.wrap_representative x⟩

/-- A turn of a rectangle inside the unit square acts on the representatives in `(0, 1]²` as a
map `f` of the plane that agrees with the rotation on the open rectangle and fixes every other
point. -/
theorem turn_map_eq_tc {a₁ a₂ s₁ s₂ : ℝ} (k : TurnKind) (h1 : 0 ≤ a₁) (h1' : a₁ + s₁ ≤ 1)
    (h2 : 0 ≤ a₂) (h2' : a₂ + s₂ ≤ 1) (f : ℝ × ℝ → ℝ × ℝ)
    (hin : ∀ p ∈ Ioo a₁ (a₁ + s₁) ×ˢ Ioo a₂ (a₂ + s₂), wrap (f p) =
      k.rotate (((a₁ + s₁ / 2 : ℝ) : UnitAddCircle), ((a₂ + s₂ / 2 : ℝ) : UnitAddCircle)) (wrap p))
    (hout : ∀ p ∉ Ioo a₁ (a₁ + s₁) ×ˢ Ioo a₂ (a₂ + s₂), f p = p) (x : TwoTorus) :
    (Move.turn a₁ a₂ s₁ s₂ k).map x = wrap (f (representative x)) := by
  simp only [Move.map]
  by_cases hx : x ∈ rect a₁ a₂ s₁ s₂
  · rw [if_pos hx, hin _ ((mem_rect_iff_tc h1 h1' h2 h2' x).mp hx), Repair.wrap_representative]
  · rw [if_neg hx, hout _ (mt (mem_rect_iff_tc h1 h1' h2 h2' x).mpr hx),
      Repair.wrap_representative]

theorem coe_eq_coe_tc {u v : ℝ} (h : u = v) : (u : UnitAddCircle) = (v : UnitAddCircle) := by
  rw [h]

theorem halfTurn_rotate_tc (a₁ a₂ s₁ s₂ : ℝ) (p : ℝ × ℝ)
    (hp : p ∈ Ioo a₁ (a₁ + s₁) ×ˢ Ioo a₂ (a₂ + s₂)) :
    wrap (Smooth.halfTurn a₁ (a₁ + s₁) a₂ (a₂ + s₂) p) =
      TurnKind.half.rotate (((a₁ + s₁ / 2 : ℝ) : UnitAddCircle),
        ((a₂ + s₂ / 2 : ℝ) : UnitAddCircle)) (wrap p) := by
  rw [Smooth.halfTurn_of_mem hp]
  refine Prod.ext ?_ ?_ <;>
    simp only [wrap, Prod.map_fst, Prod.map_snd, TurnKind.rotate, ← AddCircle.coe_add,
      ← AddCircle.coe_sub] <;> apply coe_eq_coe_tc <;> ring

theorem quarterTurn_rotate_tc (a c s : ℝ) (p : ℝ × ℝ)
    (hp : p ∈ Ioo a (a + s) ×ˢ Ioo c (c + s)) :
    wrap (Smooth.quarterTurn a c s p) =
      TurnKind.ccw.rotate (((a + s / 2 : ℝ) : UnitAddCircle),
        ((c + s / 2 : ℝ) : UnitAddCircle)) (wrap p) := by
  rw [Smooth.quarterTurn_of_mem hp]
  refine Prod.ext ?_ ?_ <;>
    simp only [wrap, Prod.map_fst, Prod.map_snd, TurnKind.rotate, ← AddCircle.coe_add,
      ← AddCircle.coe_sub] <;> apply coe_eq_coe_tc <;> ring

/-- The rotation by `-π/2` of the open square `(a, a + s) × (c, c + s)` about its center,
extended by the identity. -/
def cwTurn (a c s : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  if z ∈ Smooth.rect a (a + s) c (c + s) then (a - c + z.2, a + c + s - z.1) else z

theorem cwTurn_rotate_tc (a c s : ℝ) (p : ℝ × ℝ)
    (hp : p ∈ Ioo a (a + s) ×ˢ Ioo c (c + s)) :
    wrap (cwTurn a c s p) =
      TurnKind.cw.rotate (((a + s / 2 : ℝ) : UnitAddCircle),
        ((c + s / 2 : ℝ) : UnitAddCircle)) (wrap p) := by
  rw [cwTurn, if_pos (show p ∈ Smooth.rect a (a + s) c (c + s) from hp)]
  refine Prod.ext ?_ ?_ <;>
    simp only [wrap, Prod.map_fst, Prod.map_snd, TurnKind.rotate, ← AddCircle.coe_add,
      ← AddCircle.coe_sub] <;> apply coe_eq_coe_tc <;> ring

/-- Three rotations by `π/2` of a square make its rotation by `-π/2`. -/
theorem quarterTurn_three_tc (a c s : ℝ) (z : ℝ × ℝ) :
    Smooth.quarterTurn a c s (Smooth.quarterTurn a c s (Smooth.quarterTurn a c s z)) =
      cwTurn a c s z := by
  by_cases h : z ∈ Smooth.rect a (a + s) c (c + s)
  · rw [Smooth.quarterTurn_of_mem (Smooth.quarterTurn_mem (Smooth.quarterTurn_mem h)),
      Smooth.quarterTurn_of_mem (Smooth.quarterTurn_mem h), Smooth.quarterTurn_of_mem h,
      cwTurn, if_pos h]
    ext <;> dsimp only <;> ring
  · rw [Smooth.quarterTurn_of_not_mem h, Smooth.quarterTurn_of_not_mem h,
      Smooth.quarterTurn_of_not_mem h, cwTurn, if_neg h]

/-! ### The move of a tile -/

/-- The move of a tile, with coordinates divided by `D`: a shear tile is the vertical shear of a
strip, a quarter tile the rotation by `π/2` of a square, and a half tile the half turn of a
rectangle. -/
def tileMove (D : ℤ) : Tile → Move
  | .shear a b k => .shear (stripShear ((a:ℝ)/D) ((b:ℝ)/D) ((k:ℝ)/D))
  | .quarter a c s => .turn ((a:ℝ)/D) ((c:ℝ)/D) ((s:ℝ)/D) ((s:ℝ)/D) .ccw
  | .half a b c d => .turn ((a:ℝ)/D) ((c:ℝ)/D) (((b - a : ℤ):ℝ)/D) (((d - c : ℤ):ℝ)/D) .half

theorem unit_bounds_tc {D a s : ℤ} (hD : 0 < D) (ha : 0 ≤ a) (hs : a + s ≤ D) :
    0 ≤ (a:ℝ)/D ∧ (a:ℝ)/D + (s:ℝ)/D ≤ 1 := by
  have hD' : (0:ℝ) < D := by exact_mod_cast hD
  refine ⟨div_nonneg (by exact_mod_cast ha) hD'.le, ?_⟩
  rw [← add_div, div_le_one hD']
  exact_mod_cast hs

theorem side_bounds_tc {D s : ℤ} (hD : 0 < D) (hs : 0 < s) (hs' : s ≤ D) :
    (s:ℝ)/D ∈ Ioc (0:ℝ) 1 := by
  have hD' : (0:ℝ) < D := by exact_mod_cast hD
  exact ⟨div_pos (by exact_mod_cast hs) hD', (div_le_one hD').mpr (by exact_mod_cast hs')⟩

theorem shear_bounds_tc {D a b : ℤ} (hD : 0 < D) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ D) :
    0 ≤ (a:ℝ)/D ∧ (a:ℝ)/D < (b:ℝ)/D ∧ (b:ℝ)/D ≤ 1 := by
  have hD' : (0:ℝ) < D := by exact_mod_cast hD
  exact ⟨div_nonneg (by exact_mod_cast ha) hD'.le,
    div_lt_div_of_pos_right (by exact_mod_cast hab) hD',
    (div_le_one hD').mpr (by exact_mod_cast hb)⟩

/-- The move of a valid tile is the map of the tile on the torus. -/
theorem tileMove_map {D : ℤ} (hD : 0 < D) {t : Tile} (ht : t.valid D) :
    (tileMove D t).map = Tile.onTorus D t := by
  have hD' : (0:ℝ) < D := by exact_mod_cast hD
  funext x
  cases t with
  | shear a b k =>
    obtain ⟨ha, hab, hb⟩ := ht
    obtain ⟨h0, -, h1⟩ := shear_bounds_tc hD ha hab hb
    have hx : (AddCircle.equivIco 1 0 x.1 : ℝ) = Int.fract (representative x).1 := by
      conv_lhs => rw [← coe_fst_representative_tc x]
      rw [AddCircle.coe_equivIco_mk_apply]
      simp
    have key : stripShear ((a:ℝ)/D) ((b:ℝ)/D) ((k:ℝ)/D) (AddCircle.equivIco 1 0 x.1 : ℝ) =
        if (representative x).1 ∈ Ioo ((a:ℝ)/D) ((b:ℝ)/D) then (k:ℝ)/D else 0 := by
      rw [stripShear, hx, Int.fract_fract]
      have hr := (mem_unitRoot_tc.mp (Repair.representative_mem x)).1
      rcases hr.2.lt_or_eq with h | h
      · rw [Int.fract_eq_self.mpr ⟨hr.1.le, h⟩]
      · rw [h, Int.fract_one]
        have n0 : (0:ℝ) ∉ Ioo ((a:ℝ)/D) ((b:ℝ)/D) := fun h' => by linarith [h'.1]
        have n1 : (1:ℝ) ∉ Ioo ((a:ℝ)/D) ((b:ℝ)/D) := fun h' => by linarith [h'.2]
        rw [if_neg n0, if_neg n1]
    simp only [tileMove, Move.map, Tile.onTorus, Tile.onPair]
    rw [key]
    refine Prod.ext ?_ ?_
    · exact (coe_fst_representative_tc x).symm
    · simp only [wrap, Prod.map_snd, AddCircle.coe_add, coe_snd_representative_tc]
  | quarter a c s =>
    obtain ⟨ha, hc, hs, has, hcs⟩ := ht
    obtain ⟨h1, h1'⟩ := unit_bounds_tc hD ha has
    obtain ⟨h2, h2'⟩ := unit_bounds_tc hD hc hcs
    rw [tileMove, turn_map_eq_tc .ccw h1 h1' h2 h2'
      (Smooth.quarterTurn ((a:ℝ)/D) ((c:ℝ)/D) ((s:ℝ)/D)) (quarterTurn_rotate_tc _ _ _)
      (fun p hp => Smooth.quarterTurn_of_not_mem hp)]
    rfl
  | half a b c d =>
    obtain ⟨ha, hab, hb, hc, hcd, hd⟩ := ht
    obtain ⟨h1, h1'⟩ := unit_bounds_tc hD ha (show a + (b - a) ≤ D by omega)
    obtain ⟨h2, h2'⟩ := unit_bounds_tc hD hc (show c + (d - c) ≤ D by omega)
    have e1 : (a:ℝ)/D + ((b - a : ℤ):ℝ)/D = (b:ℝ)/D := by push_cast; ring
    have e2 : (c:ℝ)/D + ((d - c : ℤ):ℝ)/D = (d:ℝ)/D := by push_cast; ring
    rw [tileMove, turn_map_eq_tc .half h1 h1' h2 h2'
      (Smooth.halfTurn ((a:ℝ)/D) ((a:ℝ)/D + ((b - a : ℤ):ℝ)/D) ((c:ℝ)/D)
        ((c:ℝ)/D + ((d - c : ℤ):ℝ)/D)) (halfTurn_rotate_tc _ _ _ _)
      (fun p hp => Smooth.halfTurn_of_not_mem hp), e1, e2]
    rfl

/-- The move of a valid tile is a valid move. -/
theorem tileMove_valid {D : ℤ} (hD : 0 < D) {t : Tile} (ht : t.valid D) : (tileMove D t).Valid := by
  cases t with
  | shear a b k =>
    obtain ⟨ha, hab, hb⟩ := ht
    obtain ⟨h0, h01, h1⟩ := shear_bounds_tc hD ha hab hb
    exact ⟨stripShear_periodic _ _ _, stripShear_boundedVariation h0 h01 h1⟩
  | quarter a c s =>
    obtain ⟨ha, hc, hs, has, hcs⟩ := ht
    exact ⟨side_bounds_tc hD hs (by omega), side_bounds_tc hD hs (by omega), Or.inr rfl⟩
  | half a b c d =>
    obtain ⟨ha, hab, hb, hc, hcd, hd⟩ := ht
    exact ⟨side_bounds_tc hD (by omega) (by omega), side_bounds_tc hD (by omega) (by omega),
      Or.inl rfl⟩

/-- The cost of a move: the cost of its turn plus the cost of its shear. -/
def movePrice (m : Move) : ℝ := m.turnCost + m.shearCost

theorem cost_eq_sum_tc (ms : List Move) :
    turnCost ms + shearCost ms = (ms.map movePrice).sum := by
  induction ms with
  | nil => simp [turnCost, shearCost]
  | cons m ms ih =>
    simp only [turnCost, shearCost, List.map_cons, List.sum_cons, movePrice] at ih ⊢
    linarith

/-- The cost of the move of a valid tile is at most its price with constant `1`. -/
theorem tileMove_price {D : ℤ} (hD : 0 < D) {t : Tile} (ht : t.valid D) :
    movePrice (tileMove D t) ≤ Tile.price D 1 t := by
  have hD' : (0:ℝ) < D := by exact_mod_cast hD
  cases t with
  | shear a b k =>
    obtain ⟨ha, hab, hb⟩ := ht
    obtain ⟨h0, h01, h1⟩ := shear_bounds_tc hD ha hab hb
    simp only [movePrice, tileMove, Move.turnCost, zero_add, Tile.price]
    exact stripShear_cost h0 h01 h1
  | quarter a c s =>
    simp [movePrice, tileMove, Move.turnCost, Move.shearCost, Tile.price]
  | half a b c d =>
    simp only [movePrice, tileMove, Move.turnCost, Move.shearCost, Tile.price, add_zero, one_mul]
    rw [Int.cast_max, max_div_div_right hD'.le]

/-- Three rotations by `π/2` of a square inside the unit square make its rotation by `-π/2`. -/
theorem cw_map_eq_tc {D : ℤ} (hD : 0 < D) {a c s : ℤ} (ht : (Tile.quarter a c s).valid D) :
    (Move.turn ((a:ℝ)/D) ((c:ℝ)/D) ((s:ℝ)/D) ((s:ℝ)/D) .cw).map =
      Bands.forwardWord (Tile.onTorus D) (List.replicate 3 (Tile.quarter a c s)) := by
  obtain ⟨ha, hc, hs, has, hcs⟩ := ht
  obtain ⟨h1, h1'⟩ := unit_bounds_tc hD ha has
  obtain ⟨h2, h2'⟩ := unit_bounds_tc hD hc hcs
  funext x
  set q := Smooth.quarterTurn ((a:ℝ)/D) ((c:ℝ)/D) ((s:ℝ)/D) with hqdef
  have hq : ∀ p ∈ Repair.unitRoot.region, q p ∈ Repair.unitRoot.region := by
    intro p hp
    by_cases h : p ∈ Smooth.rect ((a:ℝ)/D) ((a:ℝ)/D + (s:ℝ)/D) ((c:ℝ)/D) ((c:ℝ)/D + (s:ℝ)/D)
    · obtain ⟨m1, m2, m3, m4⟩ := Smooth.mem_rect.mp (Smooth.quarterTurn_mem h)
      rw [mem_unitRoot_tc]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · rw [hqdef, Smooth.quarterTurn_of_not_mem h]
      exact hp
  have T : ∀ y, Tile.onTorus D (Tile.quarter a c s) y = wrap (q (representative y)) :=
    fun y => rfl
  rw [turn_map_eq_tc .cw h1 h1' h2 h2' (cwTurn _ _ _) (cwTurn_rotate_tc _ _ _)
    (fun p hp => by rw [cwTurn, if_neg (show p ∉ Smooth.rect _ _ _ _ from hp)])]
  simp only [Bands.forwardWord, List.replicate_succ, List.replicate_zero, List.foldl_cons,
    List.foldl_nil]
  rw [T, T, T, Repair.representative_wrap (hq _ (Repair.representative_mem x)),
    Repair.representative_wrap (hq _ (hq _ (Repair.representative_mem x))), hqdef,
    quarterTurn_three_tc]

end Superexponential.Smoothing.Turns
