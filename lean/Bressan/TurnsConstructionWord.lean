import Bressan.TurnsConstructionMoves

/-! # The construction of the paper on Conjecture 1 as a composition of turns and shears

Each ticket of the diary of the construction of the paper on Conjecture 1 becomes a list of moves:
the move of each of its tiles, except that each quarter row, which repeats the rotation by `π/2`
of a square three times or once, becomes one rotation of the square, by `-π/2` or by `π/2`. The
composition of these moves is the composition of the tiles on the torus. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal Classical
namespace Bressan.Turns
open Bressan.Bands (Tile Ticket)

/-- The rotation of the square of side `width B i` in the row `j` of the column `n`: by `-π/2`
where the quarter row has three rotations by `π/2`, and by `π/2` where it has one. -/
def quarterMove (B : ℤ) (top i : ℕ) (n : ℤ) (j : ℕ) : Move :=
  .turn ((Bands.left B i n : ℝ) / Bands.P B top)
    ((((j:ℤ) * Bands.width B i : ℤ) : ℝ) / Bands.P B top)
    ((Bands.width B i : ℝ) / Bands.P B top) ((Bands.width B i : ℝ) / Bands.P B top)
    (if Bands.stripe (Bands.kick B i : ℝ) (((j:ℤ) * Bands.width B i : ℤ) : ℝ) then .cw else .ccw)

/-- The tiles of an opening after its quarter rows: the exchange rows of a parked column, or the
vertical shear of the right half of one of the last two columns. -/
def openingTail (B : ℤ) (top i : ℕ) (n : ℤ) : List Tile :=
  if Bands.park B top i n then (Bands.rows B top i).flatMap (Bands.exchangeRow B i n)
  else [.shear (Bands.edge B i n - Bands.fine B i) (Bands.edge B i n) (Bands.kick B i)]

/-- The moves of a ticket of the diary. -/
def ticketMoves (B : ℤ) (top : ℕ) : Ticket → List Move
  | .shear t => (Bands.tilesOf B top (.shear t)).map (tileMove (Bands.P B top))
  | .opening i n => (Bands.rows B top i).map (quarterMove B top i n) ++
      (openingTail B top i n).map (tileMove (Bands.P B top))
  | .restore i n => (Bands.tilesOf B top (.restore i n)).map (tileMove (Bands.P B top))

/-- The moves of the construction of the paper on Conjecture 1. -/
def constructionMoves (B : ℤ) (top : ℕ) : List Move :=
  (Bands.diary B top).flatMap (ticketMoves B top)

theorem tilesOf_opening_tc (B : ℤ) (top i : ℕ) (n : ℤ) :
    Bands.tilesOf B top (.opening i n) =
      (Bands.rows B top i).flatMap (Bands.quarterRow B i n) ++ openingTail B top i n := rfl

theorem quarter_mem_quarterRow_tc (B : ℤ) (i : ℕ) (n : ℤ) (j : ℕ) :
    Tile.quarter (Bands.left B i n) ((j:ℤ) * Bands.width B i) (Bands.width B i) ∈
      Bands.quarterRow B i n j := by
  simp only [Bands.quarterRow]
  exact List.mem_replicate.mpr ⟨by split_ifs <;> norm_num, rfl⟩

/-- The composition of the moves of a list of valid tiles is the composition of the tiles. -/
theorem compose_map_tileMove {D : ℤ} (hD : 0 < D) (l : List Tile) (hl : ∀ t ∈ l, t.valid D) :
    compose (l.map (tileMove D)) = Bands.forwardWord (Tile.onTorus D) l := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    funext x
    rw [List.map_cons, compose_cons, tileMove_map hD (hl t List.mem_cons_self),
      ih (fun t' ht' => hl t' (List.mem_cons_of_mem _ ht'))]
    rfl

theorem compose_flatMap_tc {α : Type*} {D : ℤ} (l : List α) (f : α → List Move)
    (g : α → List Tile) (h : ∀ a ∈ l, compose (f a) = Bands.forwardWord (Tile.onTorus D) (g a)) :
    compose (l.flatMap f) = Bands.forwardWord (Tile.onTorus D) (l.flatMap g) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    funext x
    rw [List.flatMap_cons, List.flatMap_cons, compose_append, Bands.forward_append,
      h a List.mem_cons_self, ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

/-- The rotation of a square in a quarter row is the composition of the tiles of the row. -/
theorem compose_quarterMove {B : ℤ} {top i : ℕ} {n : ℤ} {j : ℕ} (hD : 0 < Bands.P B top)
    (ht : (Tile.quarter (Bands.left B i n) ((j:ℤ) * Bands.width B i) (Bands.width B i)).valid
      (Bands.P B top)) :
    compose [quarterMove B top i n j] =
      Bands.forwardWord (Tile.onTorus (Bands.P B top)) (Bands.quarterRow B i n j) := by
  funext x
  change (quarterMove B top i n j).map x = _
  simp only [Bands.quarterRow]
  by_cases hs : Bands.stripe (Bands.kick B i : ℝ) (((j:ℤ) * Bands.width B i : ℤ) : ℝ)
  · rw [quarterMove, if_pos hs, if_pos hs, cw_map_eq_tc hD ht]
  · rw [quarterMove, if_neg hs, if_neg hs]
    have e := tileMove_map hD ht
    simp only [tileMove] at e
    rw [e]
    rfl

theorem tile_valid_tc {B : ℤ} (hB : 8 ≤ B) (top : ℕ) {a : Ticket} (ha : a ∈ Bands.diary B top)
    {t : Tile} (ht : t ∈ Bands.tilesOf B top a) : t.valid (Bands.P B top) :=
  Bands.actual_tile_valid hB top (List.mem_flatMap.mpr ⟨a, ha, ht⟩)

/-- The composition of the moves of a ticket is the composition of its tiles. -/
theorem compose_ticketMoves {B : ℤ} (hB : 8 ≤ B) (top : ℕ) {a : Ticket}
    (ha : a ∈ Bands.diary B top) :
    compose (ticketMoves B top a) =
      Bands.forwardWord (Tile.onTorus (Bands.P B top)) (Bands.tilesOf B top a) := by
  have hD : 0 < Bands.P B top := Bands.wpos (by omega) _
  have valid := fun t (ht : t ∈ Bands.tilesOf B top a) => tile_valid_tc hB top ha ht
  cases a with
  | shear t => exact compose_map_tileMove hD _ valid
  | restore i n => exact compose_map_tileMove hD _ valid
  | opening i n =>
    rw [tilesOf_opening_tc] at valid ⊢
    have hq : compose ((Bands.rows B top i).map (quarterMove B top i n)) =
        Bands.forwardWord (Tile.onTorus (Bands.P B top))
          ((Bands.rows B top i).flatMap (Bands.quarterRow B i n)) := by
      rw [List.map_eq_flatMap]
      exact compose_flatMap_tc _ _ _ (fun j hj => compose_quarterMove hD
        (valid _ (List.mem_append_left _
          (List.mem_flatMap.mpr ⟨j, hj, quarter_mem_quarterRow_tc B i n j⟩))))
    funext x
    simp only [ticketMoves]
    rw [compose_append, Bands.forward_append, hq,
      compose_map_tileMove hD _ (fun t ht => valid t (List.mem_append_right _ ht))]

/-- The composition of the moves of the construction is the composition of its tiles. -/
theorem compose_constructionMoves {B : ℤ} (hB : 8 ≤ B) (top : ℕ) :
    compose (constructionMoves B top) =
      Bands.forwardWord (Tile.onTorus (Bands.P B top)) (Bands.tileDiary B top) :=
  compose_flatMap_tc _ _ _ (fun _ ha => compose_ticketMoves hB top ha)

theorem quarterMove_valid {B : ℤ} {top i : ℕ} {n : ℤ} {j : ℕ} (hD : 0 < Bands.P B top)
    (ht : (Tile.quarter (Bands.left B i n) ((j:ℤ) * Bands.width B i) (Bands.width B i)).valid
      (Bands.P B top)) :
    (quarterMove B top i n j).Valid := by
  obtain ⟨hl, -, hs, has, -⟩ := ht
  exact ⟨side_bounds_tc hD hs (by omega), side_bounds_tc hD hs (by omega), Or.inr rfl⟩

theorem map_tileMove_valid_tc {D : ℤ} (hD : 0 < D) {l : List Tile} (hl : ∀ t ∈ l, t.valid D) :
    ∀ m ∈ l.map (tileMove D), m.Valid := by
  intro m hm
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hm
  exact tileMove_valid hD (hl t ht)

/-- The moves of a ticket are valid. -/
theorem ticketMoves_valid {B : ℤ} (hB : 8 ≤ B) (top : ℕ) {a : Ticket}
    (ha : a ∈ Bands.diary B top) : ∀ m ∈ ticketMoves B top a, m.Valid := by
  have hD : 0 < Bands.P B top := Bands.wpos (by omega) _
  have valid := fun t (ht : t ∈ Bands.tilesOf B top a) => tile_valid_tc hB top ha ht
  cases a with
  | shear t => exact map_tileMove_valid_tc hD valid
  | restore i n => exact map_tileMove_valid_tc hD valid
  | opening i n =>
    rw [tilesOf_opening_tc] at valid
    intro m hm
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hm
      exact quarterMove_valid hD (valid _ (List.mem_append_left _
        (List.mem_flatMap.mpr ⟨j, hj, quarter_mem_quarterRow_tc B i n j⟩)))
    · exact map_tileMove_valid_tc hD (fun t ht => valid t (List.mem_append_right _ ht)) m hm

/-- The moves of the construction are valid. -/
theorem constructionMoves_valid {B : ℤ} (hB : 8 ≤ B) (top : ℕ) :
    ∀ m ∈ constructionMoves B top, m.Valid := by
  intro m hm
  obtain ⟨a, ha, hm⟩ := List.mem_flatMap.mp hm
  exact ticketMoves_valid hB top ha m hm

end Bressan.Turns
