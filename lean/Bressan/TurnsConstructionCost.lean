import Bressan.TurnsConstructionWord
import Bressan.BandsTileBudget

/-! # The cost of the construction of the paper on Conjecture 1

With `h = B^{-J}` and the widths `ℓ = B^{i-J}`, `0 ≤ i < J`: the vertical shears of the pulses cost
`2B` in total; the rotations of the squares cost `ℓ²` for each of the `1/ℓ` rows of each of the
`1/ℓ` columns of width `ℓ`, that is `1` at each width; each exchange row is the half turn of a
`2ℓ × ℓ` rectangle followed by the half turns of two `ℓ/2 × ℓ` pieces and of an `ℓ × ℓ` square,
of cost `7ℓ²`, so the two exchanges of each of the `1/ℓ - 2` parked columns cost less than `14` at
each width; and the vertical shears of the right halves of the last two columns of each width cost
`2B ∑ ℓ < 3` in total, together with the pulses at most `2B + 3`. -/
noncomputable section
open Set
open scoped Classical
namespace Bressan.Turns
open Bressan.Bands (Tile Ticket)

/-- An exchange row is the half turn of a `2w × w` rectangle followed by the half turns of its two
end pieces of size `w/2 × w` and of the `w × w` square between them; its price is `7 w²`. -/
theorem exchangeRow_price_tc {B : ℤ} (bp : 0 < B) (top i : ℕ) (n : ℤ) (j : ℕ) :
    ((Bands.exchangeRow B i n j).map (Tile.price (Bands.P B top) 1)).sum =
      7 * ((Bands.width B i : ℝ) / Bands.P B top) ^ 2 := by
  let w := Bands.width B i
  let a := Bands.edge B i n - Bands.fine B i
  let b := Bands.edge B i n + 12 * Bands.r B i
  let f := Bands.fine B i
  have W : 0 < w := Bands.wpos bp i
  have eq : b - a = 2 * w := by dsimp [a, b, w, Bands.width, Bands.fine]; ring
  have eqf : w = 2 * f := by dsimp [w, Bands.width, f, Bands.fine]; ring
  have hd : b - f - (a + f) = w := by omega
  simp only [Bands.exchangeRow, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Tile.price, add_sub_cancel_left, sub_sub_cancel]
  change 1 * ((max (b - a) w : ℤ) / (Bands.P B top : ℝ)) ^ 2 +
    (1 * ((max f w : ℤ) / (Bands.P B top : ℝ)) ^ 2 +
    (1 * ((max (b - f - (a + f)) w : ℤ) / (Bands.P B top : ℝ)) ^ 2 +
    (1 * ((max f w : ℤ) / (Bands.P B top : ℝ)) ^ 2 + 0))) = _
  rw [eq, hd, max_eq_left (by omega : w ≤ 2 * w), max_eq_right (by omega : f ≤ w), max_self]
  push_cast
  ring

/-- The exchange rows of a column of width `w` cost `7 w/D` in total. -/
theorem exchangeRows_price_tc {B : ℤ} (bp : 0 < B) {top i : ℕ} (hi : i ≤ top) (n : ℤ) :
    (((Bands.rows B top i).flatMap (Bands.exchangeRow B i n)).map
      (Tile.price (Bands.P B top) 1)).sum ≤ 7 * Bands.ratio B top i := by
  apply (Bands.rows_price _ _ _ _ (fun j _ => (exchangeRow_price_tc bp top i n j).le)).trans_eq
  have e := Bands.row_normalization bp hi
  unfold Bands.ratio
  calc _ = 7 * ((Bands.rows B top i).length *
        ((Bands.width B i : ℝ) / Bands.P B top) ^ 2) := by ring
    _ = _ := by rw [e]

theorem quarterMove_price {B : ℤ} (top i : ℕ) (n : ℤ) (j : ℕ) :
    movePrice (quarterMove B top i n j) = ((Bands.width B i : ℝ) / Bands.P B top) ^ 2 := by
  simp [movePrice, quarterMove, Move.turnCost, Move.shearCost]

/-- The rotations of the squares of a column of width `w` cost `w/D` in total. -/
theorem quarterMoves_price_tc {B : ℤ} (bp : 0 < B) {top i : ℕ} (hi : i ≤ top) (n : ℤ) :
    (((Bands.rows B top i).map (quarterMove B top i n)).map movePrice).sum ≤
      Bands.ratio B top i := by
  rw [show (Bands.rows B top i).map (quarterMove B top i n) =
    (Bands.rows B top i).flatMap (fun j => [quarterMove B top i n j]) by rw [List.map_eq_flatMap]]
  apply (Bands.rows_price _ _ _ (((Bands.width B i : ℝ) / Bands.P B top) ^ 2)
    (fun j _ => by simp [quarterMove_price])).trans_eq
  exact Bands.row_normalization bp hi

theorem map_tileMove_price_tc {D : ℤ} (hD : 0 < D) (l : List Tile) (hl : ∀ t ∈ l, t.valid D) :
    ((l.map (tileMove D)).map movePrice).sum ≤ (l.map (Tile.price D 1)).sum := by
  rw [List.map_map]
  exact List.sum_le_sum (fun t ht => tileMove_price hD (hl t ht))

/-- The cost of the moves of the construction is at most `2B + 3 + 15 (top + 1)`. -/
theorem constructionMoves_price {B : ℤ} (hB : 8 ≤ B) (top : ℕ) :
    ((constructionMoves B top).map movePrice).sum ≤ 2 * (B:ℝ) + 3 + 15 * ((top:ℝ) + 1) := by
  have bp : 0 < B := by omega
  have hD : 0 < Bands.P B top := Bands.wpos bp (top+1)
  have pp : (0:ℝ) < Bands.P B top := by exact_mod_cast hD
  let f (a : Ticket) := ((ticketMoves B top a).map movePrice).sum
  have direct (i : ℕ) : 2 * |(Bands.kick B i : ℝ) / Bands.P B top| = Bands.edgePrice B top i := by
    have hk : 0 ≤ (Bands.kick B i : ℝ) := by
      unfold Bands.kick Bands.fine; push_cast; have := Bands.rpos bp i; positivity
    rw [abs_of_nonneg (div_nonneg hk pp.le)]; dsimp [Bands.edgePrice]; ring
  -- the pulses
  have fs (t : ℤ) (ht : t ∈ Bands.pulseSet B top) : f (.shear t) ≤ 4 * (B:ℝ) / Bands.P B top := by
    have ha : (.shear t : Ticket) ∈ Bands.diary B top := by
      rw [Bands.mem_diary, Bands.mem_shear]
      simpa [Bands.pulseSet] using ht
    refine (map_tileMove_price_tc hD _ (fun s hs => tile_valid_tc hB top ha hs)).trans_eq ?_
    have bb : 0 ≤ (2 * (B:ℝ)) / Bands.P B top := by positivity
    simp only [Bands.tilesOf, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Tile.price,
      add_zero, Int.cast_mul, Int.cast_ofNat, abs_of_nonneg bb]
    ring
  -- the restorations
  have fr (i : ℕ) (n : ℤ) (hi : i ≤ top) (hn : n ∈ Bands.restoresAt B top i) :
      f (.restore i n) ≤ 7 * Bands.ratio B top i := by
    have hp : (i, n) ∈ Bands.parked B top := (Finset.mem_filter.mp hn).2
    have ha : (.restore i n : Ticket) ∈ Bands.diary B top := by
      rw [Bands.mem_diary, Bands.mem_restore]; exact hp
    exact (map_tileMove_price_tc hD _ (fun s hs => tile_valid_tc hB top ha hs)).trans
      (exchangeRows_price_tc bp hi n)
  -- the openings
  have fo (i : ℕ) (n : ℤ) (hi : i ≤ top) (hn : n ∈ Bands.openingsAt B top i) :
      f (.opening i n) ≤ Bands.ratio B top i +
        if n ∈ Bands.restoresAt B top i then 7 * Bands.ratio B top i
        else Bands.edgePrice B top i := by
    have hc : (i, n) ∈ Bands.cols B top := (Finset.mem_filter.mp hn).2
    have ha : (.opening i n : Ticket) ∈ Bands.diary B top := by
      rw [Bands.mem_diary, Bands.mem_open]; exact hc
    have valid := fun t (ht : t ∈ Bands.tilesOf B top (.opening i n)) => tile_valid_tc hB top ha ht
    rw [tilesOf_opening_tc] at valid
    have parkI : n ∈ Bands.restoresAt B top i ↔ Bands.park B top i n := by
      simp [Bands.restoresAt, hn, hc]
    simp only [f, ticketMoves, List.map_append, List.sum_append]
    apply add_le_add (quarterMoves_price_tc bp hi n)
    refine (map_tileMove_price_tc hD _ (fun t ht => valid t (List.mem_append_right _ ht))).trans ?_
    by_cases h : n ∈ Bands.restoresAt B top i
    · rw [if_pos h, openingTail, if_pos (parkI.mp h)]
      exact exchangeRows_price_tc bp hi n
    · rw [if_neg h, openingTail, if_neg (mt parkI.mpr h)]
      simp [Tile.price, direct]
  have os (i : ℕ) (hi : i ≤ top) :
      (∑ n ∈ Bands.openingsAt B top i, f (.opening i n)) ≤
        (Bands.openingsAt B top i).card * Bands.ratio B top i +
        (Bands.restoresAt B top i).card * (7 * Bands.ratio B top i) +
        2 * Bands.edgePrice B top i := by
    let S := Bands.openingsAt B top i
    let R := Bands.restoresAt B top i
    have sub : R ⊆ S := Finset.filter_subset _ _
    have cnt := (Bands.event_counts hB hi).2.2
    have cnt' : ((S \ R).card:ℝ) = 2 := by exact_mod_cast cnt
    change (∑ n ∈ S, f (.opening i n)) ≤ _
    calc
      _ ≤ ∑ n ∈ S, (Bands.ratio B top i +
          if n ∈ R then 7 * Bands.ratio B top i else Bands.edgePrice B top i) :=
        Finset.sum_le_sum (fun n hn => fo i n hi hn)
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_ite,
          show S.filter (fun n => n ∈ R) = R by ext n; simp; exact fun hn => sub hn,
          show S.filter (fun n => n ∉ R) = S \ R by ext; simp]
        simp only [Finset.sum_const, nsmul_eq_mul, cnt']
        ring
  have rs (i : ℕ) (hi : i ≤ top) :
      (∑ n ∈ Bands.restoresAt B top i, f (.restore i n)) ≤
        (Bands.restoresAt B top i).card * (7 * Bands.ratio B top i) := by
    calc _ ≤ ∑ _n ∈ Bands.restoresAt B top i, 7 * Bands.ratio B top i :=
          Finset.sum_le_sum (fun n hn => fr i n hi hn)
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]
  have ps : (∑ t ∈ Bands.pulseSet B top, f (.shear t)) ≤
      (Bands.pulseSet B top).card * (4 * (B:ℝ) / Bands.P B top) := by
    calc _ ≤ ∑ _t ∈ Bands.pulseSet B top, 4 * (B:ℝ) / Bands.P B top := Finset.sum_le_sum fs
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]
  have width_i (i : ℕ) (hi : i ≤ top) :
      ((Bands.openingsAt B top i).card:ℝ) * Bands.ratio B top i +
        14 * ((Bands.restoresAt B top i).card:ℝ) * Bands.ratio B top i ≤ 15 := by
    obtain ⟨ha, hb, _⟩ := Bands.event_counts hB hi
    have eq : (Bands.P B top:ℝ) = (Bands.width B i:ℝ) * (Bands.N B top i:ℝ) := by
      exact_mod_cast Bands.period_grid B hi
    have za : ((Bands.openingsAt B top i).card:ℝ) = (Bands.N B top i:ℝ) := by exact_mod_cast ha
    have zb : ((Bands.restoresAt B top i).card:ℝ) = (Bands.N B top i:ℝ) - 2 := by
      exact_mod_cast hb
    have hw : (0:ℝ) < Bands.width B i := by exact_mod_cast Bands.wpos bp i
    have r0 : 0 ≤ Bands.ratio B top i := div_nonneg hw.le pp.le
    have r1 : (Bands.N B top i:ℝ) * Bands.ratio B top i = 1 := by
      have hN : (0:ℝ) < Bands.N B top i := by
        have := Bands.N_large hB hi
        exact_mod_cast (show 0 < Bands.N B top i by omega)
      unfold Bands.ratio; rw [eq]; field_simp
    rw [za, zb]
    have e : (Bands.N B top i:ℝ) * Bands.ratio B top i +
        14 * ((Bands.N B top i:ℝ) - 2) * Bands.ratio B top i =
        15 * ((Bands.N B top i:ℝ) * Bands.ratio B top i) - 28 * Bands.ratio B top i := by ring
    rw [e, r1]
    linarith
  rw [constructionMoves, Bands.flat_price, Bands.diary_sum]
  change (∑ t ∈ Bands.pulseSet B top, f (.shear t)) +
    (∑ i ∈ Finset.range (top+1), ∑ n ∈ Bands.openingsAt B top i, f (.opening i n)) +
    (∑ i ∈ Finset.range (top+1), ∑ n ∈ Bands.restoresAt B top i, f (.restore i n)) ≤ _
  have osum := Finset.sum_le_sum (s := Finset.range (top+1))
    (fun i hi => os i (by simpa [Nat.lt_succ_iff] using hi))
  have rsum := Finset.sum_le_sum (s := Finset.range (top+1))
    (fun i hi => rs i (by simpa [Nat.lt_succ_iff] using hi))
  have wsum : (∑ i ∈ Finset.range (top+1),
      (((Bands.openingsAt B top i).card:ℝ) * Bands.ratio B top i +
        14 * ((Bands.restoresAt B top i).card:ℝ) * Bands.ratio B top i)) ≤ 15 * ((top:ℝ) + 1) := by
    calc _ ≤ ∑ _i ∈ Finset.range (top+1), (15:ℝ) :=
          Finset.sum_le_sum (fun i hi => width_i i (by simpa [Nat.lt_succ_iff] using hi))
      _ = _ := by simp [mul_comm]
  have st := Bands.shear_budget hB top
  have split : (∑ i ∈ Finset.range (top+1),
        (((Bands.openingsAt B top i).card:ℝ) * Bands.ratio B top i +
          (Bands.restoresAt B top i).card * (7 * Bands.ratio B top i) +
          2 * Bands.edgePrice B top i)) +
      (∑ i ∈ Finset.range (top+1),
        ((Bands.restoresAt B top i).card:ℝ) * (7 * Bands.ratio B top i)) =
      (∑ i ∈ Finset.range (top+1), 4 * (Bands.kick B i:ℝ) / Bands.P B top) +
      (∑ i ∈ Finset.range (top+1),
        (((Bands.openingsAt B top i).card:ℝ) * Bands.ratio B top i +
          14 * ((Bands.restoresAt B top i).card:ℝ) * Bands.ratio B top i)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold Bands.edgePrice
    ring
  linarith [ps, osum, rsum, wsum, st, split]

end Bressan.Turns
