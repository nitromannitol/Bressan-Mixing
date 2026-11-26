import Bressan.SpeedBandsRows
import Bressan.BandsTileBudget
import Bressan.BandsTileBounds

/-! # The speed of the flow of Theorem 1 of the paper on Conjecture 1

Each ticket of the diary is realized with the rows of its column running at the same time. A shear
ticket translates a strip by `2B/P`. An opening turns the squares of its column, then exchanges two
strips or translates the right half of the column; a restore exchanges the two strips back. The
turns and exchanges have integral of the speed a constant times the width of the column. Summing
over the diary as for the cost bounds the integral of the speed by `B + 192 J + 2`. -/
noncomputable section
open Set MeasureTheory
namespace Bressan.Speed
open Bressan.Repair Bressan.Bands
open Bressan.Schedule.Ticket (shear opening restore)

open scoped Classical in
/-- The bound on the integral of the speed of the realization of one ticket of the diary. -/
def ticketSpeed (B : ℤ) (top : ℕ) : Ticket → ℝ
  | .shear _ => |((2*B:ℤ):ℝ)/(P B top:ℝ)|
  | .opening i n => 24*((width B i:ℝ)/(P B top:ℝ)) +
      if park B top i n then 64*((width B i:ℝ)/(P B top:ℝ)) else |(kick B i:ℝ)/(P B top:ℝ)|
  | .restore i _ => 64*((width B i:ℝ)/(P B top:ℝ))

theorem forwardWord_append {α : Type*} (ideal : α → Torus → Torus) (u w : List α) (x : Torus) :
    forwardWord ideal (u ++ w) x = forwardWord ideal w (forwardWord ideal u x) := by
  simp only [forwardWord, List.foldl_append]

/-- Every ticket of the diary is realized with the integral of the speed bounded by
`ticketSpeed`. -/
theorem ticket_realizable {B : ℤ} (bp : 0 < B) (top : ℕ) (a : Ticket)
    (hv : ∀ t ∈ tilesOf B top a, t.valid (P B top)) :
    SpeedRealizable (forwardWord (Tile.onTorus (P B top)) (tilesOf B top a))
      (((tilesOf B top a).map (Tile.price (P B top) (128*Real.pi))).sum)
      (ticketSpeed B top a) := by
  have hD : 0 < P B top := wpos bp (top+1)
  cases a with
  | shear t =>
    have e : tilesOf B top (shear t) = [Tile.shear t (P B top) (2*B)] := rfl
    rw [e] at hv ⊢
    exact shear_tile hD (hv _ List.mem_cons_self)
  | opening i n =>
    by_cases hp : park B top i n
    · have e : tilesOf B top (opening i n) = (rows B top i).flatMap (quarterRow B i n) ++
          (rows B top i).flatMap (exchangeRow B i n) := by
        simp only [tilesOf, if_pos hp]
      rw [e] at hv ⊢
      have Q := quarter_part bp (top := top) (i := i) (n := n)
        (fun t ht => hv t (List.mem_append_left _ ht))
      have E := exchange_part bp (top := top) (i := i) (n := n)
        (fun t ht => hv t (List.mem_append_right _ ht))
      refine (Q.seq E).weaken (fun x => (forwardWord_append _ _ _ x).symm)
        (le_of_eq (by rw [List.map_append, List.sum_append])) (le_of_eq ?_)
      simp only [ticketSpeed, if_pos hp]
    · have e : tilesOf B top (opening i n) = (rows B top i).flatMap (quarterRow B i n) ++
          [.shear (edge B i n - fine B i) (edge B i n) (kick B i)] := by
        simp only [tilesOf, if_neg hp]
      rw [e] at hv ⊢
      have Q := quarter_part bp (top := top) (i := i) (n := n)
        (fun t ht => hv t (List.mem_append_left _ ht))
      have E := shear_tile hD (hv _ (List.mem_append_right _ List.mem_cons_self))
      refine (Q.seq E).weaken (fun x => (forwardWord_append _ _ _ x).symm)
        (le_of_eq (by rw [List.map_append, List.sum_append])) (le_of_eq ?_)
      simp only [ticketSpeed, if_neg hp]
  | restore i n => exact exchange_part bp hv

/-- The whole diary, one ticket after another. -/
theorem diary_realizable {B : ℤ} (hB : 8 ≤ B) (top : ℕ) :
    SpeedRealizable (forwardWord (Tile.onTorus (P B top)) (tileDiary B top))
      (((tileDiary B top).map (Tile.price (P B top) (128*Real.pi))).sum)
      (((diary B top).map (ticketSpeed B top)).sum) :=
  SpeedRealizable.seqList (Tile.onTorus (P B top)) (Tile.price (P B top) (128*Real.pi))
    (tilesOf B top) (ticketSpeed B top) (diary B top) (fun a ha => ticket_realizable (by omega) top a
      (fun t ht => actual_tile_valid hB top (List.mem_flatMap.mpr ⟨a, ha, ht⟩)))

/-- The integral of the speed over the diary is at most `B + 192 J + 2`, where `J = top + 1`. -/
theorem diary_speed {B : ℤ} (hB : 8 ≤ B) (top : ℕ) :
    ((diary B top).map (ticketSpeed B top)).sum ≤ (B:ℝ) + 2 + 192*(top+1:ℕ) := by
  have bp : 0 < B := by omega
  have pp : 0 < (P B top:ℝ) := by exact_mod_cast wpos bp (top+1)
  have kn (i : ℕ) : 0 ≤ (kick B i:ℝ)/(P B top:ℝ) := by
    have hk : 0 ≤ (kick B i:ℝ) := by
      unfold kick fine; push_cast; have := rpos bp i; positivity
    exact div_nonneg hk pp.le
  have os (i : ℕ) (hi : i ≤ top) :
      (∑ n ∈ openingsAt B top i, ticketSpeed B top (.opening i n)) =
        (openingsAt B top i).card*(24*ratio B top i) +
        (restoresAt B top i).card*(64*ratio B top i) + 2*((kick B i:ℝ)/(P B top:ℝ)) := by
    let S := openingsAt B top i
    let R := restoresAt B top i
    have sub : R ⊆ S := Finset.filter_subset _ _
    have parkI (n : ℤ) (hn : n∈S) : n∈R ↔ park B top i n := by
      have hc := (Finset.mem_filter.mp hn).2
      simp [R,restoresAt,S,hn,hc]
    have cnt := (event_counts hB hi).2.2
    have cnt' : ((S \ R).card:ℝ) = 2 := by exact_mod_cast cnt
    change (∑ n ∈ S, ticketSpeed B top (.opening i n)) = _
    calc
      _ = ∑ n ∈ S, (24*ratio B top i +
          if n ∈ R then 64*ratio B top i else (kick B i:ℝ)/(P B top:ℝ)) := by
        apply Finset.sum_congr rfl
        intro n hn
        simp only [ticketSpeed, ratio]
        by_cases h : n ∈ R
        · rw [if_pos h, if_pos ((parkI n hn).mp h)]
        · rw [if_neg h, if_neg (mt (parkI n hn).mpr h), abs_of_nonneg (kn i)]
      _ = _ := by
        rw [Finset.sum_add_distrib,Finset.sum_ite,show S.filter (fun n => n ∈ R) = R by
          ext n; simp; exact fun hn => sub hn,
          show S.filter (fun n => n ∉ R) = S \ R by ext; simp]
        simp only [Finset.sum_const, nsmul_eq_mul]
        rw [cnt']
        ring
  have rs (i : ℕ) : (∑ n ∈ restoresAt B top i, ticketSpeed B top (.restore i n)) =
      (restoresAt B top i).card*(64*ratio B top i) := by
    simp [ticketSpeed, ratio]
  have ps : (∑ t ∈ pulseSet B top, ticketSpeed B top (.shear t)) =
      (pulseSet B top).card*(2*(B:ℝ)/(P B top:ℝ)) := by
    have ff (t : ℤ) : ticketSpeed B top (.shear t) = 2*(B:ℝ)/(P B top:ℝ) := by
      simp only [ticketSpeed]
      rw [abs_of_nonneg (div_nonneg (by exact_mod_cast (show 0 ≤ 2*B by omega)) pp.le)]
      push_cast
      ring
    simp_rw [ff]
    simp
  rw [diary_sum, ps]
  have o_le : (∑ i ∈ Finset.range (top+1), ∑ n ∈ openingsAt B top i,
      ticketSpeed B top (.opening i n)) =
      ∑ i ∈ Finset.range (top+1), ((openingsAt B top i).card*(24*ratio B top i) +
        (restoresAt B top i).card*(64*ratio B top i) + 2*((kick B i:ℝ)/(P B top:ℝ))) :=
    Finset.sum_congr rfl (fun i hi => os i (by simpa [Nat.lt_succ_iff] using hi))
  rw [o_le, Finset.sum_congr rfl (fun i _ => rs i)]
  have st := shear_budget hB top
  have tt := turn_budget hB top 64 (by norm_num)
  have pulses : (pulseSet B top).card*(4*(B:ℝ)/(P B top:ℝ)) =
      2*((pulseSet B top).card*(2*(B:ℝ)/(P B top:ℝ))) := by ring
  have kicks : (∑ i ∈ Finset.range (top+1), 4*(kick B i:ℝ)/(P B top:ℝ)) =
      2*∑ i ∈ Finset.range (top+1), 2*((kick B i:ℝ)/(P B top:ℝ)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have turns : (∑ i ∈ Finset.range (top+1), ((openingsAt B top i).card*(24*ratio B top i) +
      (restoresAt B top i).card*(64*ratio B top i))) +
      ∑ i ∈ Finset.range (top+1), (restoresAt B top i).card*(64*ratio B top i) ≤
      ∑ i ∈ Finset.range (top+1),
        (((openingsAt B top i).card:ℝ)+2*((restoresAt B top i).card:ℝ)) *
          (64*(width B i:ℝ)/(P B top:ℝ)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have r0 : 0 ≤ ratio B top i := div_nonneg (by exact_mod_cast (wpos bp i).le) pp.le
    have c0 : (0:ℝ) ≤ (openingsAt B top i).card := Nat.cast_nonneg _
    have e : 64*(width B i:ℝ)/(P B top:ℝ) = 64*ratio B top i := by unfold ratio; ring
    rw [e]
    nlinarith [mul_nonneg c0 r0]
  have split : (∑ i ∈ Finset.range (top+1), ((openingsAt B top i).card*(24*ratio B top i) +
      (restoresAt B top i).card*(64*ratio B top i) + 2*((kick B i:ℝ)/(P B top:ℝ)))) =
      (∑ i ∈ Finset.range (top+1), ((openingsAt B top i).card*(24*ratio B top i) +
      (restoresAt B top i).card*(64*ratio B top i))) +
      ∑ i ∈ Finset.range (top+1), 2*((kick B i:ℝ)/(P B top:ℝ)) := Finset.sum_add_distrib
  rw [split]
  push_cast at tt ⊢
  linarith

end Bressan.Speed
