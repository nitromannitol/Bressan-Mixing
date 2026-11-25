import Bressan.ScheduleSnapshots
import Bressan.PairsWord
import Bressan.PairsPhysical

noncomputable section
open scoped Classical
namespace Bressan.Schedule
open Bressan.Pairs

def gridRows (B : ℤ) (top i : ℕ) : ℕ := (B*B^(top-i)).toNat
def gridIndex (B : ℤ) (i : ℕ) (x : ℝ) : ℕ := (homeIndex B i x-1).toNat

theorem gridRows_cast {B : ℤ} (bp : 0 < B) (top i : ℕ) :
    (gridRows B top i : ℤ) = B*B^(top-i) :=
  Int.toNat_of_nonneg (mul_nonneg bp.le (pow_nonneg bp.le _))

theorem gridRows_fit {B : ℤ} (bp : 0 < B) {i top : ℕ} (hi : i ≤ top) :
    (period B top : ℝ) = (gridRows B top i:ℝ)*physicalColumnWidth B i := by
  have he := period_grid B hi
  unfold edge at he
  have hcast := gridRows_cast bp top i
  unfold physicalColumnWidth
  exact_mod_cast (show period B top = (gridRows B top i:ℤ)*(4*radius B i) by rw [hcast,he]; ring)

theorem rowCount_grid {B : ℤ} (bp : 0 < B) {i top : ℕ} (hi : i ≤ top) :
    rowCount (period B top:ℝ) (physicalColumnWidth B i) = gridRows B top i := by
  have hr := radius_pos bp i
  have hs : 0 < physicalColumnWidth B i := by unfold physicalColumnWidth; exact_mod_cast (show 0 < 4*radius B i by omega)
  rw [rowCount,gridRows_fit bp hi,mul_div_cancel_right₀ _ hs.ne',Nat.floor_natCast]

theorem column_width_succ (B : ℤ) (i : ℕ) :
    physicalColumnWidth B (i+1) = (B:ℝ)*physicalColumnWidth B i := by
  unfold physicalColumnWidth
  rw [radius_succ]
  push_cast
  ring

theorem column_width_top (B : ℤ) (top : ℕ) :
    physicalColumnWidth B (top+1) = (period B top : ℝ) := by
  unfold physicalColumnWidth period
  rw [radius_succ]
  push_cast
  ring

theorem column_width_sideAt (B : ℤ) (i : ℕ) :
    physicalColumnWidth B i = sideAt (4*(B:ℝ)) B i := by
  unfold physicalColumnWidth radius sideAt
  rw [pow_succ]
  push_cast
  ring

theorem left_plus_width (B : ℤ) (i : ℕ) (n : ℤ) :
    physicalColumnLeft B i n + physicalColumnWidth B i = (edge B i n:ℝ) := by
  unfold physicalColumnLeft physicalColumnWidth
  push_cast
  ring

theorem canonical_chart_offset {B : ℤ} (bp : 0 < B) (x : ℝ) (i : ℕ) :
    ValidOffset B (offsetAt (4*(B:ℝ)) B (fun j => physicalColumnLeft B j (homeIndex B j x)) i) := by
  have bound := column_nested bp (Nat.le_succ i) (home_contains bp i x) (home_contains bp (i+1) x)
  let l := physicalColumnLeft B i (homeIndex B i x)
  let u := physicalColumnLeft B (i+1) (homeIndex B (i+1) x)
  let s := physicalColumnWidth B i
  have hL : u ≤ l := by
    dsimp [u,l,physicalColumnLeft]
    exact_mod_cast bound.1
  have hR : l+s ≤ u+(B:ℝ)*s := by
    change physicalColumnLeft _ _ _ + physicalColumnWidth _ _ ≤ physicalColumnLeft _ _ _ + (B:ℝ)*physicalColumnWidth _ _
    rw [← column_width_succ,left_plus_width,left_plus_width]
    exact_mod_cast bound.2
  have hb : 0 < (B:ℝ) := by exact_mod_cast bp
  have hs : 0 < s := by
    unfold s physicalColumnWidth
    exact_mod_cast (show 0 < 4*radius B i by have := radius_pos bp i; omega)
  have den := mul_pos hb hs
  unfold offsetAt
  rw [← column_width_sideAt]
  change 0 ≤ (l-u)/((B:ℝ)*s) ∧ (l-u)/((B:ℝ)*s)+1/(B:ℝ) ≤ 1
  constructor
  · exact div_nonneg (sub_nonneg.mpr hL) den.le
  · have he : 1/(B:ℝ) = s/((B:ℝ)*s) := by field_simp
    rw [he,←add_div,div_le_one den]
    linarith

theorem grid_index_spec {B : ℤ} (bp : 0 < B) {i top : ℕ} (hi : i ≤ top) {x : ℝ}
    (x0 : 0 ≤ x) (xs : x < (stop B top:ℝ)) :
    (gridIndex B i x:ℤ)+1 = homeIndex B i x ∧
    gridIndex B i x < rowCount (period B top:ℝ) (physicalColumnWidth B i) ∧
    physicalColumnLeft B i (homeIndex B i x) = (gridIndex B i x:ℝ)*physicalColumnWidth B i := by
  have hc := home_scheduled bp hi x0 xs
  have ⟨hn,hn'⟩ := (scheduled_column_indices bp i top hi _).mp hc
  have hc' : (gridIndex B i x:ℤ) = homeIndex B i x-1 := Int.toNat_of_nonneg (by omega)
  refine ⟨by omega,?_,?_⟩
  · rw [rowCount_grid bp hi]
    have hr := gridRows_cast bp top i
    have hpow := pow_pos bp (top-i)
    have hh : (gridIndex B i x:ℤ) < (gridRows B top i:ℤ) := by
      rw [hr,hc']
      nlinarith
    exact_mod_cast hh
  · unfold physicalColumnLeft physicalColumnWidth edge
    exact_mod_cast (show 4*radius B i*homeIndex B i x-4*radius B i =
      (gridIndex B i x:ℤ)*(4*radius B i) by rw [hc']; ring)

private theorem columnTurns_open (left side : ℝ) (n : ℕ) (p : ℝ × ℝ)
    (h : p.1 ∈ Set.Ioo left (left+side)) :
    (columnTurns left side n p).1 ∈ Set.Ioo left (left+side) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    let q := columnTurns left side n p
    change (squareTurn left (n*side) side q).1 ∈ _
    by_cases inside : q ∈ squareRegion left (n*side) side
    · have hv := inside.2
      simp only [squareTurn,Set.piecewise_eq_of_mem _ _ _ inside,affineQuarter,Set.mem_Ioo]
      exact ⟨by linarith [hv.2],by linarith [hv.1]⟩
    · simpa [squareTurn,inside,q] using ih

def openColumn (B : ℤ) (i : ℕ) (n : ℤ) := Set.Ioo (physicalColumnLeft B i n) (edge B i n:ℝ)

theorem actualTurn_source (P : ℝ) [Fact (0 < P)] {B : ℤ} (bp : 0 < B) (i : ℕ) (n : ℤ) :
    Confined (Prod.fst ⁻¹' sourceColumn B i n) ((actualRotations P bp).turn i n) := by
  change Confined (Prod.fst ⁻¹' Set.Ico (physicalColumnLeft B i n) (edge B i n:ℝ))
    (cylTurn P _ _ _)
  rw [← left_plus_width]
  exact cylTurn_confined _ _ _ _

theorem actualTurn_open (P : ℝ) [Fact (0 < P)] {B : ℤ} (bp : 0 < B) (i : ℕ) (n : ℤ)
    (p : ℝ × AddCircle P) (h : p.1 ∈ openColumn B i n) :
    ((actualRotations P bp).turn i n p).1 ∈ openColumn B i n := by
  unfold openColumn at *
  rw [← left_plus_width] at h ⊢
  exact columnTurns_open _ _ _ (liftCyl P p) h

theorem home_open_subset {B : ℤ} (bp : 0 < B) {i j : ℕ} (hi : i ≤ j) (x : ℝ) :
    openColumn B i (homeIndex B i x) ⊆ openColumn B j (homeIndex B j x) := by
  have ⟨hl,hr⟩ := column_nested bp hi (home_contains bp i x) (home_contains bp j x)
  exact Set.Ioo_subset_Ioo (by unfold physicalColumnLeft; exact_mod_cast hl) (by exact_mod_cast hr)

theorem stages_open (P : ℝ) [Fact (0 < P)] {B : ℤ} (bp : 0 < B) (d : AddCircle P)
    (x : ℝ) (p : ℝ × AddCircle P) (hp : p.1 ∈ openColumn B 0 (homeIndex B 0 x)) (i : ℕ) :
    (Ticket.stagesFrom bp (actualRotations P bp) d x p i).1 ∈ openColumn B i (homeIndex B i x) := by
  induction i with
  | zero => exact hp
  | succ i ih =>
    rw [Ticket.stagesFrom_succ]
    exact home_open_subset bp (Nat.le_succ i) x (actualTurn_open P bp i _ _ ih)

theorem domino_open {B : ℤ} (bp : 0 < B) (k : ℤ) {x : ℝ}
    (lo : (2*k:ℤ) < x) (hi : x < (2*k+1:ℤ)) (i : ℕ) :
    x ∈ openColumn B i (homeIndex B i x) ∧ x+1 ∈ openColumn B i (homeIndex B i x) := by
  have home := home_contains bp i x
  have farhome := (source_even_domino i _ k lo hi).mp home
  have interior (a : ℤ) (z : ℝ) (az : (a:ℝ) < z) (za : z < ((a+1:ℤ):ℝ))
      (h : z ∈ sourceColumn B i (homeIndex B i x)) : z ∈ openColumn B i (homeIndex B i x) := by
    refine ⟨lt_of_le_of_ne h.1 ?_,h.2⟩
    intro eq
    rw [←eq] at az za
    change (a:ℝ) < ((_ : ℤ) : ℝ) at az
    change ((_ : ℤ) : ℝ) < ((_ : ℤ) : ℝ) at za
    have hl : a < edge B i (homeIndex B i x)-4*radius B i := by exact_mod_cast az
    have hr : edge B i (homeIndex B i x)-4*radius B i < a+1 := by exact_mod_cast za
    omega
  exact ⟨interior _ _ lo hi home,interior (2*k+1) _ (by push_cast at *; linarith)
    (by push_cast at *; linarith) farhome⟩

end Bressan.Schedule
