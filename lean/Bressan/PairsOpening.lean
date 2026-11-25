import Bressan.PairsWord
import Bressan.PairsIdentification

/-! The concrete simplified ticket implements the physical ancestral pair
map on an open square away from its horizontal midline. -/
noncomputable section
namespace Bressan.Pairs
open Set MeasureTheory Bressan.Schedule
variable (P : ℝ) [Fact (0 < P)]

omit [Fact (0 < P)] in
theorem rows_of_tiling {side : ℝ} (hs : 0 < side) (rows : ℕ) (fit : P = (rows:ℝ)*side) :
    rowCount P side = rows := by
  unfold rowCount
  rw [fit,mul_div_cancel_right₀ _ hs.ne',Nat.floor_natCast]

theorem scheduled_kick {B : ℤ} (bp : 0 < B) (i : ℕ) (n : ℤ) (p : ℝ × ℝ)
    (hx : p.1 ∈ Ioo (physicalColumnLeft B i n) (physicalColumnLeft B i n + physicalColumnWidth B i))
    (hm : p.1 ≠ physicalColumnLeft B i n + physicalColumnWidth B i/2) :
    Strips.vertical ((strips B bp i n).adjustment ((radius B i).toNat •
        ((2*(B:ℝ):ℝ):AddCircle P))) (projCyl P p) =
      projCyl P (physicalKick (B:ℝ) (physicalColumnLeft B i n) (physicalColumnWidth B i) p) := by
  let s := strips B bp i n
  let x := physicalColumnLeft B i n
  let side := physicalColumnWidth B i
  have left : s.left = x+side/2 := by
    dsimp [s,strips,x,physicalColumnLeft,side,physicalColumnWidth]; push_cast; ring
  have stop : s.left+s.width = x+side := by
    dsimp [s,strips,x,physicalColumnLeft,side,physicalColumnWidth]; push_cast; ring
  have hi : p.1 < s.far := hx.2.trans_le (by rw [← stop]; exact s.apart)
  have nofar : p.1 ∉ s.H := fun h => hi.not_ge h.1
  have amt : (radius B i).toNat • ((2*(B:ℝ):ℝ):AddCircle P) =
      (((B:ℝ)*side/2 : ℝ):AddCircle P) := by
    rw [← AddCircle.coe_nsmul]
    congr 1
    have hr : 0 ≤ radius B i := (radius_pos bp _).le
    rw [nsmul_eq_mul]
    dsimp [side,physicalColumnWidth]
    have hn : ((radius B i).toNat:ℝ) = (radius B i:ℝ) := by exact_mod_cast Int.toNat_of_nonneg hr
    push_cast
    rw [hn]
    ring
  change (p.1, (p.2:AddCircle P) + s.adjustment _ p.1) =
    (p.1, ((p.2 + (if x+side/2 < p.1 then (B:ℝ)*side/2 else 0) : ℝ):AddCircle P))
  by_cases h : x+side/2 < p.1
  · have hl : p.1 ∈ s.L := ⟨left ▸ h.le,stop ▸ hx.2⟩
    simp only [Strips.adjustment, if_pos hl,if_pos h,amt,AddCircle.coe_add]
  · have hl : p.1 ∉ s.L := by
      intro k
      exact h (lt_of_le_of_ne (left ▸ k.1) hm.symm)
    simp only [Strips.adjustment,if_neg hl,if_neg nofar,if_neg h,add_zero]

theorem scheduled_opening_from_lift {B : ℤ} (bp : 0 < B) (top i : ℕ) (n : ℤ)
    (A : Finset (ℕ × ℤ)) (ha : (i,n) ∈ A) (p : ℝ × ℝ)
    (rows : ℕ) (fit : P=(rows:ℝ)*physicalColumnWidth B i)
    (hx : p.1 ∈ Ioo (physicalColumnLeft B i n) (physicalColumnLeft B i n+physicalColumnWidth B i))
    (hrow : Int.fract (p.2/physicalColumnWidth B i) ≠ 0)
    (hmid : Int.fract (p.2/physicalColumnWidth B i) ≠ 1/2) :
    Ticket.execute bp (actualRotations P bp) ((2*(B:ℝ):ℝ):AddCircle P) top A [Ticket.opening i n]
      (projCyl P p) =
      projCyl P (physicalKick B (physicalColumnLeft B i n) (physicalColumnWidth B i)
        (physicalTurn (physicalColumnLeft B i n) (physicalColumnWidth B i) p)) := by
  let x := physicalColumnLeft B i n
  let side := physicalColumnWidth B i
  have hs : 0 < side := by
    dsimp [side,physicalColumnWidth]; exact_mod_cast mul_pos (by norm_num : (0:ℤ)<4) (radius_pos bp i)
  have turn : (actualRotations P bp).turn i n (projCyl P p) = projCyl P (physicalTurn x side p) := by
    change cylTurn P x side (rowCount P side) (p.1,(p.2:AddCircle P)) = _
    rw [rows_of_tiling P hs rows fit]
    exact cylTurn_from_lift hs rows fit x p.1 p.2 hx hrow
  have xc : ((physicalTurn x side p).1-x)/side = 1-Int.fract (p.2/side) :=
    congrArg Prod.fst (chart_turn x hs p)
  have z := Int.fract_nonneg (p.2/side)
  have o := Int.fract_lt_one (p.2/side)
  have nz : 0 < Int.fract (p.2/side) := lt_of_le_of_ne z hrow.symm
  have hx' : (physicalTurn x side p).1 ∈ Ioo x (x+side) := by
    obtain ⟨l,r⟩ : 0 < ((physicalTurn x side p).1-x)/side ∧
        ((physicalTurn x side p).1-x)/side < 1 := ⟨by linarith,by linarith⟩
    constructor
    · linarith [(lt_div_iff₀ hs).mp l]
    · linarith [(div_lt_iff₀ hs).mp r]
  have hm' : (physicalTurn x side p).1 ≠ x+side/2 := by
    intro hh
    apply hmid
    rw [hh] at xc
    have e : (x+side/2-x)/side = 1/2 := by field_simp; ring
    rw [e] at xc; linarith
  rw [Ticket.execute_open, if_pos ha,turn]
  exact scheduled_kick P bp i n _ hx' hm'

end Bressan.Pairs
