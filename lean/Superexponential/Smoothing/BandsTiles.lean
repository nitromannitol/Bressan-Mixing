import Superexponential.Smoothing.BandsBudget
import Superexponential.Smoothing.SmoothRectangles
import Superexponential.Smoothing.RepairDescent

/-! Adapted from `lean/Bressan/BandsTiles.lean`,
in the formalization of the earlier papers in this repository. -/

noncomputable section
open scoped Classical
open Set
namespace Superexponential.Smoothing.Bands
open Superexponential.Smoothing.Repair

/-- Corners and translations are specified in integer units h/8.
After division by P every letter is one normalized physical primitive. -/
inductive Tile
  | shear (a b displacement : ℤ)
  | quarter (left bottom side : ℤ)
  | half (left right bottom top : ℤ)
deriving DecidableEq

def Tile.onPair (P : ℤ) (A : Tile) (p : Pt) : Pt :=
  let D (v : ℤ) := (v:ℝ)/(P:ℝ)
  match A with
  | .shear a b k => (p.1, p.2 + if p.1 ∈ Ioo (D a) (D b) then D k else 0)
  | .quarter a c s => Smooth.quarterTurn (D a) (D c) (D s) p
  | .half a b c d => Smooth.halfTurn (D a) (D b) (D c) (D d) p

def Tile.onTorus (P : ℤ) (A : Tile) (x : Torus) : Torus :=
  wrap (A.onPair P (representative x))

def Tile.price (P : ℤ) (C : ℝ) : Tile → ℝ
  | .shear _ _ k => 2*|(k:ℝ)/(P:ℝ)|
  | .quarter _ _ s => C*((s:ℝ)/(P:ℝ))^2
  | .half a b c d => C*((max (b-a) (d-c):ℤ)/(P:ℝ))^2

def rows (B : ℤ) (top i : ℕ) := List.range (N B top i).toNat

def quarterRow (B : ℤ) (i : ℕ) (n : ℤ) (j : ℕ) : List Tile :=
  let w := width B i
  let c := (j:ℤ)*w
  List.replicate (if stripe (kick B i:ℝ) (c:ℝ) then 3 else 1)
    (.quarter (left B i n) c w)

def exchangeRow (B : ℤ) (i : ℕ) (n : ℤ) (j : ℕ) : List Tile :=
  let w := width B i
  let f := fine B i
  let a := edge B i n-f
  let b := edge B i n+12*r B i
  let c := (j:ℤ)*w
  [.half a b c (c+w),.half (b-f) b c (c+w),
   .half (a+f) (b-f) c (c+w),.half a (a+f) c (c+w)]

def tilesOf (B : ℤ) (top : ℕ) : Ticket → List Tile
  | .shear t => [.shear t (P B top) (2*B)]
  | .opening i n => (rows B top i).flatMap (quarterRow B i n) ++
      if park B top i n then (rows B top i).flatMap (exchangeRow B i n)
      else [.shear (edge B i n-fine B i) (edge B i n) (kick B i)]
  | .restore i n => (rows B top i).flatMap (exchangeRow B i n)

def tileDiary (B : ℤ) (top : ℕ) : List Tile := (diary B top).flatMap (tilesOf B top)

theorem row_normalization {B : ℤ} (bp : 0<B) {top i : ℕ} (hit : i≤top) :
    ((rows B top i).length:ℝ)*((width B i:ℝ)/(P B top:ℝ))^2 = (width B i:ℝ)/(P B top:ℝ) := by
  have eq : (P B top:ℝ) = (width B i:ℝ)*(N B top i:ℝ) := by exact_mod_cast period_grid B hit
  have pos : 0 < (P B top:ℝ) := by exact_mod_cast wpos bp (top+1)
  have cnt : ((rows B top i).length:ℝ) = (N B top i:ℝ) := by
    unfold rows; rw [List.length_range]; exact_mod_cast Int.toNat_of_nonneg (pow_pos bp _).le
  rw [cnt]
  field_simp
  rw [eq]
  ring

theorem quarterRow_price {B : ℤ} (C : ℝ) (hC : 0≤C) (top i : ℕ) (n : ℤ) (j : ℕ) :
    ((quarterRow B i n j).map (Tile.price (P B top) C)).sum ≤
    3*C*((width B i:ℝ)/(P B top:ℝ))^2 := by
  dsimp only [quarterRow]
  split <;> simp [List.replicate_succ,Tile.price] <;> nlinarith [mul_nonneg hC (sq_nonneg ((width B i:ℝ)/(P B top:ℝ)))]

theorem exchangeRow_price {B : ℤ} (bp : 0<B) (C : ℝ) (hC : 0≤C) (top i : ℕ) (n : ℤ) (j : ℕ) :
    ((exchangeRow B i n j).map (Tile.price (P B top) C)).sum ≤
    16*C*((width B i:ℝ)/(P B top:ℝ))^2 := by
  let w := width B i
  let a := edge B i n-fine B i
  let b := edge B i n+12*r B i
  let f := fine B i
  have W : 0<w := wpos bp i
  have eq : b-a=2*w := by dsimp [a,b,w,width,fine]; ring
  have eqf : w=2*f := by dsimp [w,width,f,fine]; ring
  have hd : b-f-(a+f)=w := by omega
  simp only [exchangeRow,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Tile.price,
    add_sub_cancel_left,sub_sub_cancel]
  change C*((max (b-a) w:ℤ)/(P B top:ℝ))^2 + (C*((max f w:ℤ)/(P B top:ℝ))^2 +
    (C*((max (b-f-(a+f)) w:ℤ)/(P B top:ℝ))^2 + (C*((max f w:ℤ)/(P B top:ℝ))^2+0))) ≤ _
  rw [eq,hd,max_eq_left (by omega : w≤2*w),max_eq_right (by omega : f≤w),max_self]
  push_cast
  change _ ≤ 16*C*((w:ℝ)/(P B top:ℝ))^2
  rw [mul_div_assoc]
  nlinarith [mul_nonneg hC (sq_nonneg ((w:ℝ)/(P B top:ℝ)))]

theorem rows_price {α β : Type*} (l : List α) (word : α → List β) (price : β → ℝ) (K : ℝ)
    (H : ∀ j ∈ l, ((word j).map price).sum ≤ K) :
    ((l.flatMap word).map price).sum ≤ l.length*K := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.length_cons,Nat.cast_add_one,add_mul,one_mul]
    rw [add_comm (l.length*K)]
    exact add_le_add (H _ List.mem_cons_self) (ih (fun j hj => H _ (List.mem_cons_of_mem _ hj)))

end Superexponential.Smoothing.Bands
