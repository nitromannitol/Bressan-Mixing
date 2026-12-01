import Superexponential.Smoothing.BandsTiles
import Superexponential.Smoothing.BandsExact

/-! Adapted from `lean/Bressan/BandsRowTiles.lean`,
in the formalization of the earlier papers in this repository. -/

noncomputable section
open scoped Classical
open Set
namespace Superexponential.Smoothing.Bands
open Superexponential.Smoothing.Repair
open Superexponential.Smoothing.Schedule (Strips)

def Tile.raw : Tile → Pt → Pt
  | .shear a b k,p => (p.1,p.2+if p.1 ∈ Ioo (a:ℝ) (b:ℝ) then (k:ℝ) else 0)
  | .half a b c d,p => Smooth.halfTurn a b c d p
  | .quarter a c s,p => Smooth.quarterTurn a c s p

def rawWord (w : List Tile) (p : Pt) := w.foldl (fun z a => a.raw z) p

theorem quarterRow_off (B : ℤ) (i : ℕ) (n : ℤ) (j : ℕ) (p : Pt)
    (h : ¬ ((j:ℝ)*(width B i:ℝ) < p.2 ∧ p.2 < (j:ℝ)*(width B i:ℝ)+(width B i:ℝ))) :
    rawWord (quarterRow B i n j) p = p := by
  have fix : Smooth.quarterTurn (left B i n) ((j:ℤ)*width B i:ℤ) (width B i) p = p := by
    apply Smooth.quarterTurn_of_not_mem
    intro hp
    exact h (by simpa using (Smooth.mem_rect.mp hp).2.2)
  push_cast at fix
  dsimp only [quarterRow]
  split <;> simp [rawWord,List.replicate_succ,Tile.raw,fix]

theorem exchangeRow_off (B : ℤ) (i : ℕ) (n : ℤ) (j : ℕ) (p : Pt)
    (h : ¬ ((j:ℝ)*(width B i:ℝ) < p.2 ∧ p.2 < (j:ℝ)*(width B i:ℝ)+(width B i:ℝ))) :
    rawWord (exchangeRow B i n j) p = p := by
  let c := (j:ℤ)*width B i
  have fix (a b : ℤ) : Smooth.halfTurn a b (c:ℝ) ((c+width B i:ℤ):ℝ) p = p := by
    apply Smooth.halfTurn_of_not_mem
    intro hp
    exact h (by simpa [c] using (Smooth.mem_rect.mp hp).2.2)
  unfold rawWord exchangeRow
  simp only [List.foldl_cons,List.foldl_nil,Tile.raw]
  repeat' rw [fix]

theorem row_label {w : ℤ} (hw : 0<w) {p : Pt} {j : ℤ}
    (h : (j:ℝ)*(w:ℝ) ≤ p.2 ∧ p.2 < (j:ℝ)*(w:ℝ)+w) : row w p.2 = j := by
  have hwr : 0 < (w:ℝ) := by exact_mod_cast hw
  apply Int.floor_eq_iff.mpr
  exact ⟨(le_div_iff₀ hwr).mpr h.1,(div_lt_iff₀ hwr).mpr (by linarith [h.2])⟩

theorem quarterRow_own {B : ℤ} (bp : 0<B) (mult : 4 ∣ B) (i : ℕ) (n : ℤ) (j : ℕ)
    {p : Pt} (hg : good p) (own : row (width B i) p.2 = j) :
    rawWord (quarterRow B i n j) p = quarter B i n p := by
  let w := width B i
  let c := (j:ℤ)*w
  let a := left B i n
  have ce : rowBase w p.2 = c := by simp [rowBase,c,w,own]
  have ew : (a:ℝ)+(w:ℝ)=(edge B i n:ℝ) := by dsimp [a,w,left]; push_cast; ring
  have rr := row_range (wpos bp i) p.2
  change (rowBase w p.2:ℝ) ≤ _ ∧ _ < (rowBase w p.2:ℝ)+w at rr
  rw [ce] at rr
  have hm : stripe (kick B i:ℝ) (c:ℝ) ↔ stripe (kick B i:ℝ) p.2 := by
    apply same_coarse_row bp mult i
    · change (rowBase w p.2:ℝ) ≤ _; rw [ce]
    · change (c:ℝ) < (rowBase w p.2:ℝ)+w
      rw [ce]; have hw := wpos bp i; dsimp [w]; linarith
  by_cases hx : p.1 ∈ source B i n
  · have h := Smooth.mem_rect.mpr
          ⟨lt_of_le_of_ne hx.1 (hg.1 _).symm,ew.symm ▸ hx.2,
           lt_of_le_of_ne rr.1 (hg.2 _).symm,rr.2⟩
    change p ∈ Smooth.rect (a:ℝ) ((a:ℝ)+w) (c:ℝ) ((c:ℝ)+w) at h
    have hh := Smooth.quarterTurn_mem h
    have hhh := Smooth.quarterTurn_mem hh
    dsimp only [quarterRow]
    change rawWord (List.replicate (if stripe (kick B i:ℝ) (c:ℝ) then 3 else 1) (.quarter a c w)) p = _
    by_cases color : stripe (kick B i:ℝ) (c:ℝ)
    · simp only [if_pos color,List.replicate_succ,List.replicate_zero,rawWord,List.foldl_cons,List.foldl_nil,Tile.raw]
      rw [Smooth.quarterTurn_of_mem hhh,Smooth.quarterTurn_of_mem hh,Smooth.quarterTurn_of_mem h]
      simp only [quarter,if_pos (And.intro hx hg),if_pos (hm.mp color)]
      change _ = (p.2 + ((a - rowBase w p.2:ℤ):ℝ),((rowBase w p.2 + edge B i n:ℤ):ℝ)-p.1)
      rw [ce]; push_cast; rw [←ew]; ext <;> dsimp only <;> ring
    · simp only [if_neg color,List.replicate_succ,List.replicate_zero,rawWord,List.foldl_cons,List.foldl_nil,Tile.raw]
      rw [Smooth.quarterTurn_of_mem h]
      simp only [quarter,if_pos (And.intro hx hg),if_neg (mt hm.mpr color)]
      change _ = (((edge B i n+rowBase w p.2:ℤ):ℝ)-p.2,p.1+((rowBase w p.2-a:ℤ):ℝ))
      rw [ce]; push_cast; rw [←ew]; ext <;> dsimp only <;> ring
  · have fix : Smooth.quarterTurn a c w p=p := by
      apply Smooth.quarterTurn_of_not_mem
      intro h
      apply hx
      exact ⟨(Smooth.mem_rect.mp h).1.le,ew ▸ (Smooth.mem_rect.mp h).2.1⟩
    dsimp only [quarterRow]
    change rawWord (List.replicate (if stripe (kick B i:ℝ) (c:ℝ) then 3 else 1) (.quarter a c w)) p = _
    split <;> simp [rawWord,List.replicate_succ,Tile.raw,fix,quarter,hx]

theorem exchangeRow_own {B : ℤ} (bp : 0<B) (i : ℕ) (n : ℤ) (j : ℕ)
    {p : Pt} (hg : good p) (own : row (width B i) p.2 = j) :
    rawWord (exchangeRow B i n j) p = exchange B bp i n p := by
  let w := width B i
  let c := (j:ℤ)*w
  let e := edge B i n
  let f := fine B i
  let a := e-f
  let b := e+12*r B i
  have ce : rowBase w p.2 = c := by simp [rowBase,c,w,own]
  have rr := row_range (wpos bp i) p.2
  change (rowBase w p.2:ℝ) ≤ _ ∧ _ < (rowBase w p.2:ℝ)+w at rr
  rw [ce] at rr
  have yr : (c:ℝ)<p.2 ∧ p.2<((c+w:ℤ):ℝ) := ⟨lt_of_le_of_ne rr.1 (hg.2 _).symm,by simpa using rr.2⟩
  have af : (a:ℝ)+(f:ℝ)=(e:ℝ) := by dsimp [a]; push_cast; ring
  have bf : (b:ℝ)-(f:ℝ)=((e+w:ℤ):ℝ) := by dsimp [b,f,w,width,fine]; push_cast; ring
  have ff : 0 ≤ (f:ℝ) := by dsimp [f,fine]; have := rpos bp i; positivity
  have arg : (a:ℝ)+f ≤ (b:ℝ)-f := by rw [af,bf]; push_cast; have := wpos bp i; dsimp [w]; linarith
  have h1 : p.1≠(a:ℝ)+f := af ▸ hg.1 e
  have h2 : p.1≠(b:ℝ)-f := bf ▸ hg.1 (e+w)
  have swaps := Smooth.halfTurns_eq_stripExchange (c:=(c:ℝ)) (d:=((c+w:ℤ):ℝ)) ff arg p h1 h2
  change Smooth.halfTurn (a:ℝ) ((a+f:ℤ):ℝ) c ((c+w:ℤ):ℝ)
    (Smooth.halfTurn ((a+f:ℤ):ℝ) ((b-f:ℤ):ℝ) c ((c+w:ℤ):ℝ)
    (Smooth.halfTurn ((b-f:ℤ):ℝ) b c ((c+w:ℤ):ℝ) (Smooth.halfTurn a b c ((c+w:ℤ):ℝ) p))) = _
  rw [Int.cast_add a f,Int.cast_sub b f,swaps]
  have l : p.1 ∈ (strips B bp i n).L ↔ (a:ℝ)<p.1 ∧ p.1<(a:ℝ)+f := by
    rw [strips_L]; change (a:ℝ) ≤ p.1 ∧ p.1 < e ↔ _
    rw [af]; exact and_congr_left (fun _ => ⟨fun h => lt_of_le_of_ne h (hg.1 a).symm,le_of_lt⟩)
  have h : p.1 ∈ (strips B bp i n).H ↔ (b:ℝ)-f<p.1 ∧ p.1<b := by
    rw [strips_H,bf]; change ((e+w:ℤ):ℝ) ≤ p.1 ∧ p.1<b ↔ _
    exact and_congr_left (fun _ => ⟨fun h => lt_of_le_of_ne h (hg.1 (e+w)).symm,le_of_lt⟩)
  have dist : (b:ℝ)-a-f=(strips B bp i n).far-(strips B bp i n).left := by
    change _ = ((e+w:ℤ):ℝ)-(a:ℝ); rw [←bf]; ring
  simp only [Smooth.stripExchange,if_pos yr,exchange,Strips.exchange,Strips.swap,l,h,dist]
  split <;> (first | rfl | split <;> rfl)

end Superexponential.Smoothing.Bands
