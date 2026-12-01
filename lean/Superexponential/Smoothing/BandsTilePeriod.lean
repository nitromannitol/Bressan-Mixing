import Superexponential.Smoothing.BandsTileProjection
import Superexponential.Smoothing.BandsRefine
import Superexponential.Smoothing.BandsCounts

/-! Adapted from `lean/Bressan/BandsTilePeriod.lean`,
in the formalization of the earlier papers in this repository. -/

noncomputable section
open scoped Classical
namespace Superexponential.Smoothing.Bands
open Superexponential.Smoothing.Schedule (Strips)

theorem translated_good (D k : ℤ) {p : Pt} (hp : good p) : good (ytranslate D k p) :=
  ⟨hp.1,off_add hp.2 _⟩

theorem exchange_regular {B : ℤ} (bp : 0<B) (i : ℕ) (n : ℤ) {p : Pt} (hp : good p) :
    good (exchange B bp i n p) := by
  let s := strips B bp i n
  let a := edge B i n+width B i-(edge B i n-fine B i)
  have eq : s.far-s.left=(a:ℝ) := by dsimp [s,strips,a]; push_cast; ring
  change offGrid (s.swap p.1) ∧ offGrid p.2
  refine ⟨?_,hp.2⟩
  unfold Strips.swap
  split
  · rw [eq]; exact off_add hp.1 _
  · split
    · rw [eq,sub_eq_add_neg,←Int.cast_neg]; exact off_add hp.1 _
    · exact hp.1

theorem periodic_quarter {B : ℤ} (bp : 0<B) {top i : ℕ} (hi : i≤top) (n k : ℤ) {p : Pt} (hp : good p) :
    quarter B i n (ytranslate (P B top) k p) = ytranslate (P B top) k (quarter B i n p) := by
  let D := P B top
  let w := width B i
  let K := kick B i
  let t := D*k
  have ww : 0<(w:ℝ) := by exact_mod_cast wpos bp i
  have ww' : (D:ℝ)=(w:ℝ)*(N B top i:ℝ) := by exact_mod_cast period_grid B hi
  have shift : (p.2+(t:ℝ))/(w:ℝ)=p.2/(w:ℝ)+((N B top i*k:ℤ):ℝ) := by
    dsimp [t]; push_cast; rw [ww']; field_simp
  have rowEq : rowBase w (p.2+(t:ℝ)) = rowBase w p.2+t := by
    unfold rowBase row; rw [shift,Int.floor_add_intCast]
    dsimp [t]; rw [show D=w*N B top i from period_grid B hi]; ring
  have mult := rscale B (show i+1 ≤ top+1 by omega)
  have factor : D=2*K*B^(top-i) := by
    change 8*r B (top+1) = 2*(B*(4*r B i))*B^(top-i)
    rw [mult,Nat.add_sub_add_right]; unfold r; rw [pow_succ]; ring
  have kp : 0<(K:ℝ) := by dsimp [K,kick,fine]; push_cast; have := rpos bp i; positivity
  have phase := band_periodic (y:=p.2) kp (B^(top-i)*k)
  have ph : stripe (K:ℝ) (p.2+(t:ℝ)) ↔ stripe (K:ℝ) p.2 := by
    convert phase using 2
    dsimp [t]
    push_cast
    rw [show (D:ℝ) = (2:ℝ)*K*(B:ℝ)^(top-i) by exact_mod_cast factor]
    ring
  by_cases hx : p.1∈source B i n
  · have ht : (ytranslate D k p).1∈source B i n ∧ good (ytranslate D k p) := ⟨hx,translated_good D k hp⟩
    unfold quarter
    rw [if_pos ht,if_pos (And.intro hx hp)]
    change (if stripe (K:ℝ) (p.2+(t:ℝ)) then _ else _) = _
    rw [propext ph]
    by_cases h : stripe (K:ℝ) p.2
    all_goals simp only [h,if_true,if_false,ytranslate]
    all_goals change (_,_)=(_,_)
    all_goals change rowBase w (p.2+(t:ℝ)) = _ at rowEq
    all_goals dsimp only [D,K,w,t] at rowEq ⊢
    all_goals dsimp only [K] at h
    all_goals simp only [h,if_true,if_false]
    all_goals rw [rowEq]; ext <;> dsimp only <;> push_cast <;> ring
  · have ht : (ytranslate D k p).1∉source B i n := hx
    simp [quarter,ht,hx,D]

theorem shift_translate (A : Set ℝ) (d D k : ℤ) (p : Pt) :
    shift A d (ytranslate D k p) = ytranslate D k (shift A d p) := by
  ext
  · rfl
  · dsimp [shift,ytranslate]
    ring_nf

theorem ticket_translate {B : ℤ} (bp : 0<B) (top : ℕ) (a : Ticket) (ha : a∈population B top)
    (k : ℤ) {p : Pt} (hp : good p) :
    exec B bp top ∅ [a] (ytranslate (P B top) k p) =
      ytranslate (P B top) k (exec B bp top ∅ [a] p) := by
  cases a with
  | shear t =>
    change pulse B top t (ytranslate _ _ _) = ytranslate _ _ (pulse B top t p)
    ext
    · rfl
    · dsimp [pulse,Strips.vertical,ytranslate]
      ring
  | restore i n => rfl
  | opening i n =>
    have hi := ((mem_cols bp ..).mp ((mem_open ..).mp ha)).1
    by_cases h : park B top i n
    · simp only [exec,render,h,if_true,Finset.notMem_empty,if_false,List.flatMap_cons,List.flatMap_nil,List.append_nil]
      change exchange B bp i n (quarter B i n (ytranslate _ _ _)) = _
      rw [periodic_quarter bp hi n k hp]
      rfl
    · simp only [exec,render,h,if_false,List.flatMap_cons,List.flatMap_nil,List.append_nil]
      change shift _ _ (quarter B i n (ytranslate _ _ _)) = _
      rw [periodic_quarter bp hi n k hp,shift_translate]
      rfl

end Superexponential.Smoothing.Bands
