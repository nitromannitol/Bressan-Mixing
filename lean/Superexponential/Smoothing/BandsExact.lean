import Superexponential.Smoothing.BandsLevels
import Superexponential.Smoothing.BandsCounts

/-! Adapted from `lean/Bressan/BandsExact.lean`,
in the formalization of the earlier papers in this repository. -/

noncomputable section
open scoped Classical
namespace Superexponential.Smoothing.Bands

theorem owner_exists {B : ℤ} (bp : 0 < B) {top i : ℕ} (h : i ≤ top) {x : ℝ}
    (xin : x ∈ Set.Ico 0 (P B top:ℝ)) :
    ∃ n : ℤ, (i,n) ∈ cols B top ∧ x ∈ source B i n := by
  let j := ⌊x/(width B i:ℝ)⌋
  have hw : 0 < (width B i:ℝ) := by exact_mod_cast wpos bp i
  have hr := row_range (wpos bp i) x
  have hleft : left B i (j+1) = rowBase (width B i) x := by unfold left edge rowBase row j; ring
  have hright : (edge B i (j+1):ℝ) = (rowBase (width B i) x:ℝ)+(width B i:ℝ) := by
    unfold edge rowBase row j; push_cast; ring
  have hx : x ∈ source B i (j+1) := by
    change (left B i (j+1):ℝ) ≤ x ∧ x < (edge B i (j+1):ℝ); rwa [hleft,hright]
  refine ⟨j+1, (column_indices bp h _).mpr ⟨?_,?_⟩, hx⟩
  · have hj : 0 ≤ j := Int.floor_nonneg.mpr (div_nonneg xin.1 hw.le)
    omega
  · have hl := hx.1.trans_lt xin.2
    change (left B i (j+1):ℝ) < (P B top:ℝ) at hl
    rw [period_grid B h] at hl
    have hg : left B i (j+1) = width B i*j := by unfold left edge; ring
    rw [hg] at hl
    have hl' : width B i*j < width B i*N B top i := by exact_mod_cast hl
    have := (mul_lt_mul_iff_right₀ (wpos bp i)).mp hl'
    omega

theorem source_unique {B : ℤ} (bp : 0 < B) {i : ℕ} {n m : ℤ} {x : ℝ}
    (hn : x ∈ source B i n) (hm : x ∈ source B i m) : n=m := by
  have h₁ := nested_edge bp (le_refl i) hn hm
  have h₂ := nested_edge bp (le_refl i) hm hn
  exact mul_left_cancel₀ (wpos bp i).ne' (le_antisymm h₁ h₂)

theorem source_inside {B : ℤ} (bp : 0 < B) {top i : ℕ} {n : ℤ} (h : (i,n) ∈ cols B top) :
    source B i n ⊆ Set.Ico 0 (P B top:ℝ) := by
  obtain ⟨_,hn,he⟩ := (mem_cols bp top i n).mp h
  have hl : 0 ≤ left B i n := by
    unfold left edge
    nlinarith [mul_nonneg (wpos bp i).le (by omega : 0 ≤ n-1)]
  exact Set.Ico_subset_Ico (by exact_mod_cast hl) (by exact_mod_cast he)

theorem other_columns_fix {B : ℤ} (bp : 0 < B) {i : ℕ} {n : ℤ} (w : List Column)
    (hi : ∀ c ∈ w, c.1=i) (hn : (i,n) ∉ w) {p : Pt} (hp : p.1 ∈ source B i n) :
    fold (act B) w p = p := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    rcases c with ⟨j,m⟩
    have hj : j=i := hi (j,m) (by simp)
    subst j
    have hm : m ≠ n := by rintro rfl; exact hn (by simp)
    have hx : p.1 ∉ source B i m := fun h => hm (source_unique bp h hp)
    rw [fold_cons,(show act B (i,m) p = p from (F_confined bp i m).2 p hx)]
    exact ih (fun c hc => hi c (List.mem_cons_of_mem _ hc)) (fun h => hn (List.mem_cons_of_mem _ h))

theorem level_at_owner {B : ℤ} (bp : 0 < B) {top i : ℕ} {n : ℤ}
    (hc : (i,n) ∈ cols B top) {p : Pt} (hp : p.1 ∈ source B i n) :
    levelRun B top i p = F B i n p := by
  let w := (sites B top).filter (fun c => decide (c.1=i))
  have hm : (i,n) ∈ w := List.mem_filter.mpr ⟨(mem_sites ..).mpr hc,by simp⟩
  obtain ⟨before,after,hs⟩ := List.append_of_mem hm
  have nd : w.Nodup := (sites_nodup B top).filter _
  have lev (c : Column) (h : c ∈ w) : c.1=i := of_decide_eq_true (List.mem_filter.mp h).2
  have lb (c : Column) (h : c ∈ before) := lev c (by rw [hs]; simp [h])
  have la (c : Column) (h : c ∈ after) := lev c (by rw [hs]; simp [h])
  rw [hs] at nd
  obtain ⟨_,ndtail,dis⟩ := List.nodup_append.mp nd
  have hb : (i,n) ∉ before := fun h => dis (i,n) h (i,n) (by simp) rfl
  have ha := (List.nodup_cons.mp ndtail).1
  change fold (act B) w p = _
  rw [hs,fold_append,other_columns_fix bp before lb hb hp,fold_cons]
  exact other_columns_fix bp after la ha ((F_confined bp i n).1 hp)

theorem level_refines {B : ℤ} (bp : 0 < B) (mult : 4 ∣ B) {top i : ℕ} (h : i ≤ top)
    {p : Pt} (hx : p.1 ∈ Set.Ico 0 (P B top:ℝ)) (hg : good p) :
    let q := levelRun B top i p
    good q ∧ q.1 ∈ Set.Ico 0 (P B top:ℝ) ∧
      (stripe (fine B (i+1):ℝ) q.2 ↔ stripe (fine B i:ℝ) p.2) := by
  obtain ⟨n,hc,hn⟩ := owner_exists bp h hx
  dsimp only
  rw [level_at_owner bp hc hn]
  exact ⟨F_good B i n hg,source_inside bp hc ((F_confined bp i n).1 hn),refine bp mult i n hn hg⟩

theorem levels_refine {B : ℤ} (bp : 0 < B) (mult : 4 ∣ B) {top k : ℕ} (h : k ≤ top+1)
    {p : Pt} (hx : p.1 ∈ Set.Ico 0 (P B top:ℝ)) (hg : good p) :
    let q := fold (levelRun B top) (List.range k) p
    good q ∧ q.1 ∈ Set.Ico 0 (P B top:ℝ) ∧ (stripe (fine B k:ℝ) q.2 ↔ stripe 4 p.2) := by
  induction k with
  | zero => simpa [fine,r] using And.intro hg (And.intro hx (Iff.rfl : stripe 4 p.2 ↔ _))
  | succ k ih =>
    obtain ⟨reg,inside,equiv⟩ := ih (by omega)
    obtain ⟨reg',inside',eq'⟩ := level_refines bp mult (show k ≤ top by omega) inside reg
    dsimp only
    simp only [List.range_succ,fold_append,fold_cons,fold_nil]
    exact ⟨reg',inside',eq'.trans equiv⟩

/-- The actual finite parked sweep, including its two direct seam operations
at each scale, pulls one coarse half-period back to exactly the finest bands
at every point off the integer grid. Coordinates are measured in h/8. -/
theorem exact_color {B : ℤ} (hB : 8 ≤ B) (mult : 4 ∣ B) (top : ℕ) (p : Pt)
    (hx : p.1 ∈ Set.Ico 0 (P B top:ℝ)) (hg : good p) :
    let q := exec B (by omega) top ∅ (diary B top) p
    good q ∧ (stripe (fine B (top+1):ℝ) q.2 ↔ stripe 4 p.2) := by
  obtain ⟨m,eq⟩ := sweep_endpoint hB mult top p.1
  rcases p with ⟨x,y⟩
  have hp : good (x,y+(8*m:ℤ)) := ⟨hg.1,off_add hg.2 _⟩
  have hh := levels_refine (by omega : 0<B) mult (le_refl (top+1)) (p:=(x,y+(8*m:ℤ))) hx hp
  dsimp only
  rw [eq]
  have shiftEq : stripe 4 (y+(8*m:ℤ)) ↔ stripe 4 y := by
    norm_num only [Int.cast_mul,Int.cast_ofNat] at *; simpa only [show (2:ℝ)*4=8 by norm_num] using band_periodic (y:=y) (by norm_num : (0:ℝ)<4) m
  exact ⟨hh.1,hh.2.2.trans shiftEq⟩

end Superexponential.Smoothing.Bands
