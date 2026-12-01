import Superexponential.Smoothing.BandsColor

/-! Adapted from `lean/Bressan/BandsRefine.lean`,
in the formalization of the earlier papers in this repository. -/

noncomputable section
open scoped Classical
namespace Superexponential.Smoothing.Bands

theorem same_coarse_row {B : ℤ} (bp : 0 < B) (mult : 4 ∣ B) (i : ℕ) {y z : ℝ}
    (lo : (rowBase (width B i) y:ℝ) ≤ z) (hi : z < (rowBase (width B i) y:ℝ)+(width B i:ℝ)) :
    stripe (kick B i:ℝ) z ↔ stripe (kick B i:ℝ) y := by
  obtain ⟨q,hq⟩ := mult
  have hq' : 0 < 2*q := by omega
  have he : kick B i = (2*q)*width B i := by unfold kick fine width; rw [hq]; ring
  have ⟨hl,hh⟩ := row_range (wpos bp i) y
  unfold stripe
  rw [he,block_floor (wpos bp i) hq' _ _ lo hi,block_floor (wpos bp i) hq' _ _ hl hh]

theorem quarter_row {B : ℤ} (bp : 0 < B) (i : ℕ) (n : ℤ) {p : Pt}
    (hx : p.1 ∈ source B i n) (hg : good p) :
    let b := rowBase (width B i) p.2
    (b:ℝ) ≤ (quarter B i n p).2 ∧ (quarter B i n p).2 < (b:ℝ)+(width B i:ℝ) := by
  have ⟨⟨xl,xr⟩,_⟩ := bounds bp i n hx hg
  have e : (left B i n:ℝ)+(width B i:ℝ) = (edge B i n:ℝ) := by unfold left; push_cast; ring
  dsimp only
  simp only [quarter,if_pos (And.intro hx hg)]
  split <;> dsimp only <;> push_cast <;> constructor <;> linarith

theorem turn_side {B : ℤ} (bp : 0 < B) (i : ℕ) (n : ℤ) {p : Pt}
    (hx : p.1 ∈ source B i n) (hg : good p) :
    (quarter B i n p).1 ∈ L B i n ↔
      if stripe (kick B i:ℝ) p.2 then ¬ stripe (fine B i:ℝ) p.2 else stripe (fine B i:ℝ) p.2 := by
  classical
  have ⟨_,bl,bh⟩ := bounds bp i n hx hg
  have he : (left B i n:ℝ)+(width B i:ℝ) = (edge B i n:ℝ) := by unfold left; push_cast; ring
  have hw : (width B i:ℝ) = 2*(fine B i:ℝ) := by unfold width fine; push_cast; ring
  have neq : p.2 ≠ (rowBase (width B i) p.2:ℝ)+(fine B i:ℝ) := by
    simpa using hg.2 (rowBase (width B i) p.2 + fine B i)
  have eq := fine_lower_half bp i p.2
  by_cases h : stripe (kick B i:ℝ) p.2
  · simp only [quarter,if_pos (And.intro hx hg),if_pos h,L,Set.mem_Ico,eq,not_lt]
    push_cast
    constructor
    · rintro ⟨ha,_⟩; linarith
    · intro ha; exact ⟨by linarith,by linarith⟩
  · simp only [quarter,if_pos (And.intro hx hg),if_neg h,L,Set.mem_Ico,eq]
    push_cast
    constructor
    · rintro ⟨ha,_⟩; exact lt_of_le_of_ne (by linarith) neq
    · intro ha; exact ⟨by linarith,by linarith⟩

/-- The coarse color pulled back through one oriented quarter-turn and its
right-half translation is exactly the fine horizontal stripe. -/
theorem refine {B : ℤ} (bp : 0 < B) (mult : 4 ∣ B) (i : ℕ) (n : ℤ) {p : Pt}
    (hx : p.1 ∈ source B i n) (hg : good p) :
    stripe (fine B (i+1):ℝ) (F B i n p).2 ↔ stripe (fine B i:ℝ) p.2 := by
  classical
  let q := quarter B i n p
  have hr := quarter_row bp i n hx hg
  have hq : stripe (kick B i:ℝ) q.2 ↔ stripe (kick B i:ℝ) p.2 := same_coarse_row bp mult i hr.1 hr.2
  have hs := turn_side bp i n hx hg
  have hp : (0:ℝ) < kick B i := by
    unfold kick fine
    exact_mod_cast (mul_pos bp (mul_pos (by decide : (0:ℤ)<4) (rpos bp i)))
  rw [next_half]
  change stripe (kick B i:ℝ) (q.2+if q.1 ∈ L B i n then (kick B i:ℝ) else 0) ↔ _
  change (q.1 ∈ L B i n ↔ _) at hs
  by_cases h : q.1 ∈ L B i n
  · rw [if_pos h,stripe_flip hp,hq]
    have h' := hs.mp h
    split at h' <;> tauto
  · rw [if_neg h,add_zero,hq]
    have h' := hs.not.mp h
    split at h' <;> tauto

end Superexponential.Smoothing.Bands
