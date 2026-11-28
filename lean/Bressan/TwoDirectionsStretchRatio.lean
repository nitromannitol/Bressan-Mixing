import Bressan.TwoDirectionsStretchAverages
import Bressan.TwoDirectionsStretchLifts


/-! # Truncated distance at the two ends of a portion -/

noncomputable section
open Set MeasureTheory
open scoped Classical
namespace Bressan.TwoDirections.Stretch

private theorem abs_diff_le_variation (f : StepProfile) (x y : ℝ) :
    |f.value y - f.value x| ≤ f.variation := by
  simp only [StepProfile.value, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  split_ifs <;> simp

private theorem slot_diff_small (m : StepMove) (z y : Turns.TwoTorus) :
    |(m.displacement y).1-(m.displacement z).1| ≤ m.variation ∧
    |(m.displacement y).2-(m.displacement z).2| ≤ m.variation := by
  rcases m with ⟨a,b,u,v,k⟩ | (f|f) | _ <;> simp only [StepMove.displacement,StepMove.variation,
    sub_self,abs_zero,le_refl,and_true]
  · exact ⟨Finset.sum_nonneg fun _ _ => abs_nonneg _,abs_diff_le_variation _ _ _⟩
  · exact ⟨abs_diff_le_variation _ _ _,Finset.sum_nonneg fun _ _ => abs_nonneg _⟩

private theorem mass_mono (f : StepProfile) (x : ℝ) {r R : ℝ} (h : r ≤ R) :
    f.bandMass x r ≤ f.bandMass x R := by
  refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  exact Nat.cast_le.2 <| Finset.card_le_card <| Finset.Icc_subset_Icc
    (Int.ceil_mono (by linarith)) (Int.floor_mono (by linarith))

private theorem mass_le_centered {ε r : ℝ} (hε : 0 < ε) (hr : ε ≤ r) (hr' : r < 1/4)
    (f : StepProfile) (x : UnitAddCircle) :
    f.bandMass (AddCircle.equivIco 1 0 x : ℝ) (2*r) ≤ 8*r*centeredSum ε f x := by
  have hr0 : 0 < r := hε.trans_le hr
  obtain ⟨j,hj,h2⟩ := exists_nat_pow_near_of_lt_one (show 0 < 2*r by positivity)
    (by linarith) (show 0 < (2:ℝ)⁻¹ by norm_num) (by norm_num)
  have hjD : j < scaleCount ε := by
    have ht : (j:ℝ) ≤ Real.logb 2 (1/ε) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_natCast,
        le_div_iff₀ hε]
      rw [inv_pow, le_inv_comm₀ (by positivity) (by positivity)] at h2
      have h3 : (2:ℝ)^j ≤ 1/(2*r) := by simpa only [one_div] using h2
      have h := (le_div_iff₀ (by positivity : 0 < 2*r)).1 h3
      nlinarith [mul_le_mul_of_nonneg_left hr (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) j)]
    have hfloor := Nat.le_floor ht
    unfold scaleCount; omega
  let R := (2:ℝ)⁻¹^j
  let B := f.bandMass (AddCircle.equivIco 1 0 x : ℝ) R
  have hR : 0 < R := by dsimp [R]; positivity
  have h4 : R ≤ 4*r := by rw [pow_succ] at hj; change R*2⁻¹ < _ at hj; linarith
  have hterm : B/(2*R) ≤ centeredSum ε f x := by
    let term (i : ℕ) := f.bandMass (AddCircle.equivIco 1 0 x : ℝ) ((2:ℝ)⁻¹^i) / (2*(2:ℝ)⁻¹^i)
    have pos (i : ℕ) : 0 ≤ term i := div_nonneg (bandMass_nonneg _ _ _) (by positivity)
    exact Finset.single_le_sum (fun i _ => pos i) (Finset.mem_range.2 hjD)
  have hb := (div_le_iff₀ (by positivity : 0 < 2*R)).1 hterm
  have h := mul_le_mul_of_nonneg_left h4 (centeredSum_nonneg ε f x)
  have hB := mass_mono f (AddCircle.equivIco 1 0 x : ℝ) h2
  change _ ≤ B at hB
  nlinarith

private theorem slot_mass_le_centered {ε r : ℝ} (hε : 0 < ε) (hr : ε ≤ r) (hr' : r < 1/4)
    (m : StepMove) (z : Turns.TwoTorus) :
    verticalMass m z (2*r) ≤ 8*r*m.centeredSum ε z ∧ horizontalMass m z (2*r) ≤ 8*r*m.centeredSum ε z := by
  have h0 : 0 ≤ 8*r := by linarith
  rcases m with ⟨a,b,u,v,k⟩ | (f|f) | _ <;> simp only [verticalMass,horizontalMass,
    StepMove.centeredSum,mul_zero,le_refl,and_self]
  · exact ⟨mass_le_centered hε hr hr' _ _, mul_nonneg h0 (centeredSum_nonneg ..)⟩
  · exact ⟨mul_nonneg h0 (centeredSum_nonneg ..),mass_le_centered hε hr hr' _ _⟩

theorem centered_move_nonneg (ε : ℝ) (m : StepMove) (z : Turns.TwoTorus) : 0 ≤ m.centeredSum ε z := by
  rcases m with ⟨a,b,u,v,k⟩ | (f|f) | _
  all_goals first | exact centeredSum_nonneg _ _ _ | exact le_rfl

theorem portionSum_nonneg (ε : ℝ) (w : List StepMove) (z : Turns.TwoTorus) (a b : ℕ) :
    0 ≤ portionSum ε w z a b := Finset.sum_nonneg fun _ _ => centered_move_nonneg ..

private theorem tdist_le_sum_abs {z y : Turns.TwoTorus} {q : ℝ × ℝ} (hq : project q = y-z) :
    Turns.tdist z y ≤ |q.1| + |q.2| := by
  have hd (x b : UnitAddCircle) (d : ℝ) (h : (d : UnitAddCircle) = b-x) : dist x b ≤ |d| := by
    rw [dist_comm,dist_eq_norm, ← h]
    simpa only [AddCircle.coe_zero, dist_zero_right,sub_zero] using Turns.Step1.dist_coe_le d 0
  have h1 := hd _ _ _ (congrArg Prod.fst hq)
  have h2 := hd _ _ _ (congrArg Prod.snd hq)
  unfold Turns.tdist
  apply (Real.sqrt_le_iff ..).2
  refine ⟨add_nonneg (abs_nonneg _) (abs_nonneg _),?_⟩
  nlinarith [mul_self_le_mul_self dist_nonneg h1,mul_self_le_mul_self dist_nonneg h2, mul_nonneg (abs_nonneg q.1) (abs_nonneg q.2)]

theorem portion_ratio_bound {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1) (w : List StepMove)
    (hslot : ∀ m ∈ w, m.variation ≤ ε) (p : Pair) {i : ℕ} (hi : i ≤ w.length) :
    let a := portionStart ε w p i
    let b := if i = w.length ∨ hit w p i then i else i+1
    startRadius ε w p b / startRadius ε w p a ≤ 4 + 8 * portionSum ε w p.1 a b := by
  let a := portionStart ε w p i
  let b := if i = w.length ∨ hit w p i then i else i+1
  let r := startRadius ε w p a
  have hrε : ε ≤ r := le_max_right _ _
  have hr : 0 < r := hε.trans_le hrε
  have hai : a ≤ i := portionStart_le ..
  have hib : i ≤ b := by dsimp [b]; split_ifs <;> omega
  have hbi : b ≤ i+1 := by dsimp [b]; split_ifs <;> omega
  have hfree : ∀ j ∈ Finset.Ico a b, ¬hit w p j := by
    intro j hj
    obtain ⟨haj,hjb⟩ := Finset.mem_Ico.1 hj
    by_cases heq : j=i
    · subst j; intro ht; simp [b,ht] at hjb
    · exact (no_reset_before haj (by omega)).1
  let Q := portionSum ε w p.1 a b
  have hQ : 0 ≤ Q := portionSum_nonneg ..
  change startRadius ε w p b / r ≤ 4+8*Q
  apply (div_le_iff₀ hr).2
  by_cases hr' : r < 1/4
  swap
  · have h1 := (Turns.TheoremOne.truncDist_mem ε hε₁.le (trajectory w b p.1) (trajectory w b p.2)).2
    change startRadius ε w p b ≤ 1 at h1
    nlinarith [mul_nonneg hQ hr.le]
  let dx (k : ℕ) := |(liftedDiff w p a k).1|
  let dy (k : ℕ) := |(liftedDiff w p a k).2|
  have conf : (∀ k ∈ Finset.Icc a i, dx k ≤ 2*r) ∨ (∀ k ∈ Finset.Icc a i, dy k ≤ 2*r) := by
    by_contra! h
    obtain ⟨⟨k,hk,hkx⟩,l,hl,hly⟩ := h
    by_cases he : a=i
    · have hki : k=a := by have := Finset.mem_Icc.1 hk; omega
      rw [hki] at hkx
      have h := (liftedDiff_start (ε:=ε) w p a).1
      change dx a ≤ r at h
      linarith
    · have hj : a ≤ i-1 := by omega
      have hlt : i-1 < i := by omega
      have hno := (no_reset_before (ε:=ε) (w:=w) (p:=p) hj hlt).2
      rw [show i-1+1=i by omega] at hno
      exact hno ⟨hr',⟨k,hk,hkx.le⟩,l,hl,hly.le⟩
  have hI : ∀ k ∈ Finset.Ico a b, k ∈ Finset.Icc a i := by
    intro k hk
    have h := Finset.mem_Ico.1 hk
    exact Finset.mem_Icc.2 ⟨h.1,by omega⟩
  have hstep : dx b ≤ dx i + ε ∧ dy b ≤ dy i + ε := by
    by_cases he : i=w.length ∨ hit w p i
    · have hb : b=i := if_pos he
      rw [hb]; exact ⟨le_add_of_nonneg_right hε.le,le_add_of_nonneg_right hε.le⟩
    · have hb : b=i+1 := if_neg he
      have hil : i < w.length := by by_contra! h; exact he (Or.inl (le_antisymm hi h))
      have hmv := hslot _ (List.getElem_mem hil)
      rw [← List.getD_eq_getElem w .idle hil] at hmv
      obtain ⟨h₁,h₂⟩ := slot_diff_small (w.getD i .idle) (trajectory w i p.1) (trajectory w i p.2)
      simp only [hb,dx,dy,liftedDiff_succ _ _ hai,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub]
      exact ⟨(abs_add_le ..).trans (add_le_add le_rfl (h₁.trans hmv)),(abs_add_le ..).trans (add_le_add le_rfl (h₂.trans hmv))⟩
  have hmass : (∑ k ∈ Finset.Ico a b, verticalMass (w.getD k .idle) (trajectory w k p.1) (2*r)) ≤ 8*r*Q ∧
      (∑ k ∈ Finset.Ico a b, horizontalMass (w.getD k .idle) (trajectory w k p.1) (2*r)) ≤ 8*r*Q := by
    dsimp only [Q,portionSum]; rw [Finset.mul_sum]
    exact ⟨Finset.sum_le_sum fun k _ => (slot_mass_le_centered hε hrε hr' _ _).1,
           Finset.sum_le_sum fun k _ => (slot_mass_le_centered hε hrε hr' _ _).2⟩
  have hab := hai.trans hib
  have hdist := tdist_le_sum_abs (project_liftedDiff hab hfree)
  change _ ≤ dx b + dy b at hdist
  apply max_le _ (by nlinarith [mul_nonneg hQ hr.le])
  have hmax (f : ℕ → ℝ) (k : ℕ) (hk : k ∈ Finset.Ico a b) :
      f k ≤ (Finset.Icc a b).sup' (Finset.nonempty_Icc.2 hab) f :=
    Finset.le_sup' f (Finset.Ico_subset_Icc_self hk)
  rcases conf with conf | conf
  · have hdy := (liftedDiff_bounds (ε:=ε) w p hab hfree (fun k hk => conf k (hI k hk)) (hmax dy)).1
    change dy b ≤ r+_ at hdy
    have hdx := conf i (Finset.mem_Icc.2 ⟨hai,le_rfl⟩)
    nlinarith [hstep.1,hmass.1]
  · have hdx := (liftedDiff_bounds (ε:=ε) w p hab hfree (hmax dx) (fun k hk => conf k (hI k hk))).2
    change dx b ≤ r+_ at hdx
    have hdy := conf i (Finset.mem_Icc.2 ⟨hai,le_rfl⟩)
    nlinarith [hstep.2,hmass.2]

end Bressan.TwoDirections.Stretch
