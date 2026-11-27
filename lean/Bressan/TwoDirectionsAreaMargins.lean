import Bressan.TwoDirectionsAreaGraphs

/-! # Distances from the cuts at a parameter point -/

noncomputable section
open Set MeasureTheory
namespace Bressan.TwoDirections

private theorem weighted_difference {ι : Type*} [Fintype ι] (C t a b : ι → ℝ)
    (hC : ∀ i, C i ∈ Icc 0 (2*t i))
    (hab : (∀ i, a i ≤ b i) ∨ (∀ i, b i ≤ a i)) :
    |(∑ i, C i * a i) - ∑ i, C i * b i| ≤ 2 * |(∑ i, t i * a i) - ∑ i, t i * b i| := by
  have ordered (f g : ι → ℝ) (hfg : ∀ i, g i ≤ f i) :
      |(∑ i, C i*f i) - ∑ i, C i*g i| ≤ 2 * |(∑ i, t i*f i) - ∑ i, t i*g i| := by
    have ht (i : ι) : 0 ≤ t i := by linarith [(hC i).1,(hC i).2]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    simp only [← mul_sub]
    rw [abs_of_nonneg (Finset.sum_nonneg (fun i _ => mul_nonneg (hC i).1 (sub_nonneg.mpr (hfg i)))),
      abs_of_nonneg (Finset.sum_nonneg (fun i _ => mul_nonneg (ht i) (sub_nonneg.mpr (hfg i)))),
      Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hC i).2 (sub_nonneg.mpr (hfg i)))
  rcases hab with h | h
  · simpa only [abs_sub_comm (∑ i, C i*b i), abs_sub_comm (∑ i, t i*b i)] using ordered b a h
  · exact ordered a b h

/-- The residual along one graph moves by at least the change in its argument. -/
private theorem ramp_residual {f : ℝ → ℝ} (hf : Antitone f) {x₀ x η : ℝ}
    (h₀ : f x₀ = x₀) (hη : 0 < η) (hx : η < |x - x₀|) :
    ramp η (x - f x) = ramp η (x - x₀) := by
  rcases le_or_gt x x₀ with h | h
  · have hh := hf h
    rw [h₀] at hh
    rw [ramp_of_nonpos hη (by linarith), ramp_of_nonpos hη (by linarith)]
  · have hh := hf h.le
    rw [h₀] at hh
    rw [abs_of_pos (sub_pos.mpr h)] at hx
    rw [ramp_eq_one hη (by linarith), ramp_eq_one hη hx.le]

namespace PlaneWord

private def rowBit (w : PlaneWord) (η : ℝ) (W : w.Centers) (i : Fin w.length) (z : ℝ × ℝ) : ℝ :=
  ramp η (z.1 - w.rowGraph η W i z.2)

private def colBit (w : PlaneWord) (η : ℝ) (U : w.Centers) (j : Fin w.length) (z : ℝ × ℝ) : ℝ :=
  ramp η (z.2 - w.colGraph η U j z.1)

private def testedX (w : PlaneWord) (η : ℝ) (U : w.Centers) (i : Fin w.length) (z : ℝ × ℝ) : ℝ :=
  z.1 + ∑ j, w.rowCoeff i j * w.colBit η U j z

private def testedY (w : PlaneWord) (η : ℝ) (W : w.Centers) (j : Fin w.length) (z : ℝ × ℝ) : ℝ :=
  z.2 - ∑ i, w.colCoeff j i * w.rowBit η W i z

private theorem decision_of_residual {η t x : ℝ} (hη : 0 < η) (ht : η < |t|)
    (hx : |x - t| ≤ |t| / 2) :
    ramp η t = (if 0 ≤ x then 1 else 0) ∧ |t| ≤ 2 * |x| := by
  rcases abs_le.mp hx with ⟨h₁,h₂⟩
  rcases lt_or_ge t 0 with hn | hp
  · rw [abs_of_neg hn] at h₁ h₂ ht ⊢
    have hx' : x < 0 := by linarith
    rw [if_neg (not_le.mpr hx'),ramp_of_nonpos hη hn.le,abs_of_neg hx']
    exact ⟨rfl,by linarith⟩
  · rw [abs_of_nonneg hp] at h₁ h₂ ht ⊢
    have hx' : 0 ≤ x := by linarith
    rw [if_pos hx',ramp_eq_one hη ht.le,abs_of_nonneg hx']
    exact ⟨rfl,by linarith⟩

private theorem row_decision (w : PlaneWord) {η : ℝ} (hη : 0 < η) {U W : w.Centers}
    (hw : w.Crossings η U W) (i : Fin w.length) (p : ℝ × ℝ)
    (hrow : η < |p.1 - w.rowGraph η W i p.2|)
    (hstrip : ∀ j, η < |p.2 - W i j|)
    (hsl : ∀ u, |w.horizontalRamp η U p - w.horizontalRamp η U (u,p.2)| ≤ |p.1-u|/4) :
    w.rowBit η W i p = (if w[i].cut ≤ w.testedX η U i p then 1 else 0) ∧
      |p.1 - w.rowGraph η W i p.2| ≤ 2 * |w.testedX η U i p - w[i].cut| := by
  let F := w.rowGraph η W i p.2
  have crossed (j : Fin w.length) : w.colBit η U j (F,p.2) = ramp η (p.2 - W i j) := by
    apply ramp_residual (f := w.colGraph η U j ∘ w.rowGraph η W i)
      ((w.colGraph_monotone hη U j).comp_antitone (w.rowGraph_antitone hη W i))
    · simp only [Function.comp_apply, ← (hw i j).1, ← (hw i j).2]
    · exact hη
    · exact hstrip j
  have ant (j : Fin w.length) : Antitone (fun x => w.colBit η U j (x,p.2)) := by
    intro x y h
    exact ramp_mono hη (sub_le_sub_left ((w.colGraph_monotone hη U j) h) _)
  have hcomp := weighted_difference (w.rowCoeff i) (fun j : Fin w.length => |w[j].horizJump|)
    (fun j => w.colBit η U j p) (fun j => w.colBit η U j (F,p.2)) (w.rowCoeff_mem i)
    (by rcases le_total p.1 F with h|h
        · exact Or.inr (fun j => ant j h)
        · exact Or.inl (fun j => ant j h))
  have hbase := hsl F
  change |(∑ j, |w[j].horizJump| * w.colBit η U j p) -
    ∑ j, |w[j].horizJump| * w.colBit η U j (F,p.2)| ≤ _ at hbase
  have hres : |(w.testedX η U i p - w[i].cut) - (p.1 - F)| ≤ |p.1-F|/2 := by
    have e : (w.testedX η U i p-w[i].cut)-(p.1-F) =
        (∑ j, w.rowCoeff i j * w.colBit η U j p) -
          ∑ j, w.rowCoeff i j * w.colBit η U j (F,p.2) := by
      simp_rw [crossed]
      unfold testedX F rowGraph
      ring
    rw [e]
    linarith only [hcomp,hbase]
  simpa only [rowBit,sub_nonneg] using decision_of_residual hη hrow hres

private theorem col_decision (w : PlaneWord) {η : ℝ} (hη : 0 < η) {U W : w.Centers}
    (hw : w.Crossings η U W) (j : Fin w.length) (p : ℝ × ℝ)
    (hcol : η < |p.2 - w.colGraph η U j p.1|)
    (hstrip : ∀ i, η < |p.1 - U i j|)
    (hsl : ∀ v, |w.verticalRamp η W p - w.verticalRamp η W (p.1,v)| ≤ |p.2-v|/4) :
    w.colBit η U j p = (if w[j].cut ≤ w.testedY η W j p then 1 else 0) ∧
      |p.2 - w.colGraph η U j p.1| ≤ 2 * |w.testedY η W j p - w[j].cut| := by
  let G := w.colGraph η U j p.1
  have crossed (i : Fin w.length) : w.rowBit η W i (p.1,G) = ramp η (p.1 - U i j) := by
    apply ramp_residual (f := w.rowGraph η W i ∘ w.colGraph η U j)
      ((w.rowGraph_antitone hη W i).comp_monotone (w.colGraph_monotone hη U j))
    · simp only [Function.comp_apply, ← (hw i j).1, ← (hw i j).2]
    · exact hη
    · exact hstrip i
  have mon (i : Fin w.length) : Monotone (fun y => w.rowBit η W i (p.1,y)) := by
    intro x y h
    exact ramp_mono hη (sub_le_sub_left ((w.rowGraph_antitone hη W i) h) _)
  have hcomp := weighted_difference (w.colCoeff j) (fun i : Fin w.length => |w[i].vertJump|)
    (fun i => w.rowBit η W i p) (fun i => w.rowBit η W i (p.1,G)) (w.colCoeff_mem j)
    (by rcases le_total p.2 G with h|h
        · exact Or.inl (fun i => mon i h)
        · exact Or.inr (fun i => mon i h))
  have hbase := hsl G
  change |(∑ i, |w[i].vertJump| * w.rowBit η W i p) -
    ∑ i, |w[i].vertJump| * w.rowBit η W i (p.1,G)| ≤ _ at hbase
  have hres : |(w.testedY η W j p - w[j].cut) - (p.2 - G)| ≤ |p.2-G|/2 := by
    have e : (w.testedY η W j p-w[j].cut)-(p.2-G) =
        (∑ i, w.colCoeff j i * w.rowBit η W i (p.1,G)) -
          ∑ i, w.colCoeff j i * w.rowBit η W i p := by
      simp_rw [crossed]
      unfold testedY G colGraph
      ring
    rw [e, abs_sub_comm]
    linarith only [hcomp,hbase]
  simpa only [colBit,sub_nonneg] using decision_of_residual hη hcol hres

private theorem sum_earlier_succ {n : ℕ} (f : Fin n → ℝ) (i : Fin n) :
    (∑ j : Fin n, if (j:ℕ) < (i:ℕ)+1 then f j else 0) =
      (∑ j : Fin n, if (j : ℕ) < (i : ℕ) then f j else 0) + f i := by
  calc _ = ∑ j : Fin n, ((if (j : ℕ) < (i : ℕ) then f j else 0) + if j=i then f i else 0) := by
        apply Finset.sum_congr rfl
        intro j _
        rcases lt_trichotomy j i with h|rfl|h
        · simp [show (j:ℕ)<(i:ℕ) from h,h.ne,show (j:ℕ)<(i:ℕ)+1 by exact Nat.lt_succ_of_lt h]
        · simp
        · simp [show ¬(j:ℕ)<(i:ℕ) from h.not_gt,h.ne',show ¬(j:ℕ)<(i:ℕ)+1 by exact Nat.not_lt.mpr h]
    _ = _ := by rw [Finset.sum_add_distrib]; simp

private theorem map_of_bits (s : HalfPlaneShear) (x y a b : ℝ)
    (ha : a = if s.cut ≤ x then 1 else 0) (hb : b = if s.cut ≤ y then 1 else 0) :
    s.map (x,y) = (x + s.horizJump*b,y + s.vertJump*a) := by
  cases s with
  | vertical k v =>
    rw [ha]
    simp only [HalfPlaneShear.cut, HalfPlaneShear.map, HalfPlaneShear.vertJump,
      HalfPlaneShear.horizJump,zero_mul,add_zero]
    split_ifs <;> simp
  | horizontal k v =>
    rw [hb]
    simp only [HalfPlaneShear.cut, HalfPlaneShear.map, HalfPlaneShear.vertJump,
      HalfPlaneShear.horizJump,zero_mul,add_zero]
    split_ifs <;> simp

private theorem trajectory_tested (w : PlaneWord) (η : ℝ) (U W : w.Centers) (p : ℝ × ℝ)
    (hV : ∀ i, w.rowBit η W i p = if w[i].cut ≤ w.testedX η U i p then 1 else 0)
    (hH : ∀ j, w.colBit η U j p = if w[j].cut ≤ w.testedY η W j p then 1 else 0)
    (t : Fin w.length) :
    w.trajectory t (w.parameterMap η U W p) = (w.testedX η U t p,w.testedY η W t p) := by
  let q := w.parameterMap η U W p
  let a (i : Fin w.length) := w.rowBit η W i p
  let b (j : Fin w.length) := w.colBit η U j p
  let P (n : ℕ) : ℝ × ℝ :=
    (q.1 + ∑ j : Fin w.length, if (j:ℕ)<n then w[j].horizJump * b j else 0,
     q.2 + ∑ i : Fin w.length, if (i:ℕ)<n then w[i].vertJump * a i else 0)
  have hP (i : Fin w.length) : P i = (w.testedX η U i p,w.testedY η W i p) := by
    apply Prod.ext
    · simp only [P,q,parameterMap,horizontalRamp,testedX,rowCoeff,b,colBit,add_mul,Finset.sum_add_distrib,
        ite_mul,zero_mul,Fin.lt_def,add_assoc]
    · simp only [P,q,parameterMap,verticalRamp,testedY,colCoeff,a,rowBit,sub_mul,Finset.sum_sub_distrib,
        ite_mul,zero_mul,Fin.lt_def]
      ring
  suffices ht : ∀ n, n ≤ w.length → w.trajectory n q = P n by
    exact (ht t t.isLt.le).trans (hP t)
  intro n hn
  induction n with
  | zero => simp [trajectory,P]
  | succ n ih =>
    let i : Fin w.length := ⟨n,by omega⟩
    have hprev := ih (by omega)
    have step : w.trajectory (n+1) q = w[i].map (P n) := by
      rw [← hprev]
      unfold trajectory
      rw [List.take_add_one,List.getElem?_eq_getElem i.isLt,List.foldl_append]
      rfl
    have move : w[i].map (P n) = ((P n).1 + w[i].horizJump*b i,(P n).2 + w[i].vertJump*a i) := by
      change w[i].map (P i) = ((P i).1+_,(P i).2+_)
      rw [hP]
      exact map_of_bits _ _ _ _ _ (hV i) (hH i)
    rw [step, move]
    apply Prod.ext
    · change (q.1 + _) + _ = q.1 + _
      rw [add_assoc]
      apply congrArg (q.1 + ·)
      convert! (sum_earlier_succ (fun j : Fin w.length => w[j].horizJump*b j) i).symm using 2
    · change (q.2 + _) + _ = q.2 + _
      rw [add_assoc]
      apply congrArg (q.2 + ·)
      convert! (sum_earlier_succ (fun j : Fin w.length => w[j].vertJump*a j) i).symm using 2

private theorem counted_le_increment {η x cut h d : ℝ} (hη : 0 < η) (hd : η < d)
    (hm : |x-cut| ≤ 2*|h|) :
    (if |h| ≤ d then 1 else 0) ≤ ramp η (x+3*d-cut) - ramp η (x-3*d-cut) := by
  split_ifs with hg
  · have := abs_le.mp (hm.trans (mul_le_mul_of_nonneg_left hg (by norm_num)))
    rw [ramp_eq_one hη (by linarith [this.1]), ramp_of_nonpos hη (by linarith [this.2])]
    norm_num
  · exact sub_nonneg.mpr (ramp_mono hη (by linarith))

/-- Away from the maximal sets and the strips (11), the margins (12) ensure that every cut
in a trajectory band contributes its jump to the corresponding ramp increment. -/
theorem bands_le_ramp_increments (w : PlaneWord) {η : ℝ} (hη : 0 < η)
    {U W : w.Centers} (hw : w.Crossings η U W) (p : ℝ × ℝ)
    (hrow : ∀ i, η < |p.1 - w.rowGraph η W i p.2|)
    (hcol : ∀ j, η < |p.2 - w.colGraph η U j p.1|)
    (hW : ∀ i j, η < |p.2 - W i j|) (hU : ∀ i j, η < |p.1 - U i j|)
    (hu : ∀ u, |w.horizontalRamp η U p - w.horizontalRamp η U (u,p.2)| ≤ |p.1-u|/4)
    (hv : ∀ v, |w.verticalRamp η W p - w.verticalRamp η W (p.1,v)| ≤ |p.2-v|/4)
    {d e : ℝ} (hd : η < d) (he : η < e) :
    w.vertBand (w.parameterMap η U W p) d ≤
      w.verticalRamp η W (p.1+3*d,p.2) - w.verticalRamp η W (p.1-3*d,p.2) ∧
    w.horizBand (w.parameterMap η U W p) e ≤
      w.horizontalRamp η U (p.1,p.2+3*e) - w.horizontalRamp η U (p.1,p.2-3*e) := by
  have hV (i) := w.row_decision hη hw i p (hrow i) (hW i) hu
  have hH (j) := w.col_decision hη hw j p (hcol j) (fun i => hU i j) hv
  have htraj := w.trajectory_tested η U W p (fun i => (hV i).1) (fun j => (hH j).1)
  constructor
  · unfold vertBand verticalRamp
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [htraj,←mul_sub]
    simpa [mul_ite] using mul_le_mul_of_nonneg_left
      (counted_le_increment hη hd (hV i).2) (abs_nonneg w[i].vertJump)
  · unfold horizBand horizontalRamp
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro j _
    rw [htraj,←mul_sub]
    simpa [mul_ite] using mul_le_mul_of_nonneg_left
      (counted_le_increment hη he (hH j).2) (abs_nonneg w[j].horizJump)

end PlaneWord
end Bressan.TwoDirections
