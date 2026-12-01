import Superexponential.Smoothing.BandsFactor
import Superexponential.Smoothing.BandsRefine

/-! Adapted from `lean/Bressan/BandsLevels.lean`,
in the formalization of the earlier papers in this repository. -/

noncomputable section
open scoped Classical
namespace Superexponential.Smoothing.Bands
open Superexponential.Smoothing.Schedule.Ticket (opening)

abbrev Column := ℕ × ℤ
def column? : Ticket → Option Column
  | .opening i n => some (i,n) | _ => none
def sites (B : ℤ) (top : ℕ) : List Column := (diary B top).filterMap column?
def act (B : ℤ) (c : Column) := F B c.1 c.2
def ordered (B : ℤ) (c d : Column) := u B c.1 c.2 ≤ u B d.1 d.2

theorem mem_sites (B : ℤ) (top : ℕ) (i : ℕ) (n : ℤ) : (i,n) ∈ sites B top ↔ (i,n) ∈ cols B top := by
  simp only [sites,List.mem_filterMap]; constructor
  · rintro ⟨a,ha,h⟩; cases a <;> simp_all [column?]
  · intro h; exact ⟨_,(mem_diary ..).mpr ((mem_open ..).mpr h),rfl⟩

theorem sites_nodup (B : ℤ) (top : ℕ) : (sites B top).Nodup :=
  (nodup B top).filterMap (by intro a b c ha hb; cases a <;> cases b <;> simp_all [column?]; grind)

theorem sites_ordered (B : ℤ) (top : ℕ) : (sites B top).Pairwise (ordered B) :=
  (sorted B top).filterMap column? (by
    intro a b hab c hc d hd; cases a <;> cases b <;> simp_all [column?,time,ordered]; grind)

theorem main_sites (B : ℤ) (w : List Ticket) (p : Pt) :
    fold (mainMap B) w p = fold (act B) (w.filterMap column?) p := by
  induction w generalizing p with
  | nil => rfl
  | cons a w ih => cases a <;> simp [mainMap,column?,act,ih]

theorem nested_edge {B : ℤ} (bp : 0 < B) {i j : ℕ} (h : i ≤ j) {n m : ℤ} {x : ℝ}
    (hf : x ∈ source B i n) (hc : x ∈ source B j m) : edge B i n ≤ edge B j m := by
  have lo : (left B i n:ℝ) ≤ x := hf.1
  have hi : x < (edge B j m:ℝ) := hc.2
  have hlt : left B i n < edge B j m := by exact_mod_cast lo.trans_lt hi
  have he : edge B j m = width B i*(B^(j-i)*m) := by unfold edge width; rw [rscale B h]; ring
  have hl : left B i n = width B i*(n-1) := by unfold left edge; ring
  rw [he,hl] at hlt
  have hw := wpos bp i
  have hle := (mul_lt_mul_iff_right₀ hw).mp hlt
  rw [he]
  exact mul_le_mul_of_nonneg_left (by omega) hw.le

theorem inverted_commute {B : ℤ} (hB : 8 ≤ B) {a b : Column} (h : ordered B a b)
    (inv : b.1 < a.1) : Function.Commute (act B a) (act B b) := by
  have bp : 0 < B := by omega
  apply Superexponential.Smoothing.Schedule.commute_disjoint (F_confined bp ..) (F_confined bp ..)
  apply Set.disjoint_left.mpr
  intro p ha hb
  have he := nested_edge bp inv.le hb ha
  have bigger : r B b.1 < r B a.1 :=
    pow_lt_pow_right₀ (by omega : (1:ℤ) < B) inv
  unfold ordered u at h
  omega

/-- Move one class of letters to the front whenever each crossed pair
commutes. No hypothesis is required on the order inside either class. -/
theorem partition_fold {α X : Type} (f : α → X → X) (R : α → α → Prop) (test : α → Bool)
    (w : List α) (sorted : w.Pairwise R)
    (h : ∀ a b, R a b → test a = false → test b = true → Function.Commute (f a) (f b)) (p : X) :
    fold f w p = fold f (w.filter fun a => !(test a)) (fold f (w.filter test) p) := by
  induction w generalizing p with
  | nil => rfl
  | cons a w ih =>
    have ⟨ha,hw⟩ := List.pairwise_cons.mp sorted
    cases eq : test a with
    | true => simpa [eq,List.filter_cons] using ih hw (f a p)
    | false =>
      have comm := commute_fold f (f a) (w.filter test) (fun b hb =>
        h a b (ha b (List.mem_filter.mp hb).1) eq (List.mem_filter.mp hb).2)
      simp only [fold_cons,ih hw,List.filter_cons,eq,Bool.not_false,Bool.false_eq_true,
        if_false,if_true,fold_cons]
      rw [comm]

def levelRun (B : ℤ) (top i : ℕ) : Pt → Pt :=
  fold (act B) ((sites B top).filter (fun c => decide (c.1=i)))

theorem grouping {B : ℤ} (hB : 8 ≤ B) (top k : ℕ) (p : Pt) :
    fold (act B) ((sites B top).filter (fun c => decide (c.1<k))) p =
      fold (levelRun B top) (List.range k) p := by
  induction k with
  | zero => simp
  | succ k ih =>
    let w := (sites B top).filter (fun c => decide (c.1 < k+1))
    have hw : w.Pairwise (ordered B) := (sites_ordered B top).filter _
    let test := fun (c : Column) => decide (c.1 < k)
    have comm (a b : Column) (hab : ordered B a b) (ha : test a = false) (hb : test b = true) :
        Function.Commute (act B a) (act B b) := by
      simp [test] at ha hb
      exact inverted_commute hB hab (by omega)
    have small : w.filter test = (sites B top).filter (fun c => decide (c.1<k)) := by
      unfold w test
      rw [List.filter_filter]
      congr 1
      funext c
      by_cases h : c.1 < k <;> simp [h,show c.1 < k → c.1 < k+1 by omega]
    have large : (w.filter (fun c => !(test c))) = (sites B top).filter (fun c => decide (c.1=k)) := by
      unfold w test
      rw [List.filter_filter]
      congr 1
      funext c
      rcases lt_trichotomy c.1 k with h|h|h
      · simp [h,h.ne]
      · simp [h]
      · simp [h.ne',show ¬ c.1 < k+1 by omega]
    change fold (act B) w p = _
    rw [partition_fold _ _ test w hw comm p,small,large,ih,List.range_succ,fold_append]
    rfl

theorem complete_grouping {B : ℤ} (hB : 8 ≤ B) (top : ℕ) (p : Pt) :
    fold (act B) (sites B top) p = fold (levelRun B top) (List.range (top+1)) p := by
  have h : ((sites B top).filter (fun c => decide (c.1<top+1))) = sites B top := by
    apply List.filter_eq_self.mpr
    rintro ⟨i,n⟩ h
    have hh := (mem_cols (by omega : 0<B) top i n).mp ((mem_sites ..).mp h)
    simp; omega
  simpa only [h] using grouping hB top (top+1) p

/-- The entire ideal parked word consists of the scale-ordered full-column
refinements, preceded by an x-dependent integer multiple of one fine stripe. -/
theorem sweep_endpoint {B : ℤ} (hB : 8 ≤ B) (mult : 4 ∣ B) (top : ℕ) (x : ℝ) :
    ∃ m : ℤ, ∀ y : ℝ, exec B (by omega) top ∅ (diary B top) (x,y) =
      fold (levelRun B top) (List.range (top+1)) (x,y+(8*m:ℤ)) := by
  obtain ⟨m,hm⟩ := all_drift_form mult top (diary B top) x
  refine ⟨m,fun y => ?_⟩
  rw [all_exchanges hB mult,factorDrifts _ _ (fun a ha => (mem_diary ..).mp ha) (sorted ..),hm,main_sites]
  exact complete_grouping hB top _

end Superexponential.Smoothing.Bands
