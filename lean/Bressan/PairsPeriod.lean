import Bressan.PairsInverse
import Bressan.PairsRepair
import Bressan.RepairDescent

/-! The original guarded endpoint and its reversed word on the physical unit torus. -/
noncomputable section
namespace Bressan.Pairs
open Set MeasureTheory Bressan.Schedule Bressan.Repair
variable (P : ℝ) [hP : Fact (0 < P)]

private theorem column_fix_outside {x s : ℝ} (n : ℕ) (p : ℝ × ℝ)
    (h : p.1 ∉ Ioo x (x+s)) : columnTurns x s n p = p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change squareTurn x (n*s) s (columnTurns x s n p) = p
    rw [ih]
    have outside : p ∉ squareRegion x (n*s) s := fun hm => h hm.1
    simp [squareTurn,outside]

theorem actualTurn_box {B : ℤ} (bp : 0 < B) {i top : ℕ} {n : ℤ}
    (fit : P=(period B top:ℝ)) (hc : (i,n) ∈ Ticket.columns B top) (a : ℝ × AddCircle P) :
    ((actualRotations P bp).turn i n a).1 ∈ Ioc 0 P ↔ a.1 ∈ Ioc 0 P := by
  have ⟨_,hn,he⟩ := (Ticket.mem_columns bp top i n).mp hc
  have leftNat : 0 ≤ edge B i n - 4*radius B i := by
    unfold edge
    nlinarith [mul_nonneg (show 0 ≤ n-1 by omega) (radius_pos bp i).le]
  have rightNat : edge B i n ≤ period B top := by
    unfold stop at he
    linarith [radius_pos bp top]
  have sub : openColumn B i n ⊆ Ioc (0:ℝ) P := by
    intro x hx
    exact ⟨lt_of_le_of_lt (by unfold physicalColumnLeft; exact_mod_cast leftNat : (0:ℝ) ≤ physicalColumnLeft B i n) hx.1,
      hx.2.le.trans (by rw [fit]; exact_mod_cast rightNat)⟩
  by_cases h : a.1 ∈ openColumn B i n
  · exact iff_of_true (sub (actualTurn_open P bp i n a h)) (sub h)
  · have hh : (liftCyl P a).1 ∉ Ioo (physicalColumnLeft B i n)
          (physicalColumnLeft B i n+physicalColumnWidth B i) := by rwa [left_plus_width]
    have fix := column_fix_outside (rowCount P (physicalColumnWidth B i)) (liftCyl P a) hh
    change (projCyl P (columnTurns _ _ _ (liftCyl P a))).1 ∈ _ ↔ _
    rw [fix,proj_lift_cyl]

theorem guardedEndpoint_box {B : ℤ} (hB : 64 ≤ B) (ev : 2 ∣ B) (bp : 0 < B)
    (top : ℕ) (fit : P=(period B top:ℝ)) (a : ℝ × AddCircle P) :
    (guardedEndpoint P bp top a).1 ∈ Ioc 0 P ↔ a.1 ∈ Ioc 0 P := by
  let d : AddCircle P := ((2*(B:ℝ):ℝ):AddCircle P)
  let A := Ticket.columns B top
  let R := actualRotations P bp
  have part (w : List Ticket) (hw : ∀ t ∈ w, t ∈ Ticket.population B top) (p : ℝ × AddCircle P) :
      (Ticket.execute bp R d top A w p).1 ∈ Ioc 0 P ↔ p.1 ∈ Ioc 0 P := by
    induction w generalizing p with
    | nil => rfl
    | cons t w ih =>
      have head := hw t (List.mem_cons_self ..)
      have after := ih (fun u hu => hw u (List.mem_cons_of_mem _ hu))
      cases t with
      | shear t => rw [Ticket.execute_shear,after]; rfl
      | opening i n =>
        have col : (i,n) ∈ A := (Ticket.mem_opening ..).mp head
        rw [Ticket.execute_open,if_pos col,after]
        exact actualTurn_box P bp fit col p
      | restore i n =>
        have col : (i,n) ∈ A := (Ticket.mem_restore ..).mp head
        rw [Ticket.execute_restore,if_pos col,after]
  rw [guardedEndpoint_simplified P hB ev top]
  exact part _ (fun t ht => (Ticket.mem_diary ..).mp ht) a

/-- Rescaling the vertical factor is the additive-group equivalence of circles. -/
def scaleCircle : UnitAddCircle ≃+ AddCircle P := AddCircle.equivAddCircle 1 P one_ne_zero hP.out.ne'

def torusRaw (q : Torus) : ℝ × AddCircle P := ((representative q).1*P,scaleCircle P q.2)

def rawTorus (a : ℝ × AddCircle P) : Torus := (((a.1/P:ℝ):UnitAddCircle),(scaleCircle P).symm a.2)

theorem torusRaw_eq_sample (q : Torus) : torusRaw P q = sample P (representative q) := by
  apply Prod.ext
  · rfl
  have eq : (((representative q).2:ℝ):UnitAddCircle) = q.2 := congrArg Prod.snd (wrap_representative q)
  change scaleCircle P q.2 = _
  rw [← eq]
  simp [scaleCircle,sample]

theorem torusRaw_box (q : Torus) : (torusRaw P q).1 ∈ Ioc 0 P := by
  have h : (representative q).1 ∈ Ioc (0:ℝ) 1 := by
    simpa only [unitRoot,zero_add] using (representative_mem q).1
  exact ⟨mul_pos h.1 hP.out,(mul_le_mul_of_nonneg_right h.2 hP.out.le).trans_eq (one_mul P)⟩

theorem rawTorus_torusRaw (q : Torus) : rawTorus P (torusRaw P q) = q := by
  apply Prod.ext
  · have eq : (((representative q).1:ℝ):UnitAddCircle) = q.1 := congrArg Prod.fst (wrap_representative q)
    change (((representative q).1*P/P:ℝ):UnitAddCircle) = _
    rw [mul_div_cancel_right₀ _ hP.out.ne']; exact eq
  · exact (scaleCircle P).symm_apply_apply q.2

theorem torusRaw_rawTorus (a : ℝ × AddCircle P) (ha : a.1 ∈ Ioc 0 P) :
    torusRaw P (rawTorus P a) = a := by
  apply Prod.ext
  · have hx : a.1/P ∈ Ioc (0:ℝ) (0+1) := ⟨div_pos ha.1 hP.out, by simpa using (div_le_one hP.out).mpr ha.2⟩
    have key := AddCircle.equivIoc_coe_of_mem (p := (1:ℝ)) (a := 0) hx
    change (↑(AddCircle.equivIoc 1 0 ((a.1/P : ℝ):UnitAddCircle)) : ℝ)*P = a.1
    rw [key,div_mul_cancel₀ _ hP.out.ne']
  · exact (scaleCircle P).apply_symm_apply _

end Bressan.Pairs
