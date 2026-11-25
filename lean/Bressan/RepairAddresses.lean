import Bressan.RepairDomino
import Bressan.RepairDescent

/-! # Identifying every leaf with its physical unit-grid domino -/
noncomputable section
namespace Bressan.Repair
open Set MeasureTheory

structure MeshAddress (n : ℕ) (q : SquareCell) where
  ix : ℕ
  iy : ℕ
  ix_lt : ix < 2^n
  iy_lt : iy < 2^n
  side_eq : q.side = 1/(2:ℝ)^n
  x_eq : q.x = ix*q.side
  y_eq : q.y = iy*q.side

def rootAddress : MeshAddress 0 unitRoot :=
  ⟨0,0,by decide,by decide,by norm_num [unitRoot],by simp [unitRoot],by simp [unitRoot]⟩

def MeshAddress.child {n : ℕ} {q : SquareCell} (a : MeshAddress n q) (j : Fin 4) :
    MeshAddress (n+1) (q.child j) := by
  let bx : ℕ := if j.val < 2 then 0 else 1
  let by' : ℕ := if j.val % 2 = 0 then 0 else 1
  have hix := a.ix_lt
  have hiy := a.iy_lt
  have bxle : bx ≤ 1 := by unfold bx; split <;> decide
  have byle : by' ≤ 1 := by unfold by'; split <;> decide
  refine ⟨2*a.ix+bx,2*a.iy+by',?_,?_,?_,?_,?_⟩
  · rw [pow_succ]; omega
  · rw [pow_succ]; omega
  · change q.side/2 = _
    rw [a.side_eq,pow_succ]; ring
  · change (if j.val < 2 then q.x else q.x+q.side/2) = _*(q.side/2)
    rw [a.x_eq]
    dsimp [bx]
    split_ifs <;> push_cast <;> ring
  · change (if j.val%2 = 0 then q.y else q.y+q.side/2) = _*(q.side/2)
    rw [a.y_eq]
    dsimp [by']
    split_ifs <;> push_cast <;> ring

/-- Every possible first endpoint of a failing pair has the exact unit-grid
cursor coordinates, and the mate is precisely the translation by `1/P`.
The half-open endpoint convention agrees with `Pairs.LeafSquare`. -/
theorem MeshAddress.left_data {n : ℕ} {q : SquareCell} (a : MeshAddress n q)
    {p : ProductPlane} (hp : p ∈ q.domino.left) :
    p ∈ Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1 ∧
    2*(a.ix:ℝ) ≤ (2:ℝ)^(n+1)*p.1 ∧ (2:ℝ)^(n+1)*p.1 < 2*(a.ix:ℝ)+1 ∧
    q.domino.mate p = p+(1/(2:ℝ)^(n+1),0) := by
  change (q.x ≤ p.1 ∧ p.1 < q.x+q.side/2) ∧ (q.y ≤ p.2 ∧ p.2 < q.y+q.side) at hp
  have ps : 0 < (2:ℝ)^(n+1) := by positivity
  have width : (2:ℝ)^n*q.side = 1 := by rw [a.side_eq]; field_simp
  have pw : (2:ℝ)^(n+1)*q.side = 2 := by rw [pow_succ]; nlinarith [width]
  have bx : (a.ix:ℝ)+1 ≤ (2:ℝ)^n := by exact_mod_cast a.ix_lt
  have by' : (a.iy:ℝ)+1 ≤ (2:ℝ)^n := by exact_mod_cast a.iy_lt
  have ranges (v : ℝ) (i : ℕ) (lo : v = i*q.side) (up : (i:ℝ)+1 ≤ (2:ℝ)^n) :
      0 ≤ v ∧ v+q.side ≤ 1 := by
    rw [lo]; constructor
    · exact mul_nonneg (Nat.cast_nonneg _) q.pos.le
    · nlinarith [mul_le_mul_of_nonneg_right up q.pos.le]
  have ⟨xl,xr⟩ := ranges q.x a.ix a.x_eq bx
  have ⟨yl,yr⟩ := ranges q.y a.iy a.y_eq by'
  have base : (2:ℝ)^(n+1)*q.x = 2*a.ix := by rw [a.x_eq,mul_left_comm,pw]; ring
  refine ⟨⟨⟨xl.trans hp.1.1,by linarith [hp.1.2,q.pos]⟩,yl.trans hp.2.1,hp.2.2.trans_le yr⟩,?_,?_,?_⟩
  · rw [← base]; exact mul_le_mul_of_nonneg_left hp.1.1 ps.le
  · have h := mul_lt_mul_of_pos_left hp.1.2 ps
    rw [mul_add,base,mul_div_assoc',pw] at h
    linarith
  · change p+(q.side/2,0) = _
    have half : q.side/2 = 1/(2:ℝ)^(n+1) := by rw [a.side_eq,pow_succ]; ring
    rw [half]

theorem coversFailed_unit_of_left_endpoints (n : ℕ) (E F : Set ProductPlane)
    (localBound : ∀ i : ℕ, i < 2^n → ∀ᵐ p ∂volume,
      p ∈ Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1 →
      2*(i:ℝ) ≤ (2:ℝ)^(n+1)*p.1 → (2:ℝ)^(n+1)*p.1 < 2*i+1 →
      (p ∈ E ↔ p+(1/(2:ℝ)^(n+1),0) ∈ E) → p ∈ F) : coversFailed E F n unitRoot := by
  have aux (d : ℕ) : ∀ (k : ℕ) (q : SquareCell), k+d=n → MeshAddress k q → coversFailed E F d q := by
    induction d with
    | zero =>
      intro k q eq a
      have e : k=n := by omega
      subst k
      filter_upwards [localBound a.ix a.ix_lt] with p hp
      intro fail
      obtain ⟨box,lo,hi,mate⟩ := a.left_data fail.1
      exact hp box lo hi (mate ▸ fail.2)
    | succ d ih =>
      intro k q eq a i
      exact ih (k+1) (q.child i) (by omega) (a.child i)
  exact aux n 0 unitRoot (by omega) rootAddress

end Bressan.Repair
