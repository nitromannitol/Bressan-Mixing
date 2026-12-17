import TwoThirds.PlaceIteration
import TwoThirds.CompressMain4
import TwoThirds.ReserveRunAll

/-! ## The executable compression on any two consecutive cells -/

noncomputable section
open Set MeasureTheory
open scoped Classical
namespace TwoThirds
open Superexponential (TwoTorus column stripes)

def PlaceAt (k J t : ℕ) (n : Segment × ℕ → ℕ) (X : Set TwoTorus) (p : Segment × ℕ) : Prop :=
  let x := Sec4_reserveRight k t p.1 p.2
  let a := Sec4_rightCursor k t p (n p)
  AgreeOn X (Par.F k J) (column x a) ∧ AgreeOn X (stripes (Par.e k t)) (column a (x + Par.g k t))

def PlaceZone (k t : ℕ) (p : Segment × ℕ) : Set TwoTorus :=
  Sec4_rightReserveColumn k t p ∪ Sec4_rightReserveColumn k t (Place_next p)

def PlaceMap (k t : ℕ) (p : Segment × ℕ) : TwoTorus → TwoTorus :=
  compressTarget (Par.H k t) (Sec4_recutCenter k t p.1 p.2) (Par.rho k t / 2)
    (dHalf (Par.w k t) p.1.n p.1.b (p.2+1)) (dHalf (Par.w k t) p.1.n p.1.b (p.2+2))

def PlaceExecute : Prop :=
  ∃ C > (0 : ℝ), ∃ k₀ : ℕ, ∀ {k J t : ℕ} {G : Input}
    {R : ℕ → Input → Set TwoTorus → List Move} {X : Set TwoTorus}
    {p : Segment × ℕ} {n : Segment × ℕ → ℕ},
    k₀ ≤ k → t < J → Sec4_GroupInput k t G → p ∈ Place_pairs G →
    0 < dHalf (Par.w k t) p.1.n p.1.b (p.2+1) →
    n p ≤ 2 * Par.Lambda k → n (Place_next p) ≤ 2 * Par.Lambda k →
    PlaceAt k J t n X p → PlaceAt k J t n X (Place_next p) →
    Sec4_IsRefineAl k J (t + Par.Q k) (R (t + Par.Q k)) →
    ∃ (i j : ℕ) (m : Segment × ℕ → ℕ) (s : List RStep),
      i ≤ 2 * Par.Lambda k ∧ j ≤ 2 * Par.Lambda k ∧ Place_increase n m p i j ∧
      Sec4_FinishPhase k t G R X ((↑(i+j) : ℝ) * (2 * Par.w k t))
        (C * (Par.Lambda k : ℝ) * Place_pairCost k t p) s ∧
      PlaceAt k J t m (compose (runR R s X) '' X) p ∧
      PlaceAt k J t m (compose (runR R s X) '' X) (Place_next p) ∧
      ∀ᵐ z, z ∉ PlaceZone k t p →
        (∃ a : ℤ, compose (runR R s X) z = up (a * Par.H k t) (PlaceMap k t p z)) ∧
          compose (runR R s X) z ∉ PlaceZone k t p

variable {k J t : ℕ} {G : Input} {n m : Segment × ℕ → ℕ}
    {p : Segment × ℕ} {X : Set TwoTorus}

theorem Place_cursor (hG : Sec4_GroupInput k t G) (hp : p ∈ Sec4_recutCells G)
    (hn : n p ≤ 2 * Par.Lambda k) :
    let x := Sec4_reserveRight k t p.1 p.2
    let a := Sec4_rightCursor k t p (n p)
    x ≤ a ∧ a ≤ x + Par.g k t ∧ Sec4_Mul (Par.rho k (t + Par.Q k)) a ∧
      a ≤ x + 4 * Par.Lambda k * Par.w k t := by
  obtain ⟨hD,hj⟩ := Sec4_mem_recutCells.mp hp
  have heρ : Sec4_Mul (Par.rho k (t + Par.Q k)) (Par.e k t) :=
    (show Sec4_Mul (Par.rho k (t + Par.Q k)) (2 * Par.rho k (t + Par.Q k)) from
      ⟨2, by simp⟩).trans (Sec4_rhoQ_e k t)
  have hgrid := (heρ.trans (Sec4_half_w_mul_e k t)).trans
    (Sec4_reserve_centers_aligned (hG.2.1 _ hD) (Sec4_group_halfWidths hG hD) hj).2
  obtain ⟨hl,hr⟩ := Sec4_rightCursor_bounds (p := p) (t := t) (n := n p)
    (by omega : n p ≤ 4 * Par.Lambda k)
  refine ⟨hl,hr,hgrid.add (heρ.trans (Sec4_compression_use_grid k t (n p)).1),?_⟩
  have hc : (n p : ℝ) ≤ 2 * Par.Lambda k := by exact_mod_cast hn
  simp only [Sec4_rightCursor]
  linarith [mul_le_mul_of_nonneg_right hc (Sec4_w_pos k t).le]

theorem Place_at_add {i : ℕ} (hm : m p = n p + i)
    (h : let x := Sec4_reserveRight k t p.1 p.2
         let a := Sec4_rightCursor k t p (n p) + i * (2 * Par.w k t)
         AgreeOn X (Par.F k J) (column x a) ∧ AgreeOn X (stripes (Par.e k t)) (column a (x + Par.g k t))) :
    PlaceAt k J t m X p := by
  simpa only [PlaceAt,Sec4_rightCursor,hm,Nat.cast_add,add_mul,add_assoc] using h

theorem Place_execute : PlaceExecute := by
  obtain ⟨C,hC,k₀,compress⟩ := Sec4_pair_program lemma_3_2_strong reserve_substitution
  refine ⟨C,hC,k₀,?_⟩
  intro k J t G R X p n hk ht hG hp hd hn hn' hx hx' hR
  obtain ⟨hD,hj⟩ := Place_pairs_mem.mp hp
  have hw := Sec4_group_halfWidths hG hD
  let l := Sec4_recutCenter k t p.1 p.2
  let r := Par.rho k t / 2
  let d := dHalf (Par.w k t) p.1.n p.1.b
  let a := Sec4_reserveRight k t p.1 p.2
  let b := Sec4_reserveRight k t p.1 (p.2+1)
  let g := Par.g k t
  let edge : Fin 2 → ℝ := ![a+g,b+g]
  let cur : Fin 2 → ℝ := ![Sec4_rightCursor k t p (n p),Sec4_rightCursor k t (Place_next p) (n (Place_next p))]
  have e : Sec4_pairEdge k t l (d p.2) (d (p.2+1)) (d (p.2+2)) = edge := by
    unfold edge a b Sec4_reserveRight Sec4_pairEdge Sec4_reserveDistance
    rw [Sec4_recutCenter_succ]
  have hl : spanLeft G ≤ l - Par.rho k t / 4 := by
    rw [← Sec4_recutLeft_center]
    exact (Sec4_spanLeft_le hG.1 hD).trans (Sec4_recutLeft_bounds (by omega : p.2 < 2*p.1.n)).1
  have hr : l + r + Par.rho k t / 4 ≤ spanRight k t G := by
    have hb := (Sec4_recutLeft_bounds (k := k) (t := t) hj).2
    rw [Sec4_recutLeft_succ,Sec4_recutLeft_center,Sec4_recutCenter_succ] at hb
    unfold l r
    linarith [Sec4_right_le_spanRight hG.1 hD]
  obtain ⟨hL,_,hU⟩ := Sec4_span_bounds hG.1
  have step := compress (J := J) hk ht (Sec4_dHalf_bounds hw (by omega : p.2 ≤ 2*p.1.n))
    (Sec4_dHalf_bounds hw hj.le) (Sec4_dHalf_bounds hw (by omega : p.2+2 ≤ 2*p.1.n))
    hd (hL.trans hl) (hr.trans hU)
  dsimp only at step
  rw [e] at step
  obtain ⟨a₀,a₁,a₂,a₃⟩ := Place_cursor (p := p) (n := n) hG (Sec4_mem_recutCells.mpr ⟨hD,by omega⟩) hn
  obtain ⟨b₀,b₁,b₂,b₃⟩ := Place_cursor (p := Place_next p) (n := n) hG (Sec4_mem_recutCells.mpr ⟨hD,hj⟩) hn'
  have e₀ : edge 0 - Par.g k t = a := add_sub_cancel_right _ _
  have e₁ : edge 1 - Par.g k t = b := add_sub_cancel_right _ _
  have hcur : ReserveCursor k t edge cur := by
    intro i
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    · rw [e₀]; exact ⟨a₀,a₁,a₂⟩
    · rw [e₁]; exact ⟨b₀,b₁,b₂⟩
  have hroom : ∀ i, cur i ≤ edge i - Par.g k t + 4 * Par.Lambda k * Par.w k t := by
    intro i
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    · rw [e₀]; exact a₃
    · rw [e₁]; exact b₃
  have ready : ReserveReady k J t edge cur X := by
    intro i
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    · rw [e₀]; exact hx
    · rw [e₁]; exact hx'
  obtain ⟨u,s,hu,_,hchild,hcost,hwidth,_,hs⟩ := step cur hcur hroom
  obtain ⟨_,hv,hnew,he,heff⟩ := hs R X hR ready
  let m := fun q => if q = p then n p + u 0 else
    if q = Place_next p then n (Place_next p) + u 1 else n q
  have hm : Place_increase n m p (u 0) (u 1) :=
    ⟨if_pos rfl,by simp [m,(Place_distinct p).symm],fun q h h' => by simp [m,h,h']⟩
  refine ⟨u 0,u 1,m,s,hu 0,hu 1,hm,⟨hchild,hwidth,hcost,hv,he.enlarge hl hr⟩,?_,?_,?_⟩
  · have h := hnew 0
    rw [e₀] at h
    exact Place_at_add hm.1 h
  · have h := hnew 1
    rw [e₁] at h
    exact Place_at_add hm.2.1 h
  · rw [ReserveZone,e₀,e₁] at heff
    exact heff

end TwoThirds
