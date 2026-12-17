import TwoThirds.PlacePair
import TwoThirds.Sec4_ReassemblyCells

/-! ## Reassembly at one center, with the actual reserve distance -/

noncomputable section
open Set MeasureTheory
namespace TwoThirds
open Superexponential (TwoTorus column stripes)

variable {k J t j : ℕ} {X : Set TwoTorus} {D : Segment} {G : Input} {flip : Bool}

theorem Place_color {a b H r α : ℝ} (flip : Bool) (i : ℕ)
    (hr : 0 < r) (ha : 0 ≤ a) (hb : b ≤ 1)
    (hl : α + i*r - r/2 ≤ a) (hu : b ≤ α + i*r + r/2) :
    AgreeOn (Sec4_orient flip (checker H r α))
      (Sec4_orient (Sec4_reserveFlip flip i) (stripes H)) (column a b) := by
  apply Last.ae_iff_agree.mp
  filter_upwards [Last.interior ha hb] with z hz he
  obtain ⟨l,u⟩ := hz he
  have h₁ : (i : ℝ) - 1/2 ≤ (rep z.1 - α) / r := (le_div_iff₀ hr).mpr (by linarith)
  have h₂ : (rep z.1 - α) / r < (i : ℝ) + 1/2 := (div_lt_iff₀ hr).mpr (by linarith)
  simpa only [if_true] using (Sec4_checker_reserve (H := H) (i := i) (j := i) (r := r)
    (α := α) flip (z := z) (.inl rfl) (by linarith) (by linarith))

theorem Place_bounds (hG : IsInput k t G) (hD : D ∈ G) (hj : j < 2*D.n) :
    0 ≤ Sec4_recutLeft k t D j ∧ Sec4_recutLeft k t D (j+1) ≤ 1 :=
  ⟨(hG.2.1 D hD).2.1.trans (Sec4_recutLeft_bounds hj).1,
    (Sec4_recutLeft_bounds hj).2.trans (hG.2.1 D hD).2.2.1⟩

theorem Place_geometry (hk : 5 ≤ k) (hG : Sec4_GroupInput k t G) (hD : D ∈ G)
    (hj : j < 2*D.n) :
    let x := Sec4_recutLeft k t D j
    let y := Sec4_recutLeft k t D (j+1)
    let a := Sec4_reserveLeft k t D j
    let b := Sec4_reserveRight k t D j
    let l := Sec4_recutCenter k t D j
    let d := dHalf (Par.w k t) D.n D.b (j+1)
    let g := Par.g k t
    x ≤ a ∧ a+g ≤ l-d-g ∧ 0 ≤ d ∧ l+d+g ≤ b ∧ b+g ≤ y := by
  obtain ⟨ha,_,_,_,_,_,hb,hu,hv,_⟩ := Sec4_movedHalves_bounds hk (Sec4_group_halfWidths hG hD) hj
  exact ⟨ha.le,hu,(Sec4_dHalf_bounds (Sec4_group_halfWidths hG hD)
    (by omega : j+1 ≤ 2*D.n)).2.1,hv,hb.le⟩

theorem Place_one (hk : 5 ≤ k) (hG : Sec4_GroupInput k t G) (hD : D ∈ G)
    (hj : j < 2*D.n) (h : PlaceCell k J t D j flip X) :
    ∃ ms, (∀ μ ∈ ms, μ.Valid) ∧ totalCost ms ≤ 40 * Sec4_reserveDistance k t D j ∧
      Sec4_Exterior (Sec4_recutLeft k t D j) (Sec4_recutLeft k t D (j+1)) 0 ms ∧
      PlaceDone k J t D j flip (compose ms '' X) := by
  let x := Sec4_recutLeft k t D j
  let y := Sec4_recutLeft k t D (j+1)
  let a := Sec4_reserveLeft k t D j
  let b := Sec4_reserveRight k t D j
  let l := Sec4_recutCenter k t D j
  let d := dHalf (Par.w k t) D.n D.b (j+1)
  let g := Par.g k t
  let r := Par.rho k t / 2
  let P := Sec4_orient flip (checker (Par.H k t / 2) r D.left)
  have hr : 0 < r := half_pos (Sec4_rho_pos k t)
  have hg : 0 < g := Sec4_g_pos k t
  have el : l = D.left + j*r + r/2 := by unfold l Sec4_recutCenter r; ring
  have ex : x = D.left + j*r := rfl
  have ey : y = D.left + j*r + r := Sec4_recutLeft_succ k t D j
  obtain ⟨hx,hy⟩ : 0 ≤ x ∧ y ≤ 1 := Place_bounds hG.1 hD hj
  obtain ⟨hxa,hau,hd,hvb,hby⟩ : x ≤ a ∧ a+g ≤ l-d-g ∧ 0 ≤ d ∧ l+d+g ≤ b ∧ b+g ≤ y :=
    Place_geometry hk hG hD hj
  have hpl : AgreeOn P (Sec4_orient (Sec4_reserveFlip flip j) (stripes (Par.H k t / 2)))
      (column a (l-d-g+g)) :=
    Place_color flip j hr (by linarith) (by linarith) (by linarith) (by linarith)
  have hpr : AgreeOn P (Sec4_orient (Sec4_reserveFlip flip (j+1)) (stripes (Par.H k t / 2)))
      (column (l+d) (b+g)) :=
    Place_color flip (j+1) hr (by linarith) (by linarith) (by push_cast; linarith)
      (by push_cast; linarith)
  have e : l-d-g+g = l-d := by ring
  obtain ⟨ms,hv,hc,he,hm⟩ := Place_pair (t := t) hk (g := g) rfl hx hy hxa hau
    (by linarith : l-d-g+g ≤ l+d) hvb hby (Place_stripes (Par.tau k J))
    (Place_orient _ (Place_stripes _)) (Place_orient _ (Place_stripes _)) hpl hpr
    (by rw [e]; exact h.1) h.2.1 h.2.2.1 (by rw [e]; exact h.2.2.2)
  refine ⟨ms,hv,hc.trans ?_,he,?_⟩
  · unfold a b Sec4_reserveLeft Sec4_reserveRight g
    linarith
  · unfold PlaceDone
    rw [Place_finished, show l - (d+g) = l-d-g by ring, show l + (d+g) = l+d+g by ring]
    exact hm

end TwoThirds
