import TwoThirds.GroupMendLayout

/-!
# Ordered edge pairs

Each retained segment contributes pairs of consecutive internal cell boundaries.
The two windows of a pair are separated from the windows of every other pair.
-/

noncomputable section

open Set

namespace TwoThirds

open Superexponential (TwoTorus column stripes)

/-- Left centers, in the order used by the edge phase. -/
def GroupEdge_centers (k t : ℕ) (G : Input) : List ℝ :=
  G.flatMap fun D => (List.range (D.n / 2)).map (Sec4_edgeCenter k t D)

theorem GroupEdge_mem_centers {k t : ℕ} {G : Input} {c : ℝ} :
    c ∈ GroupEdge_centers k t G ↔
      ∃ D ∈ G, ∃ i < D.n / 2, Sec4_edgeCenter k t D i = c := by
  simp only [GroupEdge_centers, List.mem_flatMap, List.mem_map, List.mem_range]

theorem GroupEdge_centers_length (k t : ℕ) (G : Input) :
    (GroupEdge_centers k t G).length = (G.map fun D => D.n / 2).sum := by
  induction G with
  | nil => rfl
  | cons D G ih =>
    change (((List.range (D.n / 2)).map _ ) ++ GroupEdge_centers k t G).length = _
    simp [ih]

theorem GroupEdge_center_bounds {k t : ℕ} {G : Input} (hG : Sec4_GroupInput k t G)
    {c : ℝ} (hc : c ∈ GroupEdge_centers k t G) :
    spanLeft G ≤ c - Par.rho k t / 4 ∧
      c + Par.rho k t + Par.rho k t / 4 ≤ spanRight k t G ∧
      Sec4_Mul (Par.w k t / 2) c := by
  obtain ⟨D, hD, i, hi, rfl⟩ := GroupEdge_mem_centers.1 hc
  obtain ⟨hlo, hhi⟩ := Sec4_edgeCenter_bounds (k := k) (t := t) hi (hG.2.2.1 D hD).1
  have hs := (GroupMend_span_bounds hG.1).2.2 D hD
  exact ⟨hs.1.trans hlo, hhi.trans hs.2, Sec4_edgeCenter_aligned (hG.2.1 D hD)⟩

theorem GroupEdge_halfWidth_lt (k t : ℕ) : 3 * Par.w k t / 2 < Par.rho k t / 4 := by
  have hK : (8 : ℝ) ≤ Par.K k := by
    rw [Par.K]
    norm_num
    linarith [Cost_one_le_m k]
  have hw := Sec4_w_pos k t
  rw [Sec4_rho_Kw]
  nlinarith [mul_le_mul_of_nonneg_right hK hw.le]

theorem GroupEdge_centers_ordered {k t : ℕ} {G : Input} (hG : Sec4_GroupInput k t G) :
    (GroupEdge_centers k t G).Pairwise
      (fun c d => c + Par.rho k t + Par.rho k t / 4 < d - Par.rho k t / 4) := by
  have hρ := Sec4_rho_pos k t
  have hodd : ∀ D ∈ G, Odd D.n := fun D hD => (hG.2.2.1 D hD).1
  have hsep := hG.1.2.2
  clear hG
  induction G with
  | nil => simp [GroupEdge_centers]
  | cons D G ih =>
    rw [GroupEdge_centers, List.flatMap_cons, List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.pairwise_map]
      apply List.pairwise_lt_range.imp
      intro i j hij
      have hij' : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
      dsimp [Sec4_edgeCenter]
      nlinarith [mul_le_mul_of_nonneg_right hij' hρ.le]
    · exact ih (fun E hE => hodd E (List.mem_cons_of_mem _ hE)) (List.pairwise_cons.1 hsep).2
    · intro c hc d hd
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hc
      obtain ⟨E, hE, j, hj, rfl⟩ := GroupEdge_mem_centers.1 hd
      have hD := (Sec4_edgeCenter_bounds (k := k) (t := t) (List.mem_range.1 hi)
        (hodd D List.mem_cons_self)).2
      have hE' := (Sec4_edgeCenter_bounds (k := k) (t := t) hj
        (hodd E (List.mem_cons_of_mem _ hE))).1
      exact hD.trans_lt ((List.pairwise_cons.1 hsep).1 E hE |>.trans_le hE')

/-- The starting pattern near a cell boundary alternates with the boundary index. -/
theorem GroupEdge_checker_strip {H ρ x : ℝ} (hρ : 0 < ρ) {j : ℕ} {z : TwoTorus}
    (hlo : x + (j : ℝ) * ρ - ρ / 4 ≤ rep z.1)
    (hhi : rep z.1 ≤ x + (j : ℝ) * ρ + ρ / 4) :
    z ∈ checker H ρ x ↔ (z ∈ stripes H ↔ Even j) := by
  have e : ⌊(rep z.1 - x) / ρ + 1 / 2⌋ = (j : ℤ) := by
    apply Int.floor_eq_iff.2
    push_cast
    have h0 : (j : ℝ) - 1 / 4 ≤ (rep z.1 - x) / ρ :=
      (le_div_iff₀ hρ).2 (by nlinarith)
    have h1 : (rep z.1 - x) / ρ ≤ (j : ℝ) + 1 / 4 :=
      (div_le_iff₀ hρ).2 (by nlinarith)
    constructor <;> linarith
  rw [checker, mem_setOf_eq, e, Int.even_add, mem_stripes_iff]
  have ej : Even (j : ℤ) ↔ Even j := by
    rw [even_iff_two_dvd, even_iff_two_dvd]
    exact Int.natCast_dvd_natCast
  rw [ej]

theorem GroupEdge_oddFinished (k t : ℕ) (D : Segment) (i : ℕ) :
    Sec4_edgeFinished k t D (2 * i + 1) = finishedColumn k t D i := by
  have hb : dHalf (Par.w k t) D.n D.b (2 * i + 1) = D.b i := by
    unfold dHalf
    rw [if_neg (by omega), if_neg (by omega), show (2 * i + 1 - 1) / 2 = i by omega]
  unfold Sec4_edgeFinished finishedColumn
  dsimp only
  rw [hb]
  push_cast
  congr 1 <;> ring

end TwoThirds
