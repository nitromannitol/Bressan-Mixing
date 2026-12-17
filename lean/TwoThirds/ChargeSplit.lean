import TwoThirds.ChargeReassembly

/-! ## Splitting the remaining input at gaps of width at least H -/

noncomputable section
namespace TwoThirds

def ChargeRate (k t : ℕ) : ℝ :=
  Par.rho k t / Par.m k + Par.w k t * (Par.Lambda k : ℝ) ^ 3 + ChargeNew k t +
    1000001 * (Par.Lambda k : ℝ) ^ 2 * (3 * Par.w k t + 4 * Par.g k t)

def ChargeRetain (k t : ℕ) (G : Input) : ℝ :=
  ChargePotential k (t + 1) (Sec4_nextGroup k t G) + ChargeGroup k t G +
    1000001 * (Par.Lambda k : ℝ) ^ 2 * ChargeBirth k t G

def ChargeKept (k t : ℕ) (T : Input) : ℝ :=
  ChargeColumns k t T + 55 * (Par.Lambda k : ℝ) ^ 2 * Par.rho k t * T.length +
    3 * Par.H k t + 4 * ChargeGaps k t T + ChargeRate k t * ChargeCells T

theorem ChargeGaps.width_nonneg {k t : ℕ} {G : Input} (h : IsInput k t G) :
    0 ≤ Sec4_groupGapWidth k t G := by
  have chain := h.2.2.isChain
  clear h
  induction G with
  | nil => simp [Sec4_groupGapWidth]
  | cons D G ih =>
    cases G with
    | nil => simp [Sec4_groupGapWidth]
    | cons E G =>
      obtain ⟨h1, h2⟩ := List.isChain_cons_cons.mp chain
      have eg : Sec4_groupGapWidth k t (D :: E :: G) =
          E.left - D.right k t + Sec4_groupGapWidth k t (E :: G) := by simp [Sec4_groupGapWidth]
      rw [eg]
      exact add_nonneg (sub_nonneg.mpr h1.le) (ih h2)

theorem ChargeRetain.le {k t : ℕ} {G : Input} (h : Sec4_GroupInput k t G) :
    ChargeRetain k t G ≤ ChargeKept k t G := by
  have hcol := ChargeColumns.recut h.1
  have hgap := ChargeGaps.recut k t G h.2.2.2
  have hnn := ChargeGaps.width_nonneg h.1
  have hen : 1 ≤ (Par.Lambda k : ℝ) ^ 2 := one_le_pow₀ (Cost_one_le_Lambda k)
  have hr : 0 ≤ Par.rho k t * G.length :=
    mul_nonneg (Sec4_rho_pos k t).le (Nat.cast_nonneg _)
  have hl := le_mul_of_one_le_left hr hen
  unfold ChargeRetain ChargePotential ChargeKept ChargeRate ChargeBirth ChargeGroup
  rw [Sec4_rho_succ, Sec4_H_succ, show (Sec4_nextGroup k t G).length = G.length by simp [Sec4_nextGroup]]
  linarith only [hcol, hgap, hnn, hl, hr]

theorem ChargeGaps.large {k t : ℕ} (hk : 1 ≤ k) (G T : Input) (hG : G ≠ []) (hT : T ≠ [])
    (hsep : Par.H k t ≤ (T.head hT).left - (G.getLast hG).right k t) :
    ChargeGaps k t G + Par.H k t + ChargeGaps k t T ≤ ChargeGaps k t (G ++ T) := by
  have hc : ∀ x, Par.H k t ≤ x → Par.H k t ≤ ChargeCap (Par.H k) k t x := by
    intro x hx
    have h0 := (Sec4_H_pos k t).le.trans hx
    have e := Finset.single_le_sum (f := fun i => min x (Par.H k (t + i)))
      (s := Finset.range k) (fun i _ => le_min h0 (Sec4_H_pos k _).le)
      (Finset.mem_range.mpr (show 0 < k from hk))
    simpa [ChargeCap, min_eq_right hx] using e
  induction G with
  | nil => contradiction
  | cons D G ih =>
    cases G with
    | nil =>
      cases T with
      | nil => contradiction
      | cons E T =>
        rw [List.cons_append, List.nil_append, ChargeGaps.cons]
        have h : ChargeGaps k t [D] = 0 := by simp [ChargeGaps]
        rw [h, zero_add]
        exact add_le_add (hc _ hsep) le_rfl
    | cons E G =>
      have h' := ih (by simp) (by simpa using hsep)
      rw [List.cons_append, List.cons_append, ChargeGaps.cons, ChargeGaps.cons]
      change ChargeGaps k t (E :: G) + Par.H k t + ChargeGaps k t T ≤
        ChargeGaps k t (E :: (G ++ T)) at h'
      linarith only [h']

theorem ChargeKept.append {k t : ℕ} (hk : 1 ≤ k) (G T : Input) (hG : G ≠ []) (hT : T ≠ [])
    (hsep : Par.H k t ≤ (T.head hT).left - (G.getLast hG).right k t) :
    ChargeKept k t G + ChargeKept k t T ≤ ChargeKept k t (G ++ T) := by
  have e := ChargeGaps.large hk G T hG hT hsep
  simp only [ChargeKept, ChargeColumns, ChargeCells, List.map_append, List.sum_append,
    List.length_append, Nat.cast_add]
  linarith only [e, Sec4_H_pos k t]

theorem ChargeKept.groups {k t : ℕ} (hk : 1 ≤ k) (T : Input)
    (h : ∀ G ∈ Sec4_groups k t T, Sec4_GroupInput k t G) :
    ((Sec4_groups k t T).map (ChargeRetain k t)).sum ≤ ChargeKept k t T := by
  have chain := List.isChain_getLast_head_splitBy
    (fun D E : Segment => decide (E.left - D.right k t < Par.H k t)) T
  change (Sec4_groups k t T).IsChain _ at chain
  conv_rhs => rw [← Sec4_groups_flatten k t T]
  generalize Sec4_groups k t T = L at *
  induction L with
  | nil =>
    simp [ChargeKept, ChargeColumns, ChargeCells, ChargeGaps]
    have := Sec4_H_pos k t
    positivity
  | cons G L ih =>
    have hG := h G List.mem_cons_self
    cases L with
    | nil => simpa using ChargeRetain.le hG
    | cons T L =>
      obtain ⟨⟨h₀, h₁, hs⟩, hc⟩ := List.isChain_cons_cons.mp chain
      have hs' : Par.H k t ≤ (T.head h₁).left - (G.getLast h₀).right k t := by simpa using hs
      have hT : T ++ L.flatten ≠ [] := by simp [h₁]
      have hhead : (T ++ L.flatten).head hT = T.head h₁ := by
        cases T with
        | nil => contradiction
        | cons => rfl
      rw [List.map_cons, List.sum_cons, List.flatten_cons]
      exact (add_le_add (ChargeRetain.le hG)
        (ih (fun U hU => h U (List.mem_cons_of_mem _ hU)) hc)).trans
          (ChargeKept.append hk G (T ++ L.flatten) h₀ hT (by rw [hhead]; exact hs'))

end TwoThirds
