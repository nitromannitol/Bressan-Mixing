import TwoThirds.GroupEdgeGeometry
import TwoThirds.GroupMendRead

/-!
Away from the new finished columns the output of an edge program is read at a
vertical translate of the input. Each passed center adds one shift of (3H/2).
The reading rule composes without measurability assumptions on the initial set.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Classical

namespace TwoThirds

open Superexponential (TwoTorus column stripes)

def GroupEdge_cross (ρ c x : ℝ) : ℕ :=
  (if c < x then 1 else 0) + (if c + ρ < x then 1 else 0)

def GroupEdge_count (ρ : ℝ) (cs : List ℝ) (x : ℝ) : ℕ :=
  (cs.map fun c => GroupEdge_cross ρ c x).sum

/-- Geometry of the two finished columns in the single-pair reading rule. -/
def GroupEdge_pairColumns (ρ w c : ℝ) : Set TwoTorus :=
  column (c - 3 * w / 2) (c + 3 * w / 2) ∪
    column (c + ρ - 3 * w / 2) (c + ρ + 3 * w / 2)

/-- Input read after all edge pairs in the given list. -/
def GroupEdge_read (ρ w H : ℝ) (cs : List ℝ) (F X : Set TwoTorus) : Set TwoTorus :=
  {z | if ∃ c ∈ cs, z ∈ GroupEdge_pairColumns ρ w c then z ∈ F
    else up ((GroupEdge_count ρ cs (rep z.1) : ℝ) * (3 * H / 2)) z ∈ X}

theorem GroupEdge_up_up (a b : ℝ) (z : TwoTorus) : up a (up b z) = up (a + b) z := by
  change (z.1, z.2 + (b : UnitAddCircle) + (a : UnitAddCircle)) =
    (z.1, z.2 + ((a + b : ℝ) : UnitAddCircle))
  rw [AddCircle.coe_add]
  exact Prod.ext rfl (by abel_nf)

theorem GroupEdge_up_mp (s : ℝ) : MeasurePreserving (up s) volume volume :=
  (MeasurePreserving.id volume).prod (measurePreserving_add_right volume (s : UnitAddCircle))

theorem GroupEdge_read_nil (ρ w H : ℝ) (F X : Set TwoTorus) : GroupEdge_read ρ w H [] F X = X := by
  ext z
  simp [GroupEdge_read, GroupEdge_count, up]

theorem GroupEdge_read_AE {ρ w H : ℝ} {cs : List ℝ} {F X Y : Set TwoTorus}
    (h : ∀ᵐ z, z ∈ X ↔ z ∈ Y) :
    ∀ᵐ z, z ∈ GroupEdge_read ρ w H cs F X ↔ z ∈ GroupEdge_read ρ w H cs F Y := by
  have he : ∀ᵐ z : TwoTorus, ∀ j : ℕ,
      (up ((j : ℝ) * (3 * H / 2)) z ∈ X ↔ up ((j : ℝ) * (3 * H / 2)) z ∈ Y) :=
    ae_all_iff.2 fun j => (GroupEdge_up_mp _).quasiMeasurePreserving.ae h
  filter_upwards [he] with z hz
  simp only [GroupEdge_read, mem_setOf_eq]
  split_ifs
  · rfl
  · exact hz _

theorem GroupEdge_read_cons (ρ w H c : ℝ) (cs : List ℝ) (F X : Set TwoTorus)
    (hF : ∀ (j : ℕ) (z : TwoTorus), up ((j : ℝ) * (3 * H / 2)) z ∈ F ↔ z ∈ F) :
    GroupEdge_read ρ w H cs F (GroupEdge_read ρ w H [c] F X) =
      GroupEdge_read ρ w H (c :: cs) F X := by
  ext z
  let j := GroupEdge_count ρ cs (rep z.1)
  let i := GroupEdge_cross ρ c (rep z.1)
  let p := up ((j : ℝ) * (3 * H / 2)) z
  have hpair : p ∈ GroupEdge_pairColumns ρ w c ↔ z ∈ GroupEdge_pairColumns ρ w c := Iff.rfl
  have hcount : GroupEdge_count ρ (c :: cs) (rep z.1) = i + j := rfl
  have hc : GroupEdge_count ρ [c] (rep p.1) = i := by simp [GroupEdge_count, p, up, i]
  simp only [GroupEdge_read, mem_setOf_eq, List.mem_cons, List.not_mem_nil, or_false]
  have ex (z : TwoTorus) :
      (∃ d, (d = c ∨ d ∈ cs) ∧ z ∈ GroupEdge_pairColumns ρ w d) ↔
        z ∈ GroupEdge_pairColumns ρ w c ∨ ∃ d ∈ cs, z ∈ GroupEdge_pairColumns ρ w d := by
    constructor
    · rintro ⟨d, rfl | hd, hz⟩
      · exact Or.inl hz
      · exact Or.inr ⟨d, hd, hz⟩
    · rintro (hz | ⟨d, hd, hz⟩)
      · exact ⟨c, Or.inl rfl, hz⟩
      · exact ⟨d, Or.inr hd, hz⟩
  have es (q : TwoTorus) : (∃ d, d = c ∧ q ∈ GroupEdge_pairColumns ρ w d) ↔
      q ∈ GroupEdge_pairColumns ρ w c := by simp
  rw [ex, hcount]
  by_cases ht : ∃ d ∈ cs, z ∈ GroupEdge_pairColumns ρ w d
  · simp [ht]
  · simp only [ht, if_false, or_false]
    change (if ∃ d, d = c ∧ p ∈ GroupEdge_pairColumns ρ w d then p ∈ F
      else up ((GroupEdge_count ρ [c] (rep p.1) : ℝ) * (3 * H / 2)) p ∈ X) ↔
      if z ∈ GroupEdge_pairColumns ρ w c then z ∈ F
      else up (((i + j : ℕ) : ℝ) * (3 * H / 2)) z ∈ X
    rw [es, hpair, hc]
    split_ifs
    · exact hF j z
    · dsimp [p]
      rw [GroupEdge_up_up]
      push_cast
      rw [add_mul]

theorem GroupEdge_F_period {k J t : ℕ} (ht : t < J) (j : ℕ) (z : TwoTorus) :
    up ((j : ℝ) * (3 * Par.H k t / 2)) z ∈ Par.F k J ↔ z ∈ Par.F k J := by
  have ht' : t ≤ J + Par.Q k := by omega
  obtain ⟨n, hn⟩ := Sec4_tau_H (k := k) ht'
  have e : (j : ℝ) * (3 * Par.H k t / 2) = (↑((j : ℤ) * 3 * n) : ℝ) * Par.tau k J := by
    push_cast
    linear_combination ((j : ℝ) * 3) * hn
  rw [e]
  unfold Par.F
  apply Edge_up_stripes (M := 2 ^ (J + 33 * k + 744))
  rw [Sec4_tau_pow, Nat.cast_pow, Nat.cast_ofNat]
  field_simp

theorem GroupEdge_read_pair {ρ w H c : ℝ} {X F Y : Set TwoTorus}
    (hw : 0 < w) (hsep : 3 * w < ρ)
    (hF : AgreeOn Y F (GroupEdge_pairColumns ρ w c))
    (hY : AgreeOn Y (edgeTarget c (c + ρ) w H X) (GroupEdge_pairColumns ρ w c)ᶜ) :
    ∀ᵐ z, z ∈ Y ↔ z ∈ GroupEdge_read ρ w H [c] F X := by
  filter_upwards [GroupMend_agree_ae hF, GroupMend_agree_ae hY] with z hf hy
  by_cases hz : z ∈ GroupEdge_pairColumns ρ w c
  · simpa [GroupEdge_read, hz] using hf hz
  · have h₀ : ¬(c - 3 * w / 2 ≤ rep z.1 ∧ rep z.1 ≤ c + 3 * w / 2) :=
      fun h => hz (Or.inl ⟨rep z.1, h, coe_rep _⟩)
    have h₁ : ¬(c + ρ - 3 * w / 2 ≤ rep z.1 ∧ rep z.1 ≤ c + ρ + 3 * w / 2) :=
      fun h => hz (Or.inr ⟨rep z.1, h, coe_rep _⟩)
    refine (hy hz).trans ?_
    simp only [GroupEdge_read, mem_setOf_eq, List.mem_singleton, exists_eq_left, hz, if_false,
      GroupEdge_count, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    by_cases h0 : rep z.1 < c - 3 * w / 2
    · have hnc : ¬c < rep z.1 := by linarith
      have hnd : ¬c + ρ < rep z.1 := by linarith
      have hna : ¬c + 3 * w / 2 < rep z.1 := by linarith
      have hnb : ¬c + ρ + 3 * w / 2 < rep z.1 := by linarith
      simp [edgeTarget, GroupEdge_cross, h0, hnc, hnd, hna, hnb, up]
    · have ha : c + 3 * w / 2 < rep z.1 := by
        by_contra! ha
        exact h₀ ⟨le_of_not_gt h0, ha⟩
      have hc : c < rep z.1 := by linarith
      by_cases h1 : rep z.1 < c + ρ - 3 * w / 2
      · have hnd : ¬c + ρ < rep z.1 := by linarith
        have hnb : ¬c + ρ + 3 * w / 2 < rep z.1 := by linarith
        simp [edgeTarget, GroupEdge_cross, h0, h1, hc, hnd, ha, hnb]
      · have hb : c + ρ + 3 * w / 2 < rep z.1 := by
          by_contra! hb
          exact h₁ ⟨le_of_not_gt h1, hb⟩
        have hd : c + ρ < rep z.1 := by linarith
        simp [edgeTarget, GroupEdge_cross, h0, h1, hc, hd, hb,
          show (2 : ℝ) * (3 * H / 2) = 3 * H by ring]

end TwoThirds
