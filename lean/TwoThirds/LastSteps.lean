import TwoThirds.LastCells

/-!
# Last steps and the unrestricted existence of refinement sequences

In Section 3.2 the ordinary material is divided into strips of width w. We
batch consecutive strips of a common color into one call of Lemma 2.3.
The normalizing shifts are chosen for the original color. The exterior
displacements are accumulated and performed at the end, on the entire
right complement of the span. The effect required by (a) and (b) is the
same. This also gives existence for unaligned inputs at earlier indices,
where this direct construction has no uniform leaf cost estimate.
-/

noncomputable section
open Set MeasureTheory
namespace TwoThirds
open Superexponential (TwoTorus stripes column)

namespace Last

variable {k J t : ℕ} {D : Segment} {X : Set TwoTorus}

theorem segment (ht : t ≤ J + Par.Q k) (g : Good k t D) (h : Colors k t D X)
    (hf : ∀ j < D.n, AgreeOn X (Par.F k J) (finishedColumn k t D j)) :
    Done X (Par.F k J) D.left (D.right k t)
      (rate k J t * ∑ j ∈ Finset.range D.n, (Par.rho k t - 2 * D.b j)) := by
  suffices ∀ m ≤ D.n, Done X (Par.F k J) D.left (D.left + m * Par.rho k t)
      (rate k J t * ∑ j ∈ Finset.range m, (Par.rho k t - 2 * D.b j)) from this D.n le_rfl
  intro m
  induction m with
  | zero =>
    intro _
    simp only [Nat.cast_zero, zero_mul, add_zero, Finset.range_zero, Finset.sum_empty, mul_zero]
    exact Done.id (measure_mono_null inter_subset_right (volume_column_of_le le_rfl))
  | succ m ih =>
    intro hm
    rw [Finset.sum_range_succ, mul_add, Nat.cast_succ]
    have hp := Cost_rho_pos k t
    exact Done.join g.2.1 (le_add_of_nonneg_right (by positivity)) (by linarith)
      (by simpa using cell_bound g hm) (ih (by omega)) (cell ht g h hm (hf _ hm))

theorem seg_pos (_g : Good k t D) : D.left ≤ D.right k t := by
  have := Cost_rho_pos k t
  exact le_add_of_nonneg_right (by positivity)

theorem span (ht : t ≤ J + Par.Q k) {S : Input} (hS : IsInput k t S)
    (hX : Agrees k J t S X) :
    0 ≤ spanLeft S ∧ spanLeft S ≤ spanRight k t S ∧ spanRight k t S ≤ 1 ∧
    Done X (Par.F k J) (spanLeft S) (spanRight k t S) (rate k J t * activeWidth k t S) := by
  induction S with
  | nil => exact absurd rfl hS.1
  | cons D S ih =>
    have g : Good k t D := hS.2.1 D List.mem_cons_self
    have h : Colors k t D X := hX.2.2.imp (fun p => p D List.mem_cons_self)
      (fun p => p D List.mem_cons_self)
    have hd := segment ht g h (hX.1 D List.mem_cons_self)
    cases S with
    | nil =>
      refine ⟨g.2.1, ?_, ?_, ?_⟩
      · simpa [spanLeft,spanRight] using seg_pos g
      · simpa [spanRight] using g.2.2.1
      · simpa [spanLeft,spanRight,activeWidth] using hd
    | cons E T =>
      obtain ⟨hs,htail⟩ := List.pairwise_cons.mp hS.2.2
      have hs' : IsInput k t (E :: T) :=
        ⟨List.cons_ne_nil _ _, fun d hd => hS.2.1 d (List.mem_cons_of_mem D hd), htail⟩
      have hx' : Agrees k J t (E :: T) X := by
        refine ⟨fun d hd => hX.1 d (List.mem_cons_of_mem D hd), fun p hp => hX.2.1 p ?_,
          hX.2.2.imp (fun f d hd => f d (List.mem_cons_of_mem D hd))
            (fun f d hd => f d (List.mem_cons_of_mem D hd))⟩
        exact List.mem_cons_of_mem (D,E) hp
      obtain ⟨_,he,he',htl⟩ := ih hs' hx'
      have hgap : Done X (Par.F k J) (D.right k t) E.left 0 :=
        Done.id (hX.2.1 (D,E) List.mem_cons_self)
      have hde := (hs E List.mem_cons_self).le
      change E.left ≤ spanRight k t (E :: T) at he
      have hleft := Done.join g.2.1 (seg_pos g) hde (he.trans he') hd hgap
      have hall := Done.join g.2.1 ((seg_pos g).trans hde) he he' hleft htl
      have er : spanRight k t (D :: E :: T) = spanRight k t (E :: T) := by
        simp [spanRight]
      rw [er]
      refine ⟨g.2.1, ((seg_pos g).trans hde).trans he, he', ?_⟩
      simpa only [activeWidth,List.map_cons,List.sum_cons,mul_add,add_zero,spanLeft,List.headD_cons]
        using hall

theorem nonneg {S : Input} (hS : IsInput k t S) : 0 ≤ activeWidth k t S := by
  apply List.sum_nonneg
  intro a ha
  obtain ⟨D,hD,rfl⟩ := List.mem_map.mp ha
  apply Finset.sum_nonneg
  intro i hi
  linarith [Cost_rho_pos k t, ((hS.2.1 D hD).2.2.2 i (Finset.mem_range.mp hi)).2.2]

theorem complete {S : Input} (ht : t ≤ J + Par.Q k) (hS : IsInput k t S)
    (hX : Agrees k J t S X) :
    ∃ ms : List Move, (∀ μ ∈ ms, μ.Valid) ∧ PropA k J t S X ms ∧ PropB k t S ms ∧
      totalCost ms ≤ (rate k J t + Par.V k) * activeWidth k t S := by
  obtain ⟨ha,hab,hb,ms,hv,hc,hf,hm⟩ := span ht hS hX
  let d := Par.V k * activeWidth k t S / 2
  let μ := Move.shift (spanRight k t S) 1 d
  have hμ : μ.Valid := ⟨hb, by linarith⟩
  have v : ∀ ν ∈ [μ], ν.Valid := by simpa using hμ
  have fix : ∀ z ∉ column (spanRight k t S) 1, compose [μ] z = z := by
    intro z hz
    simp only [μ,compose_cons,compose_nil,Move.map,if_neg hz]
  refine ⟨ms ++ [μ], fun ν hν => (List.mem_append.mp hν).elim (hv ν) (v ν), ?_, ⟨?_,?_⟩, ?_⟩
  · unfold PropA
    rw [image_append]
    exact agree_trans (exterior v fix (ha.trans hab) le_rfl ha hb (.inl le_rfl)) hm
  · intro z hz hz'
    rw [compose_append,hf z (outside ha hb (.inl ⟨hz,hz'⟩))]
    exact fix z (outside (ha.trans hab) le_rfl (.inl ⟨hz,hz'.trans_le hab⟩))
  · intro z hz
    rw [compose_append,hf z (outside ha hb (.inr hz)),compose_cons,compose_nil]
    simp only [μ,Move.map,if_pos (inside hz.le (rep_mem z.1).2.le)]
    rfl
  · have hd : 0 ≤ d := div_nonneg (mul_nonneg
      (mul_nonneg (Cost_m_pos k).le (Cost_K_pos k).le) (nonneg hS)) (by norm_num)
    rw [totalCost_append,totalCost_cons,totalCost_nil,add_zero,add_mul]
    apply add_le_add hc
    change 2 * |d| ≤ _
    rw [abs_of_nonneg hd]
    exact le_of_eq (by unfold d; ring)

end Last

theorem refine_direct {k J t : ℕ} (ht : t ≤ J + Par.Q k) {S : Input} (hS : IsInput k t S)
    {X : Set TwoTorus} (hX : Agrees k J t S X) :
    ∃ ms : List Move, (∀ μ ∈ ms, μ.Valid) ∧ PropA k J t S X ms ∧ PropB k t S ms := by
  obtain ⟨ms,hv,ha,hb,_⟩ := Last.complete ht hS hX
  exact ⟨ms,hv,ha,hb⟩

/-- Properties (a) and (b) for every input, including unaligned segments. -/
theorem property_ab : property_ab_statement :=
  ⟨0, fun _ _ _ _ _ ht _ hS _ hX => refine_direct ht hS hX⟩

/-- Leaf cost bound of Section 3.2. -/
theorem last_steps {k J t : ℕ} (hk : 5 ≤ k) (ht : J ≤ t) (ht' : t ≤ J + Par.Q k)
    {S : Input} (hS : IsInput k t S) {X : Set TwoTorus} (hX : Agrees k J t S X) :
    ∃ ms : List Move, (∀ μ ∈ ms, μ.Valid) ∧ PropA k J t S X ms ∧ PropB k t S ms ∧
      totalCost ms ≤ 40 * Par.V k * activeWidth k t S := by
  obtain ⟨ms,hv,ha,hb,hc⟩ := Last.complete ht' hS hX
  refine ⟨ms,hv,ha,hb,hc.trans (mul_le_mul_of_nonneg_right ?_ (Last.nonneg hS))⟩
  have hn : Last.depth k J t ≤ 32 * Par.Lambda k := by
    unfold Last.depth Par.Q Par.Lambda
    omega
  have hn' : (Last.depth k J t : ℝ) ≤ 32 * (Par.Lambda k : ℝ) := by exact_mod_cast hn
  have hV : 32 * Par.m k ≤ Par.V k := by
    rw [Par.V,mul_comm]
    exact mul_le_mul_of_nonneg_left (by rw [Par.K]; linarith [Cost_one_le_m k]) (Cost_m_pos k).le
  unfold Last.rate
  linarith [Cost_Lambda_le_m k hk, Cost_m_pos k]

end TwoThirds
