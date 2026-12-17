import TwoThirds.Sec4_TrimOrder
import TwoThirds.Sec4_TrimState
import TwoThirds.Sec4_FinishCell

noncomputable section

open Set

namespace TwoThirds

open Superexponential (TwoTorus)

structure Sec4_TrimProgram (C : ℝ) (k J t : ℕ) (S : Input) (flip : Bool)
    (done : List (Segment × ℕ)) (tasks : List Sec4_TrimTask)
    (R : ℕ → Input → Set TwoTorus → List Move) (X : Set TwoTorus) (ss : List RStep) : Prop where
  child : ∀ u T, RStep.call u T ∈ ss → u = t + Par.Q k ∧ IsInput k u T ∧
    Sec4_Aligned k u T ∧ T.length = 1 ∧ (∀ D ∈ T, ∀ j < D.n, D.b j = 0) ∧
    Par.e k t ≤ activeWidth k u T
  width : (ss.map (RStep.width k)).sum = (tasks.map (Sec4_TrimTask.width k t)).sum
  own : (ss.map Sec4_stepCost).sum ≤ C * (Par.Lambda k : ℝ) ^ 2 * Par.rho k t * tasks.length
  valid : ∀ μ ∈ runR R ss X, μ.Valid
  callsAgree : Sec4_callsAgree k J R ss X
  exterior : Sec4_Exterior (spanLeft S) (spanRight k t S)
    (Par.V k * (tasks.map (Sec4_TrimTask.width k t)).sum / 2) (runR R ss X)
  state : Sec4_TrimState k J t S flip (tasks.reverse.map Sec4_TrimTask.cell ++ done)
    (compose (runR R ss X) '' X)

theorem Sec4_runTrim (h22a : lemma_2_2_a_statement) :
    ∃ C > (0 : ℝ), ∀ {k J t : ℕ} {S : Input} {X : Set TwoTorus}
      {R : ℕ → Input → Set TwoTorus → List Move},
      2 ≤ k → t < J → IsInput k t S → Sec4_Aligned k t S → Agrees k J t S X →
      Sec4_IsRefineAl k J (t + Par.Q k) (R (t + Par.Q k)) →
        ∃ flip ss, Sec4_TrimProgram C k J t S flip [] (Sec4_trimTasks k t S) R X ss := by
  obtain ⟨C, hC, hfinish⟩ := Sec4_finishRetiredCell h22a
  refine ⟨C, hC, ?_⟩
  intro k J t S X R hk ht hS hSa hX hR
  have ht' : t ≤ J + Par.Q k := by omega
  have run (tasks : List Sec4_TrimTask) (flip : Bool)
      (hm : ∀ p ∈ tasks, p.segment ∈ S ∧ p.index < p.segment.n)
      (hn : (tasks.map Sec4_TrimTask.cell).Nodup) (done : List (Segment × ℕ)) (Y : Set TwoTorus)
      (hd : ∀ p ∈ tasks, p.cell ∉ done) (hY : Sec4_TrimState k J t S flip done Y) :
      ∃ ss, Sec4_TrimProgram C k J t S flip done tasks R Y ss := by
    induction tasks generalizing done Y with
    | nil =>
      refine ⟨[], ?_, rfl, ?_, ?_, trivial, ?_, ?_⟩
      · simp
      · simp
      · simp [runR]
      · simp [Sec4_Exterior, runR, compose_nil, down]
      · simpa [runR, compose_nil] using hY
    | cons p tasks ih =>
      let D := p.segment
      let j := p.index
      let x := Sec4_cellLeft k t D j
      obtain ⟨hD, hj⟩ := hm p List.mem_cons_self
      obtain ⟨_, hxD, hDr, hb⟩ := hS.2.1 D hD
      obtain ⟨hx, hr⟩ := Sec4_cellLeft_bounds hxD hDr hj
      have hxgrid : Sec4_Mul (Par.rho k t) x :=
        (show Sec4_Mul (Par.rho k t) D.left from hSa D hD).add ⟨j, by push_cast; rfl⟩
      obtain ⟨hbgrid, hb0, hb1⟩ := hb j hj
      obtain ⟨hL, hR', hF⟩ := hY.cells D hD j hj (hd p List.mem_cons_self)
      obtain ⟨sp, _, hpch, hpC, hpW, hp⟩ :=
        hfinish (k := k) (J := J) (t := t) hk ht hx hr hxgrid hbgrid hb0 hb1 hL hR' hF
      obtain ⟨hpA, hpV, hpF, hpE⟩ := hp R hR
      let Y' := compose (runR R sp Y) '' Y
      have hY' : Sec4_TrimState k J t S flip (p.cell :: done) Y' :=
        Sec4_trimState_step ht' hS hD hj hY hpV hpE hpF
      obtain ⟨hpN, hn⟩ := List.nodup_cons.mp hn
      have hd' (q : Sec4_TrimTask) (hq : q ∈ tasks) : q.cell ∉ p.cell :: done := by
        intro hh
        rcases List.mem_cons.mp hh with h | h
        · exact hpN (h ▸ List.mem_map_of_mem (f := Sec4_TrimTask.cell) hq)
        · exact hd q (List.mem_cons_of_mem _ hq) h
      obtain ⟨ss, hs⟩ := ih (fun q hq => hm q (List.mem_cons_of_mem _ hq)) hn (p.cell :: done) Y' hd' hY'
      have he := hpE.enlarge
        ((Sec4_spanLeft_le hS hD).trans (Sec4_cell_inside k t D hj).1)
        ((Sec4_cell_inside k t D hj).2.trans (Sec4_right_le_spanRight hS hD))
      have hRun : runR R (sp ++ ss) Y = runR R sp Y ++ runR R ss Y' := Sec4_runR_append _ _ _ _
      refine ⟨sp ++ ss, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro u T hu
        exact (List.mem_append.mp hu).elim (hpch u T) (hs.child u T)
      · simp only [List.map_append, List.sum_append, hpW, hs.width, List.map_cons, List.sum_cons]
        rfl
      · simp only [List.map_append, List.sum_append, List.length_cons, Nat.cast_add, Nat.cast_one]
        nlinarith only [hpC, hs.own]
      · rw [hRun]
        intro μ hμ
        exact (List.mem_append.mp hμ).elim (hpV μ) (hs.valid μ)
      · exact (Sec4_callsAgree_append _ _ _ _ _ _).2 ⟨hpA, hs.callsAgree⟩
      · rw [hRun]
        convert he.append hs.exterior using 2
        simp only [List.map_cons, List.sum_cons, Sec4_TrimTask.width]
        ring
      · rw [hRun, Sec4_compose_append_image, List.reverse_cons, List.map_append, List.map_cons,
          List.map_nil, List.append_assoc, List.singleton_append]
        exact hs.state
  obtain ⟨flip, hinit⟩ := Sec4_trimState_init hS hX
  obtain ⟨ss, hs⟩ := run (Sec4_trimTasks k t S) flip (fun _ => Sec4_trimTasks_mem)
    (Sec4_trimTasks_cells_nodup hS) [] X (by simp) hinit
  exact ⟨flip, ss, hs⟩

end TwoThirds
