import TwoThirds.Sec4_ReassemblyCells
import TwoThirds.Sec4_PeriodTransport
import TwoThirds.Sec4_GroupProgram

/-!
# Preparing every reserve in a group

The first reassembly phase finishes each left reserve and prepares each right
reserve. All previously established colors outside that pair are preserved.
-/

noncomputable section

open Set

namespace TwoThirds

open Superexponential (TwoTorus column stripes)

def Sec4_preparedColumns (k t : ℕ) (done : List (Segment × ℕ)) : Set TwoTorus :=
  ⋃ p ∈ done, Sec4_reserveColumns k t p

def Sec4_splitOrdinary (k t : ℕ) (D : Segment) : Set TwoTorus :=
  column D.left (D.right k t) \ ⋃ j < 2 * D.n, Sec4_splitFinished k t D j

def Sec4_recutColor (k t : ℕ) (D : Segment) (flip : Bool) : Set TwoTorus :=
  Sec4_orient flip (checker (Par.H k t / 2) (Par.rho k t / 2) D.left)

theorem Sec4_periodic_reserveColumns (k t : ℕ) (p : Segment × ℕ) :
    Sec4_VerticalPeriodic (Par.H k t) (Sec4_reserveColumns k t p) :=
  (Sec4_periodic_column _ _ _).union (Sec4_periodic_column _ _ _)

private theorem Sec4_periodic_split (k t : ℕ) (p : Segment × ℕ) :
    Sec4_VerticalPeriodic (Par.H k t) (Sec4_splitFinished k t p.1 p.2) :=
  ((Sec4_periodic_column _ _ _).inter (Sec4_periodic_rowsR k t).compl).union
    ((Sec4_periodic_column _ _ _).inter (Sec4_periodic_rowsR k t))

private theorem Sec4_periodic_ordinaryOutside (k t : ℕ) (D : Segment) (L : List (Segment × ℕ)) :
    Sec4_VerticalPeriodic (Par.H k t) (Sec4_splitOrdinary k t D \ Sec4_preparedColumns k t L) :=
  ((Sec4_periodic_column _ _ _).diff
    (.iUnion fun j => .iUnion fun _ => Sec4_periodic_split k t (D, j))).diff
    (.iUnion fun p => .iUnion fun _ => Sec4_periodic_reserveColumns k t p)

structure Sec4_PrepareState (k J t : ℕ) (G : Input) (flip : Bool)
    (done : List (Segment × ℕ)) (X : Set TwoTorus) : Prop where
  gaps : Sec4_finishedGaps k J t G X
  finished : ∀ p ∈ Sec4_recutCells G, AgreeOn X (Par.F k J) (Sec4_splitFinished k t p.1 p.2)
  ordinary : ∀ D ∈ G, AgreeOn X (Sec4_recutColor k t D flip)
    (Sec4_splitOrdinary k t D \ Sec4_preparedColumns k t done)
  prepared : ∀ p ∈ done, AgreeOn X (Par.F k J) (Sec4_leftReserveColumn k t p) ∧
    AgreeOn X (stripes (Par.e k t)) (Sec4_rightReserveColumn k t p)
  waiting : ∀ p ∈ Sec4_recutCells G, p ∉ done →
    let P := Sec4_orient (Sec4_reserveFlip flip p.2) (stripes (Par.H k t / 2))
    AgreeOn X P (Sec4_leftReserveColumn k t p) ∧ AgreeOn X Pᶜ (Sec4_rightReserveColumn k t p)

theorem Sec4_prepareState_init {k J t : ℕ} (hk : 5 ≤ k) {G : Input} (hG : Sec4_GroupInput k t G)
    {flip : Bool} {X : Set TwoTorus} (hX : Sec4_AfterMends k J t G flip X) :
    Sec4_PrepareState k J t G flip [] X := by
  refine ⟨hX.1, ?_, ?_, by simp, ?_⟩
  · intro p hp
    obtain ⟨hD, hj⟩ := Sec4_mem_recutCells.mp hp
    exact (hX.2 p.1 hD).1 p.2 hj
  · exact fun D hD => Edge_agree_mono (hX.2 D hD).2 sdiff_subset
  · intro p hp _
    obtain ⟨hD, hj⟩ := Sec4_mem_recutCells.mp hp
    exact Sec4_reserve_patterns hk hG hX hD hj

theorem Sec4_prepareState_step {k J t : ℕ} (hk : 5 ≤ k) (ht : t ≤ J + Par.Q k)
    {G : Input} (hG : Sec4_GroupInput k t G) {flip : Bool} {done : List (Segment × ℕ)}
    (hdone : ∀ q ∈ done, q ∈ Sec4_recutCells G)
    {p : Segment × ℕ} (hp : p ∈ Sec4_recutCells G) {X : Set TwoTorus}
    (hX : Sec4_PrepareState k J t G flip done X) {ms : List Move}
    (hv : ∀ μ ∈ ms, μ.Valid)
    (he : Sec4_Exterior (Sec4_reserveLeft k t p.1 p.2) (Sec4_reserveRight k t p.1 p.2 + Par.g k t)
      (Par.V k * Par.g k t / 2) ms)
    (hl : AgreeOn (compose ms '' X) (Par.F k J) (Sec4_leftReserveColumn k t p))
    (hr : AgreeOn (compose ms '' X) (stripes (Par.e k t)) (Sec4_rightReserveColumn k t p))
    (ho : AgreeOn (compose ms '' X) {z | up (Par.V k * Par.g k t / 2) z ∈ X}
      ((Sec4_reserveColumns k t p)ᶜ ∩ {z | Sec4_reserveLeft k t p.1 p.2 + Par.g k t < rep z.1})) :
    Sec4_PrepareState k J t G flip (p :: done) (compose ms '' X) := by
  have hf := Sec4_periodic_F ht
  have keep {E P : Set TwoTorus} (hE : E ⊆ (Sec4_reserveColumns k t p)ᶜ)
      (hEP : Sec4_VerticalPeriodic (Par.H k t) E) (hPP : Sec4_VerticalPeriodic (Par.H k t) P)
      (h : AgreeOn X P E) : AgreeOn (compose ms '' X) P E :=
    Sec4_preserve_off_reserve_prep hv hE hEP hPP (Sec4_g_shift_H k t) he ho h
  have others {q : Segment × ℕ} (hq : q ∈ Sec4_recutCells G) (hn : q ≠ p) :
      Sec4_reserveColumns k t q ⊆ (Sec4_reserveColumns k t p)ᶜ :=
    fun _ hz h => (Set.disjoint_left.mp (Sec4_reserves_disjoint hk hG hq hp hn)) hz h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact fun gap hgap => keep (Sec4_reserves_avoid_gap hk hG hp hgap) (Sec4_periodic_column _ _ _)
      hf (hX.gaps gap hgap)
  · exact fun q hq => keep (Sec4_reserves_avoid_split hk hG hp hq) (Sec4_periodic_split k t q)
      hf (hX.finished q hq)
  · intro D hD
    have hmem {q : Segment × ℕ} (hq : q ∈ p :: done) :
        Sec4_reserveColumns k t q ⊆ Sec4_preparedColumns k t (p :: done) := fun z hz =>
      mem_iUnion₂.mpr ⟨q, hq, hz⟩
    have hEA : (Sec4_splitOrdinary k t D \ Sec4_preparedColumns k t (p :: done)) ⊆
        (Sec4_reserveColumns k t p)ᶜ :=
      fun _ hz h => hz.2 (hmem List.mem_cons_self h)
    have hEB : (Sec4_splitOrdinary k t D \ Sec4_preparedColumns k t (p :: done)) ⊆
        (Sec4_splitOrdinary k t D \ Sec4_preparedColumns k t done) := by
      intro z hz
      refine ⟨hz.1, ?_⟩
      rintro h
      obtain ⟨q, hq, hqz⟩ := mem_iUnion₂.mp h
      exact hz.2 (hmem (List.mem_cons_of_mem _ hq) hqz)
    exact keep hEA (Sec4_periodic_ordinaryOutside k t D (p :: done))
      (Sec4_periodic_recutChecker k t D.left flip) (Edge_agree_mono (hX.ordinary D hD) hEB)
  · intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨hl, hr⟩
    by_cases h : q = p
    · subst q
      exact ⟨hl, hr⟩
    have hd := others (hdone q hq) h
    exact ⟨keep (subset_union_left.trans hd) (Sec4_periodic_column _ _ _) hf (hX.prepared q hq).1,
      keep (subset_union_right.trans hd) (Sec4_periodic_column _ _ _) (Sec4_periodic_prepared k t)
        (hX.prepared q hq).2⟩
  · intro q hq hnot
    have hd := others hq fun h => hnot (List.mem_cons.mpr (Or.inl h))
    have he := hX.waiting q hq fun h => hnot (List.mem_cons_of_mem _ h)
    have hc := Sec4_periodic_recutRows k t (Sec4_reserveFlip flip q.2)
    exact ⟨keep (subset_union_left.trans hd) (Sec4_periodic_column _ _ _) hc he.1,
      keep (subset_union_right.trans hd) (Sec4_periodic_column _ _ _) hc.compl he.2⟩

theorem Sec4_FinishPhase.append {k t : ℕ} {G : Input}
    {R : ℕ → Input → Set TwoTorus → List Move} {X : Set TwoTorus}
    {A B c d : ℝ} {a b : List RStep}
    (ha : Sec4_FinishPhase k t G R X A c a)
    (hb : Sec4_FinishPhase k t G R (compose (runR R a X) '' X) B d b) :
    Sec4_FinishPhase k t G R X (A + B) (c + d) (a ++ b) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact fun u S hS => (List.mem_append.mp hS).elim (ha.child u S) (hb.child u S)
  · rw [List.map_append, List.sum_append, ha.width, hb.width]
  · rw [List.map_append, List.sum_append]
    exact add_le_add ha.own hb.own
  · rw [Sec4_runR_append]
    exact fun μ hμ => (List.mem_append.mp hμ).elim (ha.valid μ) (hb.valid μ)
  · rw [Sec4_runR_append]
    convert ha.exterior.append hb.exterior using 1
    ring

theorem Sec4_prepareAll (h21 : lemma_2_1_statement) :
    ∃ C > (0 : ℝ), ∀ {k J t : ℕ} {G : Input} {flip : Bool} {X : Set TwoTorus}
      {R : ℕ → Input → Set TwoTorus → List Move},
      5 ≤ k → t < J → Sec4_GroupInput k t G → Sec4_AfterMends k J t G flip X →
      Sec4_IsRefineAl k J (t + Par.Q k) (R (t + Par.Q k)) →
      ∃ ss, Sec4_FinishPhase k t G R X (Sec4_reservesWidth k t G / 2)
        (C * (Par.Lambda k : ℝ) * Sec4_reserveDistanceSum k t G) ss ∧
        Sec4_callsAgree k J R ss X ∧
        Sec4_PrepareState k J t G flip (Sec4_recutCells G).reverse (compose (runR R ss X) '' X) := by
  obtain ⟨C, hC, hp⟩ := Sec4_finishLeftReserveOn h21
  refine ⟨C, hC, ?_⟩
  intro k J t G flip X R hk ht hG hX hR
  have loop (todo done : List (Segment × ℕ)) (Y : Set TwoTorus)
      (hTodo : ∀ p ∈ todo, p ∈ Sec4_recutCells G) (hDone : ∀ p ∈ done, p ∈ Sec4_recutCells G)
      (hnd : todo.Nodup) (hdisj : List.Disjoint todo done)
      (hY : Sec4_PrepareState k J t G flip done Y) :
      ∃ ss, Sec4_FinishPhase k t G R Y ((todo.map fun _ => Par.g k t).sum)
          (C * (Par.Lambda k : ℝ) * (todo.map fun p => Sec4_reserveDistance k t p.1 p.2).sum) ss ∧
        Sec4_callsAgree k J R ss Y ∧
        Sec4_PrepareState k J t G flip (todo.reverse ++ done) (compose (runR R ss Y) '' Y) := by
    induction todo generalizing done Y with
    | nil =>
      refine ⟨[], ⟨by simp, rfl, by simp, by simp [runR], ?_⟩, trivial, ?_⟩
      · simp [Sec4_Exterior, runR, compose_nil, down]
      · simpa [runR, compose_nil] using hY
    | cons p todo ih =>
      obtain ⟨hhd, hnd⟩ := List.nodup_cons.mp hnd
      have hpG := hTodo p List.mem_cons_self
      obtain ⟨hD, hj⟩ := Sec4_mem_recutCells.mp hpG
      obtain ⟨hl, hr⟩ := hY.waiting p hpG (fun h => hdisj List.mem_cons_self h)
      obtain ⟨a, _, haC, haOwn, haW, ha⟩ := hp hk ht hG hD hj hl hr
      obtain ⟨hac, hav, hae, haF, haP, hao⟩ := ha R hR
      have hstate := Sec4_prepareState_step hk (by omega) hG hDone hpG hY hav hae haF haP hao
      have hdisj' : List.Disjoint todo (p :: done) := by
        intro q hq hq'
        rcases List.mem_cons.mp hq' with rfl | ht'
        · exact hhd hq
        · exact hdisj (List.mem_cons_of_mem _ hq) ht'
      obtain ⟨b, hb, hbc, hs⟩ := ih (p :: done) _ (fun q hq => hTodo q (List.mem_cons_of_mem _ hq))
        (fun q hq => (List.mem_cons.mp hq).elim (· ▸ hpG) (hDone q)) hnd hdisj' hstate
      obtain ⟨hL, hR'⟩ := Sec4_recutLeft_bounds (k := k) (t := t) hj
      have hi := Sec4_reserve_inside hk (Sec4_group_halfWidths hG hD) hj
      have hRight : p.1.left + ((p.2 : ℝ) + 1) * (Par.rho k t / 2) ≤ spanRight k t G := by
        simpa only [Sec4_recutLeft, Nat.cast_add, Nat.cast_one] using
          hR'.trans (Sec4_right_le_spanRight hG.1 hD)
      have haE := hae.enlarge ((Sec4_spanLeft_le hG.1 hD).trans (hL.trans hi.1.le))
        (hi.2.le.trans hRight)
      have hfa : Sec4_FinishPhase k t G R Y (Par.g k t)
          (C * (Par.Lambda k : ℝ) * Sec4_reserveDistance k t p.1 p.2) a :=
        ⟨fun u T h => let hc := haC u T h; ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.2⟩,
          haW, haOwn, hav, haE⟩
      refine ⟨a ++ b, ?_, (Sec4_callsAgree_append _ _ _ _ _ _).2 ⟨hac, hbc⟩, ?_⟩
      · have hs := hfa.append hb
        rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, mul_add]
        exact hs
      · rwa [Sec4_runR_append, Sec4_compose_append_image, List.reverse_cons, List.append_assoc,
          List.singleton_append]
  obtain ⟨ss, hss, ha, hs⟩ := loop (Sec4_recutCells G) [] X (fun _ h => h) (by simp)
    (Sec4_recutCells_nodup hG.1) (by simp [List.Disjoint]) (Sec4_prepareState_init hk hG hX)
  rw [Sec4_recutCells_width, Sec4_recutCells_distance] at hss
  exact ⟨ss, hss, ha, by simpa using hs⟩

end TwoThirds
