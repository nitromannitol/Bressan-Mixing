import TwoThirds.GroupEdgeCount
import TwoThirds.GroupEdgeReady

/-! Reading the scheduled edge program on finished columns, gaps and the new checkerboard. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Classical

namespace TwoThirds

open Superexponential (TwoTorus column)

theorem GroupEdge_evenFinished {k t : ℕ} {D : Segment} (hD : Odd D.n) {i : ℕ}
    (hi : i < D.n / 2) :
    let c := Sec4_edgeCenter k t D i
    let ρ := Par.rho k t
    let d := 3 * Par.w k t / 2
    Sec4_edgeFinished k t D (4 * i + 2) = column (c - d) (c + d) ∧
      Sec4_edgeFinished k t D (4 * i + 4) = column (c + ρ - d) (c + ρ + d) := by
  obtain ⟨m, hm⟩ := hD
  have h0 : dHalf (Par.w k t) D.n D.b (4 * i + 2) = 3 * Par.w k t / 2 := by
    unfold dHalf
    rw [if_neg (by omega), if_pos (by omega)]
  have h1 : dHalf (Par.w k t) D.n D.b (4 * i + 4) = 3 * Par.w k t / 2 := by
    unfold dHalf
    rw [if_neg (by omega), if_pos (by omega)]
  constructor
  · simp only [Sec4_edgeFinished, h0, Sec4_edgeCenter]
    push_cast
    congr 1 <;> ring
  · simp only [Sec4_edgeFinished, h1, Sec4_edgeCenter]
    push_cast
    congr 1 <;> ring

theorem GroupEdge_pair_in_segment {k t : ℕ} {G : Input} (hG : Sec4_GroupInput k t G)
    {D : Segment} (hD : D ∈ G) {i : ℕ} (hi : i < D.n / 2) {z : TwoTorus}
    (hz0 : 0 < rep z.1)
    (hz : z ∈ GroupEdge_pairColumns (Par.rho k t) (Par.w k t) (Sec4_edgeCenter k t D i)) :
    z ∈ GroupMend_band D.left (D.right k t) := by
  let c := Sec4_edgeCenter k t D i
  let ρ := Par.rho k t
  let w := Par.w k t
  have hw : 0 < w := Sec4_w_pos k t
  have hρ : 0 < ρ := Sec4_rho_pos k t
  have hd : 3 * w / 2 < ρ / 4 := GroupEdge_halfWidth_lt k t
  obtain ⟨_, hl, hr, _⟩ := hG.1.2.1 D hD
  obtain ⟨hL, hR⟩ := Sec4_edgeCenter_bounds (k := k) (t := t) hi (hG.2.2.1 D hD).1
  change D.left ≤ c - ρ / 4 at hL
  change c + ρ + ρ / 4 ≤ D.right k t at hR
  change z ∈ column (c - 3 * w / 2) (c + 3 * w / 2) ∨
    z ∈ column (c + ρ - 3 * w / 2) (c + ρ + 3 * w / 2) at hz
  rcases hz with hz | hz
  · obtain ⟨h0, h1⟩ := GroupMend_mem_column_bounds (by linarith) (by linarith) hz hz0
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨h0, h1⟩ := GroupMend_mem_column_bounds (by linarith) (by linarith) hz hz0
    exact ⟨by linarith, by linarith⟩

theorem GroupEdge_same_segment {k t : ℕ} {G : Input} (hG : IsInput k t G)
    {D E : Segment} (hD : D ∈ G) (hE : E ∈ G) {z : TwoTorus}
    (hzD : z ∈ GroupMend_band D.left (D.right k t))
    (hzE : z ∈ GroupMend_band E.left (E.right k t)) : D = E := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hD
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hE
  have ho := List.pairwise_iff_getElem.1 hG.2.2
  rcases lt_trichotomy i j with hij | hij | hij
  · exact False.elim ((ho i j hi hj hij).not_gt (hzE.1.trans hzD.2))
  · subst j; rfl
  · exact False.elim ((ho j i hj hi hij).not_gt (hzD.1.trans hzE.2))

theorem GroupEdge_checker_even_shift {H ρ x : ℝ} {N : ℕ}
    (hH : 0 < H) (hN : H * (N : ℝ) = 1) (n : ℕ) (z : TwoTorus) :
    up ((3 * (n : ℝ)) * H) z ∈ checker H ρ x ↔ z ∈ checker H ρ x := by
  let i : ℤ := 6 * (n : ℤ)
  have e : 3 * (n : ℝ) * H = (i : ℝ) * H / 2 := by dsimp [i]; push_cast; ring
  simp only [checker, mem_setOf_eq, e]
  change Even (⌊2 * rep (up ((i : ℝ) * H / 2) z).2 / H⌋ + _) ↔ Even (⌊2 * rep z.2 / H⌋ + _)
  rw [Sec4_up_floor hH hN]
  have he (a : ℤ) : Even (i - 2 * a) := ⟨3 * (n : ℤ) - a, by dsimp [i]; ring⟩
  simp only [Int.even_add, he, iff_true, up]

theorem GroupEdge_checker_read {k t : ℕ} {G : Input} (hG : Sec4_GroupInput k t G)
    {D : Segment} (hD : D ∈ G) {z : TwoTorus}
    (hz : z ∈ GroupMend_band D.left (D.right k t))
    (hgrid : GroupMend_horizontalGridFree (Par.rho k t / 4) z) :
    up ((GroupEdge_count (Par.rho k t) (GroupEdge_centers k t G) (rep z.1) : ℝ) *
      (3 * Par.H k t / 2)) z ∈ checker (Par.H k t) (Par.rho k t) D.left ↔
      z ∈ middle (Par.H k t) (Par.rho k t / 2) D.left := by
  let H := Par.H k t
  let r := Par.rho k t / 2
  have hH : 0 < H := Sec4_H_pos k t
  have hr : 0 < r := div_pos (Sec4_rho_pos k t) (by norm_num)
  have hN : H * (↑(2 ^ (t + k) : ℕ) : ℝ) = 1 := by
    dsimp [H]
    rw [Sec4_H_pow, Nat.cast_pow, Nat.cast_ofNat]; field_simp
  obtain ⟨j, _, n, hn, h0, h1⟩ := GroupEdge_count_parity hG hD hz hgrid
  change D.left + (j : ℝ) * r < rep z.1 at h0
  change rep z.1 < D.left + ((j : ℝ) + 1) * r at h1
  have hs0 : (j : ℝ) ≤ (rep z.1 - D.left) / r := (le_div_iff₀ hr).2 (by linarith)
  have hs1 : (rep z.1 - D.left) / r < j + 1 := (div_lt_iff₀ hr).2 (by linarith)
  have e : (((j / 2 + 2 * n : ℕ) : ℝ) * (3 * H / 2)) =
      3 * (n : ℝ) * H + ((j / 2 : ℕ) : ℝ) * (3 * H / 2) := by push_cast; ring
  change up ((GroupEdge_count (Par.rho k t) (GroupEdge_centers k t G) (rep z.1) : ℝ) *
    (3 * H / 2)) z ∈ checker H (Par.rho k t) D.left ↔ _
  rw [hn, e, ← GroupEdge_up_up, GroupEdge_checker_even_shift hH hN]
  have h := Sec4_edge_middle_iff hH hN hr hs0 hs1
  have er : 2 * r = Par.rho k t := by dsimp [r]; ring
  rwa [er] at h

theorem GroupEdge_initial_ae {k J t : ℕ} {G : Input} {X : Set TwoTorus} {flip : Bool}
    (hF : ∀ D ∈ G, ∀ j < D.n, AgreeOn X (Par.F k J) (finishedColumn k t D j))
    (hg : Sec4_finishedGaps k J t G X)
    (ho : ∀ D ∈ G, AgreeOn X (Sec4_orient flip (checker (Par.H k t) (Par.rho k t) D.left))
      (ordinaryPart k t D)) :
    ∀ᵐ z : TwoTorus, ∀ j : ℕ,
      let p := up ((j : ℝ) * (3 * Par.H k t / 2)) z
      (∀ g ∈ G.zip G.tail, p ∈ column (g.1.right k t) g.2.left → (p ∈ X ↔ p ∈ Par.F k J)) ∧
        ∀ D ∈ G,
          (∀ i < D.n, p ∈ finishedColumn k t D i → (p ∈ X ↔ p ∈ Par.F k J)) ∧
          (p ∈ ordinaryPart k t D →
            (p ∈ X ↔ p ∈ Sec4_orient flip (checker (Par.H k t) (Par.rho k t) D.left))) := by
  have hg' := GroupMend_ae_list (G.zip G.tail) (fun g h => GroupMend_agree_ae (hg g h))
  have hs (D : Segment) (hD : D ∈ G) :
      ∀ᵐ z : TwoTorus,
        (∀ i < D.n, z ∈ finishedColumn k t D i → (z ∈ X ↔ z ∈ Par.F k J)) ∧
        (z ∈ ordinaryPart k t D →
          (z ∈ X ↔ z ∈ Sec4_orient flip (checker (Par.H k t) (Par.rho k t) D.left))) := by
    have hf (i : ℕ) : ∀ᵐ z : TwoTorus,
        i < D.n → z ∈ finishedColumn k t D i → (z ∈ X ↔ z ∈ Par.F k J) := by
      by_cases hi : i < D.n
      · exact (GroupMend_agree_ae (hF D hD i hi)).mono fun _ h _ => h
      · exact .of_forall fun _ h _ => (hi h).elim
    exact (ae_all_iff.2 hf).and (GroupMend_agree_ae (ho D hD))
  exact ae_all_iff.2 fun j =>
    (GroupEdge_up_mp ((j : ℝ) * (3 * Par.H k t / 2))).quasiMeasurePreserving.ae
      (hg'.and (GroupMend_ae_list G hs))

theorem GroupEdge_after {k J t : ℕ} {G : Input} (ht : t < J) (hG : Sec4_GroupInput k t G)
    {X Y : Set TwoTorus} {flip : Bool}
    (hF : ∀ D ∈ G, ∀ j < D.n, AgreeOn X (Par.F k J) (finishedColumn k t D j))
    (hg : Sec4_finishedGaps k J t G X)
    (ho : ∀ D ∈ G, AgreeOn X (Sec4_orient flip (checker (Par.H k t) (Par.rho k t) D.left))
      (ordinaryPart k t D))
    (hY : ∀ᵐ z, z ∈ Y ↔ z ∈ GroupEdge_read (Par.rho k t) (Par.w k t) (Par.H k t)
      (GroupEdge_centers k t G) (Par.F k J) X) :
    Sec4_AfterEdges k J t G flip Y := by
  let ρ := Par.rho k t
  let H := Par.H k t
  let w := Par.w k t
  let cs := GroupEdge_centers k t G
  have he : ∀ᵐ z : TwoTorus,
      (∀ g ∈ G.zip G.tail, z ∈ column (g.1.right k t) g.2.left → (z ∈ Y ↔ z ∈ Par.F k J)) ∧
      ∀ D ∈ G,
        (∀ i ≤ 2 * D.n, z ∈ Sec4_edgeFinished k t D i → (z ∈ Y ↔ z ∈ Par.F k J)) ∧
        (z ∈ column D.left (D.right k t) →
          (∀ i ≤ 2 * D.n, z ∉ Sec4_edgeFinished k t D i) →
          (z ∈ Y ↔ z ∈ Sec4_orient flip (middle H (ρ / 2) D.left))) := by
    filter_upwards [hY, GroupEdge_initial_ae hF hg ho, GroupMend_gridFree_ae (ρ / 4) 0] with z hy hinit hgrid
    let n := GroupEdge_count ρ cs (rep z.1)
    let p := up ((n : ℝ) * (3 * H / 2)) z
    have ⟨hgap, hseg⟩ := hinit n
    have hz0 := GroupMend_grid_pos hgrid.1
    have hperiod : p ∈ Par.F k J ↔ z ∈ Par.F k J := GroupEdge_F_period ht n z
    have hm (hz : ¬∃ c ∈ cs, z ∈ GroupEdge_pairColumns ρ w c) :
        z ∈ Y ↔ p ∈ X := by
      change z ∈ Y ↔ z ∈ GroupEdge_read ρ w H cs (Par.F k J) X at hy
      simpa only [GroupEdge_read, mem_setOf_eq, if_neg hz] using hy
    have hf (hz : ∃ c ∈ cs, z ∈ GroupEdge_pairColumns ρ w c) :
        z ∈ Y ↔ z ∈ Par.F k J := by
      change z ∈ Y ↔ z ∈ GroupEdge_read ρ w H cs (Par.F k J) X at hy
      simpa only [GroupEdge_read, mem_setOf_eq, if_pos hz] using hy
    have het (hp : p ∈ X ↔ p ∈ Par.F k J) : z ∈ Y ↔ z ∈ Par.F k J := by
      by_cases hx : ∃ c ∈ cs, z ∈ GroupEdge_pairColumns ρ w c
      · exact hf hx
      · exact (hm hx).trans (hp.trans hperiod)
    constructor
    · intro g hg' hz
      exact het (hgap g hg' hz)
    · intro D hD
      have ⟨_, hl, hr, _⟩ := hG.1.2.1 D hD
      have hW := GroupMend_segment_width hG.1 hD
      have hLR : D.left ≤ D.right k t := by linarith [Sec4_rho_pos k t]
      have ha := GroupMend_aligned_endpoints hG hD
      have hend : Sec4_edgeFinished k t D 0 = column D.left D.left ∧
          Sec4_edgeFinished k t D (2 * D.n) = column (D.right k t) (D.right k t) := by
        constructor
        · simp [Sec4_edgeFinished, dHalf]
        · simp [Sec4_edgeFinished, dHalf, Segment.right]; ring_nf
      constructor
      · intro i hi hz
        by_cases hi0 : i = 0
        · rw [hi0, hend.1] at hz
          obtain ⟨h0, h1⟩ := GroupMend_mem_column_bounds hl (hLR.trans hr) hz hz0
          exact (GroupMend_grid_ne hgrid.1 ha.1 (le_antisymm h1 h0)).elim
        by_cases hi1 : i = 2 * D.n
        · rw [hi1, hend.2] at hz
          obtain ⟨h0, h1⟩ := GroupMend_mem_column_bounds (hl.trans hLR) hr hz hz0
          exact (GroupMend_grid_ne hgrid.1 ha.2 (le_antisymm h1 h0)).elim
        by_cases hp : i % 2 = 1
        · have e : i = 2 * (i / 2) + 1 := by omega
          have hi' : i / 2 < D.n := by omega
          rw [e, GroupEdge_oddFinished] at hz
          have h := (hseg D hD).1 (i / 2) hi' (by exact hz)
          exact het h
        · obtain ⟨m, hmOdd⟩ := (hG.2.2.1 D hD).1
          have hidx : (i / 2 - 1) / 2 < D.n / 2 := by omega
          let b := (i / 2 - 1) / 2
          have hmem : Sec4_edgeCenter k t D b ∈ cs :=
            GroupEdge_mem_centers.2 ⟨D, hD, b, hidx, rfl⟩
          have hcols := GroupEdge_evenFinished (k := k) (t := t) (hG.2.2.1 D hD).1 hidx
          have hh : i = 4 * b + 2 ∨ i = 4 * b + 4 := by dsimp [b]; omega
          refine hf ⟨_, hmem, ?_⟩
          rcases hh with hh | hh
          · rw [hh, hcols.1] at hz
            exact Or.inl hz
          · rw [hh, hcols.2] at hz
            exact Or.inr hz
      · intro hz hn
        obtain ⟨hzL, hzR⟩ := GroupMend_mem_column_bounds hl hr hz hz0
        have hzD : z ∈ GroupMend_band D.left (D.right k t) :=
          ⟨lt_of_le_of_ne hzL (GroupMend_grid_ne hgrid.1 ha.1).symm,
            lt_of_le_of_ne hzR (GroupMend_grid_ne hgrid.1 ha.2)⟩
        have hnone : ¬∃ c ∈ cs, z ∈ GroupEdge_pairColumns ρ w c := by
          rintro ⟨c, hc, hzC⟩
          obtain ⟨E, hE, i, hi, rfl⟩ := GroupEdge_mem_centers.1 hc
          have e := GroupEdge_same_segment hG.1 hD hE hzD (GroupEdge_pair_in_segment hG hE hi hz0 hzC)
          subst E
          have hcols := GroupEdge_evenFinished (k := k) (t := t) (hG.2.2.1 D hD).1 hi
          rcases hzC with hzC | hzC
          · exact hn (4 * i + 2) (by omega) (by rwa [hcols.1])
          · exact hn (4 * i + 4) (by omega) (by rwa [hcols.2])
        have hOrd : p ∈ ordinaryPart k t D := by
          refine ⟨hz, ?_⟩
          intro h
          obtain ⟨i, hi⟩ := mem_iUnion.1 h
          obtain ⟨hi', hiZ⟩ := mem_iUnion.1 hi
          exact hn (2 * i + 1) (by omega) (by rwa [GroupEdge_oddFinished])
        exact (hm hnone).trans (((hseg D hD).2 hOrd).trans
          (GroupMend_orient_iff flip (GroupEdge_checker_read hG hD hzD hgrid.1)))
  constructor
  · intro g hg'
    exact GroupMend_ae_agree (he.mono fun _ h => h.1 g hg')
  · intro D hD
    constructor
    · intro i hi
      exact GroupMend_ae_agree (he.mono fun _ h => (h.2 D hD).1 i hi)
    · apply GroupMend_ae_agree
      filter_upwards [he] with z h ⟨hz, hnot⟩
      exact (h.2 D hD).2 hz (fun i hi hzi => hnot (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨hi, hzi⟩⟩))

end TwoThirds
