import TwoThirds.GroupMendSegment

/-!
The symbolic readings of the group mends give the finished gaps, the split finished columns, and
the recut checkerboards required for reassembly. The color orientation is carried through.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Classical

namespace TwoThirds

open Superexponential (TwoTorus column stripes)

theorem GroupMend_ae_list {ι : Type*} (L : List ι) {P : ι → TwoTorus → Prop}
    (h : ∀ i ∈ L, ∀ᵐ z : TwoTorus, P i z) :
    ∀ᵐ z : TwoTorus, ∀ i ∈ L, P i z := by
  induction L with
  | nil => exact Eventually.of_forall (by simp)
  | cons i L ih =>
    filter_upwards [h i List.mem_cons_self, ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]
      with z hi hL j hj
    rcases List.mem_cons.1 hj with e | e
    · rwa [e]
    · exact hL j e

def GroupMend_EdgePoint (k J t : ℕ) (G : Input) (flip : Bool) (X : Set TwoTorus) (z : TwoTorus) :
    Prop :=
  (∀ p ∈ G.zip G.tail, z ∈ column (p.1.right k t) p.2.left → (z ∈ X ↔ z ∈ Par.F k J)) ∧
  ∀ D ∈ G,
    (∀ i ≤ 2 * D.n, z ∈ Sec4_edgeFinished k t D i → (z ∈ X ↔ z ∈ Par.F k J)) ∧
    (z ∈ column D.left (D.right k t) →
      (∀ i ≤ 2 * D.n, z ∉ Sec4_edgeFinished k t D i) →
      (z ∈ X ↔ z ∈ Sec4_orient flip (middle (Par.H k t) (Par.rho k t / 2) D.left))) ∧
    (z ∈ GroupMend_band D.left (D.left + 3 * Par.rho k t / 8) →
      (z ∈ X ↔ z ∈ Sec4_orient flip (GroupMend_base (Par.H k t)))) ∧
    (z ∈ GroupMend_band (D.right k t - 3 * Par.rho k t / 8) (D.right k t) →
      (z ∈ X ↔ z ∈ Sec4_orient flip (GroupMend_base (Par.H k t))ᶜ))

theorem GroupMend_edgePoint_ae {k J t : ℕ} {G : Input} {flip : Bool} {X : Set TwoTorus}
    (hG : Sec4_GroupInput k t G) (hX : Sec4_AfterEdges k J t G flip X) :
    ∀ᵐ z : TwoTorus, ∀ n : ℤ,
      GroupMend_EdgePoint k J t G flip X (z + pt ((n : ℝ) * (Par.rho k t / 4)) 0) := by
  have hgp := GroupMend_ae_list (G.zip G.tail) (fun p hp => GroupMend_agree_ae (hX.1 p hp))
  have hD (D : Segment) (hD : D ∈ G) :
      ∀ᵐ z : TwoTorus,
        (∀ i ≤ 2 * D.n, z ∈ Sec4_edgeFinished k t D i → (z ∈ X ↔ z ∈ Par.F k J)) ∧
        (z ∈ column D.left (D.right k t) →
          (∀ i ≤ 2 * D.n, z ∉ Sec4_edgeFinished k t D i) →
          (z ∈ X ↔ z ∈ Sec4_orient flip (middle (Par.H k t) (Par.rho k t / 2) D.left))) ∧
        (z ∈ GroupMend_band D.left (D.left + 3 * Par.rho k t / 8) →
          (z ∈ X ↔ z ∈ Sec4_orient flip (GroupMend_base (Par.H k t)))) ∧
        (z ∈ GroupMend_band (D.right k t - 3 * Par.rho k t / 8) (D.right k t) →
          (z ∈ X ↔ z ∈ Sec4_orient flip (GroupMend_base (Par.H k t))ᶜ)) := by
    have hfinish (i : ℕ) : ∀ᵐ z : TwoTorus, i ≤ 2 * D.n → z ∈ Sec4_edgeFinished k t D i →
        (z ∈ X ↔ z ∈ Par.F k J) := by
      by_cases hi : i ≤ 2 * D.n
      · exact (GroupMend_agree_ae ((hX.2 D hD).1 i hi)).mono fun _ h _ => h
      · exact .of_forall fun _ h _ => (hi h).elim
    obtain ⟨hleft, hright⟩ := GroupMend_edge_end_pattern hG hX hD
    filter_upwards [ae_all_iff.2 hfinish, GroupMend_agree_ae (hX.2 D hD).2,
      GroupMend_agree_ae hleft, GroupMend_agree_ae hright] with z hf ho hl hr
    refine ⟨hf, fun hc he => ho ⟨hc, ?_⟩, hl, hr⟩
    intro h
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    obtain ⟨hi', hi''⟩ := mem_iUnion.1 hi
    exact he i hi' hi''
  have hbase : ∀ᵐ z : TwoTorus, GroupMend_EdgePoint k J t G flip X z :=
    hgp.and (GroupMend_ae_list G hD)
  refine ae_all_iff.2 fun n => ?_
  let d := pt ((n : ℝ) * (Par.rho k t / 4)) 0
  have hmp : MeasurePreserving (fun z : TwoTorus => z + d) volume volume :=
    (measurePreserving_add_right volume d.1).prod (measurePreserving_add_right volume d.2)
  exact hmp.quasiMeasurePreserving.ae hbase

theorem GroupMend_orient_iff {P Q : Set TwoTorus} {z w : TwoTorus}
    (flip : Bool) (he : z ∈ P ↔ w ∈ Q) :
    z ∈ Sec4_orient flip P ↔ w ∈ Sec4_orient flip Q := by
  cases flip <;> simp [Sec4_orient, he]

theorem GroupMend_transfer_F {k J : ℕ} {p z : TwoTorus} (he : p.2 = z.2) :
    p ∈ Par.F k J ↔ z ∈ Par.F k J := by simp [Par.F, stripes, he]

theorem GroupMend_transfer_base {H : ℝ} {p z : TwoTorus} (he : p.2 = z.2) :
    p ∈ GroupMend_base H ↔ z ∈ GroupMend_base H := by simp [GroupMend_base, he]

theorem GroupMend_fixed_moves (ms : List Move) (z : TwoTorus)
    (h : ∀ μ ∈ ms, μ.map z = z) : compose ms z = z := by
  induction ms with
  | nil => rfl
  | cons μ ms ih =>
    rw [compose_cons, h μ List.mem_cons_self]
    exact ih fun m hm => h m (List.mem_cons_of_mem _ hm)

/-- The group moves of tex 325–343 produce the post-mend pattern. -/
theorem Sec4_group_slide_mend :
    ∃ C > (0 : ℝ), ∃ k₀ : ℕ, ∀ k J t : ℕ, k₀ ≤ k → t < J →
      ∀ (G : Input) (flip : Bool) (X : Set TwoTorus), Sec4_GroupInput k t G →
      Sec4_AfterEdges k J t G flip X →
      ∃ ms : List Move, (∀ μ ∈ ms, μ.Valid) ∧
        Sec4_Exterior (spanLeft G) (spanRight k t G) 0 ms ∧
        Sec4_AfterMends k J t G flip (compose ms '' X) ∧
        totalCost ms ≤ C * ((spanRight k t G - spanLeft G) / Par.m k +
          Par.H k t + Sec4_groupGapWidth k t G) := by
  refine ⟨25, by norm_num, 0, ?_⟩
  intro k J t hk ht G flip X hG hX
  let l := spanLeft G
  let r := spanRight k t G
  let H := Par.H k t
  let ρ := Par.rho k t
  let a := ρ / 4
  let slides := Sec4_slides k t l (r - l)
  let raw := compose slides '' X
  have hρ : 0 < ρ := Sec4_rho_pos k t
  have hH : 0 < H := Sec4_H_pos k t
  have ha : 0 < a := div_pos hρ (by norm_num)
  have hN : ((2 ^ (t + k) : ℕ) : ℝ) * H = 1 := by
    dsimp [H]; rw [Sec4_H_pow, Nat.cast_pow, Nat.cast_ofNat]; field_simp
  obtain ⟨hl, hr, hspan⟩ := GroupMend_span_bounds hG.1
  change 0 ≤ l at hl
  change r ≤ 1 at hr
  have hW : ρ ≤ r - l := by
    have h := GroupMend_span_width hG.1
    change l + ρ ≤ r at h
    linarith
  obtain ⟨hvs, hread⟩ := GroupMend_slide_read hG hX hl hr hW
  obtain ⟨mends, hvm, hem, hcm, hmend⟩ := GroupMend_program hG raw
  let output := compose mends '' raw
  have hx : l + (r - l) = r := by ring
  have hslideFix : ∀ z ∉ column l r, compose slides z = z := by
    intro z hz
    have hs : rep z.1 ≤ l ∨ r ≤ rep z.1 := by
      by_contra! e
      exact hz (GroupMend_band_column ⟨e.1, e.2⟩)
    exact GroupMend_fixed_moves slides z (fun μ hμ => by
      simpa using Sec4_slides_support hl (by rw [hx]; exact hr) hμ (by rwa [hx]))
  have hes : Sec4_Exterior l r 0 slides := Sec4_Exterior.of_fix hl hr hslideFix
  refine ⟨slides ++ mends, ?_, by simpa using hes.append hem, ?_, ?_⟩
  · intro μ hμ
    exact (List.mem_append.1 hμ).elim (hvs μ) (hvm μ)
  · have eOut : compose (slides ++ mends) '' X = output := by
      have : compose (slides ++ mends) = compose mends ∘ compose slides :=
        funext (compose_append _ _)
      rw [this, image_comp]
    rw [eOut]
    have hrAE := (MovesM_compose_mp mends hvm).quasiMeasurePreserving.ae (GroupMend_agree_ae hread)
    have hused : ∀ᵐ z : TwoTorus,
        (∀ p ∈ G.zip G.tail, z ∈ column (p.1.right k t) p.2.left →
          (z ∈ output ↔ z ∈ Par.F k J)) ∧
        ∀ D ∈ G,
          (∀ j < 2 * D.n, z ∈ Sec4_splitFinished k t D j → (z ∈ output ↔ z ∈ Par.F k J)) ∧
          (z ∈ column D.left (D.right k t) →
            (∀ j < 2 * D.n, z ∉ Sec4_splitFinished k t D j) →
            (z ∈ output ↔ z ∈ Sec4_orient flip (checker (H / 2) (ρ / 2) D.left))) := by
      filter_upwards [hmend, hrAE, GroupMend_gridFree_ae a (H / 4), GroupMend_edgePoint_ae hG hX]
        with z hm hu ⟨hzGrid, hyGrid⟩ hdata
      let w := compose mends z
      have hz0 := GroupMend_grid_pos hzGrid
      obtain ⟨hmread, hpiece, hfixed⟩ := hm
      have getData {p : TwoTorus} {d : ℝ} (hd : Sec4_Mul a d) (hp : p = z + pt d 0) :
          GroupMend_EdgePoint k J t G flip X p := by
        obtain ⟨j, rfl⟩ := hd
        rw [hp]
        exact hdata j
      have readAt (hw : w ∈ GroupMend_band l r) :
          z ∈ output ↔ w ∈ GroupMend_read l r H a flip X :=
        hmread.trans (hu hw)
      have regular {D : Segment} (hD : D ∈ G) (hzD : z ∈ GroupMend_band D.left (D.right k t))
          (hs : if z ∈ rowsR H then D.left < rep z.1 - a else rep z.1 + a < D.right k t) :
          let p := GroupMend_source H a z
          (z ∈ output ↔ p ∈ X) ∧ p.2 = z.2 ∧ p ∈ GroupMend_band D.left (D.right k t) ∧
          GroupMend_EdgePoint k J t G flip X p ∧
          (if z ∈ rowsR H then rep p.1 = rep z.1 - a else rep p.1 = rep z.1 + a) := by
        let p := GroupMend_source H a z
        have he : w = z := GroupMend_regular_mend_fixed hG hD hzD hs hpiece hfixed
        obtain ⟨hpy, hp, hP, hrep⟩ := GroupMend_regular_source hG hD hzD hs
        have hzspan : z ∈ GroupMend_band l r := ⟨(hspan D hD).1.trans_lt hzD.1,
          hzD.2.trans_le (hspan D hD).2⟩
        have hout := readAt (he.symm ▸ hzspan)
        rw [he] at hout
        refine ⟨hout.trans hP, hpy, hp, ?_, hrep⟩
        by_cases hR : z ∈ rowsR H
        · exact getData (by simpa using (Sec4_Mul.zero a).sub (Sec4_Mul.refl a))
            (by simp [GroupMend_source, hR, grp_pt_neg])
        · exact getData (Sec4_Mul.refl a) (by simp [GroupMend_source, hR])
      constructor
      · intro pair hpair hzc
        obtain ⟨i, hi⟩ := GroupMend_gapIndex_cover hpair
        let Y := GroupMend_gapR G i
        let X₀ := GroupMend_gapL k t G i
        have eX : X₀ = pair.1.right k t := by dsimp [X₀, GroupMend_gapL]; rw [hi]
        have eY : Y = pair.2.left := by dsimp [Y, GroupMend_gapR]; rw [hi]
        have ⟨hl0, hr0, hgap, hmul⟩ := GroupMend_gap_bounds hG i
        change l + 2 * a ≤ X₀ - a at hl0
        change Y + a ≤ r - 2 * a at hr0
        have hLR : 0 ≤ X₀ := by linarith
        have hRR : Y ≤ 1 := by linarith
        have ⟨hx0, hx1⟩ := GroupMend_mem_column_bounds
          (by rw [← eX]; exact hLR) (by rw [← eY]; exact hRR) hzc hz0
        rw [← eX] at hx0
        rw [← eY] at hx1
        have ⟨hD, hE⟩ : pair.1 ∈ G ∧ pair.2 ∈ G.tail := by
          cases pair
          exact List.of_mem_zip hpair
        have haX := (GroupMend_aligned_endpoints hG hD).2
        have haY := (GroupMend_aligned_endpoints hG (List.mem_of_mem_tail hE)).1
        rw [← eX] at haX
        rw [← eY] at haY
        have hx0' := lt_of_le_of_ne hx0 (GroupMend_grid_ne hzGrid haX).symm
        have hx1' := lt_of_le_of_ne hx1 (GroupMend_grid_ne hzGrid haY)
        change a ≤ Y - X₀ at hgap
        have hg : 4 * a ≤ Y - X₀ := by
          have hpos : pair.1.right k t < pair.2.left := by
            rw [← eX, ← eY]
            linarith
          have h := Sec4_aligned_gap_lower hG.2.1 hD (List.mem_of_mem_tail hE) hpos
          rw [← eX, ← eY] at h
          change ρ ≤ Y - X₀ at h
          dsimp [a]
          linarith
        have hw : w = GroupMend_gapMap H a X₀ Y z :=
          hpiece (.inr i) ⟨by dsimp [GroupMend_low, X₀, a] at *; linarith,
            by dsimp [GroupMend_high, Y, a] at *; linarith⟩
        obtain ⟨hpy, hp, hwspan, ⟨d, hd, he⟩, hrr⟩ :=
          GroupMend_gap_source ha hg hl hr (by linarith) (by linarith)
            ((GroupMend_rho_mul_a k t).trans hmul) ⟨hx0', hx1'⟩
            (GroupMend_grid_ne hzGrid (haX.add (Sec4_Mul.refl a)))
            (GroupMend_grid_ne hzGrid (haY.sub (Sec4_Mul.refl a)))
        rw [← hw] at hpy hp hwspan he hrr
        have hcol := GroupMend_band_column hp
        rw [eX, eY] at hcol
        exact (readAt hwspan).trans (hrr.trans (((getData hd he).1 pair hpair hcol).trans
          (GroupMend_transfer_F hpy)))
      · intro D hD
        have hda := GroupMend_aligned_endpoints hG hD
        have hL := (hspan D hD).1
        have hR := (hspan D hD).2
        have hn := (hG.1.2.1 D hD).1
        have hleft := (hG.1.2.1 D hD).2.1
        have hright := (hG.1.2.1 D hD).2.2.1
        have hn1 : (1 : ℝ) ≤ D.n := by exact_mod_cast hn
        have hwD := GroupMend_segment_width hG.1 hD
        have hDa : D.right k t = D.left + (D.n : ℝ) * (4 * a) := by dsimp [a, ρ, Segment.right]; ring
        constructor
        · intro j hj hz
          obtain ⟨hzD, hs⟩ := GroupMend_split_safe hG hD hj hzGrid hz
          obtain ⟨hout, hpy, hp, hdata', hrep⟩ := regular hD hzD hs
          have hsplit : GroupMend_source H a z ∈ Sec4_edgeFinished k t D
              (if z ∈ rowsR H then j else j + 1) :=
            (GroupMend_split_read hG hD hj hz0 hp hrep).1 hz
          have hi : (if z ∈ rowsR H then j else j + 1) ≤ 2 * D.n := by split_ifs <;> omega
          exact hout.trans (((hdata'.2 D hD).1 _ hi hsplit).trans (GroupMend_transfer_F hpy))
        · intro hz hnSplit
          have he := GroupMend_mem_column_bounds hleft hright hz hz0
          have hzD : z ∈ GroupMend_band D.left (D.right k t) :=
            ⟨lt_of_le_of_ne he.1 (GroupMend_grid_ne hzGrid hda.1).symm,
             lt_of_le_of_ne he.2 (GroupMend_grid_ne hzGrid hda.2)⟩
          by_cases hsafe : if z ∈ rowsR H then D.left < rep z.1 - a else rep z.1 + a < D.right k t
          · obtain ⟨ho, hy, hp, hdata', hrep⟩ := regular hD hzD hsafe
            let p := GroupMend_source H a z
            have hpn (i : ℕ) (hi : i ≤ 2 * D.n) : p ∉ Sec4_edgeFinished k t D i := by
              intro hzF
              have hp0 := hleft.trans_lt hp.1
              by_cases hi0 : i = 0
              · subst i
                have hf : Sec4_edgeFinished k t D 0 = column D.left D.left := by
                  simp [Sec4_edgeFinished, dHalf]
                rw [hf] at hzF
                exact hp.1.not_ge
                  (GroupMend_mem_column_bounds hleft (by linarith [Sec4_rho_pos k t]) hzF hp0).2
              by_cases hi1 : i = 2 * D.n
              · subst i
                have hf : Sec4_edgeFinished k t D (2 * D.n) = column (D.right k t) (D.right k t) := by
                  simp [Sec4_edgeFinished, dHalf, Segment.right]; ring_nf
                rw [hf] at hzF
                exact hp.2.not_ge (GroupMend_mem_column_bounds (hleft.trans (by linarith)) hright hzF hp0).1
              by_cases hrow : z ∈ rowsR H
              · have hlt : i < 2 * D.n := lt_of_le_of_ne hi hi1
                apply hnSplit i hlt
                apply (GroupMend_split_read hG hD hlt hz0 hp hrep).2
                simpa only [← show H = Par.H k t from rfl, if_pos hrow] using hzF
              · have hlt : i - 1 < 2 * D.n := by omega
                apply hnSplit (i - 1) hlt
                apply (GroupMend_split_read hG hD hlt hz0 hp hrep).2
                simpa only [← show H = Par.H k t from rfl, if_neg hrow,
                  Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hi0)] using hzF
            have hs := (hdata'.2 D hD).2.1 (GroupMend_band_column hp) hpn
            have hcol : if z ∈ rowsR H then 0 ≤ rep z.1 - a ∧ rep z.1 - a < 1
                else 0 ≤ rep z.1 + a ∧ rep z.1 + a < 1 := by
              by_cases hR : z ∈ rowsR H <;> simp only [hR, if_true, if_false] at hrep ⊢
              all_goals rw [← hrep]; exact rep_mem _
            have hc := GroupMend_read_checker (α := D.left) hH ha flip z hcol
            have hρ' : 2 * a = ρ / 2 := by dsimp [a]; ring
            rw [hρ'] at hc
            have hc' : p ∈ Sec4_orient flip (middle H (ρ / 2) D.left) ↔
                z ∈ Sec4_orient flip (checker (H / 2) (ρ / 2) D.left) := by
              by_cases hR : z ∈ rowsR H <;> simpa [p, GroupMend_source, slideRead, hR] using hc
            exact ho.trans (hs.trans hc')
          · by_cases hrow : z ∈ rowsR H
            · have hzS : z ∈ GroupMend_band D.left (D.left + a) :=
                ⟨hzD.1, by
                  rw [if_pos hrow] at hsafe
                  have hne := GroupMend_grid_ne hzGrid (hda.1.add (Sec4_Mul.refl a))
                  linarith [lt_of_le_of_ne (show rep z.1 ≤ D.left + a by linarith) hne]⟩
              have hc := GroupMend_checker_end (h := H / 2) ha (n := D.n) flip (Or.inl hzS)
              have hρ' : 2 * a = ρ / 2 := by dsimp [a]; ring
              rw [hρ'] at hc
              have hphase := GroupMend_recut_base hH z
              have hc' : z ∈ Sec4_orient flip (checker (H / 2) (ρ / 2) D.left) ↔
                  z ∈ Sec4_orient flip (GroupMend_base H)ᶜ :=
                hc.trans (GroupMend_orient_iff flip (by simpa [hrow] using hphase))
              rw [hc']
              rcases GroupMend_left_gap hG.1 hD with hEnd | ⟨i, hi⟩
              · change D.left = l at hEnd
                rw [hEnd] at hzS
                have hW' : w = GroupMend_endMap H a l false (2 ^ (t + k)) z := hpiece (.inl false) hzS
                obtain ⟨hwx, hwR, hwbase⟩ := GroupMend_end_effect hH hN false
                  hzS (by simp [hrow]) hyGrid
                rw [← hW'] at hwx hwR hwbase
                have hwspan : w ∈ GroupMend_band l r := by
                  have e : rep w.1 = rep z.1 := congrArg rep hwx
                  exact ⟨by rw [e]; exact hzS.1, by rw [e]; exact hzD.2.trans_le hR⟩
                have hreadW : w ∈ GroupMend_read l r H a flip X ↔
                    w ∈ Sec4_orient flip (GroupMend_base H) := by
                  have hwL : rep w.1 - a ≤ l := by
                    rw [congrArg rep hwx]; linarith [hzS.2]
                  simp only [GroupMend_read, mem_setOf_eq, if_pos (hwR.2 hrow), if_pos hwL]
                exact (readAt hwspan).trans (hreadW.trans (GroupMend_orient_iff flip hwbase))
              · let A := (G.zip G.tail)[i.val].1
                have haD : A ∈ G := (List.of_mem_zip (List.getElem_mem i.isLt)).1
                have hgapY : GroupMend_gapR G i = D.left := by dsimp [GroupMend_gapR]; rw [← hi]
                have hzstrip : z ∈ GroupMend_band (GroupMend_gapR G i) (GroupMend_gapR G i + a) := by
                  rw [hgapY]; exact hzS
                have ⟨hg0, hg1, hgap, hmul⟩ := GroupMend_gap_bounds hG i
                have hw := hpiece (.inr i) (by
                  change GroupMend_gapL k t G i - a < rep z.1 ∧ rep z.1 < GroupMend_gapR G i + a
                  exact ⟨by linarith [hzstrip.1], hzstrip.2⟩)
                obtain ⟨hpE, hpy, hp, hwspan, he⟩ := GroupMend_segment_left_gap_source hG i hzstrip hrow
                rw [← hw] at hpE hpy hp hwspan he
                have hp' : w - pt a 0 ∈ GroupMend_band (A.right k t - 3 * ρ / 8) (A.right k t) := by
                  have hb := hp.1
                  change A.right k t - ρ / 4 < rep (w - pt a 0).1 at hb
                  exact ⟨by linarith, hp.2⟩
                have hd : Sec4_Mul a (-(GroupMend_gapR G i - GroupMend_gapL k t G i) - a) := by
                  simpa using ((Sec4_Mul.zero a).sub ((GroupMend_rho_mul_a k t).trans hmul)).sub
                    (Sec4_Mul.refl a)
                have hcol := (getData hd hpE).2 A haD
                exact (readAt hwspan).trans (he.trans ((hcol.2.2.2 hp').trans
                  (GroupMend_orient_iff flip (not_congr (GroupMend_transfer_base (H := H) hpy)))))
            · have hzS : z ∈ GroupMend_band (D.right k t - a) (D.right k t) :=
                ⟨by
                  rw [if_neg hrow] at hsafe
                  have hne := GroupMend_grid_ne hzGrid (hda.2.sub (Sec4_Mul.refl a))
                  linarith [lt_of_le_of_ne (show D.right k t - a ≤ rep z.1 by linarith) hne.symm],
                 hzD.2⟩
              have hc := GroupMend_checker_end (h := H / 2) ha (x := D.left) (n := D.n) flip
                (Or.inr (by rw [← hDa]; exact hzS))
              have hρ' : 2 * a = ρ / 2 := by dsimp [a]; ring
              rw [hρ'] at hc
              have hphase := GroupMend_recut_base hH z
              have hc' : z ∈ Sec4_orient flip (checker (H / 2) (ρ / 2) D.left) ↔
                  z ∈ Sec4_orient flip (GroupMend_base H) :=
                hc.trans (GroupMend_orient_iff flip (by simpa [hrow] using hphase))
              rw [hc']
              rcases GroupMend_right_gap hG.1 hD with hEnd | ⟨i, hi⟩
              · change D.right k t = r at hEnd
                rw [hEnd] at hzS
                have hW' : w = GroupMend_endMap H a (r - a) true (2 ^ (t + k)) z :=
                  hpiece (.inl true) hzS
                obtain ⟨hwx, hwR, hwbase⟩ := GroupMend_end_effect (x := r - a) (a := a) hH hN true
                  (by simpa only [sub_add_cancel] using hzS) (by simp [hrow]) hyGrid
                rw [← hW'] at hwx hwR hwbase
                have hwspan : w ∈ GroupMend_band l r := by
                  have e : rep w.1 = rep z.1 := congrArg rep hwx
                  exact ⟨by rw [e]; exact hL.trans_lt hzD.1, by rw [e]; exact hzS.2⟩
                have hreadW : w ∈ GroupMend_read l r H a flip X ↔
                    w ∈ Sec4_orient flip (GroupMend_base H)ᶜ := by
                  have hwL : r ≤ rep w.1 + a := by rw [congrArg rep hwx]; linarith [hzS.1]
                  simp only [GroupMend_read, mem_setOf_eq, if_neg (mt hwR.1 hrow), if_pos hwL]
                exact (readAt hwspan).trans (hreadW.trans (GroupMend_orient_iff flip (by simpa using not_congr hwbase)))
              · let B := (G.zip G.tail)[i.val].2
                have hbD : B ∈ G := List.mem_of_mem_tail (List.of_mem_zip (List.getElem_mem i.isLt)).2
                have hgapX : GroupMend_gapL k t G i = D.right k t := by dsimp [GroupMend_gapL]; rw [← hi]
                have hzstrip : z ∈ GroupMend_band (GroupMend_gapL k t G i - a) (GroupMend_gapL k t G i) := by
                  rw [hgapX]; exact hzS
                have ⟨hg0, hg1, hgap, hmul⟩ := GroupMend_gap_bounds hG i
                have hw := hpiece (.inr i) (by
                  change GroupMend_gapL k t G i - a < rep z.1 ∧ rep z.1 < GroupMend_gapR G i + a
                  exact ⟨hzstrip.1, by linarith [hzstrip.2]⟩)
                obtain ⟨hpE, hpy, hp, hwspan, he⟩ := GroupMend_segment_right_gap_source hG i hzstrip hrow
                rw [← hw] at hpE hpy hp hwspan he
                have hp' : w + pt a 0 ∈ GroupMend_band B.left (B.left + 3 * ρ / 8) := by
                  have hb := hp.2
                  change rep (w + pt a 0).1 < B.left + ρ / 4 at hb
                  exact ⟨hp.1, by linarith⟩
                have hd := ((GroupMend_rho_mul_a k t).trans hmul).add (Sec4_Mul.refl a)
                have hcol := (getData hd hpE).2 B hbD
                exact (readAt hwspan).trans (he.trans ((hcol.2.2.1 hp').trans
                  (GroupMend_orient_iff flip (GroupMend_transfer_base (H := H) hpy))))
    constructor
    · intro p hp
      exact GroupMend_ae_agree (hused.mono fun _ h => h.1 p hp)
    · intro D hD
      constructor
      · intro j hj
        exact GroupMend_ae_agree (hused.mono fun _ h => (h.2 D hD).1 j hj)
      · apply GroupMend_ae_agree
        filter_upwards [hused] with z hz ⟨hz0, hz1⟩
        exact (hz.2 D hD).2 hz0 (fun j hj hzj => hz1 (mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨hj, hzj⟩⟩))
  · rw [totalCost_append, Sec4_slides_cost]
    have hm := Sec4_m_pos k
    have hnon : 0 ≤ (r - l) / Par.m k := div_nonneg (hρ.le.trans hW) hm.le
    have hgap : 0 ≤ Sec4_groupGapWidth k t G := by
      unfold Sec4_groupGapWidth
      apply List.sum_nonneg
      intro gap hg
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hg
      obtain ⟨i, hi⟩ := GroupMend_gapIndex_cover hp
      have hd := (GroupMend_gap_bounds hG i).2.2.1
      dsimp [GroupMend_gapL, GroupMend_gapR] at hd
      rw [hi] at hd
      linarith
    have he : (r - l) / (2 * Par.m k) = (r - l) / Par.m k / 2 := by field_simp
    rw [he]
    linarith

end TwoThirds
