import TwoThirds.Sec4_ReassemblyColor
import TwoThirds.Sec4_SegmentProfile

/-!
# Applying a modeled exchange to a segment profile

The ideal exchange supplies the color transport off the active reserves.
The real program is allowed whole vertical periods of displacement there.
Only the cursors of the right reserves used by the program can change.
-/

noncomputable section

open Set MeasureTheory

namespace TwoThirds

open Superexponential (TwoTorus column stripes)

def Sec4_ReserveAt (k J t : ℕ) (counts : Segment × ℕ → ℕ) (X : Set TwoTorus) (p : Segment × ℕ) : Prop :=
  let x := Sec4_reserveRight k t p.1 p.2
  let a := Sec4_rightCursor k t p (counts p)
  AgreeOn X (Par.F k J) (column x a) ∧ AgreeOn X (stripes (Par.e k t)) (column a (x + Par.g k t))

theorem Sec4_profileExchange {k J t : ℕ} (ht : t ≤ J + Par.Q k) {G : Input} {flip : Bool}
    {holes holes' : Segment → Set TwoTorus} {counts counts' : Segment × ℕ → ℕ}
    {X : Set TwoTorus} (hX : Sec4_SegmentProfile k J t G flip holes counts X)
    {D : Segment} {A B E : Set TwoTorus} {g : TwoTorus → TwoTorus}
    (h : Sec4_Exchanges g A B)
    (hA : A ⊆ holes D) (hB : Disjoint B (holes D))
    (hAc : A ⊆ Sec4_segmentOutsideReserves k t G D)
    (hBc : B ⊆ Sec4_segmentOutsideReserves k t G D)
    (h₁ : ∀ z, g z ∈ Sec4_recutColor k t D flip ↔ z ∈ Sec4_recutColor k t D flip)
    (h₂ : ∀ z, (g z).2 = z.2)
    (hnew : holes' D = (holes D \ A) ∪ B) (hold : ∀ T ∈ G, T ≠ D → holes' T = holes T)
    (hPer : ∀ T ∈ G, Sec4_VerticalPeriodic (Par.H k t) (holes' T))
    (hOthers : ∀ T ∈ G, T ≠ D → Disjoint (Sec4_segmentOutsideReserves k t G T) (A ∪ B))
    (hGap : ∀ p ∈ G.zip G.tail, Disjoint (column (p.1.right k t) p.2.left) (A ∪ B))
    (hEGaps : ∀ p ∈ G.zip G.tail, column (p.1.right k t) p.2.left ⊆ Eᶜ)
    (hE : MeasurableSet E) (hEcols : E ⊆ Sec4_allReserveColumns k t G)
    (hLeft : ∀ p ∈ Sec4_recutCells G, Sec4_leftReserveColumn k t p ⊆ Eᶜ)
    {ms : List Move} (hv : ∀ μ ∈ ms, μ.Valid)
    (he : ∀ᵐ z, z ∉ E → (∃ i : ℤ, compose ms z = up (i * Par.H k t) (g z)) ∧ compose ms z ∉ E)
    (hn : ∀ p ∈ Sec4_recutCells G, counts p ≤ 4 * Par.Lambda k)
    (hR : ∀ p ∈ Sec4_recutCells G,
      (Sec4_rightReserveColumn k t p ⊆ Eᶜ ∧ counts' p = counts p) ∨
        Sec4_ReserveAt k J t counts' (compose ms '' X) p) :
    Sec4_SegmentProfile k J t G flip holes' counts' (compose ms '' X) := by
  have hF := Sec4_periodic_F ht
  have tab : A ∪ B ⊆ (Sec4_allReserveColumns k t G)ᶜ := by
    rintro z (h | h)
    · exact (hAc h).2
    · exact (hBc h).2
  have dia {S : Set TwoTorus} (hS : S ⊆ Sec4_allReserveColumns k t G) : Disjoint S (A ∪ B) :=
    Set.disjoint_left.mpr fun _ h hz => tab hz (hS h)
  have pg {S P : Set TwoTorus} (hS : S ⊆ Eᶜ) (hSP : Sec4_VerticalPeriodic (Par.H k t) S)
      (hPP : Sec4_VerticalPeriodic (Par.H k t) P) (hD : Disjoint S (A ∪ B)) (hP : AgreeOn X P S) :
      AgreeOn (compose ms '' X) P S := by
    apply Sec4_agree_mod_period hv hE hS hSP hPP he _ hP
    apply Filter.Eventually.of_forall
    intro z _ hz
    have hequiv := h.other_preimage (hD.mono_right subset_union_left) (hD.mono_right subset_union_right) z
    have hz' := hequiv.mp hz
    exact ⟨hz', by rw [h.outside _ (fun h => (Set.disjoint_left.mp hD) hz' h)]⟩
  have hres {p : Segment × ℕ} (hp : p ∈ Sec4_recutCells G) :
      Sec4_reserveColumns k t p ⊆ Sec4_allReserveColumns k t G :=
    fun z hz => mem_iUnion₂.mpr ⟨p, hp, hz⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact fun p hp => pg (hEGaps p hp) (Sec4_periodic_column _ _ _) hF (hGap p hp) (hX.gaps p hp)
  · intro T hT
    have hS : Sec4_segmentOutsideReserves k t G T ⊆ Eᶜ := fun _ hz he' => hz.2 (hEcols he')
    have hSP := Sec4_periodic_AvoidReserves k t G T
    have hPP := Sec4_periodic_colorProfile (Sec4_periodic_recutChecker k t T.left flip) hF (hPer T hT)
    by_cases hTD : T = D
    · subst T
      apply Sec4_agree_mod_period hv hE hS hSP hPP he _ (hX.profile D hT)
      apply Filter.Eventually.of_forall
      intro z _ hz
      refine ⟨(h.invariant hAc hBc z).mp hz, ?_⟩
      rw [hnew]
      exact (h.profile hA hB h₁ (fun z => Sec4_F_snd k J _ _ (h₂ z)) z).symm
    · rw [hold T hT hTD] at hPP ⊢
      exact pg hS hSP hPP (hOthers T hT hTD) (hX.profile T hT)
  · exact fun p hp => pg (hLeft p hp) (Sec4_periodic_column _ _ _) hF
      (dia (subset_union_left.trans (hres hp))) (hX.left p hp)
  · intro p hp
    change Sec4_ReserveAt k J t counts' _ p
    rcases hR p hp with ⟨he', hn'⟩ | hr
    · unfold Sec4_ReserveAt
      rw [hn']
      have hc := Sec4_rightCursor_bounds (t := t) (p := p) (hn p hp)
      have hpre : column (Sec4_reserveRight k t p.1 p.2) (Sec4_rightCursor k t p (counts p)) ⊆
          Sec4_rightReserveColumn k t p := Sec4_column_mono le_rfl hc.2
      have hsuf : column (Sec4_rightCursor k t p (counts p))
          (Sec4_reserveRight k t p.1 p.2 + Par.g k t) ⊆ Sec4_rightReserveColumn k t p :=
        Sec4_column_mono hc.1 le_rfl
      have hex := hres hp
      exact ⟨pg (hpre.trans he') (Sec4_periodic_column _ _ _) hF
          (dia (hpre.trans (subset_union_right.trans hex))) (hX.right p hp).1,
        pg (hsuf.trans he') (Sec4_periodic_column _ _ _) (Sec4_periodic_prepared k t)
          (dia (hsuf.trans (subset_union_right.trans hex))) (hX.right p hp).2⟩
    · exact hr

end TwoThirds
