import TwoThirds.PlaceComplete
import TwoThirds.PlacePrepend
import TwoThirds.Sec4_DisplaceAll

/-! ## From the displacement and pair programs to the complete compression phase -/

noncomputable section
namespace TwoThirds
open Superexponential (TwoTorus)

def PlaceUpdates : Prop :=
  ∃ C > (0 : ℝ), ∃ k₀ : ℕ, ∀ {k J t : ℕ} {G : Input}
    {R : ℕ → Input → Set TwoTorus → List Move},
    k₀ ≤ k → t < J → Sec4_GroupInput k t G →
    Sec4_IsRefineAl k J (t + Par.Q k) (R (t + Par.Q k)) →
    ∀ flip, PlacePairStep k t G R C
      (fun done => Sec4_SegmentProfile k J t G flip (Sec4_compressionHoles k t done))

theorem Place_merge (h : PlaceUpdates) : PlaceCompression := by
  obtain ⟨C,hC,k₀,step⟩ := h
  refine ⟨80+2*C,by positivity,max 5 k₀,?_⟩
  intro k J t G R X flip hk ht hG hx hr
  have hk' : 5 ≤ k := by omega
  obtain ⟨ms,hv,hc,he,hd⟩ := Sec4_displaceAll hk' (by omega) hG (Sec4_segmentProfile_init hG hx)
  have h₀ : Sec4_compressionHoles k t [] =
      fun D => Sec4_segmentHoles k t D (Sec4_beforeCompressSlots k t D) := by
    funext D
    rw [Sec4_compressionHoles,Sec4_compressionSlots_init]
  rw [← h₀] at hd
  obtain ⟨n,s,hn,hs,hy⟩ := Place_iteration hG hC (step (by omega) ht hG hr flip) hd
  refine ⟨n,Sec4_movesProgram ms ++ s,hn,Place_prepend hG hv hc he hs,?_⟩
  rw [Sec4_runR_prepend,Sec4_compose_append_image]
  exact Place_completed hk' hG hy

end TwoThirds
