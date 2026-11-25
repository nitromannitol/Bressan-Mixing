import Bressan.PairsQuotient

/-! Every original guarded ticket as a Haar-measure-preserving unit-torus letter. -/
noncomputable section
namespace Bressan.Pairs
open Set MeasureTheory Bressan.Schedule Bressan.Repair
variable (P : ℝ) [hP : Fact (0<P)]

omit hP in
theorem exchange_box {B : ℤ} (hB : 64 ≤ B) (bp : 0 < B) {i top : ℕ} {n : ℤ}
    (fit : P=(period B top:ℝ)) (hc : (i,n) ∈ Ticket.columns B top) (a : ℝ × AddCircle P) :
    (strips B bp i n).exchange a ∈ fundamentalStrip P ↔ a ∈ fundamentalStrip P := by
  have ⟨ht,hn,he⟩ := (Ticket.mem_columns bp top i n).mp hc
  have far := far_inside hB ht n he
  have hr := radius_pos bp i
  have htop := radius_pos bp top
  have lo : 0 < edge B i n - 2*radius B i := by
    unfold edge; nlinarith [mul_nonneg (show 0 ≤ n-1 by omega) hr.le]
  have hi : farLeft B i n+2*radius B i ≤ period B top := by unfold back at far; omega
  have l : (0:ℝ) < (strips B bp i n).left := by change (0:ℝ) < ((edge B i n - 2*radius B i:ℤ):ℝ); exact_mod_cast lo
  have r : (strips B bp i n).far+(strips B bp i n).width ≤ P := by
    rw [fit]; change (farLeft B i n:ℝ)+((2*radius B i:ℤ):ℝ) ≤ _
    exact_mod_cast hi
  let s := strips B bp i n
  have sub : Prod.fst ⁻¹' s.active ⊆ fundamentalStrip P := by
    intro x h
    rcases h with h|h
    · exact ⟨l.trans_le h.1,h.2.le.trans (s.apart.trans ((le_add_of_nonneg_right s.width_pos.le).trans r))⟩
    · exact ⟨l.trans_le (((le_add_of_nonneg_right s.width_pos.le).trans s.apart).trans h.1),h.2.le.trans r⟩
  have confined := (s.exchange_confined (Y := AddCircle P)).mono sub
  by_cases h : a ∈ fundamentalStrip P
  · exact iff_of_true (confined.1 h) h
  · rw [confined.2 _ h]

theorem ticket_box {B : ℤ} (hB : 64 ≤ B) (bp : 0 < B) (d : AddCircle P) (top : ℕ)
    (fit : P=(period B top:ℝ)) (t : Ticket) (ht : t ∈ Ticket.population B top)
    (p : ℝ × AddCircle P) :
    Ticket.execute bp (actualRotations P bp) d top ∅ [t] p ∈ fundamentalStrip P ↔ p ∈ fundamentalStrip P := by
  cases t with
  | shear t => rfl
  | opening i n =>
    have hc := (Ticket.mem_opening ..).mp ht
    rw [Ticket.execute_open,if_neg (Finset.notMem_empty _)]
    change (strips B bp i n).exchange ((actualRotations P bp).turn i n p) ∈ fundamentalStrip P ↔ _
    rw [exchange_box P hB bp fit hc]
    exact actualTurn_box P bp fit hc p
  | restore i n =>
    rw [Ticket.execute_restore,if_neg (Finset.notMem_empty _)]
    exact exchange_box P hB bp fit ((Ticket.mem_restore ..).mp ht) p

private def measurableOfEquiv (e : Torus ≃ Torus) (h : Measurable e) : Torus ≃ᵐ Torus where
  toEquiv := e
  measurable_toFun := h
  measurable_invFun := by
    intro s hs
    rw [← e.image_eq_preimage_symm]
    exact (h.measurableEmbedding e.injective).measurableSet_image.mpr hs

def descendRaw (f : (ℝ × AddCircle P) → (ℝ × AddCircle P)) (bij : Function.Bijective f)
    (hm : MeasurePreserving f volume volume)
    (box : ∀ a, f a ∈ fundamentalStrip P ↔ a ∈ fundamentalStrip P) : Torus ≃ᵐ Torus :=
  let e := Equiv.ofBijective f bij
  measurableOfEquiv
    { toFun := fun q => rawTorus P (f (torusRaw P q))
      invFun := fun q => rawTorus P (e.symm (torusRaw P q))
      left_inv := by
        intro q
        have h := (box _).mpr (torusRaw_box P q)
        dsimp only
        rw [torusRaw_rawTorus P _ h]
        exact (congrArg (rawTorus P) (e.symm_apply_apply _)).trans (rawTorus_torusRaw P q)
      right_inv := by
        intro q
        have h : e.symm (torusRaw P q) ∈ fundamentalStrip P := (box _).mp (by
          change e (e.symm _) ∈ _; rw [e.apply_symm_apply]; exact torusRaw_box P q)
        dsimp only
        rw [torusRaw_rawTorus P _ h]
        exact (congrArg (rawTorus P) (e.apply_symm_apply _)).trans (rawTorus_torusRaw P q) }
    ((rawTorus_measurable P).comp (hm.measurable.comp (torusRaw_preserving P).measurable))

theorem descendRaw_preserving (f : (ℝ × AddCircle P) → (ℝ × AddCircle P)) (bij : Function.Bijective f)
    (hm : MeasurePreserving f volume volume)
    (box : ∀ a, f a ∈ fundamentalStrip P ↔ a ∈ fundamentalStrip P) :
    MeasurePreserving (descendRaw P f bij hm box) volume volume := by
  have pre : f ⁻¹' fundamentalStrip P = fundamentalStrip P := Set.ext box
  have law := hm.restrict_preimage (measurable_fst measurableSet_Ioc : MeasurableSet (fundamentalStrip P))
  change MeasurePreserving f (volume.restrict (f ⁻¹' fundamentalStrip P)) (volume.restrict (fundamentalStrip P)) at law
  rw [pre] at law
  exact (rawTorus_preserving P).comp ((law.smul_measure (areaFactor P)).comp (torusRaw_preserving P))

def quotientTicket {B : ℤ} (hB : 64 ≤ B) (bp : 0 < B) (d : AddCircle P) (top : ℕ)
    (fit : P=(period B top:ℝ)) (t : Ticket) : Torus ≃ᵐ Torus :=
  if ht : t ∈ Ticket.population B top then
    descendRaw P _ (ticket_bijective P bp d top ∅ t) (ticket_preserving P bp d top ∅ t)
      (ticket_box P hB bp d top fit t ht)
  else MeasurableEquiv.refl _

theorem quotientTicket_preserving {B : ℤ} (hB : 64 ≤ B) (bp : 0 < B) (d : AddCircle P) (top : ℕ)
    (fit : P=(period B top:ℝ)) (t : Ticket) :
    MeasurePreserving (quotientTicket P hB bp d top fit t) volume volume := by
  classical
  by_cases ht : t ∈ Ticket.population B top
  · rw [quotientTicket,dif_pos ht]; exact descendRaw_preserving ..
  · rw [quotientTicket,dif_neg ht]; exact MeasurePreserving.id _

theorem torusRaw_quotientTicket {B : ℤ} (hB : 64 ≤ B) (bp : 0 < B) (d : AddCircle P) (top : ℕ)
    (fit : P=(period B top:ℝ)) (t : Ticket) (ht : t ∈ Ticket.population B top) (q : Torus) :
    torusRaw P (quotientTicket P hB bp d top fit t q) =
      Ticket.execute bp (actualRotations P bp) d top ∅ [t] (torusRaw P q) := by
  rw [quotientTicket,dif_pos ht]
  apply torusRaw_rawTorus
  exact (ticket_box P hB bp d top fit t ht _).mpr (torusRaw_box P q)

end Bressan.Pairs
