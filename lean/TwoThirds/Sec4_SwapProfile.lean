import TwoThirds.Sec4_SwapModel

/-!
# Transport of finished material by a column exchange

The ordinary color agrees at the two slots. Exchanging their material moves
the finished slot and preserves all other parts of the color profile.
-/

noncomputable section

open Set

namespace TwoThirds

open Superexponential (TwoTorus)

def Sec4_openSlot (a d : ℝ) (E : Set TwoTorus) : Set TwoTorus :=
  {z | z ∈ E ∧ a < rep z.1 ∧ rep z.1 < a + d}

def Sec4_colorProfile (ordinary finished holes : Set TwoTorus) : Set TwoTorus :=
  (finished ∩ holes) ∪ (ordinary \ holes)

structure Sec4_Exchanges (f : TwoTorus → TwoTorus) (A B : Set TwoTorus) : Prop where
  disjoint : Disjoint A B
  first : ∀ z ∈ A, f z ∈ B
  second : ∀ z ∈ B, f z ∈ A
  outside : ∀ z ∉ A ∪ B, f z = z

theorem Sec4_Exchanges.symm {f : TwoTorus → TwoTorus} {A B : Set TwoTorus}
    (h : Sec4_Exchanges f A B) : Sec4_Exchanges f B A :=
  ⟨h.disjoint.symm, h.second, h.first, by simpa only [union_comm] using h.outside⟩

theorem Sec4_Exchanges.comp {f g : TwoTorus → TwoTorus} {A B C D : Set TwoTorus}
    (hf : Sec4_Exchanges f A B) (hg : Sec4_Exchanges g C D)
    (hdis : Disjoint (A ∪ B) (C ∪ D)) :
    Sec4_Exchanges (g ∘ f) (A ∪ C) (B ∪ D) := by
  have hd := Set.disjoint_left.mp hdis
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    intro z ha hb
    rcases ha with ha | hc <;> rcases hb with hb | hd'
    · exact Set.disjoint_left.mp hf.disjoint ha hb
    · exact hd (Or.inl ha) (Or.inr hd')
    · exact hd (Or.inr hb) (Or.inl hc)
    · exact Set.disjoint_left.mp hg.disjoint hc hd'
  · intro z hz
    rcases hz with ha | hc
    · have hb := hf.first z ha
      change g (f z) ∈ B ∪ D
      rw [hg.outside _ (fun h => hd (Or.inr hb) h)]
      exact Or.inl hb
    · change g (f z) ∈ B ∪ D
      rw [hf.outside _ (fun h => hd h (Or.inl hc))]
      exact Or.inr (hg.first z hc)
  · intro z hz
    rcases hz with hb | hd'
    · have ha := hf.second z hb
      change g (f z) ∈ A ∪ C
      rw [hg.outside _ (fun h => hd (Or.inl ha) h)]
      exact Or.inl ha
    · change g (f z) ∈ A ∪ C
      rw [hf.outside _ (fun h => hd h (Or.inr hd'))]
      exact Or.inr (hg.second z hd')
  · intro z hz
    change g (f z) = z
    rw [hf.outside z, hg.outside z]
    · exact fun h => h.elim (fun h => hz (Or.inl (Or.inr h))) (fun h => hz (Or.inr (Or.inr h)))
    · exact fun h => h.elim (fun h => hz (Or.inl (Or.inl h))) (fun h => hz (Or.inr (Or.inl h)))

theorem Sec4_Exchanges.other_preimage {f : TwoTorus → TwoTorus} {A B E : Set TwoTorus}
    (hf : Sec4_Exchanges f A B) (h₁ : Disjoint E A) (h₂ : Disjoint E B) (z : TwoTorus) :
    f z ∈ E ↔ z ∈ E := by
  by_cases ha : z ∈ A
  · constructor
    · intro h
      exact False.elim (Set.disjoint_left.mp h₂ h (hf.first z ha))
    · intro h
      exact False.elim (Set.disjoint_left.mp h₁ h ha)
  by_cases hb : z ∈ B
  · constructor
    · intro h
      exact False.elim (Set.disjoint_left.mp h₁ h (hf.second z hb))
    · intro h
      exact False.elim (Set.disjoint_left.mp h₂ h hb)
  · rw [hf.outside z (by simp [mem_union, ha, hb])]

theorem Sec4_Exchanges.invariant {f : TwoTorus → TwoTorus} {A B S : Set TwoTorus}
    (hf : Sec4_Exchanges f A B) (hA : A ⊆ S) (hB : B ⊆ S) (z : TwoTorus) :
    f z ∈ S ↔ z ∈ S := by
  by_cases ha : z ∈ A
  · exact iff_of_true (hB (hf.first z ha)) (hA ha)
  by_cases hb : z ∈ B
  · exact iff_of_true (hA (hf.second z hb)) (hB hb)
  · rw [hf.outside z (by simp [mem_union, ha, hb])]

theorem Sec4_Exchanges.sameColor {f : TwoTorus → TwoTorus} {A B P Q : Set TwoTorus}
    (hf : Sec4_Exchanges f A B) (h₂ : ∀ z, (f z).2 = z.2)
    (hQ : ∀ z w : TwoTorus, z.2 = w.2 → (z ∈ Q ↔ w ∈ Q))
    (hP : ∀ z ∈ A ∪ B, z ∈ P ↔ z ∈ Q) (z : TwoTorus) :
    f z ∈ P ↔ z ∈ P := by
  by_cases ha : z ∈ A
  · exact (hP _ (Or.inr (hf.first z ha))).trans ((hQ _ _ (h₂ z)).trans (hP _ (Or.inl ha)).symm)
  by_cases hb : z ∈ B
  · exact (hP _ (Or.inl (hf.second z hb))).trans ((hQ _ _ (h₂ z)).trans (hP _ (Or.inr hb)).symm)
  · rw [hf.outside z (by simp [mem_union, ha, hb])]

theorem Sec4_swapRep {z : TwoTorus} {c : ℝ}
    (h₀ : 0 ≤ rep z.1 + c) (h₁ : rep z.1 + c < 1) :
    rep (z.1 + (c : UnitAddCircle)) = rep z.1 + c := by
  have e : z.1 + (c : UnitAddCircle) = ((rep z.1 + c : ℝ) : UnitAddCircle) := by
    rw [AddCircle.coe_add, coe_rep]
  rw [e, rep_coe_of_mem ⟨h₀, h₁⟩]

theorem Sec4_swapColumns_exchanges {E : Set TwoTorus}
    (hE : ∀ z w : TwoTorus, z.2 = w.2 → (z ∈ E ↔ w ∈ E))
    {a b d : ℝ} (hab : a + d ≤ b ∨ b + d ≤ a)
    (ha₀ : 0 ≤ a) (hb₀ : 0 ≤ b) (ha₁ : a + d ≤ 1) (hb₁ : b + d ≤ 1) :
    Sec4_Exchanges (swapColumns E a b d) (Sec4_openSlot a d E) (Sec4_openSlot b d E) := by
  classical
  have hd : Disjoint (Sec4_openSlot a d E) (Sec4_openSlot b d E) := by
    rw [Set.disjoint_left]
    rintro z ⟨_, hal, har⟩ ⟨_, hbl, hbr⟩
    rcases hab with h | h <;> linarith
  refine ⟨hd, ?_, ?_, ?_⟩
  · rintro z ⟨he, hl, hr⟩
    rw [swapColumns, if_pos ⟨he, hl, hr⟩]
    have hrep := Sec4_swapRep (z := z) (c := b - a) (by linarith) (by linarith)
    exact ⟨(hE (z.1 + ((b - a : ℝ) : UnitAddCircle), z.2) z rfl).mpr he,
      by linarith, by linarith⟩
  · rintro z hz
    have he := hz.1
    have hl := hz.2.1
    have hr := hz.2.2
    have ha : ¬ (z ∈ E ∧ a < rep z.1 ∧ rep z.1 < a + d) := fun h =>
      Set.disjoint_left.mp hd h hz
    rw [swapColumns, if_neg ha, if_pos ⟨he, hl, hr⟩]
    have hrep := Sec4_swapRep (z := z) (c := -(b - a)) (by linarith) (by linarith)
    rw [AddCircle.coe_neg, ← sub_eq_add_neg] at hrep
    exact ⟨(hE (z.1 - ((b - a : ℝ) : UnitAddCircle), z.2) z rfl).mpr he,
      by linarith, by linarith⟩
  · intro z hz
    exact if_neg (fun h => hz (Or.inl h)) |>.trans (if_neg fun h => hz (Or.inr h))

theorem Sec4_Exchanges.profile {f : TwoTorus → TwoTorus} {A B P F T : Set TwoTorus}
    (h : Sec4_Exchanges f A B) (hA : A ⊆ T) (hB : Disjoint B T)
    (hP : ∀ z, f z ∈ P ↔ z ∈ P) (hF : ∀ z, f z ∈ F ↔ z ∈ F) (z : TwoTorus) :
    f z ∈ Sec4_colorProfile P F ((T \ A) ∪ B) ↔ z ∈ Sec4_colorProfile P F T := by
  have hT : f z ∈ (T \ A) ∪ B ↔ z ∈ T := by
    by_cases ha : z ∈ A
    · exact iff_of_true (Or.inr (h.first z ha)) (hA ha)
    by_cases hb : z ∈ B
    · have hn : f z ∉ (T \ A) ∪ B := by
        rintro (hn | hn)
        · exact hn.2 (h.second z hb)
        · exact Set.disjoint_left.mp h.disjoint (h.second z hb) hn
      exact iff_of_false hn (fun ht => Set.disjoint_left.mp hB hb ht)
    · rw [h.outside z (by simp [mem_union, ha, hb])]
      simp [mem_union, mem_sdiff, ha, hb]
  exact or_congr (and_congr (hF z) hT) (and_congr (hP z) (not_congr hT))

end TwoThirds
