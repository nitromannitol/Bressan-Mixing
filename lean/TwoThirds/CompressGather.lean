import TwoThirds.CompressPacking3

/-!
# Lemma 3.2, the gathering (`.tex` line 368)

* Exchanges by the same vector with disjoint supports compose to the exchange of the unions
  (`Compress_ex_comp`).
* Rows exchanged at several horizontal positions at once (`Compress_cols_ex`): one round of the
  gathering, in which the first part of each pair of adjacent columns is exchanged with the material
  just to the left of the second part.
-/

noncomputable section

open Set MeasureTheory

namespace TwoThirds

open Superexponential (TwoTorus column)

/-- Two exchanges by the same vector, with disjoint supports and each mapping its sets onto each
other, compose to the exchange of the unions. -/
theorem Compress_ex_comp {A A' B B' : Set TwoTorus} {v : TwoTorus}
    (hd : ∀ z, z ∈ A ∪ A' → z ∉ B ∪ B') (hv : ∀ z ∈ A, z + v ∈ A') (hv' : ∀ z ∈ A', z - v ∈ A)
    (z : TwoTorus) : exchange B B' v (exchange A A' v z) = exchange (A ∪ B) (A' ∪ B') v z := by
  by_cases h1 : z ∈ A
  · have h2 := hd _ (Or.inr (hv z h1))
    rw [ex_left h1, ex_none (fun h => h2 (Or.inl h)) (fun h => h2 (Or.inr h)),
      ex_left (Or.inl h1)]
  by_cases h3 : z ∈ A'
  · have h2 := hd _ (Or.inl (hv' z h3))
    have h4 : z ∉ B := fun h => hd z (Or.inr h3) (Or.inl h)
    rw [ex_right h1 h3, ex_none (fun h => h2 (Or.inl h)) (fun h => h2 (Or.inr h)),
      ex_right (fun h => h.elim h1 h4) (Or.inl h3)]
  · rw [ex_none h1 h3]
    by_cases h5 : z ∈ B
    · rw [ex_left h5, ex_left (Or.inr h5)]
    by_cases h6 : z ∈ B'
    · rw [ex_right h5 h6, ex_right (fun h => h.elim h1 h5) (Or.inr h6)]
    · rw [ex_none h5 h6, ex_none (fun h => h.elim h1 h5) (fun h => h.elim h3 h6)]

/-- The union of the rows `Compress_rows b w y₀ t ks`, `b ∈ bs`. -/
def Compress_cols (bs : List ℝ) (w y₀ t : ℝ) (ks : List ℕ) : Set TwoTorus :=
  {z | ∃ b ∈ bs, z ∈ Compress_rows b w y₀ t ks}

theorem Compress_rows_x {b w y₀ t : ℝ} {ks : List ℕ} {z : TwoTorus} (hb : 0 ≤ b) (hbw : b + w ≤ 1)
    (hy₀ : 0 ≤ y₀) (ht : 0 ≤ t) (htop : ∀ k ∈ ks, y₀ + k * t + t ≤ 1)
    (hz : z ∈ Compress_rows b w y₀ t ks) : b < rep z.1 ∧ rep z.1 < b + w := by
  obtain ⟨k, hk, hz⟩ := hz
  exact ((Compress_mem_rect hb hbw (add_nonneg hy₀ (mul_nonneg (Nat.cast_nonneg k) ht))
    (htop k hk)).1 hz).1

theorem Compress_cols_nil (w y₀ t : ℝ) (ks : List ℕ) (z : TwoTorus) :
    z ∉ Compress_cols [] w y₀ t ks := by
  rintro ⟨b, hb, -⟩
  simp at hb

theorem Compress_cols_cons (b : ℝ) (bs : List ℝ) (w y₀ t : ℝ) (ks : List ℕ) :
    Compress_cols (b :: bs) w y₀ t ks = Compress_rows b w y₀ t ks ∪ Compress_cols bs w y₀ t ks := by
  ext z
  simp [Compress_cols]

/-- Rows exchanged with their translates by `X` at the horizontal positions `bs`, whose windows
`(b, b + X + w)` are disjoint, by Lemma 2.1 at each height: cost `|bs| |ks| 20 w X`. -/
theorem Compress_cols_ex {X w t y₀ : ℝ} {ks : List ℕ} (hnd : ks.Nodup) (ht : 0 < t)
    (htw : t ≤ w) (hwX : w ≤ X) (hy₀ : 0 ≤ y₀) (htop : ∀ k ∈ ks, y₀ + k * t + t ≤ 1) :
    ∀ bs : List ℝ, (∀ b ∈ bs, 0 ≤ b ∧ b + X + w ≤ 1) →
      bs.Pairwise (fun b b' => b + X + w ≤ b' ∨ b' + X + w ≤ b) →
      ∃ ms : List Move, (∀ μ ∈ ms, μ.IsHalf ∧ μ.Valid) ∧
        totalCost ms ≤ bs.length * (ks.length * (20 * w * X)) ∧
        (∀ a c, (∀ b ∈ bs, a ≤ b ∧ b + X + w ≤ c) → Compress_Local a c ms) ∧
        ∀ᵐ z, compose ms z = exchange (Compress_cols bs w y₀ t ks)
          (Compress_cols (bs.map (· + X)) w y₀ t ks) (pt X 0) z
  | [], _, _ => ⟨[], by simp, by simp [totalCost_nil], fun _ _ _ _ _ => rfl, ae_of_all _ fun z =>
      (ex_none (Compress_cols_nil _ _ _ _ z) (Compress_cols_nil _ _ _ _ z)).symm⟩
  | b :: bs, hb, hsep => by
    rw [List.pairwise_cons] at hsep
    obtain ⟨hb₀, hb₁⟩ := hb b List.mem_cons_self
    obtain ⟨m₁, v₁, c₁, f₁, a₁⟩ := Compress_rows_ex (b := b) (X := X) (w := w) (t := t) (y₀ := y₀)
      hnd ht htw hwX hb₀ hb₁ hy₀ htop
    obtain ⟨m₂, v₂, c₂, f₂, a₂⟩ := Compress_cols_ex hnd ht htw hwX hy₀ htop bs
      (fun b' h => hb b' (List.mem_cons_of_mem _ h)) hsep.2
    refine ⟨m₁ ++ m₂, fun μ h => (List.mem_append.1 h).elim (v₁ μ) (v₂ μ), ?_, ?_, ?_⟩
    · rw [totalCost_append, List.length_cons]
      push_cast
      linarith
    · intro a c h
      obtain ⟨h₁, h₂⟩ := h b List.mem_cons_self
      exact (f₁.mono h₁ h₂).append (f₂ a c fun x hx => h x (List.mem_cons_of_mem _ hx))
    · have hxb : ∀ z, z ∈ Compress_rows b w y₀ t ks ∪ Compress_rows (b + X) w y₀ t ks →
          b < rep z.1 ∧ rep z.1 < b + X + w := by
        rintro z (h | h)
        · have := Compress_rows_x hb₀ (by linarith) hy₀ ht.le htop h
          constructor <;> linarith [this.1, this.2]
        · have := Compress_rows_x (by linarith) hb₁ hy₀ ht.le htop h
          constructor <;> linarith [this.1, this.2]
      have hd : ∀ z, z ∈ Compress_rows b w y₀ t ks ∪ Compress_rows (b + X) w y₀ t ks →
          z ∉ Compress_cols bs w y₀ t ks ∪ Compress_cols (bs.map (· + X)) w y₀ t ks := by
        intro z hz hz'
        obtain ⟨x₁, x₂⟩ := hxb z hz
        have key : ∃ b' ∈ bs, b' < rep z.1 ∧ rep z.1 < b' + X + w := by
          rcases hz' with ⟨b', hb', h⟩ | ⟨b'', hb'', h⟩
          · obtain ⟨h0, h1⟩ := hb b' (List.mem_cons_of_mem _ hb')
            have := Compress_rows_x h0 (by linarith) hy₀ ht.le htop h
            exact ⟨b', hb', this.1, by linarith [this.2]⟩
          · obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hb''
            obtain ⟨h0, h1⟩ := hb b' (List.mem_cons_of_mem _ hb')
            have := Compress_rows_x (by linarith) h1 hy₀ ht.le htop h
            exact ⟨b', hb', by linarith [this.1], this.2⟩
        obtain ⟨b', hb', y₁, y₂⟩ := key
        rcases hsep.1 b' hb' with h | h <;> linarith
      have hv : ∀ z ∈ Compress_rows b w y₀ t ks, z + pt X 0 ∈ Compress_rows (b + X) w y₀ t ks :=
        fun z ⟨k, hk, h⟩ => ⟨k, hk, add_mem_rect X h⟩
      have hv' : ∀ z ∈ Compress_rows (b + X) w y₀ t ks, z - pt X 0 ∈ Compress_rows b w y₀ t ks :=
        fun z ⟨k, hk, h⟩ => ⟨k, hk, by have := sub_mem_rect X h; rwa [add_sub_cancel_right] at this⟩
      have key := ae_comp3 (f₃ := id) (g₃ := id)
        (measurePreserving_compose fun μ h => (v₁ μ h).1)
        (measurePreserving_compose fun μ h => (v₂ μ h).1) a₁ a₂ Filter.EventuallyEq.rfl
      filter_upwards [key] with z hz
      simp only [Function.comp_apply, id_eq] at hz
      rw [compose_append, hz, Compress_ex_comp hd hv hv', List.map_cons, Compress_cols_cons,
        Compress_cols_cons]

end TwoThirds
