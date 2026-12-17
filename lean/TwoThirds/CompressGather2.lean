import TwoThirds.CompressGather

/-!
# Lemma 3.2: the two centres are translates (`.tex` line 366, "in the same order at both centres")

* Rectangles under translation, inclusion and horizontal separation (`Compress_add_rect`,
  `Compress_rect_mono`, `Compress_rect_disj`).
* Exchanges, rows and packing rounds commute with horizontal translations
  (`Compress_ex_trans`, `Compress_rows_trans`, `Compress_packStep_trans`, `Compress_packAll_trans`):
  the packing at `edge 1 = edge 0 + c` is the translate by `c` of the packing at `edge 0`.
-/

noncomputable section

open Set MeasureTheory

namespace TwoThirds

open Superexponential (TwoTorus column)

theorem Compress_add_rect {x y w t a b : ℝ} {z : TwoTorus} (hz : z ∈ rect x y w t) :
    z + pt a b ∈ rect (x + a) (y + b) w t := by
  obtain ⟨p, q, ⟨h₁, h₂⟩, ⟨h₃, h₄⟩, rfl⟩ := exists_of_mem_rect hz
  rw [← pt_add]
  exact pt_mem_rect (by linarith) (by linarith) (by linarith) (by linarith)

theorem Compress_rect_mono {x y w t x' y' w' t' : ℝ} (h₁ : x ≤ x') (h₂ : x' + w' ≤ x + w)
    (h₃ : y ≤ y') (h₄ : y' + t' ≤ y + t) : rect x' y' w' t' ⊆ rect x y w t := by
  intro z hz
  obtain ⟨p, q, ⟨a₁, a₂⟩, ⟨a₃, a₄⟩, rfl⟩ := exists_of_mem_rect hz
  exact pt_mem_rect (by linarith) (by linarith) (by linarith) (by linarith)

/-- Rectangles whose horizontal sides lie in a common interval of length one, one to the left of
the other, are disjoint, at any heights. -/
theorem Compress_rect_disj {x y w t x' y' w' t' : ℝ} (h₁ : x + w ≤ x') (h₂ : x' + w' ≤ x + 1)
    {z : TwoTorus} (hz : z ∈ rect x y w t) (hz' : z ∈ rect x' y' w' t') : False := by
  obtain ⟨a, b, ⟨ha₁, ha₂⟩, -, rfl⟩ := exists_of_mem_rect hz
  obtain ⟨a', b', ⟨ha₁', ha₂'⟩, -, he⟩ := exists_of_mem_rect hz'
  obtain ⟨⟨n, hn⟩, -⟩ := pt_eq_iff.1 he
  have h0 : (n : ℝ) < 0 := by rw [← hn]; linarith
  have h1 : (-1 : ℝ) < n := by rw [← hn]; linarith
  have : n < 0 := by exact_mod_cast h0
  have : -1 < n := by exact_mod_cast h1
  omega

/-- An exchange of translated sets is the translate of the exchange. -/
theorem Compress_ex_trans {P Q P' Q' : Set TwoTorus} {v c : TwoTorus}
    (hP : ∀ z, z + c ∈ P' ↔ z ∈ P) (hQ : ∀ z, z + c ∈ Q' ↔ z ∈ Q) (z : TwoTorus) :
    exchange P' Q' v (z + c) = exchange P Q v z + c := by
  by_cases h1 : z ∈ P
  · rw [ex_left ((hP z).2 h1), ex_left h1]
    abel
  by_cases h2 : z ∈ Q
  · rw [ex_right (mt (hP z).1 h1) ((hQ z).2 h2), ex_right h1 h2]
    abel
  · rw [ex_none (mt (hP z).1 h1) (mt (hQ z).1 h2), ex_none h1 h2]

theorem Compress_rows_trans {b w y₀ t c : ℝ} {ks : List ℕ} {z : TwoTorus} :
    z + pt c 0 ∈ Compress_rows (b + c) w y₀ t ks ↔ z ∈ Compress_rows b w y₀ t ks := by
  constructor
  · rintro ⟨k, hk, h⟩
    refine ⟨k, hk, ?_⟩
    have := sub_mem_rect c h
    rwa [add_sub_cancel_right, add_sub_cancel_right] at this
  · rintro ⟨k, hk, h⟩
    exact ⟨k, hk, add_mem_rect c h⟩

theorem Compress_down_trans (θ c : ℝ) (z : TwoTorus) : down θ (z + pt c 0) = down θ z + pt c 0 := by
  refine Prod.ext rfl ?_
  simp only [down, pt, Prod.snd_add]
  simp

/-- A packing round at `α + c` is the translate by `c` of the round at `α`. -/
theorem Compress_packStep_trans (α g u y₀ d θ c : ℝ) (ks : List ℕ) (z : TwoTorus) :
    Compress_packStep (α + c) g u y₀ d θ ks (z + pt c 0) =
      Compress_packStep α g u y₀ d θ ks z + pt c 0 := by
  unfold Compress_packStep
  simp only [Function.comp_apply]
  have r : ∀ b b' : ℝ, b' = b + c → ∀ y : ℝ, ∀ w, w + pt c 0 ∈ Compress_rows b' u y u ks ↔
      w ∈ Compress_rows b u y u ks := fun b b' e y w => by rw [e]; exact Compress_rows_trans
  have rd : ∀ w, w + pt c 0 ∈ {w | down θ w ∈ Compress_rows (α + c) u (y₀ + d) u ks} ↔
      w ∈ {w | down θ w ∈ Compress_rows α u (y₀ + d) u ks} := fun w => by
    show down θ (w + pt c 0) ∈ Compress_rows (α + c) u (y₀ + d) u ks ↔
      down θ w ∈ Compress_rows α u (y₀ + d) u ks
    rw [Compress_down_trans]
    exact Compress_rows_trans
  rw [Compress_ex_trans (r (α - g - u) _ (by ring) _) rd,
    Compress_ex_trans (r (α - g - 2 * u) _ (by ring) _) (r α _ rfl _)]

/-- The packing at `α + c` is the translate by `c` of the packing at `α`. -/
theorem Compress_packAll_trans (α g B s H c : ℝ) (κ σ : ℕ) (R : ℕ) (z : TwoTorus) :
    Compress_packAll (α + c) g B s H κ σ R (z + pt c 0) =
      Compress_packAll α g B s H κ σ R z + pt c 0 := by
  induction R generalizing z with
  | zero => rfl
  | succ r ih =>
    simp only [Compress_packAll, Function.comp_apply]
    rw [ih, Compress_packStep_trans]

/-! ## The conjugation identity -/

/-- `.tex` line 368, the cross exchange conjugated by the packing and gathering at both centres:
let `Φ₀` and its inverse `Ψ₀` move only the window `W₀`, and `Φ₁`, `Ψ₁` be their translates by `c`,
moving only `W₁ = W₀ + c`, disjoint from `W₀`. Then exchanging `G ⊆ W₀` with `G + c` between
`Φ₁ ∘ Φ₀` and `Ψ₀ ∘ Ψ₁` exchanges `{z | Φ₀ z ∈ G}` with its translate by `c`. -/
theorem Compress_conj {Φ₀ Φ₁ Ψ₀ Ψ₁ : TwoTorus → TwoTorus} {W₀ W₁ G : Set TwoTorus} {c : TwoTorus}
    (hW : ∀ z ∈ W₀, z ∉ W₁) (hWc : ∀ z, z + c ∈ W₁ ↔ z ∈ W₀)
    (h₀ : ∀ z ∉ W₀, Φ₀ z = z) (h₀' : ∀ z ∉ W₀, Ψ₀ z = z) (m₀ : ∀ z ∈ W₀, Φ₀ z ∈ W₀)
    (inv₀ : ∀ z, Ψ₀ (Φ₀ z) = z) (h₁ : ∀ z ∉ W₁, Φ₁ z = z) (h₁' : ∀ z ∉ W₁, Ψ₁ z = z)
    (tr : ∀ z, Φ₁ (z + c) = Φ₀ z + c) (tr' : ∀ z, Ψ₁ (z + c) = Ψ₀ z + c) (hG : G ⊆ W₀)
    (z : TwoTorus) :
    Ψ₀ (Ψ₁ (exchange G {w | w - c ∈ G} c (Φ₁ (Φ₀ z)))) =
      exchange {z | Φ₀ z ∈ G} {z | Φ₀ (z - c) ∈ G} c z := by
  have inW : ∀ y, Φ₀ y ∈ G → y ∈ W₀ := fun y h => by
    by_contra hy
    rw [h₀ y hy] at h
    exact hy (hG h)
  have notG' : ∀ w ∈ W₀, w ∉ {w | w - c ∈ G} := fun w hw h => by
    have : w - c + c ∈ W₁ := (hWc _).2 (hG h)
    rw [sub_add_cancel] at this
    exact hW w hw this
  by_cases c1 : Φ₀ z ∈ G
  · have hz := inW z c1
    rw [h₁ _ (hW _ (m₀ z hz)), ex_left c1, tr', inv₀,
      h₀' _ (fun h => hW _ h ((hWc z).2 hz)), ex_left (show z ∈ {z | Φ₀ z ∈ G} from c1)]
  by_cases c2 : Φ₀ (z - c) ∈ G
  · have hy := inW _ c2
    have hz1 : z ∈ W₁ := by rw [← sub_add_cancel z c]; exact (hWc _).2 hy
    have hz0 : z ∉ W₀ := fun h => hW z h hz1
    have e : Φ₁ z = Φ₀ (z - c) + c := by rw [← tr, sub_add_cancel]
    have hn : Φ₀ (z - c) + c ∉ G := fun h => hW _ (hG h) ((hWc _).2 (m₀ _ hy))
    have hm : Φ₀ (z - c) + c ∈ {w | w - c ∈ G} := by
      show Φ₀ (z - c) + c - c ∈ G
      rwa [add_sub_cancel_right]
    rw [h₀ z hz0, e, ex_right hn hm, add_sub_cancel_right, h₁' _ (hW _ (m₀ _ hy)), inv₀,
      ex_right (show z ∉ {z | Φ₀ z ∈ G} from c1) (show z ∈ {z | Φ₀ (z - c) ∈ G} from c2)]
  · rw [ex_none (show z ∉ {z | Φ₀ z ∈ G} from c1) (show z ∉ {z | Φ₀ (z - c) ∈ G} from c2)]
    have back : ∀ w, Ψ₁ (Φ₁ w) = w := fun w => by
      by_cases hw : w ∈ W₁
      · rw [← sub_add_cancel w c, tr, tr', inv₀]
      · rw [h₁ w hw, h₁' w hw]
    by_cases hz : z ∈ W₀
    · have hw := m₀ z hz
      rw [h₁ _ (hW _ hw), ex_none c1 (notG' _ hw), ← h₁ _ (hW _ hw), back, inv₀]
    · rw [h₀ z hz]
      have hnG : Φ₁ z ∉ G ∧ Φ₁ z ∉ {w | w - c ∈ G} := by
        by_cases hz1 : z ∈ W₁
        · have hy : z - c ∈ W₀ := (hWc _).1 (by rwa [sub_add_cancel])
          have e : Φ₁ z = Φ₀ (z - c) + c := by rw [← tr, sub_add_cancel]
          rw [e]
          refine ⟨fun h => hW _ (hG h) ((hWc _).2 (m₀ _ hy)), fun h => c2 ?_⟩
          have : Φ₀ (z - c) + c - c ∈ G := h
          rwa [add_sub_cancel_right] at this
        · rw [h₁ z hz1]
          exact ⟨fun h => hz (hG h), fun h => hz1 (by
            have : z - c + c ∈ W₁ := (hWc _).2 (hG h)
            rwa [sub_add_cancel] at this)⟩
      rw [ex_none hnG.1 hnG.2, back, h₀' z hz]

end TwoThirds
