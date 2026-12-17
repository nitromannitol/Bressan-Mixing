import TwoThirds.CompressSafety
import TwoThirds.CompressRound

/-!
# Lemma 3.2: the assembly (`.tex` lines 366, 368)

The steps of the construction, in order: σ, the packing and the gathering at the first centre,
the packing and the gathering at the second centre (the same order at both centres, `.tex` line
366), the cross exchange χ, the gathering and the packing undone at the second centre, then at the
first, and σ again (line 368). Each part is a segment (`Compress_Seg`): steps that are valid, have
good offsets, cross each column a bounded number of times, and equal a target map modulo `H`
almost everywhere, the target commuting with the moves by multiples of `H`. Segments compose
(`Compress_Seg_append`), and the composed target is `compressTarget` off null lines
(`Compress_target_pt`), which gives `Compress_route`.

The packing also acts on ℛᶜ, where it is undone; the construction of tex 366
restricted to ℛ is unchanged.
-/

noncomputable section

open Set MeasureTheory

namespace TwoThirds

open Superexponential (TwoTorus column)

/-- A segment of the construction. -/
def Compress_Seg (H V e : ℝ) (edge : Fin 2 → ℝ) (n₀ n₁ : ℕ) (C : ℝ) (vs : List VStep)
    (f : TwoTorus → TwoTorus) : Prop :=
  Compress_Good H V e vs ∧ vs.countP (VStep.across 0) ≤ n₀ ∧ vs.countP (VStep.across 1) ≤ n₁ ∧
    (vs.map VStep.cost).sum ≤ C ∧ Compress_EqH H (compose (vs.flatMap (VStep.moves H edge))) f ∧
    ∀ (j : ℤ) w, f (up (j * H) w) = up (j * H) (f w)

theorem Compress_Seg_append {H V e : ℝ} {edge : Fin 2 → ℝ} {n₀ n₁ m₀ m₁ : ℕ} {C D : ℝ}
    {vs ws : List VStep} {f g : TwoTorus → TwoTorus} (h₁ : Compress_Seg H V e edge n₀ n₁ C vs f)
    (h₂ : Compress_Seg H V e edge m₀ m₁ D ws g) :
    Compress_Seg H V e edge (n₀ + m₀) (n₁ + m₁) (C + D) (vs ++ ws) (g ∘ f) := by
  obtain ⟨g₁, a₁, b₁, c₁, e₁, u₁⟩ := h₁
  obtain ⟨g₂, a₂, b₂, c₂, e₂, u₂⟩ := h₂
  refine ⟨Compress_Good_append g₁ g₂, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.countP_append]
    omega
  · rw [List.countP_append]
    omega
  · rw [List.map_append, List.sum_append]
    linarith
  · have ecomp : compose ((vs ++ ws).flatMap (VStep.moves H edge)) =
        compose (ws.flatMap (VStep.moves H edge)) ∘ compose (vs.flatMap (VStep.moves H edge)) := by
      funext z
      rw [List.flatMap_append, compose_append]
      rfl
    rw [ecomp]
    exact Compress_EqH_comp (Compress_steps_mp H edge g₁.2.2) e₁ e₂ u₂
  · intro j w
    simp only [Function.comp_apply]
    rw [u₁, u₂]

theorem Compress_Seg_moves (H V e : ℝ) (edge : Fin 2 → ℝ) {ms : List Move} {C : ℝ}
    {f : TwoTorus → TwoTorus} (hv : ∀ μ ∈ ms, μ.IsHalf ∧ μ.Valid) (hc : totalCost ms ≤ C)
    (ha : ∀ᵐ z, compose ms z = f z) (hu : ∀ (j : ℤ) w, f (up (j * H) w) = up (j * H) (f w)) :
    Compress_Seg H V e edge 0 0 C (ms.map VStep.move) f := by
  refine ⟨Compress_Good_moves H V e hv, ?_, ?_, by rw [Compress_cost_moves]; exact hc, ?_, hu⟩
  · exact (Compress_Across_moves 0 ms 0).trans (by simp)
  · exact (Compress_Across_moves 0 ms 1).trans (by simp)
  · rw [Compress_flatMap_move]
    exact Compress_EqH_of_ae ha

/-- The gathering and its undo as segments. -/
theorem Compress_gather_seg (H V e : ℝ) (edge : Fin 2 → ℝ) {x₀ B a s tp : ℝ}
    {σ κp Nb κ η : ℕ} (ha : 0 < a) (h2a : 2 * a ≤ B) (hx₀ : 0 ≤ x₀) (hx₁ : x₀ + s ≤ 1)
    (hs : (2 : ℝ) ^ σ * B = s) (htp : 0 < tp) (hta : tp ≤ a) (hat : a ≤ 2 * tp)
    (hBt : B = Nb * tp) (hNb : 0 < Nb) (hKs : ((2 ^ (κ - σ) : ℕ) : ℝ) * s = 1)
    (hlt : ∀ k ∈ Compress_ksC κ σ, k < 2 ^ (κ - σ)) (hκp : (2 : ℝ) ^ κp * tp = 1)
    (hσκ : σ ≤ κp) (hL : ((Compress_ksC κ σ).length : ℝ) * s * 2 ^ σ ≤ 1)
    (hHus : ((2 ^ (η - σ) : ℕ) : ℝ) * s = H) (hPHu : 2 ^ σ ∣ 2 ^ (η - σ))
    (hHK : 2 ^ (η - σ) ∣ 2 ^ (κ - σ))
    {lo hi : ℝ} {avoid : Set ℝ} (hlo : lo ≤ x₀) (hhi : x₀ + s ≤ hi)
    (hsafe : ∀ x ∈ avoid, x ≤ x₀ ∨ x₀ + s ≤ x) :
    ∃ vs vs' : List VStep, Compress_Blocks lo hi avoid vs ∧ Compress_Blocks lo hi avoid vs' ∧
      Compress_Seg H V e edge 0 0 (σ * (20 * B)) vs
        (Compress_gAll x₀ B a s σ (Compress_ksC κ σ) σ) ∧
      Compress_Seg H V e edge 0 0 (σ * (20 * B)) vs'
        (Compress_gInvAll x₀ B a s σ (Compress_ksC κ σ) σ) := by
  obtain ⟨ms, ms', v, v', c, c', f, f', a₁, a₂⟩ := Compress_gather_moves (x₀ := x₀) (ks := Compress_ksC κ σ)
    ha h2a hx₀ hx₁ hs htp hta hat hBt hNb hKs hlt hκp hσκ hL σ le_rfl
  have up := fun (j : ℤ) w => Compress_gAll_up (x₀ := x₀) (B := B) (a := a) (σ := σ)
    (K := 2 ^ (κ - σ)) (Hu := 2 ^ (η - σ)) (P := 2 ^ σ) (Q := 2 ^ (σ - σ)) hKs hHus hPHu hHK σ j w
  obtain ⟨fix, _, fix', _⟩ := Compress_gAll_win (ks := Compress_ksC κ σ) ha h2a hs hx₀ hx₁
    le_rfl le_rfl σ le_rfl
  have out : ∀ z : TwoTorus, rep z.1 ∈ avoid → z ∉ Compress_W x₀ (x₀ + s) := by
    rintro z hz ⟨h1,h2⟩
    rcases hsafe _ hz with h | h <;> linarith
  refine ⟨_, _, .moves (f.mono hlo hhi) ?_, .moves (f'.mono hlo hhi) ?_,
    Compress_Seg_moves H V e edge v c a₁ (fun j w => (up j w).1),
    Compress_Seg_moves H V e edge v' c' a₂ (fun j w => (up j w).2)⟩
  · filter_upwards [a₁] with z hz hav
    exact hz.trans (fix z (out z hav))
  · filter_upwards [a₂] with z hz hav
    exact hz.trans (fix' z (out z hav))

/-- The construction, with the parameters as hypotheses. -/
theorem Compress_route (k t : ℕ) {l d d' r g B s τ tp α₀ c : ℝ}
    {κ η σ NB Na κτ κp Nb n : ℕ} {ng : ℤ}
    (hτ : 0 < τ) (hB : 0 < B) (hBτ : B = NB * τ) (haτ : 2 * d = Na * τ) (hNa : 0 < Na)
    (hgτ : g = ng * τ) (h2a : 2 * (2 * d) ≤ B) (hg : 0 ≤ g) (hgB : g ≤ B)
    (hK : (2 : ℝ) ^ κ * B = 1) (hH : (2 : ℝ) ^ η * B = Par.H k t) (hs : (2 : ℝ) ^ σ * B = s)
    (hση : 2 * σ + 2 ≤ η) (hηκ : η ≤ κ) (hτ1 : (2 : ℝ) ^ κτ * τ = 1)
    (hn : 0 < n) (hdn : d = n * (Par.w k t / 2)) (hnk : 2 * n ≤ 2 ^ (2 * k + 24))
    (hd : 0 < d) (hl : 0 ≤ l - d) (o1 : l + d ≤ α₀ - g - 2 * d)
    (o2 : α₀ - g - 2 * d + 2 * d ≤ l + r - 2 * d - d')
    (o3 : l + r - 2 * d - d' + d ≤ l + r + d + d') (o4 : l + r + d + d' + d ≤ α₀ - g - 2 * d + c)
    (o5 : α₀ - g - 2 * d + c + 2 * d ≤ 1)
    (hα₀ : 0 ≤ α₀ - g - s) (hα₁ : α₀ + c + s ≤ 1) (hsep : α₀ + s ≤ α₀ + c - g - s)
    (hcs : c ≤ 33 * s)
    (hbr : ∀ b ∈ [l - d, l, l + d, α₀ - g - 2 * d, α₀ - g - 2 * d + d, α₀ - g - 2 * d + 2 * d,
      l + r - 2 * d - d', l + r - 2 * d - d' + d, l + r + d + d', l + r + d + d' + d,
      α₀ - g - 2 * d + c, α₀ - g - 2 * d + c + d, α₀ - g - 2 * d + c + 2 * d],
      ∃ n : ℤ, b = α₀ - g - s + n * τ)
    (htp : 0 < tp) (hta : tp ≤ 2 * d) (hat : 2 * d ≤ 2 * tp) (hBt : B = Nb * tp) (hNb : 0 < Nb)
    (hκp : (2 : ℝ) ^ κp * tp = 1) (hσκ : σ + σ ≤ κp)
    (hdV : ∀ r' < σ, ∃ j : ℤ, 2 * (s * 2 ^ r') / Par.V k = j * Par.e k t)
    (hHV : ∃ j : ℤ, 2 * Par.H k t / Par.V k = j * Par.e k t)
    {lo hi : ℝ} (hlo : lo ≤ α₀ - g - s) (hhi : α₀ + c + s ≤ hi)
    (hlow : lo ≤ l - d) (hgap : α₀ ≤ l + r - 2 * d - d') :
    ∃ vs : List VStep, (∀ x ∈ vs, x.Valid) ∧ (∀ x ∈ vs, x.OffsetOk (Par.H k t) (Par.V k) (Par.e k t)) ∧
      (vs.map VStep.cost).sum ≤ 80 * ((α₀ - g - 2 * d + c + d - (l + r - 2 * d - d')) +
        (α₀ - g - 2 * d + c - (l + r + d + d')) + (α₀ - g - 2 * d - (l - d))) +
        σ * (280 * B) + 1320 * B ∧
      vs.countP (VStep.across 0) ≤ 2 * σ ∧ vs.countP (VStep.across 1) ≤ 2 * σ ∧
      Compress_Blocks lo hi (Compress_reserves α₀ c g) vs ∧
      ∀ᵐ z, ∃ i : ℤ, compose (vs.flatMap (VStep.moves (Par.H k t) ![α₀, α₀ + c])) z =
        up (i * Par.H k t) (compressTarget (Par.H k t) l r d d' z) := by
  -- notation and the numbers of the parts
  have hpow : ∀ p q : ℕ, q ≤ p → (2 : ℝ) ^ p = 2 ^ (p - q) * 2 ^ q := fun p q h => by
    rw [← pow_add, Nat.sub_add_cancel h]
  have hσκ' : σ + σ ≤ κ := by omega
  have hs0 : 0 < s := by rw [← hs]; positivity
  have hBs : B * 2 ^ σ = s := by rw [← hs]; ring
  have hsB : B ≤ s := by
    rw [← hs]
    exact le_mul_of_one_le_left hB.le (one_le_pow₀ (by norm_num))
  have hc0 : 0 ≤ c := by linarith
  have hH0 : 0 < Par.H k t := by rw [← hH]; positivity
  have hN := Compress_N k t
  have hKs : ((2 ^ (κ - σ) : ℕ) : ℝ) * s = 1 := by
    push_cast
    rw [← hs, ← hK, hpow κ σ (by omega)]
    ring
  have hHus : ((2 ^ (η - σ) : ℕ) : ℝ) * s = Par.H k t := by
    push_cast
    rw [← hs, ← hH, hpow η σ (by omega)]
    ring
  have hPHu : 2 ^ σ ∣ 2 ^ (η - σ) := Nat.pow_dvd_pow 2 (by omega)
  have hHK : 2 ^ (η - σ) ∣ 2 ^ (κ - σ) := Nat.pow_dvd_pow 2 (by omega)
  have hlt : ∀ k ∈ Compress_ksC κ σ, k < 2 ^ (κ - σ) := fun k hk => (Compress_mem_ksAll.1 hk).1
  have htop : ∀ k ∈ Compress_ksC κ σ, (k : ℝ) * s + s ≤ 1 := fun k hk => by
    have h2 : ((k + 1 : ℕ) : ℝ) ≤ ((2 ^ (κ - σ) : ℕ) : ℝ) := by exact_mod_cast hlt k hk
    have h3 := mul_le_mul_of_nonneg_right h2 hs0.le
    rw [hKs] at h3
    push_cast at h3
    linarith
  have hX : (2 : ℝ) ^ (κ - σ - σ) * 2 ^ σ * s = 1 := by
    rw [← hs, ← hK, show (2 : ℝ) ^ κ = 2 ^ (κ - σ - σ) * 2 ^ σ * 2 ^ σ by
      rw [← pow_add, ← pow_add]; congr 1; omega]
    ring
  have hLn : (Compress_ksC κ σ).length ≤ 2 ^ (κ - σ - σ) :=
    (Compress_ksAll_length (Nat.pow_dvd_pow 2 (by omega))).trans
      (by rw [Nat.pow_div (by omega) (by norm_num), Nat.sub_self, pow_zero, mul_one])
  have hLr : ((Compress_ksC κ σ).length : ℝ) ≤ 2 ^ (κ - σ - σ) := by exact_mod_cast hLn
  have hL : ((Compress_ksC κ σ).length : ℝ) * s * 2 ^ σ ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLr hs0.le)
      (by positivity)).trans (le_of_eq ?_)
    linear_combination hX
  have ok₀ : ∀ x ∈ Compress_reserves α₀ c g,
      x ≤ α₀ - g - s ∨ α₀ - g ≤ x ∧ x ≤ α₀ ∨ α₀ + s ≤ x := by
    rintro x (⟨hx, hy⟩ | ⟨hx, hy⟩)
    · exact .inr (.inl ⟨hx.le, hy.le⟩)
    · exact .inr (.inr (by linarith))
  have ok₁ : ∀ x ∈ Compress_reserves α₀ c g,
      x ≤ α₀ + c - g - s ∨ α₀ + c - g ≤ x ∧ x ≤ α₀ + c ∨ α₀ + c + s ≤ x := by
    rintro x (⟨hx, hy⟩ | ⟨hx, hy⟩)
    · exact .inl (by linarith)
    · exact .inr (.inl ⟨hx.le, hy.le⟩)
  -- the segments
  obtain ⟨msS, vS, cS, fS, aS⟩ := Compress_sig_moves k t hn hdn hnk hl o1 o2 o3 o4 o5
  have SegS := Compress_Seg_moves (Par.H k t) (Par.V k) (Par.e k t) ![α₀, α₀ + c] vS cS aS
    (fun j w => Compress_sig_up hH0 hN _ _ _ _ _ _ j w)
  obtain ⟨v₀, w₀, gv₀, gw₀, cv₀, cw₀, av₀, aw₀, bP₀, bP₀', ev₀, ew₀, u₀, u₀'⟩ :=
    Compress_pack2 (H := Par.H k t) (V := Par.V k) (e := Par.e k t) (s := s) ![α₀, α₀ + c] 0
      hB hg hgB hK hH hs (by omega) hηκ (show 0 ≤ α₀ - g - s from hα₀)
      (show α₀ + s ≤ 1 by linarith) hdV hHV σ le_rfl
      hlo (show α₀ + s ≤ hi by linarith) ok₀
  obtain ⟨v₁, w₁, gv₁, gw₁, cv₁, cw₁, av₁, aw₁, bP₁, bP₁', ev₁, ew₁, u₁, u₁'⟩ :=
    Compress_pack2 (H := Par.H k t) (V := Par.V k) (e := Par.e k t) (s := s) ![α₀, α₀ + c] 1
      hB hg hgB hK hH hs (by omega) hηκ (show 0 ≤ α₀ + c - g - s by linarith)
      (show α₀ + c + s ≤ 1 from hα₁) hdV hHV σ le_rfl
      (show lo ≤ α₀ + c - g - s by linarith) hhi ok₁
  have SegP₀ : Compress_Seg (Par.H k t) (Par.V k) (Par.e k t) ![α₀, α₀ + c] σ 0 (σ * (50 * B))
      v₀ (Compress_packAll α₀ g B s (Par.H k t) κ σ σ) :=
    ⟨gv₀, (av₀ 0).trans (by simp), (av₀ 1).trans (by simp), cv₀, ev₀, u₀⟩
  have SegP₀' : Compress_Seg (Par.H k t) (Par.V k) (Par.e k t) ![α₀, α₀ + c] σ 0 (σ * (50 * B))
      w₀ (Compress_packInvAll α₀ g B s (Par.H k t) κ σ σ) :=
    ⟨gw₀, (aw₀ 0).trans (by simp), (aw₀ 1).trans (by simp), cw₀, ew₀, u₀'⟩
  have SegP₁ : Compress_Seg (Par.H k t) (Par.V k) (Par.e k t) ![α₀, α₀ + c] 0 σ (σ * (50 * B))
      v₁ (Compress_packAll (α₀ + c) g B s (Par.H k t) κ σ σ) :=
    ⟨gv₁, (av₁ 0).trans (by simp), (av₁ 1).trans (by simp), cv₁, ev₁, u₁⟩
  have SegP₁' : Compress_Seg (Par.H k t) (Par.V k) (Par.e k t) ![α₀, α₀ + c] 0 σ (σ * (50 * B))
      w₁ (Compress_packInvAll (α₀ + c) g B s (Par.H k t) κ σ σ) :=
    ⟨gw₁, (aw₁ 0).trans (by simp), (aw₁ 1).trans (by simp), cw₁, ew₁, u₁'⟩
  obtain ⟨G₀, G₀', bG₀, bG₀', SegG₀, SegG₀'⟩ := Compress_gather_seg (Par.H k t) (Par.V k) (Par.e k t)
    ![α₀, α₀ + c] (x₀ := α₀ - g - s) (a := 2 * d) (by linarith) h2a hα₀ (by linarith) hs htp hta
    (by linarith) hBt hNb hKs hlt hκp (by omega) hL hHus hPHu hHK
    hlo (show α₀ - g - s + s ≤ hi by linarith)
    (avoid := Compress_reserves α₀ c g) (by
      rintro x (⟨hx, hy⟩ | ⟨hx, hy⟩) <;> right <;> linarith)
  obtain ⟨G₁, G₁', bG₁, bG₁', SegG₁, SegG₁'⟩ := Compress_gather_seg (Par.H k t) (Par.V k) (Par.e k t)
    ![α₀, α₀ + c] (x₀ := α₀ + c - g - s) (a := 2 * d) (by linarith) h2a (by linarith)
    (by linarith) hs htp hta (by linarith) hBt hNb hKs hlt hκp (by omega) hL hHus hPHu hHK
    (show lo ≤ α₀ + c - g - s by linarith) (show α₀ + c - g - s + s ≤ hi by linarith)
    (avoid := Compress_reserves α₀ c g) (by
      rintro x (⟨hx, hy⟩ | ⟨hx, hy⟩)
      · left; linarith
      · right; linarith)
  -- χ
  have h2σ : (0 : ℝ) < 2 ^ σ := by positivity
  have hav : 2 * d * 2 ^ σ ≤ B * 2 ^ σ := mul_le_mul_of_nonneg_right (by linarith) h2σ.le
  obtain ⟨msX, vX, cX, fX, aX⟩ := Compress_chiG (α := α₀) (g := g) (B := B) (a := 2 * d) (s := s)
    (c := c) (t' := tp * 2 ^ σ) (H := Par.H k t) (κ := κ) (σ := σ) (Nt := Nb)
    (K := 2 ^ (κ - σ)) (κt := κp - σ) (Mq := 2 ^ (η - σ - 2)) (by linarith) hg hα₀
    (by linarith) (by linarith) hav (by positivity) (mul_le_mul_of_nonneg_right hta h2σ.le) hNb
    (by rw [← hBs, hBt]; ring) hKs hlt
    (by rw [← hκp, hpow κp σ (by omega)]; ring) (Nat.two_pow_pos _)
    (by
      push_cast
      rw [← hs, ← hH, show (2 : ℝ) ^ η = 2 ^ (η - σ - 2) * 2 ^ σ * 4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add, ← pow_add]; congr 1; omega]
      ring)
    htop hBs
  have hχ : (((Compress_ksC κ σ).length * Nb : ℕ) : ℝ) * (20 * (2 * d * 2 ^ σ) * c) ≤
      1320 * B := by
    have hNb0 : (0 : ℝ) ≤ Nb := Nat.cast_nonneg _
    have hP0 : (0 : ℝ) ≤ 2 ^ (κ - σ - σ) := by positivity
    have hX' := hX
    generalize (Compress_ksC κ σ).length = L at hLr ⊢
    push_cast
    generalize (2 : ℝ) ^ (κ - σ - σ) = P at hLr hX' hP0 ⊢
    have i1 : 2 * d * 2 ^ σ ≤ 2 * tp * 2 ^ σ := mul_le_mul_of_nonneg_right (by linarith) h2σ.le
    have i2 : 20 * (2 * d * 2 ^ σ) * c ≤ 20 * (2 * tp * 2 ^ σ) * c :=
      mul_le_mul_of_nonneg_right (by linarith) hc0
    have i3 : (0 : ℝ) ≤ 20 * (2 * d * 2 ^ σ) * c :=
      mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (by linarith) h2σ.le)) hc0
    have i4 : (L : ℝ) * Nb ≤ P * Nb := mul_le_mul_of_nonneg_right hLr hNb0
    calc (L : ℝ) * Nb * (20 * (2 * d * 2 ^ σ) * c)
        ≤ P * Nb * (20 * (2 * tp * 2 ^ σ) * c) := mul_le_mul i4 i2 i3 (mul_nonneg hP0 hNb0)
      _ = 40 * c * B * (P * 2 ^ σ) := by rw [hBt]; ring
      _ ≤ 40 * (33 * s) * B * (P * 2 ^ σ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hB.le)
            (mul_nonneg hP0 h2σ.le)
      _ = 1320 * B * (P * 2 ^ σ * s) := by ring
      _ = 1320 * B := by rw [hX', mul_one]
  have SegX := Compress_Seg_moves (Par.H k t) (Par.V k) (Par.e k t) ![α₀, α₀ + c] vX
    (cX.trans hχ) aX (fun j w => Compress_chiG_up (α := α₀) (g := g) (B := B) (a := 2 * d)
      (s := s) (c := c) (κ := κ) (σ := σ) hH0 hN hKs hHus hPHu hHK j w)
  have bS : Compress_Blocks lo hi (Compress_reserves α₀ c g) (msS.map VStep.move) := by
    refine .moves (fS.mono hlow (by linarith)) ?_
    filter_upwards [aS] with z hz hav'
    exact hz.trans (Compress_sig_safe hd hg o1 hgap o3 o4 hav')
  have bX : Compress_Blocks lo hi (Compress_reserves α₀ c g) (msX.map VStep.move) := by
    refine .moves (fX.mono hlo (by linarith)) ?_
    filter_upwards [aX] with z hz hav'
    exact hz.trans (Compress_chi_safe hg (by linarith) hBs (by linarith) hα₀ hα₁ hsep hav')
  -- the chain
  obtain ⟨Tg, T0, T1, Tc, Te, -⟩ := Compress_Seg_append (Compress_Seg_append
    (Compress_Seg_append (Compress_Seg_append (Compress_Seg_append (Compress_Seg_append
    (Compress_Seg_append (Compress_Seg_append (Compress_Seg_append (Compress_Seg_append
    SegS SegP₀) SegG₀) SegP₁) SegG₁) SegX) SegG₁') SegP₁') SegG₀') SegP₀') SegS
  refine ⟨_, fun x hx => Tg.1 x hx, fun x hx => Tg.2.1 x hx, Tc.trans ?_, T0.trans (by omega),
    T1.trans (by omega),
    (((((((((bS.append bP₀).append bG₀).append bP₁).append bG₁).append bX).append
      bG₁').append bP₁').append bG₀').append bP₀').append bS, ?_⟩
  · exact le_of_eq (by ring)
  · filter_upwards [Te, Compress_offB_ae hK, Compress_offX_ae (x₀ := α₀ - g - s) hτ1] with
      z hz hzB hzX
    obtain ⟨i, hi⟩ := hz
    refine ⟨i, hi.trans ?_⟩
    congr 1
    have hpt := Compress_target_pt (l := l) (r := r)
      (d := d) (d' := d') (α₀ := α₀) (c := c) (p₀ := α₀ - g - 2 * d)
      (p₁ := α₀ - g - 2 * d + c) hB hτ hBτ haτ hNa hgτ h2a hg hK hH hs hση hηκ hd hl o1 o2 o3
      o4 o5 rfl rfl hα₀ hα₁ hsep hbr hzB hzX
    simp only [Compress_Φ, Compress_Ψ, Function.comp_apply] at hpt ⊢
    exact hpt

end TwoThirds
