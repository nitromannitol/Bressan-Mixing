import TwoThirds.CompressChase4

/-!
# Lemma 3.2: the packing rounds and their undo, with the columns crossed (`.tex` lines 366, 368)

* Lists of steps that are valid, have good offsets and are half turns besides the shifts
  (`Compress_Good`), and lists that cross only `Y_i`, at most `n` times (`Compress_Across`).
* One round and its undo at the same offset (`Compress_round2`), as `Compress_round`, with the
  undo realized by the same Lemma 2.1 exchanges and the same vertical exchange in the opposite
  order.
* All rounds and their undo (`Compress_pack2`): `σ` vertical exchanges across `Y_i` each, none
  across the other column.
-/

noncomputable section

open Set MeasureTheory

namespace TwoThirds

open Superexponential (TwoTorus column)

/-- The steps are valid, have good offsets, and their moves other than the shifts are half
turns. -/
def Compress_Good (H V e : ℝ) (vs : List VStep) : Prop :=
  (∀ x ∈ vs, x.Valid) ∧ (∀ x ∈ vs, x.OffsetOk H V e) ∧ ∀ x ∈ vs, Compress_HalfStep x

theorem Compress_Good_append {H V e : ℝ} {vs ws : List VStep} (h₁ : Compress_Good H V e vs)
    (h₂ : Compress_Good H V e ws) : Compress_Good H V e (vs ++ ws) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩ <;>
    rcases List.mem_append.1 hx with h | h
  exacts [h₁.1 x h, h₂.1 x h, h₁.2.1 x h, h₂.2.1 x h, h₁.2.2 x h, h₂.2.2 x h]

theorem Compress_Good_moves (H V e : ℝ) {ms : List Move} (h : ∀ μ ∈ ms, μ.IsHalf ∧ μ.Valid) :
    Compress_Good H V e (ms.map VStep.move) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩ <;>
    obtain ⟨μ, hμ, rfl⟩ := List.mem_map.1 hx
  exacts [(h μ hμ).2, trivial, (h μ hμ).1]

/-- The steps cross `Y_i` at most `n` times and the other column never. -/
def Compress_Across (i : Fin 2) (n : ℕ) (vs : List VStep) : Prop :=
  ∀ j, vs.countP (VStep.across j) ≤ if j = i then n else 0

theorem Compress_Across_append {i : Fin 2} {n m p : ℕ} {vs ws : List VStep}
    (h₁ : Compress_Across i n vs) (h₂ : Compress_Across i m ws) (hp : n + m ≤ p) :
    Compress_Across i p (vs ++ ws) := by
  intro j
  rw [List.countP_append]
  have a₁ := h₁ j
  have a₂ := h₂ j
  split_ifs at a₁ a₂ ⊢ <;> omega

theorem Compress_Across_moves (i : Fin 2) (ms : List Move) :
    Compress_Across i 0 (ms.map VStep.move) := by
  intro j
  rw [List.countP_eq_zero.2 fun s hs => by
    obtain ⟨μ, -, rfl⟩ := List.mem_map.1 hs
    simp [VStep.across]]
  exact Nat.zero_le _

theorem Compress_Across_vexch (i : Fin 2) (θ : ℝ) (inner : List Move) :
    Compress_Across i 1 [VStep.vexch i θ inner] := by
  intro j
  rcases eq_or_ne j i with rfl | hj
  · simp [VStep.across]
  · simp [VStep.across, hj, Ne.symm hj]

theorem Compress_cost_moves (ms : List Move) :
    ((ms.map VStep.move).map VStep.cost).sum = totalCost ms := by
  rw [List.map_map, show VStep.cost ∘ VStep.move = Move.cost from rfl]
  rfl

/-- One packing round and its undo at the same offset, with the hypotheses of `Compress_round`. -/
theorem Compress_round2 {H V e g u d s : ℝ} (edge : Fin 2 → ℝ) (i : Fin 2) {K Hu P Q : ℕ}
    (hu : 0 < u) (hg : 0 ≤ g) (hd : 0 < d) (hdH : d < H) (hK : (K : ℝ) * u = 1)
    (hHu : (Hu : ℝ) * u = H) (hP : (P : ℝ) * u = d) (hQ : (Q : ℝ) * u = s) (hQP : Q ≤ P)
    (hPHu : 2 * P ∣ Hu) (hHK : Hu ∣ K) (hα₀ : 0 ≤ edge i - g - 2 * u) (hα₁ : edge i + u ≤ 1)
    (hdV : ∃ j : ℤ, 2 * d / V = j * e) (hHV : ∃ j : ℤ, 2 * H / V = j * e)
    {lo hi : ℝ} {avoid : Set ℝ}
    (hl : lo ≤ edge i - g - s) (hright : edge i + s ≤ hi)
    (havoid : ∀ x ∈ avoid, x ≤ edge i - g - s ∨ edge i - g ≤ x ∧ x ≤ edge i ∨ edge i + s ≤ x) (hsize : 2 * u ≤ s) :
    ∃ vs ws : List VStep, Compress_Good H V e vs ∧ Compress_Good H V e ws ∧
      (vs.map VStep.cost).sum ≤ 10 * s * (3 * u + 2 * g) / d ∧
      (ws.map VStep.cost).sum ≤ 10 * s * (3 * u + 2 * g) / d ∧
      Compress_Across i 1 vs ∧ Compress_Across i 1 ws ∧
      Compress_Blocks lo hi avoid vs ∧ Compress_Blocks lo hi avoid ws ∧
      Compress_EqH H (compose (vs.flatMap (VStep.moves H edge)))
        (Compress_packStep (edge i) g u 0 d (H - d) (Compress_ks K P Q)) ∧
      Compress_EqH H (compose (ws.flatMap (VStep.moves H edge)))
        (Compress_packInv (edge i) g u 0 d H (Compress_ks K P Q)) ∧
      (∀ (j : ℤ) w, Compress_packStep (edge i) g u 0 d (H - d) (Compress_ks K P Q) (up (j * H) w) =
        up (j * H) (Compress_packStep (edge i) g u 0 d (H - d) (Compress_ks K P Q) w)) ∧
      ∀ (j : ℤ) w, Compress_packInv (edge i) g u 0 d H (Compress_ks K P Q) (up (j * H) w) =
        up (j * H) (Compress_packInv (edge i) g u 0 d H (Compress_ks K P Q) w) := by
  set ks := Compress_ks K P Q with hks
  have hK0 : 0 < K := Compress_K_pos hK
  have hHuK : Hu ≤ K := Nat.le_of_dvd hK0 hHK
  have hPK : 2 * P ∣ K := dvd_trans hPHu hHK
  have hnd : ks.Nodup := (List.nodup_range (n := K)).filter _
  have hlt : ∀ k ∈ ks, k < K := fun k hk => List.mem_range.1 (List.mem_filter.1 hk).1
  have hcl : ∀ k ∈ ks, (k + Hu) % K ∈ ks := fun k hk => Compress_ks_cl hK0 hPHu hPK hk
  have hcl' : ∀ k ∈ ks, (k + (K - Hu)) % K ∈ ks := fun k hk =>
    Compress_ks_cl hK0 ((Nat.dvd_add_left hPHu).1 (by rw [Nat.sub_add_cancel hHuK]; exact hPK))
      hPK hk
  have hper : ∀ (b y₀ : ℝ) (j : ℤ) w, up (j * H) w ∈ Compress_rows b u y₀ u ks ↔
      w ∈ Compress_rows b u y₀ u ks :=
    fun b y₀ j w => Compress_rows_up hHu hK hHuK hlt hcl hcl' j w
  have hR' : ∀ w, up (-H) w ∈ Compress_rows (edge i) u 0 u ks ↔
      w ∈ Compress_rows (edge i) u 0 u ks := fun w => by
    have := hper (edge i) 0 (-1) w
    simpa using this
  have htop : ∀ k ∈ ks, (0 : ℝ) + d + k * u + u ≤ 1 := fun k hk => by
    have h := Compress_ks_top hQP hPK hk
    have h' : ((k + P + 1 : ℕ) : ℝ) * u ≤ K * u :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h) hu.le
    push_cast at h'
    linarith
  obtain ⟨ms₁, v₁, c₁, f₁, a₁⟩ := Compress_rows_ex (b := edge i - g - u) (X := u + g) (w := u)
    (t := u) (y₀ := 0 + d) hnd hu le_rfl (by linarith) (by linarith) (by linarith)
    (by linarith) htop
  obtain ⟨ms₂, v₂, c₂, f₂, a₂⟩ := Compress_rows_ex (b := edge i - g - 2 * u) (X := 2 * u + g)
    (w := u) (t := u) (y₀ := 0) hnd hu le_rfl (by linarith) hα₀ (by linarith) le_rfl
    (fun k hk => by have := htop k hk; linarith)
  rw [show edge i - g - u + (u + g) = edge i by ring] at a₁
  rw [show edge i - g - 2 * u + (2 * u + g) = edge i by ring] at a₂
  have hA : ∀ z ∈ Compress_rows (edge i - g - u) u (0 + d) u ks, z ∉ column (edge i) 1 := by
    rintro z ⟨k, -, hz⟩ ⟨s, ⟨s₁, s₂⟩, hs⟩
    obtain ⟨p, q, ⟨p₁, p₂⟩, -, rfl⟩ := exists_of_mem_rect hz
    have e1 : Int.fract p = p := Int.fract_eq_self.2 ⟨by linarith, by linarith⟩
    have e2 := congrArg rep hs
    simp only [pt, rep_coe] at e2
    rw [e1] at e2
    rcases s₂.lt_or_eq with s₃ | s₃
    · rw [Int.fract_eq_self.2 ⟨by linarith, s₃⟩] at e2
      linarith
    · have : Int.fract (1 : ℝ) = 0 := by simp
      rw [s₃, this] at e2
      linarith
  have hA' : ∀ z ∈ Compress_rows (edge i) u (0 + d) u ks, z ∈ column (edge i) 1 := by
    rintro z ⟨k, -, hz⟩
    obtain ⟨p, q, ⟨p₁, p₂⟩, -, rfl⟩ := exists_of_mem_rect hz
    exact ⟨p, ⟨p₁.le, by linarith⟩, rfl⟩
  have hv : ∀ z ∈ Compress_rows (edge i - g - u) u (0 + d) u ks,
      z + pt (u + g) 0 ∈ Compress_rows (edge i) u (0 + d) u ks := by
    rintro z ⟨k, hk, hz⟩
    refine ⟨k, hk, ?_⟩
    have := add_mem_rect (u + g) hz
    rwa [show edge i - g - u + (u + g) = edge i by ring] at this
  have hv' : ∀ z ∈ Compress_rows (edge i) u (0 + d) u ks,
      z - pt (u + g) 0 ∈ Compress_rows (edge i - g - u) u (0 + d) u ks := by
    rintro z ⟨k, hk, hz⟩
    refine ⟨k, hk, ?_⟩
    have := sub_mem_rect (u + g) hz
    rwa [show edge i - (u + g) = edge i - g - u by ring] at this
  have h₁ : Compress_EqH H (compose (VStep.moves H edge (.vexch i (H - d) ms₁)))
      (exchange (Compress_rows (edge i - g - u) u (0 + d) u ks)
        {w | down (H - d) w ∈ Compress_rows (edge i) u (0 + d) u ks}
        (pt (u + g) 0 + ((0 : UnitAddCircle), ((H - d : ℝ) : UnitAddCircle)))) := by
    filter_upwards [Compress_vexch_EqH H (H - d) edge i a₁] with z ⟨j, hj⟩
    exact ⟨j, by rw [hj, Compress_conj_ex hA hA' hv hv']⟩
  rw [Compress_rows_down hR'] at h₁
  have hs1 : Compress_HalfStep (VStep.vexch i (H - d) ms₁) := fun μ h => (v₁ μ h).1
  have hmp1 : MeasurePreserving (compose (VStep.moves H edge (.vexch i (H - d) ms₁)))
      volume volume := Compress_step_mp H edge hs1
  have hmp2 : MeasurePreserving (compose ms₂) volume volume :=
    measurePreserving_compose fun μ h => (v₂ μ h).1
  have hGv : Compress_Good H V e [VStep.vexch i (H - d) ms₁] := by
    refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩ <;>
      rw [List.mem_singleton.1 hx]
    · exact fun μ h => (v₁ μ h).2
    · obtain ⟨a, ha⟩ := hdV
      obtain ⟨b, hb⟩ := hHV
      refine ⟨by linarith, by linarith, ⟨b - a, ?_⟩, ⟨a, ?_⟩⟩
      · push_cast
        rw [sub_mul, ← ha, ← hb]
        ring
      · rw [show H - (H - d) = d by ring]
        exact ha
    · exact hs1
  have hGm := Compress_Good_moves H V e v₂
  have hcost : totalCost ms₁ + totalCost ms₂ ≤ 10 * s * (3 * u + 2 * g) / d := by
    obtain ⟨c, hc⟩ := hPK
    have hLn : ks.length ≤ c * Q := by
      rw [hks, Compress_ks, hc]
      exact Compress_count (2 * P) Q c
    have hL : (ks.length : ℝ) ≤ c * Q := by exact_mod_cast hLn
    have hK' := hK
    rw [hc] at hK'
    push_cast at hK'
    have hcd : (c : ℝ) * (2 * d) = 1 := by
      rw [← hP]
      linear_combination hK'
    have hX : 0 ≤ 20 * u * (3 * u + 2 * g) :=
      mul_nonneg (mul_nonneg (by norm_num) hu.le) (by linarith)
    have hsum : totalCost ms₁ + totalCost ms₂ ≤ c * Q * (20 * u * (3 * u + 2 * g)) := by
      have e : (ks.length : ℝ) * (20 * u * (u + g)) + ks.length * (20 * u * (2 * u + g)) =
          ks.length * (20 * u * (3 * u + 2 * g)) := by ring
      nlinarith [mul_le_mul_of_nonneg_right hL hX]
    have key : (c : ℝ) * Q * (20 * u * (3 * u + 2 * g)) * d = 10 * s * (3 * u + 2 * g) := by
      rw [← hQ]
      linear_combination (10 * Q * u * (3 * u + 2 * g)) * hcd
    rw [le_div_iff₀ hd]
    nlinarith [mul_le_mul_of_nonneg_right hsum hd.le]
  have hcv : ([VStep.vexch i (H - d) ms₁].map VStep.cost).sum = totalCost ms₁ := by
    simp [VStep.cost]
  have hcomm : ∀ (j : ℤ) w, Compress_packStep (edge i) g u 0 d (H - d) ks (up (j * H) w) =
      up (j * H) (Compress_packStep (edge i) g u 0 d (H - d) ks w) := by
    intro j w
    rw [Compress_packStep_cycle hR']
    simp only [Function.comp_apply]
    rw [Compress_ex_up (hper _ _ j) (hper _ _ j), Compress_ex_up (hper _ _ j) (hper _ _ j)]
  have hcomm' : ∀ (j : ℤ) w, Compress_packInv (edge i) g u 0 d H ks (up (j * H) w) =
      up (j * H) (Compress_packInv (edge i) g u 0 d H ks w) := by
    intro j w
    simp only [Compress_packInv, Function.comp_apply]
    rw [Compress_ex_up (hper _ _ j) (hper _ _ j), Compress_ex_up (hper _ _ j) (hper _ _ j)]
  have left : ∀ {x y : ℝ} {z : TwoTorus}, edge i - g - 2 * u ≤ x → x + u ≤ edge i - g →
      rep z.1 ∈ avoid → z ∉ Compress_rows x u y u ks := by
    rintro x y z hx hx' hz ⟨k, _, h⟩
    obtain ⟨p, q, ⟨hp, hp'⟩, _, rfl⟩ := exists_of_mem_rect h
    change rep (p : UnitAddCircle) ∈ avoid at hz
    rw [rep_coe_of_mem ⟨by linarith, by linarith⟩] at hz
    rcases havoid p hz with ht | ⟨ht, _⟩ | ht <;> linarith
  have right : ∀ {y : ℝ} {z : TwoTorus}, rep z.1 ∈ avoid →
      z ∉ Compress_rows (edge i) u y u ks := by
    rintro y z hz ⟨k, _, h⟩
    obtain ⟨p, q, ⟨hp, hp'⟩, _, rfl⟩ := exists_of_mem_rect h
    change rep (p : UnitAddCircle) ∈ avoid at hz
    rw [rep_coe_of_mem ⟨by linarith, by linarith⟩] at hz
    rcases havoid p hz with ht | ⟨_, ht⟩ | ht <;> linarith
  have bv : Compress_Blocks lo hi avoid [VStep.vexch i (H - d) ms₁] := by
    refine .vexch _ _ (f₁.mono (by linarith) (by linarith)) ?_
    filter_upwards [a₁] with z hz hav
    rw [hz]
    exact ex_none (left (by linarith) (by linarith) hav) (right hav)
  have bm : Compress_Blocks lo hi avoid (ms₂.map VStep.move) := by
    refine .moves (f₂.mono (by linarith) (by linarith)) ?_
    filter_upwards [a₂] with z hz hav
    rw [hz]
    exact ex_none (left (by linarith) (by linarith) hav) (right hav)
  refine ⟨[VStep.vexch i (H - d) ms₁] ++ ms₂.map VStep.move,
    ms₂.map VStep.move ++ [VStep.vexch i (H - d) ms₁], Compress_Good_append hGv hGm,
    Compress_Good_append hGm hGv, ?_, ?_,
    Compress_Across_append (Compress_Across_vexch i _ _) (Compress_Across_moves i _) le_rfl,
    Compress_Across_append (Compress_Across_moves i _) (Compress_Across_vexch i _ _) le_rfl,
    bv.append bm, bm.append bv, ?_, ?_, hcomm, hcomm'⟩
  · rw [List.map_append, List.sum_append, hcv, Compress_cost_moves]
    exact hcost
  · rw [List.map_append, List.sum_append, hcv, Compress_cost_moves]
    linarith
  · have e : compose (([VStep.vexch i (H - d) ms₁] ++ ms₂.map VStep.move).flatMap
        (VStep.moves H edge)) =
        compose ms₂ ∘ compose (VStep.moves H edge (.vexch i (H - d) ms₁)) := by
      funext z
      rw [List.flatMap_append, Compress_flatMap_move, compose_append]
      simp
    rw [e, Compress_packStep_cycle hR']
    exact Compress_EqH_comp hmp1 h₁ (Compress_EqH_of_ae a₂)
      (fun j w => Compress_ex_up (hper _ _ j) (hper _ _ j) _ w)
  · have e : compose ((ms₂.map VStep.move ++ [VStep.vexch i (H - d) ms₁]).flatMap
        (VStep.moves H edge)) =
        compose (VStep.moves H edge (.vexch i (H - d) ms₁)) ∘ compose ms₂ := by
      funext z
      rw [List.flatMap_append, Compress_flatMap_move, compose_append]
      simp
    rw [e]
    exact Compress_EqH_comp hmp2 (Compress_EqH_of_ae a₂) h₁
      (fun j w => Compress_ex_up (hper _ _ j) (hper _ _ j) _ w)

/-- The packing (`.tex` line 366) and its undo (line 368), with the hypotheses of `Compress_pack`:
`R ≤ σ` rounds, cost at most `50 B` each, one vertical exchange across `Y_i` each and none across
the other column. -/
theorem Compress_pack2 {H V e g B s : ℝ} (edge : Fin 2 → ℝ) (i : Fin 2) {κ η σ : ℕ}
    (hB : 0 < B) (hg : 0 ≤ g) (hgB : g ≤ B) (hK : (2 : ℝ) ^ κ * B = 1)
    (hH : (2 : ℝ) ^ η * B = H) (hs : (2 : ℝ) ^ σ * B = s) (hση : 2 * σ + 1 ≤ η) (hηκ : η ≤ κ)
    (hα₀ : 0 ≤ edge i - g - s) (hα₁ : edge i + s ≤ 1)
    (hdV : ∀ r < σ, ∃ j : ℤ, 2 * (s * 2 ^ r) / V = j * e) (hHV : ∃ j : ℤ, 2 * H / V = j * e)
    (R : ℕ) (hR : R ≤ σ)
    {lo hi : ℝ} {avoid : Set ℝ}
    (hl : lo ≤ edge i - g - s) (hright : edge i + s ≤ hi)
    (havoid : ∀ x ∈ avoid, x ≤ edge i - g - s ∨ edge i - g ≤ x ∧ x ≤ edge i ∨ edge i + s ≤ x) :
    ∃ vs ws : List VStep, Compress_Good H V e vs ∧ Compress_Good H V e ws ∧
      (vs.map VStep.cost).sum ≤ R * (50 * B) ∧ (ws.map VStep.cost).sum ≤ R * (50 * B) ∧
      Compress_Across i R vs ∧ Compress_Across i R ws ∧
      Compress_Blocks lo hi avoid vs ∧ Compress_Blocks lo hi avoid ws ∧
      Compress_EqH H (compose (vs.flatMap (VStep.moves H edge)))
        (Compress_packAll (edge i) g B s H κ σ R) ∧
      Compress_EqH H (compose (ws.flatMap (VStep.moves H edge)))
        (Compress_packInvAll (edge i) g B s H κ σ R) ∧
      (∀ (j : ℤ) w, Compress_packAll (edge i) g B s H κ σ R (up (j * H) w) =
        up (j * H) (Compress_packAll (edge i) g B s H κ σ R w)) ∧
      ∀ (j : ℤ) w, Compress_packInvAll (edge i) g B s H κ σ R (up (j * H) w) =
        up (j * H) (Compress_packInvAll (edge i) g B s H κ σ R w) := by
  have hs0 : 0 < s := by rw [← hs]; positivity
  have hG0 : Compress_Good H V e [] := ⟨by simp, by simp, by simp⟩
  have hA0 : Compress_Across i 0 [] := fun j => by simp
  have hnil : Compress_Blocks lo hi avoid [] :=
    .moves (ms := []) (fun _ _ => rfl) (ae_of_all _ fun _ _ => rfl)
  induction R with
  | zero =>
    refine ⟨[], [], hG0, hG0, by simp, by simp, hA0, hA0, hnil, hnil, ?_, ?_, fun j w => rfl, fun j w => rfl⟩
    · exact Compress_EqH_of_ae (ae_of_all _ fun z => rfl)
    · exact Compress_EqH_of_ae (ae_of_all _ fun z => rfl)
  | succ r ih =>
    obtain ⟨vs, ws, gv, gw, cv, cw, av, aw, bv, bw, ev, ew, comm, comm'⟩ := ih (by omega)
    have hr : r < σ := by omega
    have h2r : (1 : ℝ) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
    have hpow : ∀ a b : ℕ, b ≤ a → (2 : ℝ) ^ a = 2 ^ (a - b) * 2 ^ b := fun a b h => by
      rw [← pow_add, Nat.sub_add_cancel h]
    have hu2 : 2 * (B * 2 ^ r) ≤ s := by
      have h1 : (2 : ℝ) ^ (r + 1) ≤ 2 ^ σ := pow_le_pow_right₀ (by norm_num) (by omega)
      have h2 := mul_le_mul_of_nonneg_left h1 hB.le
      rw [pow_succ] at h2
      rw [← hs]
      linarith
    have hdH : s * 2 ^ r < H := by
      have h1 : (2 : ℝ) ^ σ * 2 ^ r < 2 ^ η := by
        rw [← pow_add]
        exact pow_lt_pow_right₀ (by norm_num) (by omega)
      rw [← hs, ← hH]
      nlinarith [mul_lt_mul_of_pos_right h1 hB]
    obtain ⟨vs₁, ws₁, gv₁, gw₁, cv₁, cw₁, av₁, aw₁, bv₁, bw₁, ev₁, ew₁, comm₁, comm₁'⟩ :=
      Compress_round2 (H := H) (V := V) (e := e)
      (g := g) (u := B * 2 ^ r) (d := s * 2 ^ r) (s := s) edge i (K := 2 ^ (κ - r))
      (Hu := 2 ^ (η - r)) (P := 2 ^ σ) (Q := 2 ^ (σ - r)) (mul_pos hB (by positivity)) hg
      (mul_pos hs0 (by positivity)) hdH
      (by push_cast; rw [← hK, hpow κ r (by omega)]; ring)
      (by push_cast; rw [← hH, hpow η r (by omega)]; ring)
      (by push_cast; rw [← hs]; ring)
      (by push_cast; rw [← hs, hpow σ r (by omega)]; ring)
      (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le σ r))
      (by rw [← pow_succ']; exact Nat.pow_dvd_pow 2 (by omega))
      (Nat.pow_dvd_pow 2 (by omega)) (by linarith) (by linarith) (hdV r hr) hHV
      hl hright havoid hu2
    have hround : 10 * s * (3 * (B * 2 ^ r) + 2 * g) / (s * 2 ^ r) ≤ 50 * B := by
      rw [div_le_iff₀ (mul_pos hs0 (by positivity))]
      have h1 : g ≤ B * 2 ^ r := by nlinarith [mul_le_mul_of_nonneg_left h2r hB.le]
      nlinarith [mul_le_mul_of_nonneg_left h1 hs0.le]
    refine ⟨vs ++ vs₁, ws₁ ++ ws, Compress_Good_append gv gv₁, Compress_Good_append gw₁ gw,
      ?_, ?_, Compress_Across_append av av₁ le_rfl,
      Compress_Across_append aw₁ aw (by omega), bv.append bv₁, bw₁.append bw, ?_, ?_, ?_, ?_⟩
    · rw [List.map_append, List.sum_append]
      push_cast
      linarith
    · rw [List.map_append, List.sum_append]
      push_cast
      linarith
    · have ecomp : compose ((vs ++ vs₁).flatMap (VStep.moves H edge)) =
          compose (vs₁.flatMap (VStep.moves H edge)) ∘
            compose (vs.flatMap (VStep.moves H edge)) := by
        funext z
        rw [List.flatMap_append, compose_append]
        rfl
      rw [ecomp]
      exact Compress_EqH_comp (Compress_steps_mp H edge gv.2.2) ev ev₁ comm₁
    · have ecomp : compose ((ws₁ ++ ws).flatMap (VStep.moves H edge)) =
          compose (ws.flatMap (VStep.moves H edge)) ∘
            compose (ws₁.flatMap (VStep.moves H edge)) := by
        funext z
        rw [List.flatMap_append, compose_append]
        rfl
      rw [ecomp]
      exact Compress_EqH_comp (Compress_steps_mp H edge gw₁.2.2) ew₁ ew comm'
    · intro j w
      simp only [Compress_packAll, Function.comp_apply]
      rw [comm, comm₁]
    · intro j w
      show Compress_packInvAll (edge i) g B s H κ σ r (Compress_invR (edge i) g B s H κ σ r
        (up (j * H) w)) = up (j * H) (Compress_packInvAll (edge i) g B s H κ σ r
          (Compress_invR (edge i) g B s H κ σ r w))
      unfold Compress_invR
      rw [comm₁', comm']

end TwoThirds
