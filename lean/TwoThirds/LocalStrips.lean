import TwoThirds.LocalProgram

/-! # Finishing ordinary strips on an arbitrary horizontal grid -/

noncomputable section
open Set MeasureTheory
namespace TwoThirds.LocalProgram
open Superexponential (TwoTorus column stripes)

variable {k J t : ℕ} {a b p : ℝ} {X : Set TwoTorus}

theorem shift_image (a b s : ℝ) (X : Set TwoTorus) (z : TwoTorus) :
    z ∈ compose [.shift a b s] '' X ↔
      (z ∈ column a b ∧ up s z ∈ X) ∨ (z ∉ column a b ∧ z ∈ X) := by
  classical
  constructor
  · rintro ⟨w,hw,rfl⟩
    simp only [compose_cons,compose_nil,Move.map]
    by_cases h : w ∈ column a b
    · rw [if_pos h,up_down]
      exact .inl ⟨h,hw⟩
    · rw [if_neg h]
      exact .inr ⟨h,hw⟩
  · rintro (⟨hz,hu⟩ | ⟨hz,hu⟩)
    · refine ⟨up s z,hu,?_⟩
      have he : up s z ∈ column a b := hz
      simp only [compose_cons,compose_nil,Move.map,if_pos he,down_up]
    · exact ⟨z,hu,by simp only [compose_cons,compose_nil,Move.map,if_neg hz]⟩

theorem half_period (k t : ℕ) (z : TwoTorus) :
    up (Par.H k t / 2) z ∈ stripes (Par.H k t) ↔ z ∉ stripes (Par.H k t) := by
  apply up_mem_stripes (M := 2 ^ (t+k))
  rw [Last.height,one_div,inv_mul_cancel₀ (by positivity)]

/-- A shift of the right half of a single cell makes the child checkerboard. -/
theorem checker_shift (ha : 0 ≤ a) (hb : b ≤ 1) (hw : b = a + Par.rho k t) :
    AgreeOn (compose [.shift (a + Par.rho k t / 2) b (Par.H k t / 2)] '' stripes (Par.H k t))
      (checker (Par.H k t) (Par.rho k t) a) (column a b) := by
  have hp := Sec4_rho_pos k t
  apply eq_open ha hb
  refine Filter.Eventually.of_forall fun z ⟨hl,hr⟩ => ?_
  rw [shift_image,half_period,checker,mem_setOf]
  by_cases h : rep z.1 < a + Par.rho k t / 2
  · have hn := Last.outside (by linarith : 0 ≤ a + Par.rho k t / 2) hb
      (z := z) (.inl ⟨ha.trans_lt hl,h⟩)
    have he : ⌊(rep z.1 - a) / Par.rho k t + 1 / 2⌋ = 0 := by
      rw [Int.floor_eq_iff, ← sub_le_iff_le_add, le_div_iff₀ hp,
        ← lt_sub_iff_add_lt, div_lt_iff₀ hp]
      push_cast
      constructor <;> linarith
    rw [he]
    simp [hn,mem_stripes_iff]
  · have hy := Last.inside (z := z) (le_of_not_gt h) hr.le
    have he : ⌊(rep z.1 - a) / Par.rho k t + 1 / 2⌋ = 1 := by
      rw [Int.floor_eq_iff, ← sub_le_iff_le_add, le_div_iff₀ hp,
        ← lt_sub_iff_add_lt, div_lt_iff₀ hp]
      push_cast
      constructor <;> linarith
    rw [he]
    simp [hy,mem_stripes_iff]

theorem one (ht : t ≤ J) (ha : 0 ≤ a) (hb : b ≤ 1) (hw : b = a + Par.rho k (t + Par.Q k)) :
    Program k J t a b (b-a) (stripes (Par.H k (t + Par.Q k))) := by
  let u := t + Par.Q k
  have hp := Sec4_rho_pos k u
  have he : b = a + Par.rho k u := hw
  have hper : Sec4_Mul (Par.tau k J) (Par.V k * (b-a) / 2) := by
    have h := (Sec4_tau_H (k := k) (J := J) (t := u) (by unfold u; omega)).zmul
      ((2 : ℤ) ^ (k+24))
    push_cast at h
    rw [he,add_sub_cancel_left,Sec4_rho_Kw, ← mul_assoc, mul_comm (Par.V k), mul_assoc,
      Sec4_Vw, Sec4_K_pow,mul_div_assoc]
    exact h
  refine prepend ha hb (ms := [.shift (a + Par.rho k u / 2) b (Par.H k u / 2)])
    ?_ ?_ (checker_shift ha hb he) (call (n := 1) le_rfl ha hb (by simpa using hw) hper)
  · intro μ hμ
    rw [List.mem_singleton] at hμ
    subst μ
    exact ⟨by linarith,by linarith⟩
  · intro μ hμ z hz
    rw [List.mem_singleton] at hμ
    subst μ
    have hn : z ∉ column (a + Par.rho k u / 2) b :=
      fun ⟨x,hx,e⟩ => hz ⟨x,⟨by linarith [hx.1],hx.2⟩,e⟩
    simp only [Move.map,if_neg hn]

theorem batch (ht : t ≤ J) (ha : 0 ≤ a) (hb : b ≤ 1) (n : ℕ)
    (hw : b = a + n * Par.rho k (t + Par.Q k)) :
    Program k J t a b (b-a) (stripes (Par.H k (t + Par.Q k))) := by
  induction n generalizing b with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero] at hw
    subst b
    rw [sub_self]
    exact empty (measure_mono_null inter_subset_right (volume_column_of_le le_rfl))
  | succ n ih =>
    let c := a + n * Par.rho k (t + Par.Q k)
    have hp := Sec4_rho_pos k (t + Par.Q k)
    have e : b = c + Par.rho k (t + Par.Q k) := by rw [hw]; unfold c; push_cast; ring
    have hac : a ≤ c := le_add_of_nonneg_right (by positivity)
    have hcb : c ≤ b := by linarith
    have h := join ha hac hcb hb (ih (hcb.trans hb) rfl)
      (one ht (ha.trans hac) hb e)
    rwa [show c-a + (b-c) = b-a by ring] at h


theorem strip (ht : t ≤ J) (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b)
    (hw : Sec4_Mul (Par.w k t) (b-a))
    (hx : AgreeOn X (stripes (Par.H k t)) (column a b) ∨
      AgreeOn X (stripes (Par.H k t))ᶜ (column a b)) :
    Program k J t a b (b-a) X := by
  have hmul : Sec4_Mul (Par.rho k (t + Par.Q k)) (b-a) := by
    have h : Sec4_Mul (Par.rho k (t + Par.Q k)) (2 * Par.rho k (t + Par.Q k)) :=
      ⟨2, by push_cast; rfl⟩
    exact ((h.trans (Sec4_rhoQ_e k t)).trans (Sec4_e_w k t)).trans hw
  obtain ⟨i,hi⟩ := hmul
  have hip : 0 < (i : ℝ) := pos_of_mul_pos_left (hi ▸ sub_pos.mpr hab) (Sec4_rho_pos _ _).le
  have hi' : 0 ≤ i := by exact_mod_cast hip.le
  have he : b = a + i.toNat * Par.rho k (t + Par.Q k) := by
    rw [show (i.toNat : ℝ) = i by exact_mod_cast Int.toNat_of_nonneg hi']
    linarith
  have hB := batch ht ha hb i.toNat he
  obtain ⟨ms,hv,_,hf,hfix,hm⟩ := refine_iter_local (N := 2 ^ (t+k)) Nat.one_le_two_pow ha
    (sub_pos.mpr hab) (by linarith) (Par.Q k)
  have hh : Par.H k t / 2 ^ Par.Q k = Par.H k (t + Par.Q k) := by
    rw [Sec4_H_pow,Sec4_H_pow,div_div,← pow_add,show t+k+Par.Q k = t+Par.Q k+k by omega]
  rw [← Last.height,hh] at hm
  rw [show a + (b-a) = b by ring] at hf hfix hm
  have p : Program k J t a b (b-a) (stripes (Par.H k t)) :=
    prepend ha hb (fun μ hμ => (hv μ hμ).2) hf hm hB
  rcases hx with h | h
  · exact prepend ha hb (ms := []) (by simp) (by simp)
      (by rw [show compose [] = id from rfl, image_id]; exact h) p
  let μ := Move.shift a b (Par.H k t / 2)
  have hv' : μ.Valid := ⟨hab.le,by linarith⟩
  have hf' : ∀ z ∉ column a b, μ.map z = z := by
    intro z hz
    simp [μ,Move.map,hz]
  refine prepend ha hb (ms := [μ]) (by simpa using hv') (by simpa using hf') ?_ p
  refine agree_trans (Last.transport (shift_aeBij a b (Par.H k t / 2)) hf' h) ?_
  apply Last.ae_iff_agree.mp
  refine Filter.Eventually.of_forall fun z hz => ?_
  change z ∈ compose [.shift a b (Par.H k t / 2)] '' _ ↔ _
  rw [shift_image,mem_compl_iff,half_period]
  simp [hz]

end TwoThirds.LocalProgram
