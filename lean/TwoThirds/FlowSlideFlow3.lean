import TwoThirds.FlowSlideFlow2

/-!
# Lemma A.1 for the slide: the ODE in local coordinates (tex 449)

For `q ∈ G` the trajectory `t ↦ X (s t) q` runs along the boundary of `R_c`; off the countably many
times at which it passes a corner it is on the interior of a side, which lies in one of the regions
`B`, `L`, `T`, `R` of the field, and its velocity is `s (a (1_T - 1_B), h (1_L - 1_R))` there
(`FlowSlide_ode`).
-/

noncomputable section

open Set MeasureTheory Filter Topology

namespace TwoThirds

section
variable {W h a : ℝ}

/-- The local field `s (a (1_T - 1_B), h (1_L - 1_R))` as a pair. -/
def FlowSlide_vel (W h a s : ℝ) (y : ℝ × ℝ) : ℝ × ℝ :=
  (FlowSlide_c0 W h (a / h) (s * a) y, FlowSlide_c1 W h (a / h) (s * h) y)

theorem FlowSlide_vel_eq (W h a s : ℝ) (y : ℝ × ℝ) (iB iT iL iR : ℝ)
    (hB : (FlowSlide_B W h (a / h)).indicator 1 y = iB) (hT : (FlowSlide_T W h (a / h)).indicator 1 y = iT)
    (hL : (FlowSlide_L W h (a / h)).indicator 1 y = iL) (hR : (FlowSlide_R W h (a / h)).indicator 1 y = iR) :
    FlowSlide_vel W h a s y = (s * a * (iT - iB), s * h * (iL - iR)) := by
  simp only [FlowSlide_vel, FlowSlide_c0, FlowSlide_c1, hB, hT, hL, hR]

theorem FlowSlide_ind_in {S : Set (ℝ × ℝ)} {y : ℝ × ℝ} (h : y ∈ S) : S.indicator 1 y = (1 : ℝ) := by
  classical
  simp [indicator_apply, h]

theorem FlowSlide_ind_out {S : Set (ℝ × ℝ)} {y : ℝ × ℝ} (h : y ∉ S) : S.indicator 1 y = (0 : ℝ) := by
  classical
  simp [indicator_apply, h]

/-- The ODE in local coordinates: off a countable set of times, the trajectory of `q ∈ G` has the
velocity of the field. -/
theorem FlowSlide_ode (ha : 0 < a) (hh : 0 < h) {s : ℝ} (hs : s ≠ 0) {q : ℝ × ℝ}
    (hq : q ∈ FlowSlide_G W h a) :
    ∃ E : Set ℝ, E.Countable ∧ ∀ t ∉ E, HasDerivAt (fun t => FlowSlide_X W h a (s * t) q)
      (FlowSlide_vel W h a s (FlowSlide_X W h a (s * t) q)) t := by
  obtain ⟨hP, -, -, -⟩ := FlowSlide_G_phase ha hh hq
  obtain ⟨hb, hg1, hg2⟩ := hq
  have hc0 := (FlowSlide_lev ha hh hb).1
  obtain ⟨hL0, hth, hth0, htv, htv0⟩ := slide_facts' (W := W) ha hh hc0 hg1 hg2
  have hX : ∀ t, FlowSlide_X W h a (s * t) q = slidePos W h a (slideLev W h a q.1 q.2)
      (Int.fract ((slidePhase W h a (slideLev W h a q.1 q.2) q.1 q.2 + s * t) /
        slidePer W h a (slideLev W h a q.1 q.2)) * slidePer W h a (slideLev W h a q.1 q.2)) :=
    fun t => by rw [FlowSlide_X, if_pos hb, FlowSlide_core_eq, if_neg hP.ne']
  generalize slideLev W h a q.1 q.2 = c at *
  generalize slidePhase W h a c q.1 q.2 = σ0 at *
  have hPe : slidePer W h a c = 2 * slideTh W h a c + 2 * slideTv h c := rfl
  generalize slidePer W h a c = P at *
  have eth : a * slideTh W h a c = W - 2 * (a * c / h) := by rw [mul_comm]; exact hth
  have etv : a * slideTv h c = a - 2 * (a * c / h) := by
    unfold slideTv
    rw [show a * ((h - c - c) / h) = a * h / h - 2 * (a * c / h) by ring,
      mul_div_cancel_right₀ _ hh.ne']
  have hk : ∀ y : ℝ, a / h * (h * y) = a * y := fun y => by
    rw [← mul_assoc, div_mul_cancel₀ _ hh.ne']
  have hkc : a / h * c = a * c / h := by ring
  have hpos1 : ∀ σ, σ < slideTh W h a c → slidePos W h a c σ = (W - a * c / h - a * σ, c) := by
    intro σ h1; unfold slidePos; rw [if_pos h1]
  have hpos2 : ∀ σ, slideTh W h a c ≤ σ → σ < slideTh W h a c + slideTv h c →
      slidePos W h a c σ = (a * c / h, c + h * (σ - slideTh W h a c)) := by
    intro σ h1 h2; unfold slidePos; rw [if_neg (not_lt.2 h1), if_pos h2]
  have hpos3 : ∀ σ, slideTh W h a c + slideTv h c ≤ σ → σ < 2 * slideTh W h a c + slideTv h c →
      slidePos W h a c σ = (a * c / h + a * (σ - slideTh W h a c - slideTv h c), h - c) := by
    intro σ h1 h2; unfold slidePos
    rw [if_neg (by linarith), if_neg (not_lt.2 h1), if_pos h2]
  have hpos4 : ∀ σ, 2 * slideTh W h a c + slideTv h c ≤ σ →
      slidePos W h a c σ =
        (W - a * c / h, h - c - h * (σ - 2 * slideTh W h a c - slideTv h c)) := by
    intro σ h1; unfold slidePos
    rw [if_neg (by linarith), if_neg (by linarith), if_neg (not_lt.2 h1)]
  generalize slideTh W h a c = th at *
  generalize slideTv h c = tv at *
  set F : Set ℝ := {0, th, th + tv, 2 * th + tv} with hF
  refine ⟨⋃ n : ℤ, (fun t : ℝ => σ0 + s * t - n * P) ⁻¹' F, countable_iUnion fun n =>
    (Set.Finite.preimage (fun x _ y _ hxy => mul_left_cancel₀ hs (by (try dsimp only at hxy); linarith))
      (Set.toFinite F)).countable, fun t ht => ?_⟩
  set n := ⌊(σ0 + s * t) / P⌋ with hn
  have f1 : (n : ℝ) ≤ (σ0 + s * t) / P := Int.floor_le _
  have f2 : (σ0 + s * t) / P < n + 1 := Int.lt_floor_add_one _
  rw [le_div_iff₀ hP] at f1
  rw [div_lt_iff₀ hP] at f2
  have hnot : σ0 + s * t - n * P ∉ F := fun hm => ht (mem_iUnion.2 ⟨n, hm⟩)
  simp only [hF, mem_insert_iff, mem_singleton_iff, not_or] at hnot
  obtain ⟨n0, n1, n2, n3⟩ := hnot
  have hXt : FlowSlide_X W h a (s * t) q = slidePos W h a c (σ0 + s * t - n * P) := by
    rw [hX, Int.fract, ← hn, sub_mul, div_mul_cancel₀ _ hP.ne']
  have e1 : ((n : ℝ) + 1) * P = n * P + P := by ring
  generalize hσ : σ0 + s * t - n * P = σ at n0 n1 n2 n3 hXt
  have hσ0 : 0 < σ := lt_of_le_of_ne (by linarith) (Ne.symm n0)
  have hσP : σ < P := by linarith
  rw [hXt]
  rcases lt_or_ge σ th with c1 | c1
  · -- the bottom side, in `B`
    have hd := FlowSlide_side (f := fun t => FlowSlide_X W h a (s * t) q) hX hP (r1 := 0)
      (r2 := th) le_rfl (by linarith) (b := (W - a * c / h, c)) (d := (-a, 0))
      (fun σ _ h2 => by rw [hpos1 σ h2]; refine Prod.ext ?_ ?_ <;> simp <;> ring)
      (n := n) (by rw [hσ]; exact hσ0) (by rw [hσ]; exact c1)
    rw [hpos1 σ c1]
    have m1 : 0 < a * σ := mul_pos ha hσ0
    have m2 : a * σ < a * th := mul_lt_mul_of_pos_left c1 ha
    rw [FlowSlide_vel_eq W h a s (W - a * c / h - a * σ, c) 1 0 0 0
      (FlowSlide_ind_in ⟨hc0, by dsimp only; linarith, by dsimp only; linarith,
        by dsimp only; linarith⟩)
      (FlowSlide_ind_out fun hm => by obtain ⟨h1, -⟩ := hm; dsimp only at h1; linarith)
      (FlowSlide_ind_out fun hm => by obtain ⟨-, -, h3, -⟩ := hm; dsimp only at h3; linarith)
      (FlowSlide_ind_out fun hm => by obtain ⟨-, -, h3, -⟩ := hm; dsimp only at h3; linarith)]
    convert hd using 1
    refine Prod.ext ?_ ?_ <;> simp <;> ring
  rcases lt_or_ge σ (th + tv) with c2 | c2
  · -- the left side, in `L`
    have c1' : th < σ := lt_of_le_of_ne c1 (Ne.symm n1)
    have hd := FlowSlide_side (f := fun t => FlowSlide_X W h a (s * t) q) hX hP (r1 := th)
      (r2 := th + tv) (by linarith) (by linarith) (b := (a * c / h, c - h * th)) (d := (0, h))
      (fun σ h1 h2 => by rw [hpos2 σ h1.le h2]; refine Prod.ext ?_ ?_ <;> simp <;> ring)
      (n := n) (by rw [hσ]; exact c1') (by rw [hσ]; exact c2)
    rw [hpos2 σ c1 c2]
    have m1 : 0 < a * (σ - th) := mul_pos ha (by linarith)
    have m2 : a * (σ - th) < a * tv := mul_lt_mul_of_pos_left (by linarith) ha
    have k1 : a / h * (c + h * (σ - th)) = a * c / h + a * (σ - th) := by
      rw [mul_add, hk, hkc]
    have k2 : a / h * (h - (c + h * (σ - th))) = a - a * c / h - a * (σ - th) := by
      rw [show h - (c + h * (σ - th)) = h * 1 - c - h * (σ - th) by ring, mul_sub, mul_sub, hk, hk,
        hkc]; ring
    rw [FlowSlide_vel_eq W h a s (a * c / h, c + h * (σ - th)) 0 0 1 0
      (FlowSlide_ind_out fun hm => by obtain ⟨-, -, h3, -⟩ := hm; dsimp only at h3; linarith)
      (FlowSlide_ind_out fun hm => by obtain ⟨-, -, h3, -⟩ := hm; dsimp only at h3; linarith)
      (FlowSlide_ind_in ⟨hL0, by dsimp only; linarith, by dsimp only; linarith,
        by dsimp only; linarith⟩)
      (FlowSlide_ind_out fun hm => by obtain ⟨h1, -⟩ := hm; dsimp only at h1; linarith)]
    convert hd using 1
    refine Prod.ext ?_ ?_ <;> simp <;> ring
  rcases lt_or_ge σ (2 * th + tv) with c3 | c3
  · -- the top side, in `T`
    have c2' : th + tv < σ := lt_of_le_of_ne c2 (Ne.symm n2)
    have hd := FlowSlide_side (f := fun t => FlowSlide_X W h a (s * t) q) hX hP (r1 := th + tv)
      (r2 := 2 * th + tv) (by linarith) (by linarith) (b := (a * c / h - a * (th + tv), h - c))
      (d := (a, 0))
      (fun σ h1 h2 => by rw [hpos3 σ h1.le h2]; refine Prod.ext ?_ ?_ <;> simp <;> ring)
      (n := n) (by rw [hσ]; exact c2') (by rw [hσ]; exact c3)
    rw [hpos3 σ c2 c3]
    have m1 : 0 < a * (σ - th - tv) := mul_pos ha (by linarith)
    have m2 : a * (σ - th - tv) < a * th := mul_lt_mul_of_pos_left (by linarith) ha
    have k1 : a / h * (h - (h - c)) = a * c / h := by rw [show h - (h - c) = c by ring, hkc]
    rw [FlowSlide_vel_eq W h a s (a * c / h + a * (σ - th - tv), h - c) 0 1 0 0
      (FlowSlide_ind_out fun hm => by obtain ⟨-, h2, -⟩ := hm; dsimp only at h2; linarith)
      (FlowSlide_ind_in ⟨by dsimp only; linarith, by dsimp only; linarith,
        by dsimp only; linarith, by dsimp only; linarith⟩)
      (FlowSlide_ind_out fun hm => by obtain ⟨-, -, -, h4⟩ := hm; dsimp only at h4; linarith)
      (FlowSlide_ind_out fun hm => by obtain ⟨-, -, -, h4⟩ := hm; dsimp only at h4; linarith)]
    convert hd using 1
    refine Prod.ext ?_ ?_ <;> simp <;> ring
  · -- the right side, in `R`
    have c3' : 2 * th + tv < σ := lt_of_le_of_ne c3 (Ne.symm n3)
    have hd := FlowSlide_side (f := fun t => FlowSlide_X W h a (s * t) q) hX hP (r1 := 2 * th + tv)
      (r2 := P) (by linarith) le_rfl (b := (W - a * c / h, h - c + h * (2 * th + tv)))
      (d := (0, -h))
      (fun σ h1 _ => by rw [hpos4 σ h1.le]; refine Prod.ext ?_ ?_ <;> simp <;> ring)
      (n := n) (by rw [hσ]; exact c3') (by rw [hσ]; exact hσP)
    rw [hpos4 σ c3]
    have m1 : 0 < a * (σ - 2 * th - tv) := mul_pos ha (by linarith)
    have m2 : a * (σ - 2 * th - tv) < a * tv := mul_lt_mul_of_pos_left (by linarith) ha
    have k1 : a / h * (h - c - h * (σ - 2 * th - tv)) = a - a * c / h - a * (σ - 2 * th - tv) := by
      rw [show h - c - h * (σ - 2 * th - tv) = h * 1 - c - h * (σ - 2 * th - tv) by ring, mul_sub,
        mul_sub, hk, hk, hkc]; ring
    have k2 : a / h * (h - (h - c - h * (σ - 2 * th - tv))) = a * c / h + a * (σ - 2 * th - tv) := by
      rw [show h - (h - c - h * (σ - 2 * th - tv)) = c + h * (σ - 2 * th - tv) by ring, mul_add, hk,
        hkc]
    rw [FlowSlide_vel_eq W h a s (W - a * c / h, h - c - h * (σ - 2 * th - tv)) 0 0 0 1
      (FlowSlide_ind_out fun hm => by obtain ⟨-, -, -, h4⟩ := hm; dsimp only at h4; linarith)
      (FlowSlide_ind_out fun hm => by obtain ⟨-, -, -, h4⟩ := hm; dsimp only at h4; linarith)
      (FlowSlide_ind_out fun hm => by obtain ⟨-, h2, -⟩ := hm; dsimp only at h2; linarith)
      (FlowSlide_ind_in ⟨by dsimp only; linarith, by dsimp only; linarith,
        by dsimp only; linarith, by dsimp only; linarith⟩)]
    convert hd using 1
    refine Prod.ext ?_ ?_ <;> simp <;> ring

end

end TwoThirds
