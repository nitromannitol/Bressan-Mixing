import Bressan.SpeedTheorem
import Bressan.SeparationReversal
import Bressan.SeparationSelection
import Bressan.SeparationLocalization

/-! # Theorem 1 of the paper on Conjecture 2 and the failure of Bressan's Conjecture 2

Section 3 of the paper on Conjecture 2. Let `n` be a multiple of four, `h = n^{-n} ≤ ε/128`, `ρ` an
odd multiple of `h/2` in `[ε/64, ε/32]` and `λ = ε/ρ ∈ [32, 64]`. The flow `Φ` of the time reversal
of the field of Theorem 2 has speed at most `9/32`, and the selected open set `S` has area more than
`1/16`. The trajectories of `Φ` from `S` and from `S + (0,ρ)` stay in the box `[-2,2]²`, where the
localized field agrees with the reversed field, so the flow `Ψ` of the localized field follows them.
A vertical line cuts `S` into an open set `S₁` of area `λ⁻²`, and the dilation by `λ` about
`(0, 1/2)` gives `X` of area one, `X + (0, ε)` the dilation of `S₁ + (0, ρ)`, and the field `f`. -/
noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff ENNReal Topology
namespace Bressan.Separation
open Bressan.Repair Bressan.Chord Bressan.Speed

private theorem coord_le (x : Plane) (i : Fin 2) : |x i| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i

private theorem norm_le_coords (x : Plane) : ‖x‖ ≤ |x 0| + |x 1| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  rw [Real.sqrt_le_left (by positivity)]
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [abs_nonneg (x 0), abs_nonneg (x 1), sq_abs (x 0), sq_abs (x 1)]

private theorem dilate_coord (lam : ℝ) (q c : Plane) : (lam • (q - c)) 1 = lam * (q 1 - c 1) := by
  simp

/-- The trajectories of the reversed flow from the region `0 < x < 1`, `1/3 < y < 2/3 + 1/32` stay
in the box `[-2,2]²`, so the localized flow follows them and ends at the same point, at a height
strictly between zero and one. -/
private theorem follows {u w Φ Ψ : ℝ → Plane → Plane} (hΦ : IsFlow u Φ) (hΨ : IsFlow w Ψ)
    (hw : BoundedLipschitz w) {V : ℝ} (hV : V ≤ 9/32)
    (speed : ∀ t ∈ Icc (0:ℝ) 1, ∀ p, ‖u t p‖ ≤ V)
    (agree : ∀ t ∈ Icc (0:ℝ) 1, ∀ p ∈ box 2, w t p = u t p) {z : Plane}
    (hz : 0 < z 0 ∧ z 0 < 1 ∧ 1/3 < z 1 ∧ z 1 < 2/3 + 1/32) :
    Ψ 1 z = Φ 1 z ∧ 0 < Φ 1 z 1 ∧ Φ 1 z 1 < 1 := by
  have near : ∀ t ∈ Icc (0:ℝ) 1, ‖Φ t z - z‖ ≤ 9/32 := by
    intro t ht
    have d := displacement_le hΦ speed z t ht
    have hV0 : 0 ≤ V := (norm_nonneg _).trans (speed 0 ⟨le_rfl, zero_le_one⟩ z)
    nlinarith [ht.1, ht.2]
  have inbox : ∀ t ∈ Icc (0:ℝ) 1, Φ t z ∈ box 2 := by
    intro t ht
    have h0 := (coord_le (Φ t z - z) 0).trans (near t ht)
    have h1 := (coord_le (Φ t z - z) 1).trans (near t ht)
    simp only [PiLp.sub_apply] at h0 h1
    constructor <;> rw [abs_le] <;> constructor <;>
      linarith [abs_le.mp h0, abs_le.mp h1, hz.1, hz.2.1, hz.2.2.1, hz.2.2.2]
  have solves : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt (fun s => Φ s z) (w t (Φ t z)) (Icc 0 1) t := by
    intro t ht
    rw [agree t ht _ (inbox t ht)]
    exact hΦ.2 z t ht
  have same := curve_unique hw solves (hΨ.2 z) (by rw [hΦ.1, hΨ.1]) 1 ⟨zero_le_one, le_rfl⟩
  have h1 := (coord_le (Φ 1 z - z) 1).trans (near 1 ⟨zero_le_one, le_rfl⟩)
  simp only [PiLp.sub_apply] at h1
  refine ⟨same.symm, ?_, ?_⟩ <;> linarith [abs_le.mp h1, hz.2.2.1, hz.2.2.2]

set_option maxHeartbeats 1000000 in
/-- The proof of Theorem 1 for a property `Q` of sets that is preserved by the dilations and that
some subset of area `m` of every bounded open set of area greater than `m` has. With `Q` the
property of being open this is Theorem 1; with `Q` the property of being compact it is the remark at
the end of Section 3 of the paper on Conjecture 2. -/
private theorem separation_of_cut (Q : Set Plane → Prop)
    (hQ : ∀ lam : ℝ, 0 < lam → ∀ (c : Plane) (S₁ : Set Plane), Q S₁ → Q {p | lam⁻¹ • p + c ∈ S₁})
    (cut : ∀ S : Set Plane, IsOpen S → Bornology.IsBounded S → ∀ m : ℝ, 0 ≤ m →
      ENNReal.ofReal m < volume S → ∃ S₁ ⊆ S, Q S₁ ∧ volume S₁ = ENNReal.ofReal m) :
    ∃ C > (0:ℝ), ∃ R > (0:ℝ), ∃ ε₀ > (0:ℝ), ∀ ε ∈ Ioo 0 ε₀, ∃ (X : Set Plane) (F : PlaneFlow),
      Q X ∧ Bornology.IsBounded X ∧ volume X = 1 ∧
      (∀ t ∈ Icc (0:ℝ) 1, ∀ p, divergence (F.velocity t) p = 0) ∧
      (∀ t p, p ∉ box R → F.velocity t p = 0) ∧
      (∀ p ∈ X, F.trajectory 1 p 1 < -1/2) ∧
      (∀ p ∈ X, 1/2 < F.trajectory 1 (p + EuclideanSpace.single 1 ε) 1) ∧
      (∀ t ∈ Icc (0:ℝ) 1, ∀ p, ‖F.velocity t p‖ ≤ C) ∧
      totalVariation 1 F.velocity ≤
        ENNReal.ofReal (C * Real.log (1/ε) / Real.log (Real.log (1/ε))) := by
  obtain ⟨C₂, hC₂, speedT⟩ := speed_construction
  obtain ⟨C₀, hC₀, loc⟩ := localization
  obtain ⟨C₁, hC₁, param⟩ := parameters
  obtain ⟨ε₁, hε₁, hparam⟩ := param (32 * C₂)
  refine ⟨4096 * C₀ * (C₂ + 1) * C₁ + 64 * C₀, by positivity, 320, by norm_num,
    min ε₁ 1, lt_min hε₁ one_pos, fun ε hε => ?_⟩
  have hεpos : 0 < ε := hε.1
  have hε1 : ε < 1 := hε.2.trans_le (min_le_right _ _)
  obtain ⟨n, hn4, hn8, hnN, hh, hnL⟩ := hparam ε ⟨hεpos, hε.2.trans_le (min_le_left _ _)⟩
  have hK : 0 < n ^ n := pow_pos (by omega) n
  have npos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have n8 : (8:ℝ) ≤ n := by exact_mod_cast hn8
  have hpos : (0:ℝ) < 1 / ((n^n:ℕ):ℝ) := by positivity
  obtain ⟨j, hj⟩ := odd_multiple hpos hεpos hh
  -- The translation `ρ` and the dilation factor `λ`.
  have ρpos : 0 < (2*j+1) * (1/((n^n:ℕ):ℝ)) / 2 := by linarith [hj.1, hεpos]
  set ρ := (2*j+1) * (1/((n^n:ℕ):ℝ)) / 2 with hρ
  set lam := ε / ρ with hlam
  have lampos : 0 < lam := by positivity
  have lam_lo : 32 ≤ lam := by rw [hlam, le_div_iff₀ ρpos]; linarith [hj.2]
  have lam_hi : lam ≤ 64 := by rw [hlam, div_le_iff₀ ρpos]; linarith [hj.1]
  have lamρ : lam⁻¹ * ε = ρ := by rw [hlam]; field_simp
  -- The torus flow of Theorem 2 and its time reversal.
  obtain ⟨R, err, price, speed⟩ := speedT n hn4 hn8 (1/64) (by norm_num)
  have hV : 1/4 + C₂/n ≤ 9/32 := by
    have : C₂ / n ≤ 1/32 := by rw [div_le_iff₀ npos]; linarith
    linarith
  have hV0 : 0 ≤ 1/4 + C₂/n := by positivity
  obtain ⟨Φ, hΦ, cΦ, pΦ⟩ := reversal R
  have speedU : ∀ t ∈ Icc (0:ℝ) 1, ∀ p, ‖reversed R.flow t p‖ ≤ 1/4 + C₂/n := by
    intro t ht p
    simp only [reversed, norm_neg]
    exact speed (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ p
  -- The selected set.
  obtain ⟨S, Sopen, Sbox, Svol, Sheights⟩ := selection cΦ R.map R.preserving pΦ hK
    (η := 1/64) (a := 1/64) (ρ := ρ) (by norm_num) err ⟨j, rfl⟩
  -- The localized field and its flow.
  obtain ⟨w, wsmooth, wagree, wsupp, wdiv, wspeed, wcost⟩ := loc (reversed R.flow)
    (reversed_smooth R.flow) (reversed_periodic R.flow) (reversed_divergence R.flow) _ speedU
  have wbl := boundedLipschitz_of_support wsmooth wsupp
  obtain ⟨Ψ, hΨ⟩ := flow_exists wbl
  have fol := fun z hz => follows hΦ hΨ wbl hV speedU wagree (z := z) hz
  -- A subset `S₁` of `S` of area `λ⁻²`.
  have Sbounded : Bornology.IsBounded S := by
    refine (Metric.isBounded_closedBall (x := (0:Plane)) (r := 2)).subset fun p hp => ?_
    obtain ⟨a0, a1, b0, b1⟩ := Sbox hp
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (norm_le_coords p).trans ?_
    rw [abs_of_pos a0, abs_of_pos (by linarith)]
    linarith
  have m_lt : ENNReal.ofReal (lam⁻¹ ^ 2) < volume S := by
    refine lt_of_lt_of_le ?_ Svol
    have k8 : (8:ℝ)^8 ≤ ((n^n:ℕ):ℝ) := by
      push_cast
      calc (8:ℝ)^8 ≤ (n:ℝ)^8 := by gcongr
        _ ≤ (n:ℝ)^n := pow_le_pow_right₀ (by linarith) hn8
    have small : 1 / (4 * ((n^n:ℕ):ℝ)) ≤ 1/64 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have linv : lam⁻¹ ^ 2 ≤ 1/1024 := by
      rw [inv_pow, inv_le_comm₀ (by positivity) (by norm_num)]; nlinarith
    rw [ENNReal.ofReal_lt_ofReal_iff']
    constructor <;> linarith
  obtain ⟨S₁, S₁sub, S₁Q, hcut⟩ := cut S Sopen Sbounded _ (by positivity) m_lt
  -- The dilation.
  set c : Plane := EuclideanSpace.single 1 (1/2 : ℝ) with hc
  have mem : ∀ p ∈ {p : Plane | lam⁻¹ • p + c ∈ S₁}, lam⁻¹ • p + c ∈ S := fun p hp => S₁sub hp
  obtain ⟨F, Fv, Ft, Fdiv, Fcost⟩ := dilation wsmooth hΨ lampos c
  refine ⟨{p | lam⁻¹ • p + c ∈ S₁}, F, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hQ lam lampos c S₁ S₁Q
  · refine (Metric.isBounded_closedBall (x := (0:Plane)) (r := 64 * 3)).subset fun p hp => ?_
    obtain ⟨a0, a1, b0, b1⟩ := Sbox (mem p hp)
    rw [Metric.mem_closedBall, dist_zero_right]
    have hq : ‖lam⁻¹ • p + c‖ ≤ 2 := by
      refine (norm_le_coords _).trans ?_
      rw [abs_of_pos a0, abs_of_pos (by linarith)]
      linarith
    have hcn : ‖c‖ = 1/2 := by rw [hc]; simp
    have hp' : p = lam • ((lam⁻¹ • p + c) - c) := by
      rw [add_sub_cancel_right, smul_smul, mul_inv_cancel₀ lampos.ne', one_smul]
    rw [hp', norm_smul, Real.norm_eq_abs, abs_of_pos lampos]
    have := norm_sub_le (lam⁻¹ • p + c) c
    nlinarith [norm_nonneg ((lam⁻¹ • p + c) - c)]
  · -- The area is one.
    have pre : {p : Plane | lam⁻¹ • p + c ∈ S₁} = (fun p : Plane => lam⁻¹ • p) ⁻¹'
        ((fun q => q + c) ⁻¹' S₁) := rfl
    rw [pre, Measure.addHaar_preimage_smul volume (inv_ne_zero lampos.ne'),
      measure_preimage_add_right, hcut, finrank_euclideanSpace, Fintype.card_fin,
      ← ENNReal.ofReal_mul (abs_nonneg _)]
    rw [abs_of_pos (by positivity), inv_pow, inv_inv, mul_inv_cancel₀ (by positivity)]
    simp
  · intro t ht p
    rw [Fdiv]
    exact wdiv t ht _
  · intro t p hp
    rw [Fv, wsupp t _ ?_, smul_zero]
    intro hin
    apply hp
    obtain ⟨h0, h1⟩ := hin
    have c0 : c 0 = 0 := by rw [hc]; simp
    have c1 : c 1 = 1/2 := by rw [hc]; simp
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, c0, c1] at h0 h1
    have bound (x y : ℝ) (hy : |y| ≤ 1/2) (h : |lam⁻¹ * x + y| ≤ 4) : |x| ≤ 320 := by
      have : |lam⁻¹ * x| ≤ 4 + 1/2 := by
        calc |lam⁻¹ * x| = |(lam⁻¹ * x + y) - y| := by ring_nf
          _ ≤ |lam⁻¹ * x + y| + |y| := abs_sub _ _
          _ ≤ _ := by linarith
      rw [abs_mul, abs_of_pos (inv_pos.mpr lampos), inv_mul_le_iff₀ lampos] at this
      nlinarith [abs_nonneg x]
    exact ⟨bound _ 0 (by norm_num) (by simpa using h0), bound _ (1/2) (by norm_num [abs_of_pos]) h1⟩
  · -- The points of `X` end below `y = -1/2`.
    intro p hp
    obtain ⟨a0, a1, b0, b1⟩ := Sbox (mem p hp)
    obtain ⟨same, lo, hi⟩ := fol _ ⟨a0, a1, b0, by linarith⟩
    have ht := (Sheights _ (mem p hp)).1
    rw [Int.fract_eq_self.mpr ⟨lo.le, hi⟩] at ht
    have c1 : c 1 = 1/2 := by rw [hc]; simp
    rw [Ft, same, dilate_coord, c1]
    nlinarith [ht.2]
  · -- The points of `X + (0, ε)` end above `y = 1/2`.
    intro p hp
    obtain ⟨a0, a1, b0, b1⟩ := Sbox (mem p hp)
    have single_smul : lam⁻¹ • EuclideanSpace.single (1:Fin 2) ε =
        EuclideanSpace.single (1:Fin 2) (lam⁻¹ * ε) := by
      ext i; simp [PiLp.single_apply]
    have shift : lam⁻¹ • (p + EuclideanSpace.single 1 ε) + c =
        (lam⁻¹ • p + c) + EuclideanSpace.single 1 ρ := by
      rw [smul_add, single_smul, lamρ]; abel
    have hρ1 : ρ < 1/32 := by linarith [hj.2]
    have q0 : ((lam⁻¹ • p + c) + EuclideanSpace.single 1 ρ : Plane) 0 = (lam⁻¹ • p + c) 0 := by
      simp
    have q1 : ((lam⁻¹ • p + c) + EuclideanSpace.single 1 ρ : Plane) 1 = (lam⁻¹ • p + c) 1 + ρ := by
      simp
    obtain ⟨same, lo, hi⟩ := fol ((lam⁻¹ • p + c) + EuclideanSpace.single 1 ρ)
      ⟨by rw [q0]; exact a0, by rw [q0]; exact a1, by rw [q1]; linarith, by rw [q1]; linarith⟩
    have ht := (Sheights _ (mem p hp)).2
    rw [Int.fract_eq_self.mpr ⟨lo.le, hi⟩] at ht
    have c1 : c 1 = 1/2 := by rw [hc]; simp
    rw [Ft, shift, same, dilate_coord, c1]
    nlinarith [ht.1]
  · -- The speed is bounded.
    intro t ht p
    rw [Fv, norm_smul, Real.norm_eq_abs, abs_of_pos lampos]
    have hw : ‖w t (lam⁻¹ • p + c)‖ ≤ C₀ :=
      (wspeed t ht _).trans (by nlinarith [hV])
    have hfin : 0 ≤ 4096 * C₀ * (C₂ + 1) * C₁ := by positivity
    calc lam * ‖w t (lam⁻¹ • p + c)‖ ≤ 64 * C₀ :=
          mul_le_mul lam_hi hw (norm_nonneg _) (by norm_num)
      _ ≤ _ := by linarith
  · -- The cost.
    rw [Fcost]
    rw [reversed_cost] at wcost
    refine (mul_le_mul_right wcost _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hL : 0 ≤ Real.log (1/ε) / Real.log (Real.log (1/ε)) := by
      have : 0 < C₁ * Real.log (1/ε) / Real.log (Real.log (1/ε)) := npos.trans_le hnL
      rw [mul_div_assoc] at this
      exact (pos_of_mul_pos_right this hC₁.le).le
    have lam2 : lam ^ 2 ≤ 4096 := by nlinarith
    have costn : cost R.flow + (1/4 + C₂/n) ≤ (C₂ + 1) * n := by nlinarith
    rw [mul_div_assoc] at hnL ⊢
    calc lam ^ 2 * (C₀ * (cost R.flow + (1/4 + C₂/n)))
        ≤ 4096 * (C₀ * ((C₂ + 1) * n)) := by
          have c0 := cost_nonneg R.flow
          apply mul_le_mul lam2 _ (mul_nonneg hC₀.le (by positivity)) (by norm_num)
          exact mul_le_mul_of_nonneg_left costn hC₀.le
      _ ≤ 4096 * (C₀ * ((C₂ + 1) * (C₁ * (Real.log (1/ε) / Real.log (Real.log (1/ε)))))) := by
          gcongr
      _ ≤ _ := by nlinarith [mul_nonneg hC₀.le hL]

/-- Theorem 1 of the paper on Conjecture 2. A vertical line cuts the selected open set into an
open set of the required area. -/
theorem separation_theorem : SeparationTheorem :=
  separation_of_cut IsOpen (fun _ _ _ _ h => h.preimage (by fun_prop))
    (fun S hS hb _ hm hmS => by
      obtain ⟨x, hx⟩ := vertical_cut hS.measurableSet hb hm hmS.le
      exact ⟨S ∩ {p | p 0 < x}, inter_subset_left,
        hS.inter (isOpen_lt (by fun_prop) continuous_const), hx⟩)

/-- Theorem 1 of the paper on Conjecture 2 with `X` compact, as in the remark at the end of
Section 3 of that paper: the selected open set contains a compact set of the required area. -/
theorem compact_separation_theorem : CompactSeparationTheorem := by
  obtain ⟨C, hC, R, hR, ε₀, hε₀, H⟩ := separation_of_cut IsCompact
    (fun lam hlam c S₁ h => by
      have : {p : Plane | lam⁻¹ • p + c ∈ S₁} = (fun q => lam • (q - c)) '' S₁ := by
        ext p
        constructor
        · intro hp
          exact ⟨_, hp, by simp [smul_smul, mul_inv_cancel₀ hlam.ne']⟩
        · rintro ⟨q, hq, rfl⟩
          simpa [smul_smul, inv_mul_cancel₀ hlam.ne'] using hq
      rw [this]
      exact h.image (by fun_prop))
    (fun S hS _ _ hm hmS => compact_cut hS hm hmS)
  refine ⟨C, hC, R, hR, ε₀, hε₀, fun ε hε => ?_⟩
  obtain ⟨X, F, hX, -, rest⟩ := H ε hε
  exact ⟨X, F, hX, rest⟩

/-- The conclusion of Bressan's Conjecture 2 fails in the plane with `κ' = 1` for every constant
`c > 0` at arbitrarily small `ε`. -/
theorem separation_bound_fails :
    ∀ c > (0:ℝ), ∀ ε₀ > (0:ℝ), ∃ ε ∈ Ioo 0 ε₀, ¬ SeparationBound 2 1 c ε := by
  intro c hc ε₀ hε₀
  obtain ⟨C, hC, R, hR, ε₁, hε₁, H⟩ := separation_theorem
  have lim : Tendsto (fun ε : ℝ => Real.log (Real.log (1/ε))) (𝓝[>] 0) atTop := by
    simpa only [one_div, Function.comp_def] using Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero : Tendsto (fun x : ℝ => x⁻¹) (𝓝[>] 0) atTop))
  have m0 : (0:ℝ) < min (min ε₀ ε₁) (1/3) := by positivity
  obtain ⟨ε, hbig, hεpos, hεlt⟩ :=
    ((lim.eventually_gt_atTop (C / c)).and (Ioo_mem_nhdsGT m0)).exists
  have hε0 : ε < ε₀ := hεlt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hε1 : ε < ε₁ := hεlt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hε3 : ε < 1/3 := hεlt.trans_le (min_le_right _ _)
  refine ⟨ε, ⟨hεpos, hε0⟩, fun hb => ?_⟩
  obtain ⟨X, F, -, -, Xvol, Fdiv, Fsupp, Fdown, Fup, -, Fcost⟩ := H ε ⟨hεpos, hε1⟩
  set v : Plane := EuclideanSpace.single 1 ε with hv
  have bl := boundedLipschitz_of_support F.smooth Fsupp
  have area := flow_area bl Fdiv ⟨F.initial, F.solves⟩
  have key := hb X ((· + v) '' X) (· + v) 1 F.velocity F.trajectory Xvol
    (by rw [Set.image_add_right, measure_preimage_add_right, Xvol])
    (Set.mapsTo_image _ _)
    ((measurePreserving_add_right volume v).restrict_image_emb
      (MeasurableEquiv.addRight v).measurableEmbedding X)
    (fun x _ => by simp [hv, abs_of_pos hεpos])
    one_pos F.smooth.contDiffOn F.initial F.solves
    (fun t ht Ω hΩ => by rw [area t ht Ω hΩ]; simp)
    (by
      rintro x hx _ ⟨y, hy, rfl⟩
      have h1 := Fdown x hx
      have h2 := Fup y hy
      have h3 := coord_le (F.trajectory 1 x - F.trajectory 1 (y + v)) 1
      simp only [PiLp.sub_apply] at h3
      have : 1 ≤ |F.trajectory 1 x 1 - F.trajectory 1 (y + v) 1| := by
        rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith
      exact this.trans h3)
  have hL : 1 < Real.log (1/ε) := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    have : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    rw [lt_div_iff₀ hεpos]; nlinarith
  have hlog : |Real.log ε| = Real.log (1/ε) := by
    rw [one_div, Real.log_inv, abs_of_neg (Real.log_neg hεpos (by linarith))]
  have hloglog : 0 < Real.log (Real.log (1/ε)) := (div_pos hC hc).trans hbig
  have bound := key.trans Fcost
  rw [hlog, ENNReal.ofReal_le_ofReal_iff (by positivity)] at bound
  rw [le_div_iff₀ hloglog] at bound
  have := (div_lt_iff₀ hc).mp hbig
  nlinarith

/-- Bressan's Conjecture 2 is false. -/
theorem not_conjecture2 : ¬ Conjecture2 := by
  intro h
  obtain ⟨c, hc, hbound⟩ := h 2 le_rfl 1 one_pos
  obtain ⟨ε, hε, hfail⟩ := separation_bound_fails c hc 1 one_pos
  exact hfail (hbound ε hε)

end Bressan.Separation
