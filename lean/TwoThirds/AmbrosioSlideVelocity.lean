import TwoThirds.AmbrosioSlide
import TwoThirds.FlowSlideHamC

/-!
The two orientations use the same level rectangles. Off the exceptional lines the signed
Hamiltonian gives a constant velocity on each open piece. Along any regular level where two
pieces meet, a linear functional takes value one on both of their velocities.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped NNReal Topology

namespace TwoThirds

open Superexponential (Plane project)
open Superexponential.Ambrosio.Turn

/-- The centered Hamiltonians from the explicit flow and the action and angle construction agree
definitionally, for either orientation. -/
theorem FlowSlide_Hc_eq_AmbrosioSlide_Hs (x y W h a : ℝ) (cw : Bool) :
    FlowSlide_Hc x y W h a cw = AmbrosioSlide_Hs x y W h a cw := rfl

section
variable {x y W h a : ℝ} {cw : Bool}

theorem AmbrosioSlide_sign_ne : AmbrosioSlide_sg cw ≠ 0 := by
  cases cw <;> norm_num [AmbrosioSlide_sg]

theorem AmbrosioSlide_Hs_diff {p : Plane} {L : Plane →L[ℝ] ℝ}
    (hL : HasFDerivAt (AmbrosioSlide_H x y W h a) L p) :
    HasFDerivAt (AmbrosioSlide_Hs x y W h a cw) (AmbrosioSlide_sg cw • L) p :=
  hL.const_mul _

theorem AmbrosioSlide_Hs_lineDeriv {p v : Plane} {L : Plane →L[ℝ] ℝ}
    (hL : HasFDerivAt (AmbrosioSlide_H x y W h a) L p) :
    lineDeriv ℝ (AmbrosioSlide_Hs x y W h a cw) p v =
      AmbrosioSlide_sg cw * lineDeriv ℝ (AmbrosioSlide_H x y W h a) p v := by
  rw [((AmbrosioSlide_Hs_diff (cw := cw) hL).hasLineDerivAt v).lineDeriv,
    (hL.hasLineDerivAt v).lineDeriv]
  rfl

theorem AmbrosioSlide_Hs_lipschitz (ha : 0 < a) (hh : 0 < h) :
    LipschitzWith (a + h).toNNReal (AmbrosioSlide_Hs x y W h a cw) := by
  cases cw
  · have e : AmbrosioSlide_Hs x y W h a false = -AmbrosioSlide_H x y W h a := by
      funext p; simp [AmbrosioSlide_Hs, AmbrosioSlide_sg]
    rw [e]
    exact (AmbrosioSlide_lipschitz x y W hh ha).neg
  · have e : AmbrosioSlide_Hs x y W h a true = AmbrosioSlide_H x y W h a := by
      funext p; simp [AmbrosioSlide_Hs, AmbrosioSlide_sg]
    rw [e]
    exact AmbrosioSlide_lipschitz x y W hh ha

/-- The two components of the velocity are the signed Hamiltonian derivatives almost everywhere. -/
def AmbrosioSlide_matches (x y W h a : ℝ) (cw : Bool) (u : Plane → Plane) : Prop :=
  ∀ᵐ p, u p 0 = -lineDeriv ℝ (AmbrosioSlide_Hs x y W h a cw) p (EuclideanSpace.single 1 1) ∧
    u p 1 = lineDeriv ℝ (AmbrosioSlide_Hs x y W h a cw) p (EuclideanSpace.single 0 1)

theorem AmbrosioSlide_field_matches (hv : (Move.slide x y W h a cw).Valid) :
    AmbrosioSlide_matches x y W h a cw (slideField x y W h a cw ∘ project) := by
  obtain ⟨hW, hW1, ha, hah, hh1⟩ := hv
  rw [AmbrosioSlide_matches, ← FlowSlide_Hc_eq_AmbrosioSlide_Hs]
  exact FlowSlide_ham_ae_c ha hah hh1 hW hW1

theorem AmbrosioSlide_matches_unsigned (hW1 : W ≤ 1) (hh1 : h ≤ 1) (ha : 0 < a) (hh : 0 < h)
    {u : Plane → Plane} (hu : AmbrosioSlide_matches x y W h a cw u) :
    ∀ᵐ p, u p 0 = -AmbrosioSlide_sg cw *
        lineDeriv ℝ (AmbrosioSlide_H x y W h a) p (EuclideanSpace.single 1 1) ∧
      u p 1 = AmbrosioSlide_sg cw *
        lineDeriv ℝ (AmbrosioSlide_H x y W h a) p (EuclideanSpace.single 0 1) := by
  filter_upwards [hu, measure_eq_zero_iff_ae_notMem.1 (AmbrosioSlide_volume_N x y W (a := a) hh)]
    with p hp hN
  obtain ⟨L, hL⟩ := AmbrosioSlide_H_diff x y hW1 hh1 ha hh hN
  rw [AmbrosioSlide_Hs_lineDeriv hL, AmbrosioSlide_Hs_lineDeriv hL, ← neg_mul] at hp
  exact hp

/-- Phase uniqueness for any bounded representative of the signed Hamiltonian field. -/
theorem slide_uniqueness_of_field (hv : (Move.slide x y W h a cw).Valid)
    {u : Plane → Plane} {B : ℝ} (hb : ∀ p, ‖u p‖ ≤ B)
    (hae : AmbrosioSlide_matches x y W h a cw u)
    {X : ℝ → Plane → Plane} (hX : Superexponential.IsRegularLagrangianFlow u X) :
    ∀ᵐ p, project (X 1 p) = (Move.slide x y W h a cw).map (project p) := by
  have ⟨_, hW1, ha, hah, hh1⟩ := hv
  exact slide_uniqueness x y W h a cw hv hb
    (AmbrosioSlide_matches_unsigned hW1 hh1 ha (ha.trans_le hah) hae) X hX

/-- The phase uniqueness theorem for the field used in Lemma A.1. -/
theorem slideField_uniqueness (hv : (Move.slide x y W h a cw).Valid)
    {X : ℝ → Plane → Plane} (hX : Superexponential.IsRegularLagrangianFlow
      (slideField x y W h a cw ∘ project) X) :
    ∀ᵐ p, project (X 1 p) = (Move.slide x y W h a cw).map (project p) := by
  obtain ⟨_, ⟨B, hB⟩, _, _⟩ := FlowSlide_static x y W h a cw hv
  exact slide_uniqueness_of_field hv (fun p => hB (project p)) (AmbrosioSlide_field_matches hv) hX

def AmbrosioSlide_velocity (x y W h a : ℝ) (cw : Bool) (p : Plane) : Plane :=
  if W / 2 < |AmbrosioSlide_Y x y W h p 0| ∨ h / 2 < |AmbrosioSlide_Y x y W h p 1| then 0
  else if (h / 2 - |AmbrosioSlide_Y x y W h p 1|) / h <
      (W / 2 - |AmbrosioSlide_Y x y W h p 0|) / a then
    vec (AmbrosioSlide_sg cw * (a * AmbrosioSlide_sgn (AmbrosioSlide_Y x y W h p 1))) 0
  else vec 0 (-(AmbrosioSlide_sg cw * (h * AmbrosioSlide_sgn (AmbrosioSlide_Y x y W h p 0))))

theorem AmbrosioSlide_velocity_diff (hW1 : W ≤ 1) (hh1 : h ≤ 1) (ha : 0 < a) (hh : 0 < h)
    {p : Plane} (hp : p ∉ AmbrosioSlide_N x y W h a) {L : Plane →L[ℝ] ℝ}
    (hL : HasFDerivAt (AmbrosioSlide_H x y W h a) L p) :
    AmbrosioSlide_velocity x y W h a cw p 0 = -AmbrosioSlide_sg cw * L (EuclideanSpace.single 1 1) ∧
    AmbrosioSlide_velocity x y W h a cw p 1 = AmbrosioSlide_sg cw * L (EuclideanSpace.single 0 1) := by
  have e := AmbrosioSlide_speed x y hW1 hh hh1 ha hp
  rw [(hL.hasLineDerivAt _).lineDeriv, (hL.hasLineDerivAt _).lineDeriv] at e
  simp only [← AmbrosioSlide_trap_iff (W := W) ha hh] at e
  have e0 := congrArg Prod.fst e
  have e1 := congrArg Prod.snd e
  unfold AmbrosioSlide_velocity
  split_ifs at e0 e1 ⊢ <;> simp_all [vec, ← mul_neg, mul_comm, mul_left_comm]

theorem AmbrosioSlide_ae_velocity (hW1 : W ≤ 1) (hh1 : h ≤ 1) (ha : 0 < a) (hh : 0 < h)
    {u : Plane → Plane} (hu : AmbrosioSlide_matches x y W h a cw u) :
    u =ᵐ[volume] AmbrosioSlide_velocity x y W h a cw := by
  filter_upwards [AmbrosioSlide_matches_unsigned hW1 hh1 ha hh hu,
    measure_eq_zero_iff_ae_notMem.1 (AmbrosioSlide_volume_N x y W (a := a) hh)] with p hpu hp
  obtain ⟨L, hL⟩ := AmbrosioSlide_H_diff x y hW1 hh1 ha hh hp
  rw [(hL.hasLineDerivAt _).lineDeriv, (hL.hasLineDerivAt _).lineDeriv] at hpu
  have e := AmbrosioSlide_velocity_diff (cw := cw) hW1 hh1 ha hh hp hL
  ext i
  fin_cases i
  · exact hpu.1.trans e.1.symm
  · exact hpu.2.trans e.2.symm

theorem AmbrosioSlide_sgn_eventually {f : Plane → ℝ} {p : Plane} (hf : ContinuousAt f p)
    (hp : f p ≠ 0) : ∀ᶠ q in 𝓝 p, AmbrosioSlide_sgn (f q) = AmbrosioSlide_sgn (f p) := by
  rcases lt_or_gt_of_ne hp with hn | hp
  · filter_upwards [hf.eventually_lt continuousAt_const hn] with q hq
    simp [AmbrosioSlide_sgn, hn.not_gt, hq.not_gt]
  · filter_upwards [continuousAt_const.eventually_lt hf hp] with q hq
    simp [AmbrosioSlide_sgn, hp, hq]

theorem AmbrosioSlide_Y_continuousAt (hW1 : W ≤ 1) (hh1 : h ≤ 1) {p : Plane}
    (h0 : |AmbrosioSlide_Y x y W h p 0| < W / 2)
    (h1 : |AmbrosioSlide_Y x y W h p 1| < h / 2) :
    ContinuousAt (AmbrosioSlide_Y x y W h) p := by
  have hev := ctr_eventuallyEq (x + W / 2) (y + h / 2) 0
    (AmbrosioSlide_hk x y hW1 hh1 h0 h1)
  exact ((continuousAt_id.sub continuousAt_const).sub continuousAt_const).congr hev.symm

theorem AmbrosioSlide_velocity_out {p : Plane}
    (hp : W / 2 < |AmbrosioSlide_Y x y W h p 0| ∨ h / 2 < |AmbrosioSlide_Y x y W h p 1|) :
    ∀ᶠ q in 𝓝 p, AmbrosioSlide_velocity x y W h a cw q = 0 := by
  rcases hp with hp | hp
  · filter_upwards [continuousAt_const.eventually_lt
      (AmbrosioSlide_abs_cont x y W h 0).continuousAt hp] with q hq
    exact if_pos (Or.inl hq)
  · filter_upwards [continuousAt_const.eventually_lt
      (AmbrosioSlide_abs_cont x y W h 1).continuousAt hp] with q hq
    exact if_pos (Or.inr hq)

theorem AmbrosioSlide_velocity_locally_constant (hW1 : W ≤ 1) (hh1 : h ≤ 1)
    (ha : 0 < a) (hh : 0 < h) {p : Plane} (hp : p ∉ AmbrosioSlide_N x y W h a) :
    ∀ᶠ q in 𝓝 p, AmbrosioSlide_velocity x y W h a cw q = AmbrosioSlide_velocity x y W h a cw p := by
  let Y := AmbrosioSlide_Y x y W h
  obtain ⟨b0, b1, n0, n1, hne⟩ := AmbrosioSlide_notN x y ha hh hp
  by_cases hout : W / 2 < |Y p 0| ∨ h / 2 < |Y p 1|
  · simpa only [show AmbrosioSlide_velocity x y W h a cw p = 0 from if_pos hout] using
      AmbrosioSlide_velocity_out (a := a) (cw := cw) hout
  have h0 : |Y p 0| < W / 2 := lt_of_le_of_ne (not_lt.1 (not_or.1 hout).1) b0
  have h1 : |Y p 1| < h / 2 := lt_of_le_of_ne (not_lt.1 (not_or.1 hout).2) b1
  have hY := AmbrosioSlide_Y_continuousAt hW1 hh1 h0 h1
  let R (i : Fin 2) (q : Plane) : ℝ := ((if i = 0 then W else h) / 2 - |Y q i|) /
    (if i = 0 then a else h)
  have hR (i : Fin 2) : ContinuousAt (R i) p :=
    ((continuousAt_const.sub (AmbrosioSlide_abs_cont x y W h i).continuousAt).div_const _)
  have near0 := (AmbrosioSlide_abs_cont x y W h 0).continuousAt.eventually_lt continuousAt_const h0
  have near1 := (AmbrosioSlide_abs_cont x y W h 1).continuousAt.eventually_lt continuousAt_const h1
  have near_i (i : Fin 2) (hn : Y p i ≠ 0) :=
    AmbrosioSlide_sgn_eventually ((AmbrosioSlide_cont_coord i).continuousAt.comp hY) hn
  have hne' : R 1 p ≠ R 0 p := by simpa [R] using hne
  rcases lt_or_gt_of_ne hne' with ht | ht
  · filter_upwards [near0, near1, near_i 1 n1, (hR 1).eventually_lt (hR 0) ht] with q q0 q1 qs qt
    simp [R, Y] at ht qt
    simp only [Y] at hout
    simp only [Function.comp_apply] at qs
    simp [AmbrosioSlide_velocity, hout, not_lt.mpr q0.le, not_lt.mpr q1.le, qt, ht, qs]
  · filter_upwards [near0, near1, near_i 0 n0, (hR 0).eventually_lt (hR 1) ht] with q q0 q1 qs qt
    simp [R, Y] at ht qt
    simp only [Y] at hout
    simp only [Function.comp_apply] at qs
    simp [AmbrosioSlide_velocity, hout, not_lt.mpr q0.le, not_lt.mpr q1.le, ht.not_gt, qt.not_gt, qs]

end
end TwoThirds
