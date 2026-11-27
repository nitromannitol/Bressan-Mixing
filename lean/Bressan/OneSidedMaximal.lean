import Mathlib

/-! # The one-sided maximal inequality on the real line -/
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology

namespace Bressan

/-- The non-strict level set of the one-sided maximal function on the line.
A true Boolean selects forward intervals. -/
def oneSidedMaximalLevel (f : ℝ → ℝ) (level : ℝ) (forward : Bool) : Set ℝ :=
  {x | ∀ t < level, ∃ h > 0,
    t * h < if forward then ∫ y in x..x+h, f y else ∫ y in x-h..x, f y}

private lemma compact_forward_cover (ν : Measure ℝ) (c : ℝ≥0∞) {δ : ℝ} (hδ : 0 < δ)
    (n : ℕ) (a : ℝ) (K : Set ℝ) (hK : IsCompact K) (hlo : K ⊆ Ici a)
    (hhi : K ⊆ Iio (a+n*δ))
    (hgood : ∀ x ∈ K, ∃ h ≥ δ, c * volume (Ico x (x+h)) ≤ ν (Ico x (x+h))) :
    c * volume K ≤ ν (Ici a) := by
  induction n generalizing K a with
  | zero =>
    have he : K = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx =>
      lt_irrefl a ((hlo hx).trans_lt (by simpa using hhi hx))
    simp [he]
  | succ n ih =>
    rcases K.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨x, hx, hmin⟩ := hK.exists_isLeast hne
    obtain ⟨h, hh, hmass⟩ := hgood x hx
    have hxa := hlo hx
    have htail := ih (x+h) (K ∩ Ici (x+h)) (hK.inter_right isClosed_Ici) inter_subset_right
      (fun y hy => show y < x+h+n*δ by
        have hy' : y < a + (n+1 : ℕ)*δ := hhi hy.1
        push_cast at hy'
        change a ≤ x at hxa
        linarith)
      (fun y hy => hgood y hy.1)
    have hcov : K ⊆ Ico x (x+h) ∪ (K ∩ Ici (x+h)) := by
      intro y hy
      rcases lt_or_ge y (x+h) with hlt | hge
      · exact Or.inl ⟨hmin hy, hlt⟩
      · exact Or.inr ⟨hy, hge⟩
    calc c * volume K ≤ c * (volume (Ico x (x+h)) + volume (K ∩ Ici (x+h))) :=
          mul_le_mul_right (le_trans (measure_mono hcov) (measure_union_le _ _)) _
      _ ≤ ν (Ico x (x+h)) + ν (Ici (x+h)) := by rw [mul_add]; exact add_le_add hmass htail
      _ = ν (Ici x) := by
        rw [← measure_union (disjoint_left.2 (fun z hz hz' => hz.2.not_ge hz')) measurableSet_Ici,
          Ico_union_Ici_eq_Ici (by linarith)]
      _ ≤ ν (Ici a) := measure_mono (Ici_subset_Ici.2 hxa)

private def forwardSet (f : ℝ → ℝ) (t δ : ℝ) : Set ℝ :=
  {x | ∃ h ≥ δ, t*h < ∫ y in x..x+h, f y}

private lemma isOpen_forwardSet {f : ℝ → ℝ} (hf : Integrable f) (t δ : ℝ) :
    IsOpen (forwardSet f t δ) := by
  have hF : Continuous fun x => ∫ y in (0:ℝ)..x, f y := hf.continuous_primitive _
  have hint (x h : ℝ) : (∫ y in x..x+h, f y) =
      (∫ y in (0:ℝ)..x+h, f y) - ∫ y in (0:ℝ)..x, f y :=
    (intervalIntegral.integral_interval_sub_left hf.intervalIntegrable hf.intervalIntegrable).symm
  have eq : forwardSet f t δ = ⋃ (h : ℝ) (_ : δ ≤ h),
      {x | t*h < (∫ y in (0:ℝ)..x+h, f y) - ∫ y in (0:ℝ)..x, f y} := by
    ext; simp [forwardSet, hint]
  rw [eq]
  exact isOpen_iUnion fun h => isOpen_iUnion fun _ =>
    isOpen_lt continuous_const ((hF.comp (continuous_id.add continuous_const)).sub hF)

private lemma volume_forwardSet_le {f : ℝ → ℝ} (hf : Integrable f)
    (hpos : 0 ≤ᵐ[volume] f) {t δ : ℝ} (ht : 0 < t) (hδ : 0 < δ) :
    volume (forwardSet f t δ) ≤ ENNReal.ofReal ((∫ x, f x) / t) := by
  let ν : Measure ℝ := volume.withDensity (fun x => ENNReal.ofReal (f x))
  have hmass : ∀ x ∈ forwardSet f t δ, ∃ h ≥ δ,
      ENNReal.ofReal t * volume (Ico x (x+h)) ≤ ν (Ico x (x+h)) := by
    rintro x ⟨h, hh, hav⟩
    refine ⟨h, hh, ?_⟩
    rw [Real.volume_Ico, add_sub_cancel_left, ← ENNReal.ofReal_mul ht.le]
    rw [show ν (Ico x (x+h)) = ∫⁻ y in Ioc x (x+h), ENNReal.ofReal (f y) by
      exact (withDensity_apply _ measurableSet_Ico).trans (setLIntegral_congr Ico_ae_eq_Ioc)]
    rw [← ofReal_integral_eq_lintegral_ofReal hf.integrableOn (ae_restrict_of_ae hpos)]
    rw [intervalIntegral.integral_of_le (by linarith)] at hav
    exact ENNReal.ofReal_le_ofReal hav.le
  by_contra! hlt
  obtain ⟨K, hKs, hK, hbig⟩ := (isOpen_forwardSet hf t δ).exists_lt_isCompact hlt
  obtain ⟨a, ha⟩ := hK.bddBelow
  obtain ⟨b, hb⟩ := hK.bddAbove
  obtain ⟨n, hn⟩ := exists_nat_gt ((b-a)/δ)
  have hb' := (div_lt_iff₀ hδ).mp hn
  have hz := compact_forward_cover ν (ENNReal.ofReal t) hδ n a K hK ha
    (fun x hx => lt_of_le_of_lt (hb hx) (by linarith)) (fun x hx => hmass x (hKs hx))
  have htot : ν univ = ENNReal.ofReal (∫ x, f x) := by
    simp only [ν, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hf hpos]
  apply hbig.not_ge
  rw [ENNReal.ofReal_div_of_pos ht, ENNReal.le_div_iff_mul_le
      (Or.inl (ENNReal.ofReal_pos.2 ht).ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact hz.trans ((measure_mono (subset_univ _)).trans_eq htot)

/-- The one-sided maximal function has weak type `(1,1)` with constant one. -/
theorem volume_oneSidedMaximalLevel_le {f : ℝ → ℝ} (hf : Integrable f)
    (hpos : 0 ≤ᵐ[volume] f) {level : ℝ} (hlevel : 0 < level) (forward : Bool) :
    volume (oneSidedMaximalLevel f level forward) ≤ ENNReal.ofReal ((∫ x, f x) / level) := by
  have hForward {g : ℝ → ℝ} (hg : Integrable g) (hg0 : 0 ≤ᵐ[volume] g) :
      volume (oneSidedMaximalLevel g level true) ≤ ENNReal.ofReal ((∫ x, g x) / level) := by
    have hlim : Tendsto (fun t => ENNReal.ofReal ((∫ x, g x) / t)) (𝓝[<] level)
        (𝓝 (ENNReal.ofReal ((∫ x, g x) / level))) :=
      (ENNReal.continuous_ofReal.continuousAt.comp (continuousAt_const.div continuousAt_id hlevel.ne')).tendsto.mono_left nhdsWithin_le_nhds
    apply ge_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (lt_mem_nhds hlevel)] with t htl ht
    let S (n : ℕ) := forwardSet g t (1/(n+1))
    have hm : Monotone S := by
      intro i j hij x hx
      obtain ⟨h, hh, hav⟩ := hx
      exact ⟨h, le_trans (by change 1 / (↑j + 1 : ℝ) ≤ 1 / (↑i + 1); gcongr) hh, hav⟩
    have hs : oneSidedMaximalLevel g level true ⊆ ⋃ n, S n := by
      intro x hx
      obtain ⟨h, hh, hav⟩ := hx t htl
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hh
      exact mem_iUnion.mpr ⟨n, h, hn.le, hav⟩
    apply (measure_mono hs).trans
    rw [hm.measure_iUnion]
    exact iSup_le fun n => volume_forwardSet_le hg hg0 ht (by positivity)
  cases forward with
  | true => exact hForward hf hpos
  | false =>
    let g : ℝ → ℝ := fun x => f (-x)
    have heq : oneSidedMaximalLevel f level false = (fun x : ℝ => -x) ⁻¹' oneSidedMaximalLevel g level true := by
      ext x
      simp only [oneSidedMaximalLevel, mem_setOf_eq, Bool.false_eq_true, if_false, if_true,
        Set.mem_preimage, g, intervalIntegral.integral_comp_neg, neg_neg, neg_add_rev, sub_eq_add_neg]
      simp only [add_comm]
    rw [heq, Measure.measure_preimage_neg]
    simpa [g, integral_neg_eq_self] using hForward (hf.comp_neg) ((Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae hpos)

end Bressan
