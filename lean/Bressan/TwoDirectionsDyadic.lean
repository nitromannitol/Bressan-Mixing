import Bressan.TwoDirectionsStretchDefs

/-! # The dyadic cell of a completed interval

Step 4 of the proof of Proposition 2 assigns each complete portion to its smallest dyadic block.
Two slots first belong to the same block at the height at which their indices have the same
quotient by a power of two. At the preceding height they belong to different children. -/

namespace Bressan.TwoDirections.Stretch

private abbrev spans (a j i u n : ℕ) : Prop :=
  cellLeft a j i ≤ u ∧ u < cellMid a j i ∧ cellMid a j i < n+1 ∧ n+1 ≤ cellRight a j i

private theorem spans_iff {a j i u n b : ℕ} (h : a = j + b + 1) :
    spans a j i u n ↔ u / 2^b = 2*i ∧ n / 2^b = 2*i + 1 := by
  have h₁ : a-j = b+1 := by omega
  have h₂ : a-(j+1) = b := by omega
  have hs : 0 < 2^b := by positivity
  rw [Nat.div_eq_iff hs, Nat.div_eq_iff hs]
  unfold spans cellMid cellLeft cellRight
  rw [h₁, h₂, pow_succ]
  simp only [Nat.add_mul, Nat.one_mul]
  have eq : 2*i*2^b = i*(2^b*2) := by ring
  rw [eq]
  omega

private theorem block_succ (x b : ℕ) : x / 2^(b+1) = (x / 2^b)/2 := by
  rw [Nat.div_div_eq_div_mul, pow_succ]

private theorem eq_at_larger_height {u n j k : ℕ} (hle : j ≤ k)
    (h : u / 2^j = n / 2^j) : u / 2^k = n / 2^k := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hle
  simp only [pow_add, ← Nat.div_div_eq_div_mul, h]

/-- The unique cell whose midpoint lies strictly between slot boundaries $u$ and $n+1$
and which contains the whole interval. -/
private theorem exists_unique_cell {a u n : ℕ} (hu : u < n) (hn : n < 2^a) :
    ∃ j < a, ∃ i < 2^j, spans a j i u n ∧
      ∀ l < a, ∀ v, spans a l v u n → l = j ∧ v = i := by
  have hex : ∃ k, u / 2^k = n / 2^k :=
    ⟨a, by rw [Nat.div_eq_of_lt (hu.trans hn), Nat.div_eq_of_lt hn]⟩
  have hmin := Nat.find_spec hex
  have hpos : 0 < Nat.find hex := by
    by_contra! hz
    have hz' : Nat.find hex = 0 := by omega
    rw [hz'] at hmin
    simp only [pow_zero, Nat.div_one] at hmin
    omega
  obtain ⟨b,hb⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  change Nat.find hex = b+1 at hb
  have ha : b+1 ≤ a := by
    rw [← hb]
    apply Nat.find_min'
    rw [Nat.div_eq_of_lt (hu.trans hn), Nat.div_eq_of_lt hn]
  have hprev : u / 2^b ≠ n / 2^b := Nat.find_min hex (by omega)
  rw [hb, block_succ, block_succ] at hmin
  let j := a-(b+1)
  let i := u / 2^(b+1)
  have haj : a = j+b+1 := by dsimp [j]; omega
  have hi' : i = (u / 2^b)/2 := block_succ _ _
  have huv : u / 2^b ≤ n / 2^b := Nat.div_le_div_right hu.le
  have hs : u / 2^b = 2*i ∧ n / 2^b = 2*i+1 := by omega
  have hi : i < 2^j := by
    apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    rw [← pow_add]
    simpa only [show j+(b+1) = a by omega] using hu.trans hn
  refine ⟨j, by omega, i, hi, (spans_iff haj).2 hs, ?_⟩
  intro l hl v hv
  let c := a-(l+1)
  have hal : a = l+c+1 := by dsimp [c]; omega
  obtain ⟨huc, hnc⟩ := (spans_iff hal).mp hv
  have hbig : u / 2^(c+1) = n / 2^(c+1) := by rw [block_succ, block_succ, huc, hnc]; omega
  have hkle := Nat.find_min' hex hbig
  have hcle : c ≤ b := by
    by_contra! hlt
    have base : u / 2^(b+1) = n / 2^(b+1) := by simpa only [hb] using Nat.find_spec hex
    have t := eq_at_larger_height (show b+1 ≤ c by omega) base
    omega
  have he : c = b := by omega
  rw [he] at huc
  exact ⟨by omega, by omega⟩

/-- Intervals ending at the indices in $S$ have disjoint interiors. The double sum
counts them by their unique cells. -/
theorem card_eq_sum_charged_cells {S : Finset ℕ} {start : ℕ → ℕ} {a : ℕ}
    (hl : ∀ n ∈ S, start n < n) (hr : ∀ n ∈ S, n < 2^a)
    (hdisj : ∀ u ∈ S, ∀ v ∈ S, u < v → u+1 ≤ start v) :
    (S.card : ℝ) = ∑ j ∈ Finset.range a, ∑ i ∈ Finset.range (2^j),
      (if ∃ n ∈ S, cellLeft a j i ≤ start n ∧ start n < cellMid a j i ∧
        cellMid a j i < n+1 ∧ n+1 ≤ cellRight a j i then (1:ℝ) else 0) := by
  classical
  let term (j i n : ℕ) : ℝ := if spans a j i (start n) n then 1 else 0
  have hsingle (n : ℕ) (hn : n ∈ S) :
      (∑ j ∈ Finset.range a, ∑ i ∈ Finset.range (2^j), term j i n) = 1 := by
    obtain ⟨j,hj,i,hi,good,uniq⟩ := exists_unique_cell (hl n hn) (hr n hn)
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj)]
    · rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi)]
      · exact if_pos good
      · intro v _ hv
        exact if_neg fun h => hv (uniq j hj v h).2
    · intro l hla hlj
      apply Finset.sum_eq_zero
      intro v _
      exact if_neg fun h => hlj (uniq l (Finset.mem_range.mp hla) v h).1
  have hcell (j i : ℕ) : (∑ n ∈ S, term j i n) =
      if ∃ n ∈ S, spans a j i (start n) n then 1 else 0 := by
    split_ifs with h
    · obtain ⟨n,hn,sn⟩ := h
      rw [Finset.sum_eq_single_of_mem n hn]
      · exact if_pos sn
      · intro m hm hmn
        apply if_neg
        intro sm
        rcases lt_or_gt_of_ne hmn with hlt | hgt
        · have sep := hdisj m hm n hn hlt
          exact (not_lt_of_ge (sep.trans sn.2.1.le)) sm.2.2.1
        · have sep := hdisj n hn m hm hgt
          exact (not_lt_of_ge (sep.trans sm.2.1.le)) sn.2.2.1
    · exact Finset.sum_eq_zero fun n hn => if_neg fun z => h ⟨n,hn,z⟩
  change (S.card : ℝ) = ∑ j ∈ Finset.range a, ∑ i ∈ Finset.range (2^j),
    (if ∃ n ∈ S, spans a j i (start n) n then (1:ℝ) else 0)
  calc
    (S.card : ℝ) = ∑ n ∈ S, (1 : ℝ) := by simp
    _ = ∑ n ∈ S, ∑ j ∈ Finset.range a, ∑ i ∈ Finset.range (2^j), term j i n :=
      Finset.sum_congr rfl (fun n hn => (hsingle n hn).symm)
    _ = ∑ j ∈ Finset.range a, ∑ i ∈ Finset.range (2^j), ∑ n ∈ S, term j i n := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = _ := Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl fun i _ => hcell j i)

end Bressan.TwoDirections.Stretch
