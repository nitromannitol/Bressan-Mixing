import Bressan.ScheduleEndpoint

noncomputable section
namespace Bressan.Schedule

/-- The sum of the widths of all scheduled columns is exactly one active
strip width per scale, even with the inactive return region removed. -/
theorem total_column_width {B : ℤ} (hB : 64 ≤ B) (top : ℕ) :
    ∑ c ∈ Ticket.columns B top, 4*radius B c.1 = ((top:ℤ)+1)*stop B top := by
  classical
  have bp : 0 < B := by omega
  unfold Ticket.columns
  rw [Finset.sum_filter, Finset.product_eq_sprod, Finset.sum_product]
  calc
    _ = ∑ _i ∈ Finset.range (top+1), stop B top := by
      apply Finset.sum_congr rfl
      intro i hi
      have ht : i ≤ top := by simpa using hi
      let N := (B-4)*B^(top-i)
      have hN : 0 ≤ N := mul_nonneg (by omega) (pow_nonneg bp.le _)
      have hn : (Finset.Icc (1:ℤ) (stop B top)).filter (fun n => edge B i n ≤ stop B top) =
          Finset.Icc 1 N := by
        ext n
        have h₂ := scheduled_column_indices bp i top ht n
        simp only [Finset.mem_filter,Finset.mem_Icc]
        dsimp [N]
        constructor
        · rintro ⟨⟨hl,hr⟩,he⟩
          exact h₂.mp ((Ticket.mem_columns bp top i n).mpr ⟨ht,hl,he⟩)
        · intro hn
          have hc := h₂.mpr hn
          have hle := ((Ticket.mem_columns bp top i n).mp hc).2.2
          have hp : n ≤ edge B i n := by
            have hr := radius_pos bp i
            unfold edge
            nlinarith [mul_nonneg (by have := hn.1; omega : 0 ≤ n) (by omega : 0 ≤ 4*radius B i-1)]
          exact ⟨⟨hn.1,hp.trans hle⟩,hle⟩
      change (∑ n ∈ Finset.Icc (1:ℤ) (stop B top),
        if edge B i n ≤ stop B top then 4*radius B i else 0) = _
      rw [← Finset.sum_filter, hn, Finset.sum_const, nsmul_eq_mul, Int.card_Icc_of_le (a:=1) (b:=N) (by omega)]
      rw [active_grid B ht]
      dsimp [N,edge]
      ring
    _ = _ := by simp

theorem cursor_horizon {B : ℤ} (hB : 64 ≤ B) (top : ℕ) :
    Ticket.lastTime B top < period B top := by
  have h := delay_lt_radius hB top
  have hr := radius_pos (by omega : 0 < B) top
  unfold Ticket.lastTime closes opens edge stop
  simp only [mul_zero,zero_add]
  omega

/-- The number of shear pulses is bounded by the full coordinate period. -/
theorem total_pulses {B : ℤ} (hB : 64 ≤ B) (top : ℕ) :
    ((Finset.Icc (1:ℤ) (Ticket.lastTime B top)).filter Odd).card ≤ (period B top).toNat := by
  refine le_trans (Finset.card_filter_le ..) ?_
  have h := cursor_horizon hB top
  rw [Int.card_Icc]
  omega

end Bressan.Schedule
