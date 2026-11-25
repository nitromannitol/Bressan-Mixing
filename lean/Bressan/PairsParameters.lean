import Bressan.PairsRepair
import Bressan.Conclusion

/-! The quantitative failed-leaf bound on the explicit dyadic parameter sequence. -/
noncomputable section
namespace Bressan.Pairs
open Set MeasureTheory Bressan.Schedule Bressan.Repair Bressan.Parameters

def columnExponent (k : ℕ) := u k ^ 2 + (k+10)
def meshDepth (k : ℕ) := 1 + columnExponent k * (stages k+1)
def rawPeriod (k : ℕ) : ℝ := 4*(base k:ℝ)^(stages k+1)
def topIndex (k : ℕ) := stages k-1

theorem base_ge (k : ℕ) : (64 : ℤ) ≤ (base k:ℤ) := by exact_mod_cast (admissible k).2
theorem base_pos (k : ℕ) : (0 : ℤ) < (base k:ℤ) := by linarith [base_ge k]
theorem base_even (k : ℕ) : (2 : ℤ) ∣ (base k:ℤ) := by
  rw [base_dyadic]
  push_cast
  apply dvd_pow_self 2
  omega

instance rawPeriodPositive (k : ℕ) : Fact (0 < rawPeriod k) := by
  have h : 0 < (base k:ℝ) := by exact_mod_cast base_pos k
  exact ⟨by unfold rawPeriod; positivity⟩

theorem topIndex_succ (k : ℕ) : topIndex k+1=stages k := by
  have h := (admissible k).1
  unfold topIndex
  omega

theorem rawPeriod_calendar (k : ℕ) : rawPeriod k = (period (base k:ℤ) (topIndex k):ℝ) := by
  unfold rawPeriod period Schedule.radius
  rw [topIndex_succ,pow_succ]
  push_cast; ring

theorem rawPeriod_dyadic (k : ℕ) : rawPeriod k = (2:ℝ)^(meshDepth k+1) := by
  have baseEq : (base k:ℝ)=(2:ℝ)^(columnExponent k) := by exact_mod_cast base_dyadic k
  unfold rawPeriod meshDepth
  rw [baseEq, ← pow_mul,show 1+columnExponent k*(stages k+1)+1 = 2+(columnExponent k*(stages k+1)) by omega,pow_add]
  norm_num

theorem radius_mesh (k : ℕ) : Parameters.radius k=2*(1/(2:ℝ)^meshDepth k) := by
  have h := rawPeriod_dyadic k
  rw [pow_succ] at h
  unfold rawPeriod at h
  have shift : (2:ℝ)^meshDepth k=2*(base k:ℝ)^(stages k+1) := by linarith
  rw [shift]
  unfold Parameters.radius
  ring

def parameterColor (k : ℕ) : Set ProductPlane := unitGuardedBlue (rawPeriod k) (base_pos k) (topIndex k)

theorem parameterColor_measurable (k : ℕ) : MeasurableSet (parameterColor k) :=
  measurableSet_unitGuardedBlue _ _ _

theorem bad_parameterColor (k : ℕ) :
    bad (fractions (parameterColor k) (meshDepth k) unitRoot) ≤ 52*((stages k:ℝ)/base k) := by
  have h := actual_bad_area _ (base_ge k) (base_even k) (base_pos k) _ _ (rawPeriod_calendar k) (rawPeriod_dyadic k)
  have nt : (topIndex k:ℝ)+1=(stages k:ℝ) := by exact_mod_cast topIndex_succ k
  have hj : (2:ℝ) ≤ stages k := by exact_mod_cast (admissible k).1
  have hb : (0:ℝ) < base k := by exact_mod_cast base_pos k
  refine h.trans ?_
  push_cast
  field_simp
  linarith

theorem bad_parameterColor_half (k : ℕ) :
    bad (fractions (parameterColor k) (meshDepth k) unitRoot) ≤ 1/2 := by
  refine (bad_parameterColor k).trans ?_
  have hu : (1024:ℝ) ≤ u k := by
    exact_mod_cast (show 1024 ≤ u k by
      unfold u
      exact Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 10 ≤ k+10))
  have hj : (0:ℝ)<stages k := by have h := (admissible k).1; positivity
  unfold base; push_cast
  field_simp
  nlinarith [mul_nonneg hj.le (show 0 ≤ (u k:ℝ)-1024 by linarith)]

theorem meshDepth_log (k : ℕ) :
    (meshDepth k:ℝ) ≤ (2/Real.log 2)*Real.log (1/Parameters.radius k) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have e : (base k:ℝ)=(2:ℝ)^(columnExponent k) := by exact_mod_cast base_dyadic k
  rw [log_scale,e,Real.log_pow]
  have nat : 1 ≤ columnExponent k*(stages k+1) := by
    apply Nat.one_le_iff_ne_zero.mpr
    exact Nat.mul_ne_zero (by unfold columnExponent; omega) (by omega)
  have realNat : (1:ℝ) ≤ (columnExponent k:ℝ)*((stages k:ℝ)+1) := by exact_mod_cast nat
  unfold meshDepth; push_cast
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr realNat) hl.le]

end Bressan.Pairs
