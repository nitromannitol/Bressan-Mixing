import Superexponential.Smoothing.BandsExact
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Adapted from `lean/Bressan/BandsTorus.lean`,
in the formalization of the earlier papers in this repository. -/

noncomputable section
open scoped Classical
open MeasureTheory
namespace Superexponential.Smoothing.Bands

/-- Two consecutive half periods make one full horizontal stripe period. -/
theorem stripe_fract {c : ℝ} (hc : 0 < c) (y : ℝ) :
    stripe c y ↔ Int.fract (y/(2*c)) < 1/2 := by
  let z := y/(2*c)
  have hz : 2*z = y/c := by dsimp [z]; field_simp
  change Even ⌊y/c⌋ ↔ Int.fract z < 1/2
  rw [←hz]
  have f0 := Int.fract_nonneg z
  have f1 := Int.fract_lt_one z
  have e := Int.fract_add_floor z
  by_cases h : Int.fract z < 1/2
  · have hfloor : ⌊2*z⌋=2*⌊z⌋ := Int.floor_eq_iff.mpr ⟨by push_cast; linarith,by push_cast; linarith⟩
    rw [hfloor]
    exact iff_of_true ⟨⌊z⌋,by ring⟩ h
  · have hfloor : ⌊2*z⌋=2*⌊z⌋+1 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith,by push_cast; linarith⟩
    rw [hfloor]
    exact iff_of_false (by rintro ⟨a,ha⟩; omega) h

def h (B : ℤ) (top : ℕ) : ℝ := 1/(r B (top+1):ℝ)
def band (d : ℝ) : Set Pt := {z | Int.fract (z.2/d) < 1/2}
def halfBand : Set Pt := {z | Int.fract z.2 ∈ Set.Ioo 0 (1/2)}

def physicalSweep (B : ℤ) (bp : 0 < B) (top : ℕ) (p : Pt) : Pt :=
  let s := (P B top:ℝ)
  let z := exec B bp top ∅ (diary B top) (s*Int.fract p.1,s*Int.fract p.2)
  (z.1/s + ⌊p.1⌋, z.2/s + ⌊p.2⌋)

/-- The map on the unit square extends equivariantly to all lattice translates. -/
theorem physicalSweep_periodic {B : ℤ} (bp : 0 < B) (top : ℕ) (p : Pt) (k l : ℤ) :
    physicalSweep B bp top (p.1+k,p.2+l) =
      ((physicalSweep B bp top p).1+k,(physicalSweep B bp top p).2+l) := by
  simp [physicalSweep,Int.fract_add_intCast,Int.floor_add_intCast,add_assoc]

theorem scaled_fract_off (N : ℤ) (y : ℝ) (hy : offGrid ((N:ℝ)*y)) :
    offGrid ((N:ℝ)*Int.fract y) := by
  have e : (N:ℝ)*Int.fract y = (N:ℝ)*y+((-N*⌊y⌋:ℤ):ℝ) := by
    unfold Int.fract
    push_cast; ring
  rw [e]
  exact off_add hy _

theorem good_scaled_ae (N : ℤ) (hp : 0<N) :
    ∀ᵐ p : Pt ∂volume, offGrid ((N:ℝ)*p.1) ∧ offGrid ((N:ℝ)*p.2) := by
  have hp' : (N:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have one : ∀ᵐ x : ℝ ∂volume, offGrid ((N:ℝ)*x) := by
    apply ae_all_iff.mpr
    intro k
    filter_upwards [(volume : Measure ℝ).ae_ne ((k:ℝ)/N)] with x hx
    intro he
    exact hx ((eq_div_iff hp').mpr (by rwa [mul_comm] at he))
  exact ((Measure.quasiMeasurePreserving_fst (μ:=volume) (ν:=volume)).tendsto_ae.eventually one).and ((Measure.quasiMeasurePreserving_snd (μ:=volume) (ν:=volume)).tendsto_ae.eventually one)

theorem fract_pos_of_regular {N : ℤ} (hp : 0<N) {y : ℝ} (hy : offGrid y) :
    0 < Int.fract (y/(N:ℝ)) := by
  apply lt_of_le_of_ne (Int.fract_nonneg _)
  intro hh
  have eq := Int.fract_add_floor (y/(N:ℝ))
  rw [←hh,zero_add] at eq
  have hz : (N:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have he := (eq_div_iff hz).mp eq
  exact hy (⌊y/(N:ℝ)⌋*N) (by push_cast; exact he.symm)

/-- Pointwise physical-units result off the mesh, for the reverse image
of the prescribed *open* lower half-band. The boundary conventions of the
piecewise maps never affect a label satisfying these two regularity tests. -/
theorem physical_color {B : ℤ} (hB : 8 ≤ B) (mult : 4 ∣ B) (top : ℕ) (p : Pt)
    (hg : offGrid ((P B top:ℝ)*p.1) ∧ offGrid ((P B top:ℝ)*p.2)) :
    physicalSweep B (by omega) top p ∈ halfBand ↔ p ∈ band (h B top) := by
  have bp : 0 < B := by omega
  let s : ℝ := (P B top:ℝ)
  have hp := wpos bp (top+1)
  have hs : 0 < s := by unfold s P; exact_mod_cast hp
  let z : Pt := (s*Int.fract p.1,s*Int.fract p.2)
  let q := exec B bp top ∅ (diary B top) z
  have gh : good z := ⟨scaled_fract_off _ _ hg.1,scaled_fract_off _ _ hg.2⟩
  have hh := exact_color hB mult top z
    ⟨mul_nonneg hs.le (Int.fract_nonneg _),by simpa [z] using mul_lt_mul_of_pos_left (Int.fract_lt_one p.1) hs⟩ gh
  change good q ∧ (stripe (fine B (top+1):ℝ) q.2 ↔ stripe 4 z.2) at hh
  have finepos : 0 < (fine B (top+1):ℝ) := by
    unfold fine; exact_mod_cast (mul_pos (by decide : (0:ℤ)<4) (rpos bp _))
  have whole : 2*(fine B (top+1):ℝ) = s := by dsimp [s,P,width,fine]; push_cast; ring
  have hq := stripe_fract finepos q.2
  rw [whole] at hq
  have fq := fract_pos_of_regular (N:=P B top) hp hh.1.2
  have phaseEq : z.2/(2*4) = p.2/(h B top) + ((-(r B (top+1))*⌊p.2⌋:ℤ):ℝ) := by
    dsimp only [z,s,h,P,width,Int.fract]
    push_cast
    simp only [div_eq_mul_inv,one_mul,inv_inv]
    ring
  have hz := stripe_fract (by norm_num : (0:ℝ)<4) z.2
  rw [phaseEq,Int.fract_add_intCast] at hz
  change (Int.fract (q.2/s+(⌊p.2⌋:ℝ)) ∈ Set.Ioo 0 (1/2)) ↔ Int.fract (p.2/h B top) < 1/2
  rw [Int.fract_add_intCast,Set.mem_Ioo, and_iff_right fq,← hq,hh.2,hz]

/-- Actual endpoint of the ideal finite sweep on the unit torus. -/
theorem pullback_halfBand_ae {B : ℤ} (hB : 8 ≤ B) (mult : 4 ∣ B) (top : ℕ) :
    (physicalSweep B (by omega) top ⁻¹' halfBand) =ᵐ[volume] band (h B top) := by
  filter_upwards [good_scaled_ae (P B top) (wpos (by omega : 0<B) (top+1))] with p hp
  exact propext (physical_color hB mult top p hp)

end Superexponential.Smoothing.Bands
