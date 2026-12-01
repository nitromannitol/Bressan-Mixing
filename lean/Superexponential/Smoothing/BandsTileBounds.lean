import Superexponential.Smoothing.BandsTiles
import Superexponential.Smoothing.BandsExact

/-! Adapted from `lean/Bressan/BandsTileBounds.lean`,
in the formalization of the earlier papers in this repository. -/

noncomputable section
open scoped Classical
namespace Superexponential.Smoothing.Bands

def Tile.valid (D : ℤ) : Tile → Prop
  | .shear a b _ => 0≤a ∧ a<b ∧ b≤D
  | .quarter a c s => 0≤a ∧ 0≤c ∧ 0<s ∧ a+s≤D ∧ c+s≤D
  | .half a b c d => 0≤a ∧ a<b ∧ b≤D ∧ 0≤c ∧ c<d ∧ d≤D

theorem actual_tile_valid {B : ℤ} (hB : 8≤B) (top : ℕ) {t : Tile} (ht : t∈tileDiary B top) :
    t.valid (P B top) := by
  have bp : 0<B := by omega
  rcases List.mem_flatMap.mp ht with ⟨a,ha,ht⟩
  have ha' := (mem_diary ..).mp ha
  have w (i : ℕ) := wpos bp i
  have rowBounds {i j : ℕ} (hi : i≤top) (hj : j∈rows B top i) :
      0≤(j:ℤ)*width B i ∧ (j:ℤ)*width B i+width B i≤P B top := by
    change j∈List.range _ at hj
    have h := List.mem_range.mp hj
    have npos := N_large hB hi
    have h' : (j:ℤ)+1≤N B top i := by omega
    rw [period_grid B hi]
    exact ⟨mul_nonneg (by positivity) (w i).le,by nlinarith [mul_le_mul_of_nonneg_right h' (w i).le]⟩
  have colBounds {i : ℕ} {n : ℤ} (hc : (i,n)∈cols B top) :
      0≤left B i n ∧ edge B i n ≤ P B top := by
    have ⟨_,hn,hx⟩ := (mem_cols bp ..).mp hc
    exact ⟨by unfold left edge; nlinarith [mul_nonneg (w i).le (by omega : 0≤n-1)],hx⟩
  have quarters {i : ℕ} {n : ℤ} (hc : (i,n)∈cols B top)
      (hm : t∈(rows B top i).flatMap (quarterRow B i n)) : t.valid (P B top) := by
    rcases List.mem_flatMap.mp hm with ⟨j,hj,ht⟩
    have q := List.eq_of_mem_replicate ht
    subst t
    have ⟨xl,xr⟩ := colBounds hc
    have ⟨yl,yr⟩ := rowBounds ((mem_cols bp ..).mp hc).1 hj
    exact ⟨xl,yl,w i,by unfold left; omega,yr⟩
  have halves {i : ℕ} {n : ℤ} (hc : (i,n)∈cols B top) (hp : park B top i n)
      (hm : t∈(rows B top i).flatMap (exchangeRow B i n)) : t.valid (P B top) := by
    rcases List.mem_flatMap.mp hm with ⟨j,hj,ht⟩
    have ⟨xl,xr⟩ := colBounds hc
    have ⟨yl,yr⟩ := rowBounds ((mem_cols bp ..).mp hc).1 hj
    have ri := rpos bp i
    unfold left width at xl
    unfold park width at hp
    simp only [exchangeRow,List.mem_cons,List.mem_nil_iff,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl <;> dsimp only [Tile.valid] <;>
      refine ⟨?_,?_,?_,yl,by have:=w i; omega,yr⟩ <;> (try unfold fine) <;> omega
  cases a with
  | shear k =>
    have ⟨⟨kl,kr⟩,odd⟩ := (mem_shear ..).mp ha'
    have EvenP : Even (P B top) := ⟨4*r B (top+1),by unfold P width; ring⟩
    obtain ⟨a,ah⟩ := EvenP
    obtain ⟨b,bh⟩ := odd
    simp [tilesOf] at ht
    subst t; exact ⟨by omega,by omega,le_rfl⟩
  | restore i n =>
    have ⟨hc,hp⟩ := (mem_park ..).mp ((mem_restore ..).mp ha')
    exact halves hc hp ht
  | opening i n =>
    have hc := (mem_open ..).mp ha'
    change t∈_ ++ _ at ht
    rcases List.mem_append.mp ht with h|h
    · exact quarters hc h
    · by_cases hp : park B top i n
      · simp only [if_pos hp] at h; exact halves hc hp h
      · simp only [if_neg hp,List.mem_singleton] at h
        subst t
        have ⟨xl,xr⟩ := colBounds hc
        have ri := rpos bp i
        unfold left width at xl
        exact ⟨by unfold fine; omega,by unfold fine; omega,xr⟩

end Superexponential.Smoothing.Bands
