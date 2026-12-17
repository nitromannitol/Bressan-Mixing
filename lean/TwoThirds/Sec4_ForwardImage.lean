import TwoThirds.Sec4_Exterior

/-!
# Reading agreement from the forward map

A valid move is surjective outside a null set. On such a set the color
transport of a program can be checked on its forward trajectories.
-/

noncomputable section

open Set MeasureTheory

namespace TwoThirds

open Superexponential (TwoTorus column)

private theorem Sec4_move_ae_range (μ : Move) (hv : μ.Valid) :
    ∀ᵐ z, z ∈ range μ.map := by
  classical
  cases μ with
  | shift x y d =>
    apply Filter.Eventually.of_forall
    intro z
    by_cases hz : z ∈ column x y
    · refine ⟨up d z, ?_⟩
      have hz' : up d z ∈ column x y := hz
      simp only [Move.map, if_pos hz', down_up]
    · exact ⟨z, by simp [Move.map, hz]⟩
  | half x y w h =>
    exact Filter.Eventually.of_forall fun z => ⟨(Move.half x y w h).map z, half_half x y w h z⟩
  | slide x y W h a cw =>
    obtain ⟨_, hW, ha, hah, hh⟩ := hv
    have hpos : 0 < h := ha.trans_le hah
    have hn := pt_image_null (slideGood_null (x := x) (y := y) (W := W) ha hpos)
    have hev : ∀ᵐ z, z ∉ (fun p : ℝ × ℝ => pt p.1 p.2) '' (slideBox x y W h \ slideGood x y W h a) :=
      ae_iff.mpr (by simpa only [not_not, setOf_mem_eq] using hn)
    filter_upwards [hev] with z hz
    by_cases hz' : z ∈ rect x y W h
    · obtain ⟨p, hp, rfl⟩ := hz'
      have hp' : p ∈ slideGood x y W h a := by
        by_contra he
        exact hz ⟨p, ⟨hp, he⟩, rfl⟩
      obtain ⟨hgood, hinv⟩ := slideGood_inv ha hpos (!cw) hp'
      refine ⟨pt (slideG x y W h a (!cw) p).1 (slideG x y W h a (!cw) p).2, ?_⟩
      rw [slide_map_pt cw hW hh hgood.1]
      simpa using congrArg (fun p : ℝ × ℝ => pt p.1 p.2) hinv
    · exact ⟨z, by simp [Move.map, hz']⟩

theorem Sec4_compose_ae_range (ms : List Move) (hv : ∀ μ ∈ ms, μ.Valid) :
    ∀ᵐ z, z ∈ range (compose ms) := by
  induction ms with
  | nil => exact Filter.Eventually.of_forall fun z => ⟨z, rfl⟩
  | cons μ ms ih =>
    have hv' : ∀ ν ∈ ms, ν.Valid := fun ν hν => hv ν (List.mem_cons_of_mem _ hν)
    have h := Sec4_move_ae_range μ (hv μ List.mem_cons_self)
    have hn₀ : volume (range μ.map)ᶜ = 0 := ae_iff.mp h
    have hn := (compose_aeBij' ms hv').2 _ hn₀
    have he : ∀ᵐ z, z ∉ compose ms '' (range μ.map)ᶜ := ae_iff.mpr (by simpa only [not_not, setOf_mem_eq] using hn)
    filter_upwards [ih hv', he] with z hz hz'
    obtain ⟨w, rfl⟩ := hz
    have hw : w ∈ range μ.map := by
      by_contra hw
      exact hz' ⟨w, hw, rfl⟩
    obtain ⟨v, rfl⟩ := hw
    exact ⟨v, rfl⟩

/-- If the color of each trajectory reaching a region agrees with the target
color there, then the image agrees with that target on the region. -/
theorem Sec4_agree_forward {ms : List Move} {X P E : Set TwoTorus}
    (hv : ∀ μ ∈ ms, μ.Valid)
    (h : ∀ᵐ z, compose ms z ∈ E → (z ∈ X ↔ compose ms z ∈ P)) :
    AgreeOn (compose ms '' X) P E := by
  let B : Set TwoTorus := {z | ¬ (compose ms z ∈ E → (z ∈ X ↔ compose ms z ∈ P))}
  have hB : volume B = 0 := ae_iff.mp h
  have hbad : ∀ᵐ z, z ∉ compose ms '' B :=
    ae_iff.mpr (by simpa only [not_not, setOf_mem_eq] using (compose_aeBij' ms hv).2 B hB)
  apply Edge_agree_of_ae
  filter_upwards [Sec4_compose_ae_range ms hv, hbad] with w hw hbad hwE
  have color (z : TwoTorus) (hz : compose ms z = w) : z ∈ X ↔ w ∈ P := by
    have hz' : z ∉ B := fun hbad' => hbad ⟨z, hbad', hz⟩
    have he : compose ms z ∈ E → (z ∈ X ↔ compose ms z ∈ P) := not_not.mp hz'
    simpa only [hz] using he (hz.symm ▸ hwE)
  constructor
  · rintro ⟨z, hzX, hz⟩
    exact (color z hz).mp hzX
  · intro hwP
    obtain ⟨z, hz⟩ := hw
    exact ⟨z, (color z hz).mpr hwP, hz⟩

end TwoThirds
