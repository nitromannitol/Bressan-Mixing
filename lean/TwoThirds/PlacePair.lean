import TwoThirds.PlaceAgree
import TwoThirds.Sec4_PlaceReserve
import TwoThirds.Path

/-! ## The effects of the two exchanges in one recut cell -/

noncomputable section
open Set MeasureTheory
namespace TwoThirds
open Superexponential (TwoTorus column stripes)

variable {k t : ℕ} {X P Q F L R : Set TwoTorus} {x a u v b y g : ℝ}

def PlaceHeight (P : Set TwoTorus) : Prop :=
  ∀ z w : TwoTorus, z.2 = w.2 → (z ∈ P ↔ w ∈ P)

theorem Place_stripes (H : ℝ) : PlaceHeight (stripes H) := by
  intro z w e
  rw [mem_stripes_iff, mem_stripes_iff, e]

theorem Place_orient (flip : Bool) (h : PlaceHeight P) : PlaceHeight (Sec4_orient flip P) := by
  intro z w e
  cases flip
  · exact h z w e
  · exact not_congr (h z w e)

theorem Place_slots (hx : 0 ≤ x) (hy : y ≤ 1) (hg : 0 < g) (hxa : x ≤ a)
    (hau : a+g ≤ u) (huv : u+g ≤ v) (hvb : v+g ≤ b) (hby : b+g ≤ y)
    (h : AgreeOn X P (column x y \ (column (u+g) v ∪ column a (a+g) ∪ column b (b+g)))) :
    AgreeOn X P (column u (u+g)) ∧ AgreeOn X P (column v (v+g)) := by
  have H := Last.ae_iff_agree.mpr h
  have hi := Last.interior (show 0 ≤ u+g by linarith) (show v ≤ 1 by linarith)
  have hl := Last.interior (show 0 ≤ a by linarith) (show a+g ≤ 1 by linarith)
  have hr := Last.interior (show 0 ≤ b by linarith) (show b+g ≤ 1 by linarith)
  constructor <;> apply Last.ae_iff_agree.mp
  · filter_upwards [H, hi, hl, hr, Last.interior (show 0 ≤ u by linarith)
      (show u+g ≤ 1 by linarith)] with z hz hi hl hr hq he
    obtain ⟨h₁,h₂⟩ := hq he
    refine hz ⟨Last.inside (by linarith) (by linarith), ?_⟩
    rintro ((h | h) | h)
    · linarith [(hi h).1]
    · linarith [(hl h).2]
    · linarith [(hr h).1]
  · filter_upwards [H, hi, hl, hr, Last.interior (show 0 ≤ v by linarith)
      (show v+g ≤ 1 by linarith)] with z hz hi hl hr hq he
    obtain ⟨h₁,h₂⟩ := hq he
    refine hz ⟨Last.inside (by linarith) (by linarith), ?_⟩
    rintro ((h | h) | h)
    · linarith [(hi h).2]
    · linarith [(hl h).2]
    · linarith [(hr h).1]

theorem Place_unchanged {Y : Set TwoTorus}
    (ha : 0 ≤ a) (hu : u+g ≤ 1) (hg : 0 < g) (hau : a+g ≤ u)
    (hx : 0 ≤ x) (hy : y ≤ 1) (hs : y ≤ a ∨ u+g ≤ x)
    (h : AgreeOn Y X (column a (a+g) ∪ column u (u+g))ᶜ)
    (hp : AgreeOn X P (column x y)) : AgreeOn Y P (column x y) := by
  apply Edge_agree_trans _ hp
  apply Last.ae_iff_agree.mp
  filter_upwards [Last.ae_iff_agree.mpr h, Last.interior hx hy,
    Last.interior ha (show a+g ≤ 1 by linarith),
    Last.interior (show 0 ≤ u by linarith) hu] with z hz hi hl hr he
  obtain ⟨h₁,h₂⟩ := hi he
  apply hz
  rintro (h | h)
  · obtain ⟨l,r⟩ := hl h; rcases hs with hs|hs <;> linarith
  · obtain ⟨l,r⟩ := hr h; rcases hs with hs|hs <;> linarith

theorem Place_cat {c : ℝ} (h : AgreeOn X P (column a c)) (h' : AgreeOn X P (column c b)) :
    AgreeOn X P (column a b) := by
  apply Last.ae_iff_agree.mp
  filter_upwards [Last.ae_iff_agree.mpr h, Last.ae_iff_agree.mpr h'] with z hz hz' he
  obtain ⟨r,⟨hl,hr⟩,he⟩ := he
  rcases le_total r c with hrc | hcr
  · exact hz ⟨r,⟨hl,hrc⟩,he⟩
  · exact hz' ⟨r,⟨hcr,hr⟩,he⟩

theorem Place_outside {Y Z : Set TwoTorus} (hg : 0 < g) (huv : u+g ≤ v)
    (h : AgreeOn X P (column x y \ (column (u+g) v ∪ column a (a+g) ∪ column b (b+g))))
    (hl : AgreeOn Y X (column a (a+g) ∪ column u (u+g))ᶜ)
    (hr : AgreeOn Z Y (column v (v+g) ∪ column b (b+g))ᶜ)
    (ha : AgreeOn Z P (column a (a+g))) (hb : AgreeOn Z P (column b (b+g))) :
    AgreeOn Z P (column x y \ column u (v+g)) := by
  apply Last.ae_iff_agree.mp
  filter_upwards [Last.ae_iff_agree.mpr h, Last.ae_iff_agree.mpr hl,
    Last.ae_iff_agree.mpr hr, Last.ae_iff_agree.mpr ha, Last.ae_iff_agree.mpr hb]
    with z hz h₁ h₂ h₃ h₄ he
  have hn {c d : ℝ} (hc : u ≤ c) (hd : d ≤ v+g) : z ∉ column c d := by
    rintro ⟨r,⟨l,r'⟩,e⟩
    exact he.2 ⟨r,⟨hc.trans l,r'.trans hd⟩,e⟩
  by_cases hza : z ∈ column a (a+g)
  · exact h₃ hza
  by_cases hzb : z ∈ column b (b+g)
  · exact h₄ hzb
  exact (h₂ (not_or.mpr ⟨hn (by linarith) le_rfl,hzb⟩)).trans
    ((h₁ (not_or.mpr ⟨hza,hn le_rfl (by linarith)⟩)).trans
      (hz ⟨he.1, not_or.mpr ⟨not_or.mpr ⟨hn (by linarith) (by linarith),hza⟩,hzb⟩⟩))

theorem Place_pair (hk : 5 ≤ k) (he : g = Par.g k t)
    (hx : 0 ≤ x) (hy : y ≤ 1) (hxa : x ≤ a)
    (hau : a+g ≤ u) (huv : u+g ≤ v) (hvb : v+g ≤ b) (hby : b+g ≤ y)
    (hf : PlaceHeight F) (hl : PlaceHeight L) (hr : PlaceHeight R)
    (hPL : AgreeOn P L (column a (u+g))) (hPR : AgreeOn P R (column v (b+g)))
    (hc : AgreeOn X F (column (u+g) v))
    (ha : AgreeOn X F (column a (a+g))) (hb : AgreeOn X F (column b (b+g)))
    (hp : AgreeOn X P (column x y \ (column (u+g) v ∪ column a (a+g) ∪ column b (b+g)))) :
    ∃ ms, (∀ μ ∈ ms, μ.Valid) ∧ totalCost ms ≤ 20 * ((u-a)+(b-v)) ∧
      Sec4_Exterior x y 0 ms ∧
      AgreeOn (compose ms '' X) F (column u (v+g)) ∧
      AgreeOn (compose ms '' X) P (column x y \ column u (v+g)) := by
  subst g
  have hg := Sec4_g_pos k t
  obtain ⟨hu,hv⟩ := Place_slots hx hy hg hxa hau huv hvb hby hp
  obtain ⟨l,vl,cl,el,sl⟩ := Sec4_placeReserve (t := t) lemma_2_1 hk (hx.trans hxa) hau
    (by linarith)
  obtain ⟨r,vr,cr,er,sr⟩ := Sec4_placeReserve (t := t) lemma_2_1 hk (by linarith) hvb
    (hby.trans hy)
  have sub {a b c d : ℝ} (h : c ≤ a) (h' : b ≤ d) : column a b ⊆ column c d := by
    rintro z ⟨w,⟨l,r⟩,e⟩
    exact ⟨w,⟨h.trans l,r.trans h'⟩,e⟩
  have sym {X Y E : Set TwoTorus} (h : AgreeOn X Y E) : AgreeOn Y X E := by
    apply Last.ae_iff_agree.mp
    filter_upwards [Last.ae_iff_agree.mpr h] with z hz he
    exact (hz he).symm
  obtain ⟨hal,huf,hleft⟩ := sl X F L hf hl ha
    (Edge_agree_trans hu (Edge_agree_mono hPL (sub (by linarith) le_rfl)))
  have keepL {m n : ℝ} {Q : Set TwoTorus} (hm : u + Par.g k t ≤ m) (hn : n ≤ 1)
      (h : AgreeOn X Q (column m n)) : AgreeOn (compose l '' X) Q (column m n) :=
    Place_unchanged (by linarith) (by linarith) hg hau (by linarith) hn (.inr hm) hleft h
  obtain ⟨hvf,hbr,hright⟩ := sr _ R F hr hf
    (keepL huv (by linarith) (Edge_agree_trans hv (Edge_agree_mono hPR (sub le_rfl (by linarith)))))
    (keepL (by linarith) (by linarith) hb)
  have keepR {m n : ℝ} {Q : Set TwoTorus} (hm : 0 ≤ m) (hn : n ≤ v)
      (h : AgreeOn (compose l '' X) Q (column m n)) :
      AgreeOn (compose r '' (compose l '' X)) Q (column m n) :=
    Place_unchanged (by linarith) (by linarith) hg hvb hm (by linarith) (.inl hn) hright h
  refine ⟨l ++ r, fun μ h => (List.mem_append.mp h).elim (vl μ) (vr μ), ?_, ?_, ?_⟩
  · rw [Sec4_totalCost_append]; linarith
  · simpa only [add_zero] using
      (el.enlarge hxa (by linarith : u + Par.g k t ≤ y)).append
        (er.enlarge (by linarith : x ≤ v) hby)
  · rw [Sec4_compose_append_image]
    refine ⟨Place_cat (keepR (by linarith) huv huf)
      (Place_cat (keepR (by linarith) le_rfl (keepL le_rfl (by linarith) hc)) hvf), ?_⟩
    exact Place_outside hg huv hp hleft hright
      (Edge_agree_trans (keepR (by linarith) (by linarith) hal)
        (sym (Edge_agree_mono hPL (sub le_rfl (by linarith)))))
      (Edge_agree_trans hbr (sym (Edge_agree_mono hPR (sub (by linarith) le_rfl))))

end TwoThirds
