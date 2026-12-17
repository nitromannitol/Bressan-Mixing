import Mathlib

/-!
# The Beneš rearrangeable network (combinatorics for Lemma 2.2(a))

Indices are `Fin (2 ^ d)`, read as `d` bits. `layer d i c` exchanges the pair `{x, flipBit i x}`
when `c` is true at the member whose bit `i` is `0`.

**Order of composition.** `net d [(b₁, c₁), …, (bₙ, cₙ)] = Lₙ * ⋯ * L₁` with `Lⱼ = layer d bⱼ cⱼ`:
the first element of the list acts first. The bits in the order they act are
`benesBits d = d-1, …, 1, 0, 1, …, d-1`, so the top bit is outermost.

**Route.** The looping proof, by induction on the number `k + 1` of low bits that a permutation
may change (`Pres`), inside the same type `Fin (2 ^ d)`; so no halves are cut out. The two outer
layers on bit `k` come from a two-coloring (`colouring`) for the involutions `flipBit k` and
`σ⁻¹ ∘ flipBit k ∘ σ`; what is left between them keeps bit `k` as well.
-/

namespace TwoThirds.Benes

variable {d : ℕ}

/-- Exchange bit `i` of `x` (the identity if `i ≥ d`). -/
def flipBit (i : ℕ) (x : Fin (2 ^ d)) : Fin (2 ^ d) :=
  if h : i < d then ⟨x.val ^^^ 2 ^ i, Nat.xor_lt_two_pow x.isLt (Nat.pow_lt_pow_right (by norm_num) h)⟩
  else x

theorem flipBit_val {i : ℕ} (h : i < d) (x : Fin (2 ^ d)) : (flipBit i x).val = x.val ^^^ 2 ^ i := by
  unfold flipBit; rw [dif_pos h]

theorem testBit_flipBit {i : ℕ} (h : i < d) (x : Fin (2 ^ d)) (j : ℕ) :
    (flipBit i x).val.testBit j = (x.val.testBit j ^^ decide (i = j)) := by
  rw [flipBit_val h, Nat.testBit_xor, Nat.testBit_two_pow]

theorem testBit_flipBit_self {i : ℕ} (h : i < d) (x : Fin (2 ^ d)) :
    (flipBit i x).val.testBit i = !x.val.testBit i := by
  rw [testBit_flipBit h]; simp

theorem testBit_flipBit_ne {i j : ℕ} (hij : i ≠ j) (x : Fin (2 ^ d)) :
    (flipBit i x).val.testBit j = x.val.testBit j := by
  by_cases h : i < d
  · rw [testBit_flipBit h]; simp [hij]
  · simp [flipBit, h]

theorem flipBit_flipBit {i : ℕ} (x : Fin (2 ^ d)) : flipBit i (flipBit i x) = x := by
  by_cases h : i < d
  · exact Fin.ext (Nat.eq_of_testBit_eq fun j => by
      rw [testBit_flipBit h, testBit_flipBit h, Bool.xor_assoc, Bool.xor_self, Bool.xor_false])
  · simp [flipBit, h]

/-- `flipBit i` as a permutation. -/
def flipPerm (i : ℕ) : Equiv.Perm (Fin (2 ^ d)) :=
  Function.Involutive.toPerm (flipBit i) fun x => flipBit_flipBit x

/-- The member of the pair `{x, flipBit i x}` whose bit `i` is `0`. -/
def low (i : ℕ) (x : Fin (2 ^ d)) : Fin (2 ^ d) := if x.val.testBit i then flipBit i x else x

theorem low_flipBit {i : ℕ} (h : i < d) (x : Fin (2 ^ d)) : low i (flipBit i x) = low i x := by
  unfold low
  rw [testBit_flipBit_self h]
  cases x.val.testBit i <;> simp [flipBit_flipBit]

/-- The map of a layer. -/
def layerFun (i : ℕ) (c : Fin (2 ^ d) → Bool) (x : Fin (2 ^ d)) : Fin (2 ^ d) :=
  if c (low i x) then flipBit i x else x

theorem layerFun_invol (i : ℕ) (c : Fin (2 ^ d) → Bool) : Function.Involutive (layerFun i c) := by
  intro x
  by_cases h : i < d
  · unfold layerFun
    by_cases hc : c (low i x) <;> simp [hc, low_flipBit h, flipBit_flipBit]
  · simp [layerFun, flipBit, h]

/-- The layer on bit `i` with control `c`. -/
def layer (d i : ℕ) (c : Fin (2 ^ d) → Bool) : Equiv.Perm (Fin (2 ^ d)) :=
  Function.Involutive.toPerm (layerFun i c) (layerFun_invol i c)

theorem layer_apply (i : ℕ) (c : Fin (2 ^ d) → Bool) (x : Fin (2 ^ d)) :
    layer d i c x = layerFun i c x := rfl

theorem layer_layer (i : ℕ) (c : Fin (2 ^ d) → Bool) (x : Fin (2 ^ d)) :
    layer d i c (layer d i c x) = x := layerFun_invol i c x

theorem layer_mul {i : ℕ} (h : i < d) (c c' : Fin (2 ^ d) → Bool) :
    layer d i c * layer d i c' = layer d i (fun y => c y ^^ c' y) := by
  refine Equiv.ext fun x => ?_
  simp only [Equiv.Perm.mul_apply, layer_apply]
  unfold layerFun
  by_cases h1 : c' (low i x) <;> by_cases h2 : c (low i x) <;>
    simp [h1, h2, low_flipBit h, flipBit_flipBit]

/-- A layer on bit `i` controlled by a coloring that changes along the pairs makes bit `i`
the color. -/
theorem testBit_layer {i : ℕ} (h : i < d) {g : Fin (2 ^ d) → Bool}
    (hg : ∀ z, g (flipBit i z) ≠ g z) (z : Fin (2 ^ d)) : (layer d i g z).val.testBit i = g z := by
  have hz := hg z
  clear hg
  rw [layer_apply]
  unfold layerFun low
  cases hb : z.val.testBit i <;> cases h1 : g z <;> cases h2 : g (flipBit i z) <;>
    simp_all [testBit_flipBit_self h]

theorem testBit_layer_ne {i j : ℕ} (hij : i ≠ j) (c : Fin (2 ^ d) → Bool) (x : Fin (2 ^ d)) :
    (layer d i c x).val.testBit j = x.val.testBit j := by
  rw [layer_apply]
  unfold layerFun
  split_ifs
  · exact testBit_flipBit_ne hij x
  · rfl

/-- The bits `d-1, …, 1, 0, 1, …, d-1`. -/
def benesBits : ℕ → List ℕ
  | 0 => []
  | 1 => [0]
  | k + 2 => (k + 1) :: (benesBits (k + 1) ++ [k + 1])

theorem length_benesBits : ∀ d, (benesBits (d + 1)).length = 2 * d + 1
  | 0 => rfl
  | d + 1 => by
    show ((d + 1) :: (benesBits (d + 1) ++ [d + 1])).length = 2 * (d + 1) + 1
    simp only [List.length_cons, List.length_append, List.length_nil, length_benesBits d]
    omega

/-- The product of the layers of a list; the first element acts first. -/
def net (d : ℕ) (l : List (ℕ × (Fin (2 ^ d) → Bool))) : Equiv.Perm (Fin (2 ^ d)) :=
  l.foldr (fun p τ => τ * layer d p.1 p.2) 1

theorem net_cons (a : ℕ × (Fin (2 ^ d) → Bool)) (l : List (ℕ × (Fin (2 ^ d) → Bool))) :
    net d (a :: l) = net d l * layer d a.1 a.2 := rfl

theorem foldr_eq (l : List (ℕ × (Fin (2 ^ d) → Bool))) (τ : Equiv.Perm (Fin (2 ^ d))) :
    l.foldr (fun p τ => τ * layer d p.1 p.2) τ = τ * net d l := by
  induction l with
  | nil => simp [net]
  | cons a l ih => rw [List.foldr_cons, ih, mul_assoc]; rfl

theorem net_append (l₁ l₂ : List (ℕ × (Fin (2 ^ d) → Bool))) :
    net d (l₁ ++ l₂) = net d l₂ * net d l₁ := by
  show List.foldr _ 1 (l₁ ++ l₂) = _
  rw [List.foldr_append, foldr_eq]
  rfl

/-! ## The coloring lemma -/

/-- Two involutions without fixed points have a common two-coloring: color each cycle of
`r = q * p` by comparing its least element with that of the cycle of `p x`. -/
theorem colouring {α : Type*} [Fintype α] [LinearOrder α] (p q : Equiv.Perm α)
    (hp : ∀ x, p (p x) = x) (hq : ∀ x, q (q x) = x) (hp0 : ∀ x, p x ≠ x) (hq0 : ∀ x, q x ≠ x) :
    ∃ f : α → Bool, ∀ x, f (p x) ≠ f x ∧ f (q x) ≠ f x := by
  classical
  obtain ⟨r, hr⟩ : ∃ r : Equiv.Perm α, ∀ x, r x = q (p x) := ⟨q * p, fun _ => rfl⟩
  have hrp : ∀ x, r (p (r x)) = p x := fun x => by simp only [hr, hp, hq]
  -- no power of `r` carries `x` to `p x`
  have key : ∀ n : ℕ, ∀ x, (r ^ n) x ≠ p x := by
    intro n
    refine Nat.strong_induction_on n fun n ih x hx => ?_
    rcases n with _ | _ | n
    · exact hp0 x (by simpa using hx.symm)
    · exact hq0 (p x) (by simpa [hr] using hx)
    · apply ih n (by omega) (r x)
      apply r.injective
      rw [hrp, ← hx, pow_succ' r (n + 1), Equiv.Perm.mul_apply, pow_succ, Equiv.Perm.mul_apply]
  have nsc : ∀ x, ¬ r.SameCycle x (p x) := fun x h => by
    obtain ⟨n, -, hn⟩ := h.exists_pow_eq'
    exact key n x hn
  obtain ⟨C, hC⟩ : ∃ C : α → Finset α, ∀ x z, z ∈ C x ↔ r.SameCycle x z :=
    ⟨fun x => Finset.univ.filter (r.SameCycle x), fun x z => by simp⟩
  have hne : ∀ x, (C x).Nonempty := fun x => ⟨x, (hC x x).2 (Equiv.Perm.SameCycle.refl _ _)⟩
  obtain ⟨m, hm⟩ : ∃ m : α → α, ∀ x, m x = (C x).min' (hne x) := ⟨_, fun _ => rfl⟩
  have hmC : ∀ x, r.SameCycle x (m x) := fun x =>
    (hC _ _).1 (by rw [hm]; exact Finset.min'_mem _ _)
  have hle : ∀ x y, r.SameCycle x y → m x ≤ m y := fun x y h => by
    rw [hm x]; exact Finset.min'_le _ _ ((hC x _).2 (h.trans (hmC y)))
  have hmeq : ∀ x y, r.SameCycle x y → m x = m y := fun x y h =>
    le_antisymm (hle x y h) (hle y x h.symm)
  have hmne : ∀ x, m x ≠ m (p x) := fun x e =>
    nsc x ((hmC x).trans (by rw [e]; exact hmC (p x) : r.SameCycle (p x) (m x)).symm)
  refine ⟨fun x => decide (m x < m (p x)), fun x => ?_⟩
  have e1 : m (q x) = m (p x) := (hmeq _ _ ⟨1, by simp [hr, hp]⟩).symm
  have e2 : m (p (q x)) = m x := hmeq _ _ ⟨1, by simp [hr, hp, hq]⟩
  simp only [e1, e2, hp]
  rcases lt_or_gt_of_ne (hmne x) with h | h
  · simp [h, lt_asymm h]
  · simp [h, lt_asymm h]

/-! ## The induction -/

/-- `τ` keeps every bit `j ≥ k`. -/
def Pres (k : ℕ) (τ : Equiv.Perm (Fin (2 ^ d))) : Prop :=
  ∀ x j, k ≤ j → (τ x).val.testBit j = x.val.testBit j

/-- The outer layers on bit `k`: `σ = L_g * ρ * L_f` with `ρ` keeping the bits `≥ k`. -/
theorem outer {k : ℕ} (hk : k < d) (σ : Equiv.Perm (Fin (2 ^ d))) (hσ : Pres (k + 1) σ) :
    ∃ f g : Fin (2 ^ d) → Bool, ∃ ρ : Equiv.Perm (Fin (2 ^ d)), Pres k ρ ∧
      σ = layer d k g * ρ * layer d k f := by
  have hp0 : ∀ x : Fin (2 ^ d), flipBit k x ≠ x := fun x e => by
    have h := testBit_flipBit_self hk x
    rw [e] at h
    cases hb : x.val.testBit k <;> simp [hb] at h
  obtain ⟨f, hf⟩ := colouring (flipPerm k) (σ⁻¹ * flipPerm k * σ) (fun x => flipBit_flipBit x)
    (fun x => by simp [flipPerm, flipBit_flipBit]) hp0
    (fun x e => hp0 (σ x) (by simpa [flipPerm] using congrArg σ e))
  have hf1 : ∀ z, f (flipBit k z) ≠ f z := fun z => (hf z).1
  obtain ⟨g, hgdef⟩ : ∃ g : Fin (2 ^ d) → Bool, ∀ z, g z = f (σ⁻¹ z) := ⟨_, fun _ => rfl⟩
  have hg : ∀ z, g (flipBit k z) ≠ g z := fun z => by
    simpa [flipPerm, hgdef] using (hf (σ⁻¹ z)).2
  refine ⟨f, g, layer d k g * σ * layer d k f, ?_, ?_⟩
  · intro w j hj
    simp only [Equiv.Perm.mul_apply]
    rcases Nat.lt_or_ge k j with hj' | hj'
    · rw [testBit_layer_ne (Nat.ne_of_lt hj'), hσ _ j hj', testBit_layer_ne (Nat.ne_of_lt hj')]
    · have hjk : k = j := by omega
      rw [← hjk]
      have h := testBit_layer hk hf1 (layer d k f w)
      rw [layer_layer] at h
      rw [testBit_layer hk hg, hgdef]
      simpa using h.symm
  · exact Equiv.ext fun w => by simp [layer_layer]

theorem aux (k : ℕ) : ∀ σ : Equiv.Perm (Fin (2 ^ d)), k < d → Pres (k + 1) σ →
    ∃ cs : List (Fin (2 ^ d) → Bool), cs.length = (benesBits (k + 1)).length ∧
      net d ((benesBits (k + 1)).zip cs) = σ := by
  induction k with
  | zero =>
    intro σ hk hσ
    obtain ⟨f, g, ρ, hρ, rfl⟩ := outer hk σ hσ
    have h1 : ρ = 1 :=
      Equiv.ext fun x => Fin.ext (Nat.eq_of_testBit_eq fun j => hρ x j (Nat.zero_le j))
    refine ⟨[fun y => g y ^^ f y], rfl, ?_⟩
    rw [h1, mul_one, layer_mul hk]
    simp [net, benesBits]
  | succ k ih =>
    intro σ hk hσ
    obtain ⟨f, g, ρ, hρ, rfl⟩ := outer hk σ hσ
    obtain ⟨cs, hl, hcs⟩ := ih ρ (by omega) hρ
    have hb : benesBits (k + 1 + 1) = (k + 1) :: (benesBits (k + 1) ++ [k + 1]) := rfl
    refine ⟨f :: (cs ++ [g]), by rw [hb]; simp [hl], ?_⟩
    rw [hb, List.zip_cons_cons, List.zip_append hl.symm, net_cons, net_append, hcs]
    simp [net]

/-- **The Beneš network.** Every permutation of `Fin (2 ^ d)` is a product of `2d - 1` layers on
the bits `benesBits d`, the first element of the list acting first. -/
theorem rearrangeable (d : ℕ) (hd : 1 ≤ d) (σ : Equiv.Perm (Fin (2 ^ d))) :
    ∃ cs : List (Fin (2 ^ d) → Bool), cs.length = (benesBits d).length ∧
      ((benesBits d).zip cs).foldr (fun p τ => τ * layer d p.1 p.2) 1 = σ := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  refine aux k σ (by omega) fun x j hj => ?_
  rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (σ x).isLt (Nat.pow_le_pow_right (by norm_num) hj)),
    Nat.testBit_lt_two_pow (lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by norm_num) hj))]

end TwoThirds.Benes
