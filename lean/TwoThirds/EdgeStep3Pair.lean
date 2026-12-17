import TwoThirds.EdgeStep3Hyp

/-! # Lemma 3.1, Step 3: the exchanges of one pair of tiles (tex 298).

A pair is a tile of the left part and the tile of the right part at the same height and at the same
distance from the arms. Its four tiles are the two of the pair at height `y` (`L0`, `R0`) and the
two at height `y + H/2` (`L1`, `R1`).

By `Edge_step2_complementarity`, the trace agrees with `X0` or with `X0ᶜ` on each tile. The bit of a tile is
`true` for `X0`, and the two tiles of one side carry the same bit. Lemma 3.1 asks for `X0` on the
left (bit `true`) and for `X0ᶜ` on the right (bit `false`), both before and after the two finishes.

The moves act on the bits as follows.
* An exchange of the two tiles at one height (Lemma 2.1 or 2.2(a), by translations) swaps their
  bits, since `X0` is invariant under horizontal translations.
* A finish of an arm fixes the left part and moves the right part down by `H/2`. The tile at height
  `y` then receives the content of the tile at `y + H/2`, and the tile at `y + H/2` that of the tile at
  `y + H`, which is the content at `y` since all choices are `H`-periodic. Moving down by `H/2` maps
  `X0` to `X0ᶜ`, so the bits are flipped: `(R0, R1) ↦ (¬R1, ¬R0)`.

The schedule of tex 298 depends on which sides are wrong (`εL`, `εR`).
* Left wrong only: the exchange at `y + H/2`, the first finish, the exchange at `y`, the second finish,
  and the exchange at `y + H/2` (the diagonal transposition conjugated by that exchange).
* Right wrong only: the same with the exchange at `y` each time.
* Both wrong: the first finish, both exchanges, the second finish, and both exchanges.

`Edge_tex298` checks all cases: afterwards the left tiles carry `X0` and the right tiles `X0ᶜ`.
So the transpositions of tex 298 correct every pair. -/

namespace TwoThirds

/-- The bits `(L0, L1, R0, R1)` of the four tiles of a pair. -/
abbrev Edge_quad := Bool × Bool × Bool × Bool

/-- A finish of an arm on the four tiles: the right ones move down by `H/2`. -/
def Edge_q_fin : Edge_quad → Edge_quad := fun ⟨a, b, c, d⟩ => (a, b, !d, !c)

/-- The exchange of the two tiles at height `y`. -/
def Edge_q_ex0 : Edge_quad → Edge_quad := fun ⟨a, b, c, d⟩ => (c, b, a, d)

/-- The exchange of the two tiles at height `y + H/2`. -/
def Edge_q_ex1 : Edge_quad → Edge_quad := fun ⟨a, b, c, d⟩ => (a, d, c, b)

/-- The exchanges before the first finish (`εL`: left wrong, `εR`: right wrong). -/
def Edge_q_before (εL εR : Bool) : Edge_quad → Edge_quad :=
  if εL && !εR then Edge_q_ex1 else if !εL && εR then Edge_q_ex0 else id

/-- The exchanges between the two finishes. -/
def Edge_q_mid (εL εR : Bool) : Edge_quad → Edge_quad :=
  if εL && εR then Edge_q_ex0 ∘ Edge_q_ex1 else if εL || εR then Edge_q_ex0 else id

/-- The exchanges after the second finish. -/
def Edge_q_after (εL εR : Bool) : Edge_quad → Edge_quad :=
  if εL && !εR then Edge_q_ex1 else if !εL && εR then Edge_q_ex0
  else if εL && εR then Edge_q_ex0 ∘ Edge_q_ex1 else id

/-- **Tex 298.** For a pair whose left tiles carry the bit `ℓ` and right tiles the bit `r`, the
exchanges before, between and after the two finishes leave `X0` on the left and `X0ᶜ` on the
right. -/
theorem Edge_tex298 (ℓ r : Bool) :
    Edge_q_after (!ℓ) r (Edge_q_fin (Edge_q_mid (!ℓ) r (Edge_q_fin
      (Edge_q_before (!ℓ) r (ℓ, ℓ, r, r))))) = (true, true, false, false) := by
  cases ℓ <;> cases r <;> decide

end TwoThirds
