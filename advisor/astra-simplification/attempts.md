# Simplifying the half-band counterexample

## 2026-11-25 · Starting point

Bressan's Conjecture 1 requires a smooth time-dependent field on the unit torus, the prescribed horizontal half-band at time zero, an area bound for every intermediate time, and a fixed positive fraction of each color in every terminal disk of the specified radius. The action is the space-time integral of the spatial gradient. I used §2 of the local 2003 paper and the six-page Bou-Rabee–Cooperman proof as the starting point.

The reference construction spends order (B+J) on a sweep of shears and on strip exchanges at (J) scales. Its pair estimate loses order (J/B) of the area. Redistributing colors in exceptional squares then costs order ((J/B)log(1/\varepsilon)). The first target is to remove the source of that loss.

## 2026-11-25 · Round 1. Transfer a binary digit between two particles

In a column of width (4R), try swapping the horizontal and vertical half-square indicators. Two points whose heights differ by (2R) have opposite vertical indicators. If they were in the same row, swapping the indicators could erase the height difference before the next displacement. The obstruction is a carry into the next row. For example, heights (3R) and (5R) are in adjacent rows. With the same incoming horizontal indicator and the same vertical remainder modulo (2R), their heights after a literal digit swap differ by (4R). Repeating the argument with exact equality of heights is invalid. Tracking colors instead of labeled particles leaves freedom to choose the map in each row.

## 2026-11-25 · Round 2. Choose the sign of each quarter-turn from the desired color

Work backwards from alternating horizontal bands of width (2BR). A vertical translation by (2BR) interchanges the colors. As (4R) divides (2BR), every square about to turn has a single background color. After pulling back the conditional translation on the right half of its column, the square has two vertical colors. Its two possible quarter-turns put opposite colors in its lower half. Choose the turn that puts blue there. The pullback is exactly the same horizontal band pattern of width (2R) in every square. This suggests an exact induction through all the scales, with no exceptional pairs. The sweep still has a right-hand margin used for temporary strip exchanges. Uniform mixing there and all interactions in the sweep need separate checks.
