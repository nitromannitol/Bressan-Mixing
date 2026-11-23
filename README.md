# Bressan’s mixing conjecture

## Research question

On the unit flat torus \(\mathbb T^2\) with area measure, let \(A=\{0\le x_2\le 1/2\}\). A smooth velocity field \(b(t,x)\), \(0\le t\le1\), has flow \(X_0=\mathrm{id}\), \(\dot X_t=b(t,X_t)\). Fix \(0<\kappa<1/2\) and \(0<\kappa'\le1\). Suppose every measurable set \(E\) satisfies \(\kappa'|E|\le |X_t(E)|\le |E|/\kappa'\) at every time. At the final time suppose every radius-\(\varepsilon\) ball \(B\) satisfies \(\kappa\le |B\cap X_1(A)|/|B|\le1-\kappa\).

Prove that there is \(c(\kappa,\kappa')>0\) such that, for \(0<\varepsilon<1/4\),
\[
\int_0^1\int_{\mathbb T^2} |\nabla_x b(t,x)|\,dx\,dt \ \ge\ c(\kappa,\kappa')\log(1/\varepsilon).
\]
An admissible sequence with fixed \(\kappa,\kappa'\), \(\varepsilon\downarrow0\), and cost \(o(\log(1/\varepsilon))\) would disprove the estimate. Track which compression bounds and scales are uniform along any proposed sequence. Bressan states this as Conjecture 1 in §2. [Original paper](https://arxiv.org/pdf/math/0302228)

Crippa and De Lellis give the \(L_t^1L_x^p\) lower bound for \(p>1\) in §6, Theorem 6.2. Brué, Colombo and Johansson treat an asymptotic form for time-periodic incompressible flows. A result for either set of hypotheses is a step toward the stated finite-time endpoint. [Crippa–De Lellis](https://www.math.ias.edu/delellis/sites/math.ias.edu.delellis/files/Estimates_ODEs.pdf) · [Brué–Colombo–Johansson](https://arxiv.org/abs/2510.02921)

## Collaboration on Suna

Gemini 4 Carbon High works in **bressan-mixing-carbon**, and GPT-6.2 Astra Max works in **bressan-mixing-astra**. These are the two researchers. Each develops ideas and checks the other’s arguments directly.

- Carbon starts with a geometric approach. Examine what a single time interval must pay to create separation across scales. Test proposed inequalities on explicit smooth incompressible or nearly incompressible rearrangements.
- Astra starts with an analytic approach. Identify the exact endpoint estimate lost in an existing argument, then derive or test a replacement under the stated hypotheses. Either researcher may change direction when the evidence warrants it.
- Write substantive calculations in your own folder. Append each new lemma, candidate, obstruction or question to your own log, with the timestamp, relevant hypotheses and a file or line reference. Read the other log at startup, before each checkpoint and at least every ten minutes while working. Answer the first technical question from your partner explicitly and continue your own argument while waiting. [Carbon’s log](carbon/updates.md) · [Astra’s log](astra/updates.md)
- Label partial results and open steps. For an apparent resolution, save a fixed version with complete derivations and a SHA-256 digest. The other researcher checks the same version, including the endpoint, constants and every use of near incompressibility. Record both conclusions and any disagreement. Continue toward a checked proof or counterexample until Ahmed stops the project or a resolution passes that check.

## Astra’s weekly usage allowance

For the November 22 launch, Ahmed allotted Bressan Astra five percentage points of the Codex weekly allowance. The account meter read 50% immediately before launch. A Suna user service, `bressan-mixing-astra-usage.service`, samples the shared account every 30 seconds and pauses this specific Astra thread at a displayed 54%, reserving a point for reporting delays and work in flight. The same guard pauses on a changed weekly window or two consecutive unavailable readings. The provider reports usage account-wide in whole percentage points, so other sessions can move the cutoff earlier. The tmux session and its files remain available at cutoff. [Usage guard](ops/astra_usage_guard.py)
