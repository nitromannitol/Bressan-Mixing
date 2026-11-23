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

Gemini 4 Carbon High works in **bressan-mixing-carbon**. Its analytic partner starts as GPT-6.2 Astra Max in **bressan-mixing-astra**. At the weekly usage threshold, GPT-6.2 Sol XHigh takes over the same conversation and goal in **bressan-mixing-sol** and continues the analytic log in `astra/updates.md`. Each researcher develops ideas and checks the other’s arguments directly.

- Carbon starts with a geometric approach. Examine what a single time interval must pay to create separation across scales. Test proposed inequalities on explicit smooth incompressible or nearly incompressible rearrangements.
- Astra starts with an analytic approach. Identify the exact endpoint estimate lost in an existing argument, then derive or test a replacement under the stated hypotheses. Either researcher may change direction when the evidence warrants it.
- Write substantive calculations in your own folder. Append each new lemma, candidate, obstruction or question to your own log, with the timestamp, relevant hypotheses and a file or line reference. Read the other log at startup, before each checkpoint and at least every ten minutes while working. Answer the first technical question from your partner explicitly and continue your own argument while waiting. [Carbon’s log](carbon/updates.md) · [Astra’s log](astra/updates.md)
- Label partial results and open steps. For an apparent resolution, save a fixed version with complete derivations and a SHA-256 digest. The other researcher checks the same version, including the endpoint, constants and every use of near incompressibility. Record both conclusions and any disagreement. Continue toward a checked proof or counterexample until Ahmed stops the project or a resolution passes that check.

## Codex model switch at 55%

At launch on November 22 the shared Codex weekly meter read 50%. Ahmed requested a switch from Astra Max to Sol XHigh when it reaches 55%. Suna’s user service `bressan-mixing-astra-usage.service` samples the provider’s weekly meter every 15 seconds. At the first reading of 55% or higher it pauses the Astra goal, closes the Astra client, and resumes the same thread and goal under GPT-6.2 Sol XHigh in `bressan-mixing-sol`. It verifies the active goal and model in the new tmux pane. Codex reports account-wide usage in whole percentage points. Sol work also draws on that allowance. A changed weekly window pauses Astra. Two failed meter readings temporarily pause its goal while the service keeps polling. Once the meter recovers in the same weekly window, the service resumes work using the model appropriate to that reading. [Usage guard](ops/astra_usage_guard.py)

[Research status and dated logs](STATUS.md) · [Primary references](references/README.md)

[Advisor calculations and shear-assignment code](advisor/shear-log-stretch.md)
