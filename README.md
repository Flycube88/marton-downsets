# The sharp coset covering exponent for binary downsets

**Yixuan Liu** · Nanjing University of Information Science and Technology

[Read the paper](marton-downsets.pdf) · [LaTeX source](main.tex) · [Lean proofs](lean/Marton.lean) · [中文证明导读](lean/README.md)

Let $A$ be a nonempty downset in $\mathbb F_2^n$ and let $K=|A+A|/|A|$.
At most $2K^2$ cosets of a single coordinate subspace of dimension
$\lfloor\log_2 |A|\rfloor$ cover $A$. The exponent is sharp even for
shift-minimal downsets. The two-ball examples require
$(1/2+o(1))K^2$ cosets even when the covering subspace may be any
subspace of size at most $|A|$.

## From the paper to Lean

The declarations below are in the `Marton` namespace. The definitions of the
cube and covering number are in [Basic.lean](lean/Marton/Basic.lean).
[Targets.lean](lean/Marton/Targets.lean) and [Rates.lean](lean/Marton/Rates.lean)
state the propositions used by the main proofs.

| Paper | Result | Lean declaration |
| --- | --- | --- |
| (1.1) | Three sharp exponents for both classes | [`sharpness`](lean/Marton/Sharpness.lean) |
| Theorem 2.1 | Tensor-power limits | [`hull_limits`](lean/Marton/HullLimits.lean) |
| Theorem 3.2 | Two-ball lower bounds | [`two_ball_rates`](lean/Marton/TwoBallRates.lean) |
| Example 3.3 | Exact finite example | [`example33`](lean/Marton/Example.lean) |
| Proposition 3.4 | Single-ball upper limit | [`single_ball_limsup`](lean/Marton/SingleBall.lean) |
| Theorems 4.2, 4.4 | Random projections and downsets | [`random_projection`](lean/Marton/RandomProjection.lean), [`downset_projection`](lean/Marton/DownsetProjection.lean) |
| Theorem 5.1 | Fixed-size projection | [`fixed_projection`](lean/Marton/Sharp.lean) |
| Corollary 5.2 | Simultaneous section and covering bounds | [`downset_sharp_entropy`](lean/Marton/Sharp.lean), [`downset_sharp_real`](lean/Marton/Sharp.lean) |
| Lemma 5.3 | Binary entropy estimates | [`scalar_estimate`, `boost_estimate`](lean/Marton/Sharp.lean) |

## Build and check the proofs

With [elan](https://github.com/leanprover/elan) installed, run these
commands from the repository root. The first build needs network access.
The [toolchain](lean/lean-toolchain) selects Lean 4.24.0, and the
[manifest](lean/lake-manifest.json) pins Mathlib and its dependencies.

```sh
cd lean
lake exe cache get
lake build
lake env lean audit/Final.lean
python3 scripts/check_audit.py
```

[Final.lean](lean/audit/Final.lean) prints the main statements and their
axioms. The Python audit runs Lean on the full inventory of 1,498 declarations.
The [archived report](lean/audit/proofs.log) lists only `propext`,
`Classical.choice` and `Quot.sound` across that inventory. The two certificate
coverage proofs have no axiom dependencies. The Lean kernel checks the
[certificate trees](lean/Marton/Certificates.lean) during the build.
Regenerating them with Python is optional.

## Reproduce the numerical checks

From the repository root, use Python 3.8 or newer with assertions enabled.
Both scripts use only the standard library.

```sh
python3 anc/verify_two_balls.py
python3 anc/verify_rounding.py
```

The first script verifies the covering number $2^{33}$ in dimension 65,552
and the entropy comparisons in Proposition 3.4. The second checks 855
intervals and 21,245 rectangles in Lemma 5.3.

## Compile the paper

Run `latexmk -pdf main.tex` from the repository root, or run
`pdflatex main.tex` until all cross-references stabilize. The bibliography
is included in the source.

## Attribution and use of AI

The lower-bound construction refines [Rahim Iqbal's two-ball example](https://github.com/teorth/optimizationproblems/pull/616).
The author used OpenAI's GPT-6.3 Astra in developing the mathematical
ideas and proofs, writing the paper and formalizing the results in Lean.

## License

The Lean project in [lean/](lean/) and Python code in [anc/](anc/) are
licensed under the [Apache License 2.0](LICENSE). The paper, including its
LaTeX source and PDF, is © 2026 Yixuan Liu. All rights to the paper are reserved.
