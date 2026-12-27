# The strict Dirichlet Pólya inequality in dimensions at least 100,000,000

**Authors — Xiang He, Quanyu Tang, and Zuoqin Wang**

This Lean 4 formalization proves an inclusive counting bound with an explicit
heat correction and the strict Dirichlet Pólya inequality at every eigenvalue
index. The dimension threshold is uniform over all open sets of finite
Lebesgue measure.

[Statements](Challenge.lean) · [Proofs](Solution.lean) · [Proof guide](docs/Proof.md) ·
[Verification](#verification) · [GitHub Actions](https://github.com/QuanyuTang-alt/strict-dirichlet-polya-100m/actions)

## Inclusive Dirichlet counting bound

Let $`d\ge 10^8`$ be an integer and let $`\Omega\subset\mathbb{R}^d`$ be open
with $`|\Omega|\lt\infty`$. Write $`\omega_d`$ for the volume of the unit ball
and $`H_D=-\Delta_{\Omega,D}`$ for the Dirichlet Laplacian. The set may be
unbounded or disconnected, with no boundary regularity assumption.

For every $`E\gt 0`$, count eigenvalues **with multiplicity**, including those
equal to $`E`$. Let $`f=\mathbf{1}_{\Omega}`$ and use the free heat semigroup
on the whole space.

```math
\begin{aligned}
N_\Omega(E) &= \#\{j\ge 1 : \lambda_j(H_D)\le E\},\\
Q_\Omega(t) &= \langle f,e^{t\Delta}f\rangle_{L^2(\mathbb{R}^d)} .
\end{aligned}
```

Then

```math
N_\Omega(E) \le
\frac{\omega_d E^{d/2}}{(2\pi)^d}
\left[|\Omega|-\frac{1}{100}
\left(|\Omega|-Q_\Omega\!\left(\frac{d}{8E}\right)\right)\right].
```

Both sides vanish for the empty set. For a nonempty set the heat loss is
strictly positive, so this estimate is strictly below the Weyl term.

## Strict Dirichlet Pólya inequality

For a nonempty open set $`\Omega`$ under the same dimension and measure
assumptions, the following holds for every integer $`j\ge 1`$.

```math
\lambda_j(-\Delta_{\Omega,D}) \gt
4\pi^2\left(\frac{j}{\omega_d|\Omega|}\right)^{2/d}.
```

At the energy on the right, the Weyl term is exactly $`j`$. The counting
bound puts fewer than $`j`$ eigenvalues at or below that energy, which
gives the strict inequality even for repeated eigenvalues.

## What Lean proves

The four declarations compared in [comparator.json](comparator.json) are
in the namespace `StrictPolya`.

| Declaration | Mathematical content |
| --- | --- |
| [`counting_bound`](Solution.lean#L20-L25) | The inclusive estimate at every positive energy, including the empty set. |
| [`strict_polya`](Solution.lean#L29-L33) | The strict lower bound for each positive index. |
| [`spectral_data`](Solution.lean#L37-L43) | Positive, attained min–max levels and finite inclusive counts equal to the number of listed eigenvalues at or below the energy. |
| [`operator_spectrum`](Solution.lean#L53-L76) | The weak Dirichlet operator, self-adjointness, compact resolvent, an ordered orthonormal eigenbasis and exact eigenspace multiplicities. |

The two spectral results hold in every positive dimension for nonempty open
sets of finite measure. The [definitions](StrictPolya/Statement.lean)
realize $`H^1_0(\Omega)`$ by closing the graph of smooth compactly supported
functions and their first derivatives in a product of complex $`L^2`$ spaces.
The [operator](StrictPolya/Endpoint/Operator.lean) acts on $`L^2(\Omega)`$.
Its eigenvalues form a nondecreasing sequence tending to infinity.

The statement uses the Gaussian integral for the heat content at $`t\gt 0`$,

```math
Q_\Omega(t)=\int_\Omega\int_\Omega
\frac{\exp\!\left(-|x-y|^2/(4t)\right)}{(4\pi t)^{d/2}}\,dy\,dx .
```

[`counting_bound_pairing`](Solution.lean#L80-L92) also gives the estimate
directly with positive indices and the inner product above. Its proof uses
the [spectral and heat identities](StrictPolya/Endpoint/Spectrum.lean) and
the [free heat semigroup](HighDimPolya/FreeHeat.lean).

## Verification

With [elan](https://github.com/leanprover/elan) installed, run these commands
from the repository root.

```sh
lake exe cache get
lake build
lake env lean --run verification/CompareTypes.lean
lake env lean verification/Audit.lean
lake env lean --run verification/Dependencies.lean
```

[Challenge.lean](Challenge.lean) imports only Mathlib and contains four
intentional `sorry` placeholders for Comparator. [Solution.lean](Solution.lean)
does not import it. The proofs use only `propext`, `Classical.choice` and
`Quot.sound`. The [verification guide](docs/Verification.md) describes
local replay on macOS or Linux and the sandboxed comparison on Linux.

## Source and credits

The mathematical proof is by Xiang He, Quanyu Tang, and Zuoqin Wang.
The source is their private manuscript of the same title, Sections 3 and 17.
[Project metadata](formalization.yaml) identifies the manuscript and records
the use of AI. The manuscript is omitted, so the attribution cannot be
checked from this repository alone.

The included [HighDimPolya library](HighDimPolya) comes from the
[earlier formalization](https://github.com/QuanyuTang-alt/dirichlet-polya-high-dimensions).
The [bridge to min–max levels](HighDimPolya/StatementBridge.lean) imports
the form results directly, so the earlier theorem asserting the existence
of a dimension threshold is outside the proof dependencies. The new
[StrictPolya development](StrictPolya) proves the estimates for the explicit
threshold. Codex agents produced substantial parts of the
Lean proofs and verification tools. Review is self-assessed. Independent
human review and novelty are unconfirmed.

[Apache License 2.0](LICENSE) · [Citation](CITATION.cff)
