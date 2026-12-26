# How the proof reaches the explicit dimension threshold

The main steps below refer to the two results in [Solution.lean](../Solution.lean).
The manuscript labels are `main` and `main:strict` in Section 17.
All paths under `StrictPolya` refer to the new development.

## 1. Counting eigenvalues on an arbitrary open set

Let $`d\ge 1`$ and let $`\Omega\subset\mathbb{R}^d`$ be open with finite
Lebesgue measure. From Section 2 onward assume $`d\ge 10^8`$.

[Statement](../StrictPolya/Statement.lean) represents a function and its first
partial derivatives by a tuple of complex $`L^2(\mathbb{R}^d)`$ functions.
The graph closure of smooth test functions compactly supported in the open
set defines the form domain. The value is coordinate zero. Each derivative
is a separate coordinate. A trial subspace is admissible for energy $`E`$
if every one of its vectors satisfies

```math
\sum_{i=1}^d \|\partial_i u\|_2^2 \le E\,\|u\|_2^2 .
```

The [operator construction](../StrictPolya/Endpoint/Operator.lean) starts from
the inclusion $`J`$ of the form domain into $`L^2(\Omega)`$. It constructs the
Dirichlet Laplacian $`A`$ with $`(I+A)^{-1}=JJ^*`$ and proves the weak graph
identity in Definition `dir:def`. The shifted inverse is compact. The
[complex eigenspaces](../StrictPolya/Endpoint/Weak.lean) are identified by
taking real and imaginary parts. The [ordered basis](../StrictPolya/Endpoint/Eigenbasis.lean)
relates the eigenvectors of this operator to the min–max levels. These
arguments use the [real form theory](../HighDimPolya/Forms) and
[complexification](../HighDimPolya/Complexification.lean).

[The count identities](../StrictPolya/Endpoint/Spectrum.lean) rule out the
degenerate conventions for an infimum of an empty set or the cardinality of
an infinite set. For nonempty domains each infimum at positive index is a
minimum and every finite-energy index set is finite. The empty domain has
count zero. Eigenvalues equal to the threshold are included with their full
multiplicity.

## 2. Reduction to a bounded set at one energy

Write $`D_\Omega(t)=|\Omega|-Q_\Omega(t)`$ for the free heat loss and
$`\rho(E)=\omega_d E^{d/2}/(2\pi)^d`$ for the Weyl density. Set

```math
p=\frac d2,\qquad W=\rho(p)|\Omega|,\qquad H=\rho(p)D_\Omega(1/4).
```

The [Fourier expression](../StrictPolya/Heat.lean) for the loss agrees with
the [Gaussian integral](../StrictPolya/Endpoint/Correction.lean).
The [heat semigroup proof](../HighDimPolya/FreeHeat.lean) verifies its
Fourier multiplier, its generator on Schwartz functions and the indicator
pairing.

A strict violation at energy $`E`$ would persist after a small increase of
energy on the right. This permits simultaneous [approximation of the entire
trial space](../StrictPolya/Endpoint/Exhaustion.lean) inside a large ball.
The corrected upper bound is monotone under inclusion, since it is a positive
linear combination of volume and heat content. [Dilation](../StrictPolya/Endpoint/Normalize.lean)
then moves the violation to a bounded open set at energy $`p`$.
It therefore suffices to prove $`N_\Omega(p)\le W-0.013H`$ for bounded sets.

## 3. From a deterministic count to estimates on random rows

The [multipliers](../StrictPolya/Geometry/Defs.lean) decompose the frequency
space into ordered rows. A [trial map](../StrictPolya/Rows/Fields.lean) with
a first derivative correction gives a [deterministic inequality](../StrictPolya/Rows/Pointwise.lean).
Subtracting the Weyl term leaves three contributions. These are the separated
term, the signed change of the diagonal, and the cost of restoring the full
trial operator. The [separated term](../StrictPolya/Rows/Shift.lean) is a
signed difference of counts after subtracting their free contributions.
The exact cancellation and both stages of averaging are in
[Closing.deterministic, mean and rotated](../StrictPolya/Endpoint/Bounded.lean).

The proof first averages in the row variables, and then over orthogonal
frames with Haar probability. [Expected](../StrictPolya/Frames/Integration.lean)
expresses an almost-everywhere upper bound by an integrable function with a
specified integral bound. This allows the proof to integrate explicit
majorants without assuming joint measurability of an arbitrarily chosen
spectral basis.

At the normalized energy the relevant two heat scales are

```math
\begin{aligned}
h &= 0.0018,\qquad t_s=\frac{\pi^2}{2d\,(0.0142)^2},\\
H_s &= \rho(p)D_\Omega(t_s),\qquad H_i=H-H_s .
\end{aligned}
```

Both terms are nonnegative by the [heat estimates](../StrictPolya/Times.lean).

## 4. Where each estimate enters

| Contribution | Lean argument |
| --- | --- |
| Averaged pressure | [Pressure.Main](../StrictPolya/Pressure/Main.lean) controls the spectral sum by a heat term and a commutator error. [Pressure.Sandwich](../StrictPolya/Pressure/Sandwich.lean) treats Gaussian compression and [Geometry.Multiplier](../StrictPolya/Geometry/Multiplier.lean) gives the scalar comparison. |
| Return to the central level | [Average.Order](../StrictPolya/Average/Order.lean) and [Channel.Comparison](../StrictPolya/Channel/Comparison.lean) compare inclusive counts after regularization and contour deformation. |
| Removing the off-diagonal terms | [Geometry.DiagonalBound](../StrictPolya/Geometry/DiagonalBound.lean) bounds the mean cost. [Diagonal.Comparison](../StrictPolya/Diagonal/Comparison.lean) combines this with the pressure and central-level estimates. |
| Signed correction | [SignedTable](../StrictPolya/Geometry/SignedTable.lean) gives four kernel estimates. [SignedSum](../StrictPolya/Geometry/SignedSum.lean) and [Signed.Comparison](../StrictPolya/Signed/Comparison.lean) bound the resulting change by $`0.137H_i`$. |
| Short displacements and discarded rows | [ShortBound](../StrictPolya/Rows/ShortBound.lean) supplies the order estimate with cost $`0.879H_s`$. [RetainedBound](../StrictPolya/Rows/RetainedBound.lean) controls the discarded rows and bounds the retained operator. |
| Derivative correction and residual | [Field.Price](../StrictPolya/Field/Price.lean) bounds the derivative cost. [Residual.Restore](../StrictPolya/Residual/Restore.lean) integrates the residual bound and combines the order estimates. |

The short-displacement estimate uses the
[sine](../StrictPolya/Rows/SineStep.lean) and
[cosine](../StrictPolya/Rows/CosineStep.lean) estimates for a single axis.
[ShortPriceSum](../StrictPolya/Rows/ShortPriceSum.lean) sums the resulting
bounds over both orientations and all signs. The first 50 columns cost
at most $`0.872`$ and the next 1,450 cost at most $`0.0061`$.
Accounting for the factor $`1.000001`$ gives
$`1.000001(0.872+0.0061) \lt 0.879`$.

## 5. The numerical margin

In [Closing.budget](../StrictPolya/Endpoint/Budget.lean) the coefficient
depending on $`d`$ is bounded at the smallest allowed dimension.

```math
\frac{65}{dh^2}+\frac{64000}{dh}
\le \frac{65}{324}+\frac{64000}{180000}
\lt 0.557.
```

An integrable majorant for the separated term has frame average at most
$`(-0.9975+0.049+10^{-12})H+0.557H_i`$.
After including the signed change and the restoration cost the result is

```math
\begin{aligned}
N_\Omega(p)-W
&\le (-0.9975+0.049+10^{-12})H\\
&\quad +0.879H_s+(0.557+0.137+0.176)H_i\\
&\quad +(0.00002+0.013+0.043)H\\
&\le (-0.01348+10^{-12})H\\
&\le -0.013H .
\end{aligned}
```

The decimals in the Lean inequalities are exact rationals.
[Closing.global_bound](../StrictPolya/Endpoint/Conclusion.lean) uses the
reduction in step 2. [Solution](../Solution.lean) supplies the short
displacement estimate and specializes the coefficient to $`1/100`$.
The final strict inequality follows by evaluating the inclusive bound at
the energy where the Weyl term equals the desired index.
