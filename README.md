# Zero Distributions and a Quartic Oscillator at the Spectral Edge of a Third-Order Differential Operator

YURI ODAGIRI

[Paper (PDF)](paper/main.pdf) · [LaTeX source](paper/main.tex)

Why does a third-order differential operator on polynomials lead to a quartic oscillator? The connection starts with an exact count of zeros on either side of $X=4$. At the critical spectral edge, the same count selects the oscillator level and the limiting profile locates the individual zeros closest to $4$.

**Lean 4 formalization.** Every theorem, lemma, proposition and corollary in this paper has a Lean proof under its stated hypotheses. None requires an unproved external theorem. The [transitive axiom dependencies](checks/Verify.lean) are limited to the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

Four [alternative arguments](#alternative-arguments) take cited theorems as hypotheses. Lean also proves each conclusion directly for the parameters in this paper. The numerical diagrams are illustrative.

For an integer $D\ge1$, the operator in equation (1) preserves the polynomials of degree at most $D$. For real $m>-1$ and real $e,t$, the following inequality is necessary and sufficient for a simple positive spectrum with the stated zero pattern.

$$
T=t+e(12D+4m+10)+2(3D+m+1)>0.
$$

Order the $D+1$ eigenvalues increasingly from $\lambda_0$ to $\lambda_D$. The monic eigenpolynomial $f_{D,j}$ has **exactly $j$ simple zeros in $(0,4)$ and $D-j$ in $(4,\infty)$**. At $D=1$ the characteristic polynomial already satisfies $q(4)=-4T$. In general the proof first separates the zeros on scales $1/t$ and $t$ for large $t$, then rules out collisions as $t$ decreases. The sharp criterion extends to a five-parameter family.

**Where the spectral edge changes.** Keep $T>0$ and $m>-1$, with $e\in\lbrace 0,1\rbrace$, $t=o(D^2)$ and $m/D\to\rho$. The limiting distribution of $\lambda_j/D^3$, with equal weights $1/(D+1)$, has lower edge

$$
L_\rho=
\begin{cases}
\rho^2(9-\rho)/27 & 0\le\rho\le6,\\
4 & \rho\ge6.
\end{cases}
$$

For $j/D\to\theta\in[0,1]$, the scaled eigenvalue tends to the corresponding quantile. The same quantile enters a cubic equation giving the density and support of the limiting zero distribution of $f_{D,j}$, with weight $1/D$ per zero in the coordinate $X-4$.

**Resolving individual levels.** Fix $j\ge0$ and $\alpha>0$, set $e=\alpha-1/2$ and $t=4e(e-1)$, and take $m=6D+\kappa_D D^{1/3}$ with $\kappa_D\to\kappa$. Then $(\lambda_j-4D^3+12\alpha D^2)/D^{5/3}$ converges to a level selected by regularity, decay and the positive zero count. The normalized eigenpolynomials converge locally uniformly after an exponential factor and a change of variable. At $\alpha=1/2$ and $3/2$, respectively, the limits yield the even and odd solutions of the same quartic oscillator equation

$$
-3\psi''(q)+\left(\frac{256}{3}q^4+\frac{32}{3}\kappa q^2\right)\psi(q)
=\mathcal E_{2j+e}\psi(q).
$$

## Building the formalization

Use Lean 4.35.0 and the dependencies pinned in [lake-manifest.json](lake-manifest.json),
including mathlib at commit 56a005855ea17e0b0958f73ec801ae140b0a1679.
With elan installed, run these commands from this directory.

~~~sh
lake exe cache get
lake build
lake env lean checks/Verify.lean
~~~

The last command prints types, proof terms or definitions, and axiom
dependencies for the named declarations. The Lean source archive contains
this guide, the project sources, the check file and the exact dependency settings.
It requires an installation of the dependencies.

## Correspondence with the paper

Names below are relative to **PolynomialEigenfunctionZeros**.

| Result | Principal declarations |
| --- | --- |
| Theorems 1.1–1.2, finite spectrum and exact counts | [ordered_eigenpairs](PolynomialEigenfunctionZeros/Positive.lean), [ordered_locations](PolynomialEigenfunctionZeros/RealZeros.lean) |
| Remark 2.2, real-root preservation fails | [splits_top_three_eq, fails_preservation, fails_on_quadratics](PolynomialEigenfunctionZeros/FivePreserver.lean) |
| Sections 1–2, operator formulas | [euler_dvd, euler_factorization, comparisonInterval](PolynomialEigenfunctionZeros/EulerForm.lean), [opposite_signs, from_common_sign, not_preserving](PolynomialEigenfunctionZeros/SignCitation.lean) |
| Lemma 3.1 and Theorem 3.2, collision test | [laguerre_squares, double_root_criterion_splits](PolynomialEigenfunctionZeros/FiveCriterion.lean), [no_collision](PolynomialEigenfunctionZeros/Consequences.lean) |
| Lemma 4.1 and Theorem 4.2, two limits | [multiplier_simple](PolynomialEigenfunctionZeros/Multiplier.lean), [both_limits](PolynomialEigenfunctionZeros/Large.lean) |
| Section 4, quantitative root separation | [normalizedLaguerre_coeff, schurSzego_multiplier](PolynomialEigenfunctionZeros/MeshFactors.lean), [schurSzego_strict_coeff](PolynomialEigenfunctionZeros/MeshStrict.lean), [schurSzego_separation](PolynomialEigenfunctionZeros/MeshPencil.lean), [multiplier_mesh](PolynomialEigenfunctionZeros/Mesh.lean), [mesh_laguerre_zero, multiplier_mesh_from_citations](PolynomialEigenfunctionZeros/MeshCitation.lean) |
| Section 4, terminating series | [negative_rising_ratio, profile_terminating, series_limits](PolynomialEigenfunctionZeros/SeriesForm.lean) |
| Theorem 6.1 and the exact threshold | [fiveFull_spectrum, fiveSharp, deformation_sharp, extended_spectrum](PolynomialEigenfunctionZeros/FiveSharp.lean) |
| Lemma 7.1 and Theorem 7.2, moving rows and both edges | [jacobi_shift_limit](PolynomialEigenfunctionZeros/ShiftScaling.lean), [band_bounds, lower_attained, upper_attained](PolynomialEigenfunctionZeros/Bands.lean) |
| Theorem 8.1, enclosure and weak convergence | [no_outliers](PolynomialEigenfunctionZeros/Enclosure.lean), [spectral_weak](PolynomialEigenfunctionZeros/Weak.lean) |
| Section 8, uniformity in the reference row and angle | [uniform_propagation, uniform_remainder, uniform_diagonals](PolynomialEigenfunctionZeros/UniformWaves.lean) |
| Remark 8.2, recurrence and normalization | [cut_submatrix, cut_recurrence](PolynomialEigenfunctionZeros/JacobiCuts.lean), [array_cut, array_recurrence, array_roots](PolynomialEigenfunctionZeros/JacobiArray.lean) |
| Remark 8.2, filling and passing to limits | [array_extraction, fill_growth, recover_dimensions](PolynomialEigenfunctionZeros/ArrayFilling.lean), [array_moving, array_extremes](PolynomialEigenfunctionZeros/ArrayLimits.lean), [array_hypotheses, array_iff, array_limits](PolynomialEigenfunctionZeros/ArrayTransfer.lean) |
| Remark 8.2, arcsine law and extreme zeros | [arcsine_change](PolynomialEigenfunctionZeros/ArcsineChange.lean), [array_arcsine_mean, cutoff_integral](PolynomialEigenfunctionZeros/ArrayArcsine.lean), [from_varying_recurrence](PolynomialEigenfunctionZeros/ArrayCitation.lean) |
| Remark 8.2, Laurent coefficients and traces | [bandLaurent_coeff, band_constant, band_trace_limit](PolynomialEigenfunctionZeros/BandLaurent.lean), [band_bounded, band_approximation, from_finite_band](PolynomialEigenfunctionZeros/BandCitation.lean) |
| Theorem 9.1, ordered limits | [spectral_quantile, spectral_edges](PolynomialEigenfunctionZeros/Quantiles.lean) |
| Theorem 10.1, joint limit and uniqueness | [spectral_and_zero_limit](PolynomialEigenfunctionZeros/ZeroMeasures.lean) |
| Section 10, right limits and moment recovery | [branch_right_limit, momentTransform_first, momentTransform_limit, momentTransform_quotient](PolynomialEigenfunctionZeros/TransformLimits.lean), [vertical_residue_limit](PolynomialEigenfunctionZeros/VerticalLimits.lean) |
| Section 11, inversion through real heights | [poissonAverage_eq, poisson_mass, poisson_joint_limit, poisson_bounded, poisson_local](PolynomialEigenfunctionZeros/PoissonLimits.lean) |
| Theorem 11.1, density and support | [zeroXLaw_density](PolynomialEigenfunctionZeros/DensityInversion.lean), [zeroXLaw_support, ranked_zero_limit](PolynomialEigenfunctionZeros/DensitySupport.lean), [support_interior](PolynomialEigenfunctionZeros/DensityClassification.lean) |
| Corollaries 11.2–11.3, local laws and sharp moment threshold | [density_four_critical](PolynomialEigenfunctionZeros/DensityLocal.lean), [tail_probability_limit](PolynomialEigenfunctionZeros/DensityMoments.lean), [zero_moment_iff](PolynomialEigenfunctionZeros/DensityMoments.lean) |
| Proposition 12.1 and Corollary 12.2, elliptic model and spectral density | [dual_link, band_elliptic](PolynomialEigenfunctionZeros/DensityCurve.lean), [lawCDF_band_integral_ae](PolynomialEigenfunctionZeros/DensitySpectral.lean) |
| Section 13, critical scaling and closing rank | [criticalLaw_limit](PolynomialEigenfunctionZeros/DensityCritical.lean), [three_quarter_law, four_thirds_quantile](PolynomialEigenfunctionZeros/DensityThreeQuarters.lean), [critical_rank_explicit](PolynomialEigenfunctionZeros/DensityRank.lean) |
| Sections 7, 10, 11, 14, auxiliary identities | [interior_off, recovery_steps, linearCoefficient, derivativeCoefficients](PolynomialEigenfunctionZeros/FurtherIdentities.lean) |

The remaining results are in **PolynomialEigenfunctionZeros.Quartic**.

| Result | Principal declarations |
| --- | --- |
| Theorem 14.1, fixed rank | [critical_limit](PolynomialEigenfunctionZeros/QuarticConvergence.lean), [Level.unique, Level.ordered](PolynomialEigenfunctionZeros/QuarticLevel.lean), [existence, Level.classify](PolynomialEigenfunctionZeros/QuarticExistence.lean), [Level.laguerre_polya](PolynomialEigenfunctionZeros/QuarticLP.lean) |
| Corollary 14.2, interlacing | [complementary_same_rank, complementary_next_rank](PolynomialEigenfunctionZeros/QuarticParity.lean) |
| Section 15, radial and quartic equations | [State.origin_flux, State.gauge_equation, gap_limit](PolynomialEigenfunctionZeros/QuarticGauge.lean), [radial_equation, sector_equation, sector_limit](PolynomialEigenfunctionZeros/QuarticRadial.lean), [Level.sector_square_integrable](PolynomialEigenfunctionZeros/QuarticL2.lean) |
| Corollary 15.2, ordered zeros | [critical_tracking, Tracks.limit](PolynomialEigenfunctionZeros/QuarticTracking.lean), [Window.track](PolynomialEigenfunctionZeros/QuarticWindows.lean) |

### Alternative arguments

Each reduction in the middle column proves an implication from the cited general result. The last column gives the independent proofs for this paper's polynomials and matrices. Names are relative to `PolynomialEigenfunctionZeros`.

| Conclusion | Reduction using the literature | Direct proof |
| --- | --- | --- |
| Failure to preserve real zeros | `from_common_sign` | [not_preserving](PolynomialEigenfunctionZeros/SignCitation.lean#L51) for $m>-1$ |
| Root separation | `multiplier_mesh_from_citations` | [multiplier_mesh](PolynomialEigenfunctionZeros/Mesh.lean#L91) |
| Spectral distribution and its edges | `from_varying_recurrence` | [spectral_weak](PolynomialEigenfunctionZeros/Weak.lean#L108) and [spectral_edges](PolynomialEigenfunctionZeros/Quantiles.lean#L88) |
| Spectral moments | `from_finite_band` | [moments](PolynomialEigenfunctionZeros/Moments.lean#L45) |

## Typesetting

The manuscript files are paper/main.tex and paper/main.pdf. The TeX
source includes both diagrams. We used TeX Live 2026, pdfTeX 1.40.29
and latexmk 4.88. To reproduce the PDF with its timestamp of
29 December 2026 at 12:00 JST, run these commands in the directory
containing main.tex.

~~~sh
export TZ=Asia/Tokyo FORCE_SOURCE_DATE=1 SOURCE_DATE_EPOCH=1798513200
latexmk -g -pdf -interaction=nonstopmode -halt-on-error main.tex
~~~

## Palomar comparison

The [paper and proofs](https://github.com/ixixi/polynomial-eigenfunction-zeros/tree/b3eb4d61f860e95f15644ed57adb81c2643c45ea)
correspond to [the archived preprint](https://doi.org/10.5281/zenodo.25762703).
This revision adds [seven statements](PalomarZ/Challenge.lean) and
[their proofs](PalomarZ/Solution.lean). The comparison uses
[comparator.json](comparator.json). See [formalization.yaml](formalization.yaml)
for authorship, AI contributions, review, sources and the precise scope.

All seven names below are in the namespace `PalomarZ`.

| Declaration | Content of the comparison |
| --- | --- |
| `sharp_family` | Theorem 6.1. For positive $a,b,c,d$ and $D\ge1$, the ordered family with the prescribed simple zeros exists exactly when $T>0$. |
| `sharp_deformation` | Theorems 1.1, 1.2 and 6.1. For $m>-1$ and real $e,t$, the same criterion uses $T$ from the introduction. When it holds, the eigenvalues are positive and less than $d_D$. At each rank the monic degree-$D$ solution with the designated zeros is unique. |
| `spectral_edges` | Theorems 7.2 and 9.1. The smallest and largest eigenvalues divided by $D^3$ converge to $L_\rho$ and $\rho^2+4\rho+8$. |
| `joint_limit` | Theorem 10.1. The scaled eigenvalue and its zero probability measure converge together. The spectral quantile determines the cubic equation. Its solution among probability measures supported on $[-4,\infty)$ is unique, atomless and has masses $\theta$ and $1-\theta$ on $(-4,0)$ and $(0,\infty)$. |
| `unique_level` | Theorem 14.1. For each $\alpha>0$, real $\kappa$ and nonnegative integer $j$, the normalized decaying solution and energy are unique. The energy increases strictly with the positive zero count. |
| `fixed_rank` | Theorem 14.1. At the critical scaling, the energy and the normalized profile converge. The limit function has only real, simple zeros and negative zeros of arbitrarily large magnitude. |
| `quartic_oscillator` | Corollary 15.1. For $e=0,1$ and $\alpha=e+1/2$, the function $q^e U(q^2)$ has parity $(-1)^e$, is square integrable on the real line and satisfies the quartic equation above. |

For the two distribution results we take $D\to\infty$, $m>-1$,
$e\in\lbrace 0,1\rbrace$, $T>0$, $t/D^2\to0$ and $m/D\to\rho$.
The joint limit allows $j/D\to\theta$ including both endpoints.
The distribution function in `cdf` uses normalized area on the rectangle
of row positions and angles. In `atRank` the coordinate for the zero
measure is $X-4$ and each root has weight $1/D$.

For `fixed_rank`, the input is a sequence of eigenpairs selected by the
finite root counts, with the parameters in **Resolving individual levels**.
One may start the sequence on any admissible tail. The finite criterion
ensures existence there. The result holds for every such sequence.

The comparison omits the root sum identities, explicit density and gap
formulas, interlacing, the Laguerre–Pólya assertion and individual root
tracking. None of the seven statements requires any of the conditional
literature inputs described above.

After the project build, check the two modules separately.

~~~sh
lake build PalomarZ.Challenge
lake build PalomarZ.Solution
~~~

The seven deliberate proof holes belong only to the Challenge. The Solution
uses the original proof modules independently. The permitted axioms are
`propext`, `Quot.sound` and `Classical.choice`.

## Licensing

The author's code is licensed under the [Apache License 2.0](LICENSE).
The [paper and its LaTeX source](https://doi.org/10.5281/zenodo.25762703)
remain under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
Third-party dependencies retain their own licences.
