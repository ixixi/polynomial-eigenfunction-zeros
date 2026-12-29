# Zero Distributions and a Quartic Oscillator at the Spectral Edge of a Third-Order Differential Operator

YURI ODAGIRI

For each integer D ≥ 1, a third-order differential operator preserves
the polynomials of degree at most D. In increasing spectral order,
starting at zero, eigenpolynomial j has j simple zeros in (0,4)
and D−j in (4,∞). We prove a sharp condition for this pattern in a
five-parameter family.

For the operator in equation (1), take D ≥ 1, m > −1 and
T = t + e(12D+4m+10) + 2(3D+m+1) > 0. When e belongs to {0,1},
t = o(D²), m/D → ρ and j/D → θ, eigenvalue j divided by D³ tends
to a spectral quantile. The same quantile gives the density and
support of the limiting zero distribution of eigenpolynomial j.
The eigenvalue weights are 1/(D+1). Each zero of one eigenpolynomial
has weight 1/D.

At m = 6D + κ_D D^(1/3) with κ_D → κ, a different limit resolves
each fixed j. With α > 0, e = α−1/2 and t = 4e(e−1), centering the
eigenvalues at 4D³−12αD² and scaling by D^(5/3) gives levels selected
by regularity, decay and the positive zero count. The normalized
eigenpolynomials converge after an exponential factor and a change
of variable. At α = 1/2 and 3/2 we recover the even and odd solutions
of the same quartic oscillator equation.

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
dependencies for the named declarations. The project uses only the
standard axioms of propositional extensionality, classical choice
and quotient soundness. The Lean source archive contains this guide,
the project sources, the check file and the exact dependency settings.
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

The proofs of failure of preservation, root separation, spectral limits
and trace limits are unconditional under the stated parameter hypotheses.
The separate reductions called `from_common_sign`,
`multiplier_mesh_from_citations`, `from_varying_recurrence` and `from_finite_band` take
the corresponding general literature results as explicit inputs. They
verify all applications to the specific polynomials and matrices here.

The remaining results are in **PolynomialEigenfunctionZeros.Quartic**.

| Result | Principal declarations |
| --- | --- |
| Theorem 14.1, fixed rank | [critical_limit](PolynomialEigenfunctionZeros/QuarticConvergence.lean), [Level.unique, Level.ordered](PolynomialEigenfunctionZeros/QuarticLevel.lean), [existence, Level.classify](PolynomialEigenfunctionZeros/QuarticExistence.lean), [Level.laguerre_polya](PolynomialEigenfunctionZeros/QuarticLP.lean) |
| Corollary 14.2, interlacing | [complementary_same_rank, complementary_next_rank](PolynomialEigenfunctionZeros/QuarticParity.lean) |
| Section 15, radial and quartic equations | [State.origin_flux, State.gauge_equation, gap_limit](PolynomialEigenfunctionZeros/QuarticGauge.lean), [radial_equation, sector_equation, sector_limit](PolynomialEigenfunctionZeros/QuarticRadial.lean), [Level.sector_square_integrable](PolynomialEigenfunctionZeros/QuarticL2.lean) |
| Corollary 15.2, ordered zeros | [critical_tracking, Tracks.limit](PolynomialEigenfunctionZeros/QuarticTracking.lean), [Window.track](PolynomialEigenfunctionZeros/QuarticWindows.lean) |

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
