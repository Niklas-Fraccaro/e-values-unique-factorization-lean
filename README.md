# Factorization and ramification of Siegel E-values

Lean 4 development for *Unique Factorization and Ramification in Rings of
Siegel E-Values*. It uses the strict and broad value rings from the earlier
unit formalizations.

## Proof status

[Audit](EValuesFactorization/Audit.lean)
lists the checked declarations and verifies their axiom dependencies. Lean
checks each theorem with the hypotheses in its declaration.

| Paper result | Verified in Lean |
| --- | --- |
| Exponential coefficient ring | [Group-algebra identification](EValuesFactorization/ExponentialIndependence.lean), [Ritt factorization](EValuesFactorization/RittLaurent.lean), and [squarefreeness of $e-1$](EValuesFactorization/ExponentialSquarefree.lean). |
| Theorem 2 | Ordinary [strict](EValuesFactorization/StrictValueEvaluation.lean) and [broad](EValuesFactorization/ValueEvaluation.lean) specialization. The [localized units](EValuesFactorization/ValueFactorizationFromLocalization.lean) are the nonzero scalars in both classes. Mixed factorization and primality follow from factoriality of the scalar localizations. The [finite transition criterion](EValuesFactorization/TensorStageTransitionFactorial.lean) reduces this to factorial product stages and integral tensor complements at finite transitions. [Nonfactoriality argument](EValuesFactorization/NonFactorial.lean) from the descending exponential divisors. |
| Propositions 3 and 5 | The strict and broad Frobenius stages give cofinal Hopf towers with compatible marked charts. The normalized character sections give the tensor splitting of both value rings over the exponential coefficient algebra and its compatibility with every stage. [Frobenius towers](EValuesFactorization/ActualFrobeniusHopfTower.lean), [character sections](EValuesFactorization/NumericalCharacterNormalizedSection.lean), [stage tensor splittings](EValuesFactorization/WidePVCharacterTensor.lean) |
| Lemma 6 | The strict and broad radius bounds realize the Laurent prefactor and its inverse from the normalized formal gauges. For a ranked Fourier frame with positive local radii, arithmetic realization gives the corresponding bound for the common radius. [Arithmetic of Laurent normal forms](EValuesFactorization/ArithmeticLaurentNormalForms.lean) |
| Theorem 9 | The actual strict and broad value rings decompose over the exponential coefficient algebra into polynomial coordinates and the finite-support tensor product of simply connected almost simple coordinate rings. At a solvable stage the marked variables generate the embedded stage, and the remaining coordinates give the tensor decomposition over that stage. [Structure theorem](EValuesFactorization/ActualValueRingStructure.lean) |
| Proposition 11 | [Multiplicative scalar content and the intersection with the scalar fraction field](EValuesFactorization/ActualValueContent.lean) on both value rings with their original embeddings. |
| Theorem 12 | [Exhaustive embedded coordinate towers](EValuesFactorization/ActualValueStageTower.lean) and [their finite-denominator localizations](EValuesFactorization/ActualValueLocalizedStages.lean) for both value rings. [Horizontal height-one primes](EValuesFactorization/HorizontalPrimes.lean), [normalization and ramification in directed systems](EValuesFactorization/Ramification.lean), and [finite étale descent](EValuesFactorization/EtaleStageDescent.lean). [Divisor transitions](EValuesFactorization/SplitTensorDivisorTransitions.lean) for split factorial Laurent and geometric stages. [Kummer quotients](EValuesFactorization/FractionPowerQuotients.lean) for rational function fields over algebraically closed fields. |
| Proposition 14 | [Finite and finitely presented normalization](EValuesFactorization/ActualValueNormalization.lean) for every nonzero-denominator localization of either value ring in any finite field extension. A finite stage gives the normalization by base change. [The local rings above height-one primes are DVRs, and their normalized indices detect unramifiedness](EValuesFactorization/ActualValueRamification.lean). [The étale criterion for the original value rings](EValuesFactorization/ActualUnlocalizedPurity.lean) follows from the purity of their finite stages. |
| Proposition 15 | Finite étale algebras split over both original value rings. Scalar extension to each of their scalar localizations is fully faithful and essentially surjective on finite étale algebras. [Splitting over the value rings](EValuesFactorization/ActualValueEtaleSplitting.lean), [scalar equivalence](EValuesFactorization/ActualScalarEtaleEquivalence.lean) |
| Lemma 16 | The value of the strict logarithmic integral at one is [transcendental over the fraction field of the exponential coefficient algebra](EValuesFactorization/LogIntegralValues.lean). |

The height-one criterion for arbitrary nonzero-denominator localizations still
uses purity on the smooth localized finite stages.
[Localized criterion](EValuesFactorization/ActualValueEtaleCriterion.lean).
[Implementation plan and feasibility checks](docs/Lean-Restimplementierungsplan.md).

The embedded coordinate stages are [smooth and factorial](EValuesFactorization/ActualValueStageGeometry.lean).
Their localized models have discrete valuation rings at height-one primes.
[Split stage exhaustions](EValuesFactorization/SplitStageHeightOnePrimes.lean)
preserve the normalized valuations under height-one prime lifts.
[Both actual value rings](EValuesFactorization/ActualValueDVR.lean) satisfy the
height-one intersection formula, and their localizations have discrete
valuation rings at height-one primes.
Finite separable extensions of the localized value fields descend to
[primitive models over embedded stage fraction fields](EValuesFactorization/ActualValueNormalizationStages.lean).
The quadratic example has [degree two and is horizontally unramified](EValuesFactorization/ActualValueQuadraticExample.lean).
The chosen vertical valuation has a [unique prolongation with index two](EValuesFactorization/ActualQuadraticProlongation.lean).
Closed normal inertia at all height-one primes has fixed field equal to the
original value field. [Fixed-field criterion](EValuesFactorization/ActualUnlocalizedPurity.lean).
Its images in finite Galois subextensions compute the intersections with the
fixed field. [Inertia quotients](EValuesFactorization/ValuationInertiaQuotients.lean).
All field automorphisms of either value field preserve the
[embedded exponential ring and scalar fraction field](EValuesFactorization/IntrinsicValueScalars.lean).

[Compatible detecting tori](EValuesFactorization/DetectingTorusTower.lean) in the
original affine groups preserve full character restriction along the tower.
[The global Hopf splitting criterion](EValuesFactorization/GlobalCharacterSplit.lean)
gives the tensor decomposition from compatible character retractions.
[Polynomial coordinate unions](EValuesFactorization/PolynomialCoordinateUnion.lean)
retain the variables of a chosen linear-coordinate stage.
[Unitriangular logarithms](EValuesFactorization/UnitriangularPolynomialCoordinates.lean)
identify the actual coordinate rings with polynomial rings. [Section lifting](EValuesFactorization/CompatibleKernelSections.lean)
gives compatible product charts when the quotient maps are surjective on the unitriangular kernels.
The [divisor limit](EValuesFactorization/FractionDivisorLimit.lean) assembles the
stage divisor groups and [the ambient Kummer quotients](EValuesFactorization/FreeQuotientKummer.lean)
compute reduction on a fixed free basis.
[Kummer pairing](EValuesFactorization/MaximalAbelianRadicalClosure.lean) computes
the profinite maximal abelian group from a free basis of the fraction-unit quotient.
The [Laurent coordinates and conjugate intersections](EValuesFactorization/ActualValueConjugates.lean)
are established for both actual value rings. In each case a scalar-field
automorphism moves the embedded value ring.
[Generic Taylor solutions](EValuesFactorization/GenericODESolution.lean) transport
an ordinary analytic solution to a completed Gauss field at each strict inner radius.
[Normalization at the Gauss point](EValuesFactorization/GenericFundamentalRadius.lean)
transfers that radius bound to the normalized matrix for the same polynomial clearing.
[The upper radius estimate for regular-singular reductions](EValuesFactorization/LaurentRegularSingularRadius.lean)
uses the clearing degrees and inner-disk solubility for split p-integral residues.
The [Fourier block comparison](EValuesFactorization/FourierBlockResidue.lean)
checks this residue condition at primes away from the exponent denominators.
[Inverse Euler solutions](EValuesFactorization/TateDiskEulerUnit.lean) converge
at least up to the common ordinary radius of the solution and the connection coefficient.
[Radius extraction](EValuesFactorization/TateLaurentRadiusExtraction.lean)
recovers ordinary convergence from the normalized tame-cover branch.
[Frobenius averaging](EValuesFactorization/ChristolJordanProjection.lean)
gives the coefficient projection for a small scalar residue with nilpotent part.
[Meromorphic Frobenius descent](EValuesFactorization/ChristolGaugeDescent.lean)
gives a descended Euler connection in the split small-spectrum soluble case,
with a common analytic denominator nonzero at the center. The ordinary radius
of each downsampled solution entry is the cover degree power of its gauged radius.
[Analytic Frobenius descent](EValuesFactorization/ChristolAnalyticDescent.lean)
uses an invariant row basis to construct a gauge invertible on the entire disk.
Above the factorial radius, a split small-spectrum residue gives an analytic
descended connection and raises both capped radii to the cover degree.
See the [ordinary and generic radius identities](EValuesFactorization/ChristolGaussFrobenius.lean).
[Visible generic slopes](EValuesFactorization/RationalCyclicVector.lean) bound
the denominators of the affine slopes for rational systems by the rank.
The [Tate companion calculation](EValuesFactorization/VisibleTateCompanionRadius.lean)
gives the same bound for companion coefficients in the fraction field of the unit disk.
The [Laurent radius comparison](EValuesFactorization/LaurentClearedRadiusComparison.lean)
bounds the centered logarithmic defect of the original Laurent Frobenius
matrix and its inverse by the cube of the rank times the unit Gauss defect.
For a number-field equation with split rational residues, both directions
hold outside a finite set of places with the original Laurent coefficients
embedded in the completions. [Finite-place comparison](EValuesFactorization/NumberFieldLaurentRadiusComparison.lean)
[Laplace coefficient recovery](EValuesFactorization/LaplaceCoefficientArithmetic.lean)
gives the strict and broad arithmetic bounds after inverse Pochhammer mixing
from the corresponding transformed coefficient bounds.
[Finite abelian Hopf algebras](EValuesFactorization/FiniteAbelianHopfModel.lean)
split into cyclic factors and admit sections after a tame power cover.

The coefficient factorization follows the classical [Ritt normal form](https://doi.org/10.1090/S0002-9939-97-03919-1)
and [fractional-power bound](https://doi.org/10.4064/aa-70-3-287-293).

## Reproducibility

Requires Git and elan. The [lockfile](lake-manifest.json) pins Lean's libraries.
The toolchain is Lean 4.19.0. [WideE](https://github.com/Niklas-Fraccaro/wide-e-values-lean/tree/cfa133640c1100e3dae4fecf6d8aa3d132542285)
· [Integral closedness](https://github.com/Niklas-Fraccaro/wide-e-values-integral-closedness-lean/tree/efd14d869c5c3473662453894c4f93ded4da2f6f)
· [Strict E-units](https://github.com/Hatsuwr/strict-e-unit-classification/tree/340c7435608e0f1aa1d9b08a0100721a4fd23005)

```sh
lake exe cache get
./build.sh build EValuesFactorization +EValuesFactorization.Audit
```

On Windows, use `lake build EValuesFactorization +EValuesFactorization.Audit`.
The audit permits `propext`, `Classical.choice`, and `Quot.sound`.
