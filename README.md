# Factorization and ramification of Siegel E-values

Lean 4 development for *Unique Factorization and Ramification in Rings of
Siegel E-Values*. It uses the strict and broad value rings from the earlier
unit formalizations.

## Proof status

The full statements of Theorems 2, 9 and 12 are open. [Audit](EValuesFactorization/Audit.lean)
lists the checked declarations and verifies their axiom dependencies. Lean
checks each theorem with the hypotheses in its declaration.

| Paper result | Verified in Lean |
| --- | --- |
| Exponential coefficient ring | [Group-algebra identification](EValuesFactorization/ExponentialIndependence.lean), [Ritt factorization](EValuesFactorization/RittLaurent.lean), and [squarefreeness of $e-1$](EValuesFactorization/ExponentialSquarefree.lean). |
| Theorem 2 | Ordinary [strict](EValuesFactorization/StrictValueEvaluation.lean) and [broad](EValuesFactorization/ValueEvaluation.lean) specialization. [Factorization](EValuesFactorization/ValueTensorFactorization.lean) for both actual rings given their tensor decomposition and factorial scalar localization. [Nonfactoriality argument](EValuesFactorization/NonFactorial.lean) from the descending exponential divisors. |
| Theorem 9 | [Cofinal numerical PV stages](EValuesFactorization/WidePVValueAlgebra.lean), [common-degree marked chart transitions](EValuesFactorization/PVCommonDegreeMarkedFiber.lean), and [generation of the actual coefficient algebra by characters](EValuesFactorization/WidePVPhaseTower.lean). [Tame analytic and formal sections](EValuesFactorization/TameTorsorTaylorSection.lean) and [Fourier coefficient recovery](EValuesFactorization/FourierCoefficientRecovery.lean) for the finite abelian cover step. |
| Theorem 12 | [Horizontal height-one primes](EValuesFactorization/HorizontalPrimes.lean), [normalization and ramification in directed systems](EValuesFactorization/Ramification.lean), and [finite étale descent](EValuesFactorization/EtaleStageDescent.lean). [Split divisor transitions](EValuesFactorization/DivisorStageTransitions.lean) under the squarefree and disjoint support hypotheses. [Kummer quotients](EValuesFactorization/FractionPowerQuotients.lean) for rational function fields over algebraically closed fields. |
| Lemma 16 | The value of the strict logarithmic integral at one is [transcendental over the fraction field of the exponential coefficient algebra](EValuesFactorization/LogIntegralValues.lean). |

The main remaining inputs are the compatible numerical charts, the simply
connected covers for the actual stages and their factoriality, and the geometric
purity and finite étale classification used in Theorem 12.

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
[Conjugate intersections](EValuesFactorization/ValueFractionConjugates.lean)
follow from the Laurent coordinate description and the scalar intersection.
[Generic Taylor solutions](EValuesFactorization/GenericODESolution.lean) transport
an ordinary analytic solution to a completed Gauss field at each strict inner radius.
[Radius extraction](EValuesFactorization/TateLaurentRadiusExtraction.lean)
recovers ordinary convergence from the normalized tame-cover branch.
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
