# Factorization of Siegel E-values

Lean 4 development for *Unique Factorization and Ramification in Rings of Siegel E-Values*. The project uses the same strict and broad value rings as the existing unit classification.

## Verified parts

- [Values](EValuesFactorization/Values.lean) defines the exponential coefficient algebra, its fraction field, and both localizations. [Exponential independence](EValuesFactorization/ExponentialIndependence.lean) identifies the coefficient algebra with the additive group algebra. [Wide evaluation](EValuesFactorization/ValueEvaluation.lean) and [strict evaluation](EValuesFactorization/StrictValueEvaluation.lean) prove equation (2) for the actual rings.
- [Content](EValuesFactorization/Content.lean) proves the multiplicative equivalence in equation (5), including existence of primitive representatives and equality of their associate classes. [Main](EValuesFactorization/Main.lean) specializes the result to the actual value rings under the content, scalar intersection and localized-unit hypotheses.
- [Coefficients](EValuesFactorization/Coefficients.lean) proves the coefficient test, the scalar intersection from a tensor decomposition, and the Gauss identity on a factorial stage whose primes remain prime. [Lattice transitions](EValuesFactorization/LatticeFlat.lean) proves freeness, faithful flatness, and stability of gcds for the exponential lattice inclusions. Every finite family in the full coefficient ring has a gcd.
- [Scalar primes](EValuesFactorization/ScalarPrime.lean) proves factoriality of the finite exponent lattice algebras. [Units](EValuesFactorization/Units.lean) identifies the units in the coefficient algebra and proves every irreducible in it is prime. [Nonfactoriality](EValuesFactorization/NonFactorial.lean) proves the strictly descending divisor sequence from the refinements of (e-1) in both value rings.
- [Ritt factorization](EValuesFactorization/RittLaurent.lean) proves existence and uniqueness of the mixed factorization in the actual exponential coefficient ring. The [Laurent bound](EValuesFactorization/FractionalBound.lean) uses root-of-unity character orbits and support widths to bound lengths uniformly under power substitution. [Normal form](https://doi.org/10.1090/S0002-9939-97-03919-1) · [Classical fractional-power bound](https://doi.org/10.4064/aa-70-3-287-293)
- [Mixed factorization](EValuesFactorization/Mixed.lean) transfers Ritt's normal form and a localized prime factorization to a unique mixed factorization in each value ring. [Tensor stages](EValuesFactorization/TensorStages.lean) proves the prime-persistence step of Lemma 10 from geometric integrality. [Geometric integrality](EValuesFactorization/GeometricIntegrality.lean) proves that the tensor product of two domains over an algebraically closed field is a domain. [Tensor content](EValuesFactorization/TensorContent.lean) uses this to derive the multiplicative scalar content of Proposition 11 from the tensor decomposition.
- [Cover lifts](EValuesFactorization/CoverLift.lean) proves the period correction of Proposition 8 for a given lift on compatible covers. It constructs the compatible cyclic action and identifies the kernel of the associated map of semidirect products. [Kummer covers](EValuesFactorization/KummerCover.lean) constructs the multiplier lift for the finite étale pullback. [Differential covers](EValuesFactorization/DifferentialCover.lean) extends the derivation uniquely and proves differential simplicity and preservation of constants under the integral extension.
- [Cover realization](EValuesFactorization/CoverRealization.lean) constructs a generating differential matrix on the affine torsor. [Cover points](EValuesFactorization/CoverPoint.lean) lifts the lower differential point to an algebraic closure. [Cover stages](EValuesFactorization/CoverStage.lean) proves the group maps and the surjectivity from the relative kernel under the stated group hypotheses.
- [Character splitting](EValuesFactorization/CharacterSplitting.lean) proves the splitting for a given inclusion of the divisible character group. [Directed tensor decompositions](EValuesFactorization/TensorDecompositionUnion.lean) glues compatible finite charts over the coefficient algebra.
- [Stage fibers](EValuesFactorization/ValueStageFiber.lean) embeds the fiber of a differential Laurent stage into the wide value ring. [Compatible points](EValuesFactorization/CompatiblePoints.lean) and [Hopf point towers](EValuesFactorization/HopfPointTower.lean) construct compatible trivializations for the given faithfully flat or equivariant stages.
- [Tensor localization](EValuesFactorization/TensorLocalization.lean) identifies the scalar localization with the fraction-field tensor product. [Tensor factoriality](EValuesFactorization/TensorFactorialUnion.lean) proves factoriality of its directed union from factoriality and tensor splittings of its stages. [Localized units](EValuesFactorization/LocalizedUnits.lean) proves that the localized units are scalars once the content and scalar intersection are available.
- [Big-cell factoriality](EValuesFactorization/GeometricStageFactorial.lean) derives factoriality from prime boundary equations and a factorial big cell. [Lattice smoothness](EValuesFactorization/LatticeSmooth.lean) proves finite type and smoothness for the exponential lattice transitions and the cofinal divided-lattice step.
- [Value factorization](EValuesFactorization/ValueTensorFactorization.lean) proves all factorization assertions of Theorem 2 for each actual value ring given its tensor decomposition and factorial scalar localization.
- [Tame unit roots](EValuesFactorization/TameUnitRoots.lean) constructs principal-unit roots within the same complete ultrametric ring for exponents prime to the residue characteristic. [Kummer deck transformations](EValuesFactorization/KummerDeck.lean) chooses compatible generators under refinement.
- [Ramification](EValuesFactorization/Ramification.lean) includes the stable-uniformizer and height-one prime union arguments, normalizations from normal tensor models, and the finite inverse system argument. [Horizontal primes](EValuesFactorization/HorizontalPrimes.lean) matches the height-one primes and their local rings before and after scalar localization.

## Proof plan

1. **Construct the B-algebra decomposition (1).** Reuse PV torsors and the broad arithmetic frames to get compatible embedded finite value algebras. Identify the actual character inclusion and compatible tori. Prove the radius-preserving abelian lift in both arithmetic classes. Construct the simply connected equivariant torsors and realize them in later value algebras. [Broad arithmetic frames](https://github.com/Niklas-Fraccaro/wide-e-values-integral-closedness-lean/blob/efd14d869c5c3473662453894c4f93ded4da2f6f/WideEIntegralClosed/RetainedDenominators.lean)
2. **Prove factoriality of the localized stages.** Establish factoriality for the simply connected finite products over the scalar fraction field. Apply the tensor union theorem and the factorization results for the actual value rings.
3. **Prove Theorem 12.** Build the smooth factorial stages from (1). Construct the compatible normal tensor models and use finite-stage purity to obtain the inverse system of ramified pairs. The limit lemmas preserve height one and the ramification indices. For the étale classification, descend finite covers and exhaust the exponential character lattice by its divided lattices. Use the Bruhat coordinates for the rational function field, and the divisor direct limit and Kummer theory for the abelianization.

The full statements of Theorems 2, 9 and 12 remain open in this project. The audit checks the declarations listed in [Audit](EValuesFactorization/Audit.lean), including the results with explicit hypotheses.

## Reproducibility

Requires Git and elan. The toolchain is Lean 4.19.0. The [lockfile](lake-manifest.json) pins [WideE](https://github.com/Niklas-Fraccaro/wide-e-values-lean/tree/cfa133640c1100e3dae4fecf6d8aa3d132542285), Mathlib, and Hatsuwr's strict E-value library.

```sh
lake exe cache get
./build.sh build EValuesFactorization +EValuesFactorization.Audit
```

The audit permits `propext`, `Classical.choice`, and `Quot.sound`.
The native Lake command for an existing Windows checkout is
`lake build EValuesFactorization +EValuesFactorization.Audit`.
