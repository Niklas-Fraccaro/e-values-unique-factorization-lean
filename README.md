# Factorization of Siegel E-values

Lean 4 development for *Unique Factorization and Ramification in Rings of Siegel E-Values*. The project uses the same strict and broad value rings as the existing unit classification.

## Verified parts

- [Values](EValuesFactorization/Values.lean) defines the exponential coefficient algebra, its fraction field, and the strict and broad localizations. [Exponential independence](EValuesFactorization/ExponentialIndependence.lean) identifies the coefficient algebra with the additive group algebra using the injective WideE fiber evaluation.
- [Content](EValuesFactorization/Content.lean) proves the multiplicative equivalence in equation (5), including existence of primitive representatives and equality of their associate classes. [Main](EValuesFactorization/Main.lean) specializes the result to the actual value rings under the content, scalar intersection and localized-unit hypotheses.
- [Coefficients](EValuesFactorization/Coefficients.lean) proves the coefficient test, the scalar intersection from a tensor decomposition, and the Gauss identity on a factorial stage whose primes remain prime. [Lattice transitions](EValuesFactorization/LatticeFlat.lean) proves freeness, faithful flatness, and stability of gcds for the exponential lattice inclusions. Every finite family in the full coefficient ring has a gcd.
- [Scalar primes](EValuesFactorization/ScalarPrime.lean) proves factoriality of the finite exponent lattice algebras. [Units](EValuesFactorization/Units.lean) identifies the units in the coefficient algebra and proves every irreducible in it is prime. [Nonfactoriality](EValuesFactorization/NonFactorial.lean) proves the strictly descending divisor sequence from the refinements of (e-1) in both value rings.
- [Ritt](EValuesFactorization/Ritt.lean) characterizes simple factors by the direction of their exponent support. It proves that these directions add under multiplication and that simple factors on distinct lines have only unit common divisors. [Ritt uniqueness](EValuesFactorization/RittUnique.lean) proves that any two mixed decompositions of a scalar class coincide. [Ritt existence](EValuesFactorization/RittExistence.lean) derives existence from a bound on factorization lengths. [Lattice refinements](EValuesFactorization/RittRefinement.lean) reduces this bound to the positive integer refinements of a finite lattice.
- [Mixed factorization](EValuesFactorization/Mixed.lean) transfers Ritt's normal form and a localized prime factorization to a unique mixed factorization in each value ring. [Tensor stages](EValuesFactorization/TensorStages.lean) proves the prime-persistence step of Lemma 10 from geometric integrality. [Geometric integrality](EValuesFactorization/GeometricIntegrality.lean) proves that the tensor product of two domains over an algebraically closed field is a domain. [Tensor content](EValuesFactorization/TensorContent.lean) uses this to derive the multiplicative scalar content of Proposition 11 from the tensor decomposition.
- [Cover lifts](EValuesFactorization/CoverLift.lean) proves the period correction of Proposition 8 for a given lift on compatible covers. It constructs the compatible cyclic action and identifies the kernel of the associated map of semidirect products. [Kummer covers](EValuesFactorization/KummerCover.lean) constructs the multiplier lift for the finite étale pullback. [Differential covers](EValuesFactorization/DifferentialCover.lean) extends the derivation uniquely and proves differential simplicity and preservation of constants under the integral extension.
- [Ramification](EValuesFactorization/Ramification.lean) includes the stable-uniformizer and height-one prime union arguments, normalizations from normal tensor models, and the finite inverse system argument.

## Proof plan

1. **Finish the exponential factorization.** Formalize Ritt's theorem with rational lines as support labels. The existence proof needs the bound on factors of an irreducible under fractional powers outside the one-variable case. [Normal form](https://doi.org/10.1090/S0002-9939-97-03919-1) · [Fractional-power factor bound](https://doi.org/10.4064/aa-70-3-287-293)
2. **Construct the B-algebra decomposition (1).** Reuse PV torsors and the broad arithmetic frames to get compatible embedded finite value algebras. Identify the character lattice and split the protorus. Prove the radius-preserving abelian lift in both arithmetic classes. Construct the finite étale torsor maps for the simply connected covers and realize them in later value algebras. [Broad arithmetic frames](https://github.com/Niklas-Fraccaro/wide-e-values-integral-closedness-lean/blob/efd14d869c5c3473662453894c4f93ded4da2f6f/WideEIntegralClosed/RetainedDenominators.lean)
3. **Discharge the remaining inputs of Theorem 2.** Use the Picard group calculation and scalar units of the simply connected finite products to prove these localized stages are factorial. Prime persistence and the union theorem give the localized UFD. Apply the tensor-decomposition version of the mixed-factorization theorem in [Main](EValuesFactorization/Main.lean).
4. **Prove Theorem 12.** Build the smooth factorial stages from (1). Construct the compatible normal tensor models and use finite-stage purity to obtain the inverse system of ramified pairs. The limit lemmas preserve height one and the ramification indices. For the étale classification, descend finite covers and exhaust the exponential character lattice by its divided lattices. Use the Bruhat coordinates for the rational function field, and the divisor direct limit and Kummer theory for the abelianization.

The full statements of Theorems 2 and 12 remain open in this project. The audit checks the declarations listed in [Audit](EValuesFactorization/Audit.lean), including the results with explicit hypotheses.

## Reproducibility

Requires Git and elan. The toolchain is Lean 4.19.0. The [lockfile](lake-manifest.json) pins [WideE](https://github.com/Niklas-Fraccaro/wide-e-values-lean/tree/cfa133640c1100e3dae4fecf6d8aa3d132542285), Mathlib, and Hatsuwr's strict E-value library.

```sh
lake exe cache get
./build.sh build EValuesFactorization +EValuesFactorization.Audit
```

The audit permits `propext`, `Classical.choice`, and `Quot.sound`.
The native Lake command for an existing Windows checkout is
`lake build EValuesFactorization +EValuesFactorization.Audit`.
