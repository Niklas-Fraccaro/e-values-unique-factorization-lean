# Factorization of Siegel E-values

Lean 4 development for *Unique Factorization and Ramification in Rings of Siegel E-Values*. The project uses the same strict and broad value rings as the existing unit classification.

## Verified parts

- [Values](EValuesFactorization/Values.lean) defines the exponential coefficient algebra, its fraction field, and the strict and broad localizations. The group-algebra identification takes exponential independence as a hypothesis.
- [Content](EValuesFactorization/Content.lean) proves the multiplicative equivalence in equation (5), including existence of primitive representatives and equality of their associate classes. [Main](EValuesFactorization/Main.lean) specializes the result to the actual value rings under the content, scalar intersection and localized-unit hypotheses.
- [Coefficients](EValuesFactorization/Coefficients.lean) proves the coefficient test, the scalar intersection from a tensor decomposition, and the Gauss identity on a factorial stage whose primes remain prime. [Scalar stages](EValuesFactorization/ScalarStages.lean) proves stability of gcds under injective factorial transitions with going-down.
- [Scalar primes](EValuesFactorization/ScalarPrime.lean) proves factoriality of each finite exponent lattice algebra and primality of irreducibles in the exponential algebra given exponential independence and the unit classification.
- [Mixed factorization](EValuesFactorization/Mixed.lean) transfers Ritt's normal form and a localized prime factorization to a unique mixed factorization in each value ring. [Tensor stages](EValuesFactorization/TensorStages.lean) proves the prime-persistence step of Lemma 10 from geometric integrality.
- [Ramification](EValuesFactorization/Ramification.lean) includes the stable-uniformizer and height-one prime union arguments, normalizations from normal tensor models, and the finite inverse system argument.

## Proof plan

1. **Identify the exponential group algebra.** Apply the injective wide fiber evaluation to the Laurent span of the exponential solutions. Distinct phases are independent by differential elimination, and the span is stable under the derivation. This route uses the pinned toolchain and the existing fiber theorem. [WideE fiber evaluation](https://github.com/Niklas-Fraccaro/wide-e-values-lean/blob/cfa133640c1100e3dae4fecf6d8aa3d132542285/WideE/WideFiberInjectivity.lean) · [Separate Mathlib development](https://github.com/leanprover-community/mathlib4/pull/28013/files)
2. **Finish the exponential factorization and content.** Formalize Ritt's theorem with rational lines as support labels. For the content, prove freeness of the lattice inclusions using coset representatives. Apply flat going-down to identify the gcds on a common finite stage. Combine the stage Gauss identity with geometric integrality of the complementary factors. [Everest–van der Poorten, Theorem 1](https://doi.org/10.1090/S0002-9939-97-03919-1)
3. **Construct the B-algebra decomposition (1).** Reuse PV torsors and the broad arithmetic frames to get compatible embedded finite value algebras. Identify the character lattice and split the protorus. Prove the radius-preserving abelian lift in both arithmetic classes, then realize the simply connected semisimple factors in later value algebras. [Broad arithmetic frames](https://github.com/Niklas-Fraccaro/wide-e-values-integral-closedness-lean/blob/efd14d869c5c3473662453894c4f93ded4da2f6f/WideEIntegralClosed/RetainedDenominators.lean)
4. **Discharge the remaining inputs of Theorem 2.** Use the Picard group calculation and scalar units of the simply connected finite products to prove these localized stages are factorial. Prime persistence and the union theorem give the localized UFD. The tensor decomposition supplies the scalar intersection and the coefficient basis. Apply the mixed-factorization theorem in [Main](EValuesFactorization/Main.lean).
5. **Prove Theorem 12.** Build the smooth factorial stages from (1). Construct the compatible normal tensor models and use finite-stage purity to obtain the inverse system of ramified pairs. The limit lemmas preserve height one and the ramification indices. For the étale classification, descend finite covers and exhaust the exponential character lattice by its divided lattices. Use the Bruhat coordinates for the rational function field, and the divisor direct limit and Kummer theory for the abelianization.

The full statements of Theorems 2 and 12 remain open in this project. The audit checks the declarations listed in [Audit](EValuesFactorization/Audit.lean), including the results with explicit hypotheses.

## Reproducibility

Requires Git and elan. The toolchain is Lean 4.19.0. The [lockfile](lake-manifest.json) pins [WideE](https://github.com/Niklas-Fraccaro/wide-e-values-lean/tree/cfa133640c1100e3dae4fecf6d8aa3d132542285), Mathlib, and Hatsuwr's strict E-value library.

```sh
lake exe cache get
./build.sh build EValuesFactorization +EValuesFactorization.Audit
```

The audit permits `propext`, `Classical.choice`, and `Quot.sound`.
