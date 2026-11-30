# Factorization of Siegel E-values

Lean 4 development for *Unique Factorization and Ramification in Rings of Siegel E-Values*. The project uses the same strict and broad value rings as the existing unit classification.

## Verified parts

- [Values](EValuesFactorization/Values.lean) defines the exponential coefficient algebra, its fraction field, and the strict and broad localizations. The group-algebra identification takes exponential independence as a hypothesis.
- [Content](EValuesFactorization/Content.lean) proves the multiplicative equivalence in equation (5), including existence of primitive representatives and equality of their associate classes. [Main](EValuesFactorization/Main.lean) specializes the result to the actual value rings under the content, scalar intersection and localized-unit hypotheses.
- [Coefficients](EValuesFactorization/Coefficients.lean) proves the coefficient divisibility test and the scalar intersection with a basis containing 1. [Scalar stages](EValuesFactorization/ScalarStages.lean) proves stability of gcds under injective factorial transitions with going-down.
- [Factorization](EValuesFactorization/Factorization.lean) transfers primality of irreducibles through (5). [Stages](EValuesFactorization/Stages.lean) proves the factorial union argument of Lemma 10 with prime persistence as input.
- [Ramification](EValuesFactorization/Ramification.lean) formalizes parts of the DVR and finite inverse system arguments.

## Proof plan

1. **Complete §8.** Use Laurent coordinates for each finitely generated exponent lattice. The going-down lemma identifies the finite-stage gcds that compute the content, and geometric integrality of the complementary factors proves prime persistence and the Gauss identity. Establish the local units using the same stage description. For the exponential group algebra, use the linear-independence form of Lindemann–Weierstrass and Ritt's theorem. The [Lindemann–Weierstrass development](https://github.com/leanprover-community/mathlib4/pull/28013/files) uses a different Mathlib revision. A route on the current pin is to apply [the injective wide fiber evaluation](https://github.com/Niklas-Fraccaro/wide-e-values-lean/blob/cfa133640c1100e3dae4fecf6d8aa3d132542285/WideE/WideFiberInjectivity.lean) to the Laurent span of distinct exponential solutions. This requires functional linear independence over the Laurent ring and stability of the span under differentiation.
2. **Prove the structure theorem.** Start from the existing PV torsors, Kummer descent and the [broad arithmetic frames](https://github.com/Niklas-Fraccaro/wide-e-values-integral-closedness-lean/blob/efd14d869c5c3473662453894c4f93ded4da2f6f/WideEIntegralClosed/RetainedDenominators.lean). Construct compatible embedded finite value algebras, identify the torus factor, and prove the radius-preserving abelian lift. The resulting stages must realize the simply connected semisimple factors as actual value algebras. Use the strict and broad radius estimates in their respective arithmetic classes. Apply the Picard-group theorem and prime persistence to discharge the localized UFD hypothesis of Theorem 2.
3. **Prove Theorem 12.** Build the smooth factorial stages out of the structure theorem. Descend finite extensions and their normalizations to these stages. Preserve uniformizers and ramification indices through the transitions, and build the inverse system of ramified pairs used in purity. Descend finite étale covers and identify the horizontal ones using the torus and simply connected factors. Finish with the Bruhat coordinate argument, the divisor direct limit, and Kummer theory.

The full statements of Theorems 2 and 12 remain open in this project. The audit checks the declarations listed in [Audit](EValuesFactorization/Audit.lean), including the results with explicit hypotheses.

## Reproducibility

Requires Git and elan. The toolchain is Lean 4.19.0. The [lockfile](lake-manifest.json) pins [WideE](https://github.com/Niklas-Fraccaro/wide-e-values-lean/tree/cfa133640c1100e3dae4fecf6d8aa3d132542285), Mathlib, and Hatsuwr's strict E-value library.

```sh
lake exe cache get
./build.sh build EValuesFactorization +EValuesFactorization.Audit
```

The audit permits `propext`, `Classical.choice`, and `Quot.sound`.
