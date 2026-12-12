# Factorization and ramification of Siegel E-values

This Lean library formalizes factorization, structure, and ramification results
for the strict and broad rings of Siegel E-values.

## Main results

- **Theorem 2.** Mixed factorization in the [strict and broad value rings](EValuesFactorization/ActualValueFactorization.lean).
- **Theorem 9.** The [structure of both value rings](EValuesFactorization/ActualValueRingStructure.lean) over the exponential coefficient algebra.
- **Theorem 12(iii).** Over every localization of either value ring at nonzero denominators, the normalization in a finite extension is finite and finitely presented. It is étale exactly when every ramification index in height one is one. See [`HasActualValueStageTower.localized_normalization_etale_iff_indices_one`](EValuesFactorization/ActualValueEtaleCriterion.lean).

## Reproducibility

Requires Git and elan. The project pins Lean 4.19.0, Mathlib, and the
strict and broad E-value libraries in [`lake-manifest.json`](lake-manifest.json).

```sh
git clone https://github.com/Niklas-Fraccaro/e-values-unique-factorization-lean.git
cd e-values-unique-factorization-lean
lake exe cache get
./build.sh build EValuesFactorization +EValuesFactorization.Audit
```

The final command builds the library and checks that the [audited declarations](EValuesFactorization/Audit.lean)
depend only on `propext`, `Classical.choice`, and `Quot.sound`.

## Verification

[![Lean verification](https://github.com/Niklas-Fraccaro/e-values-unique-factorization-lean/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/Niklas-Fraccaro/e-values-unique-factorization-lean/actions/workflows/lean.yml)

The workflow builds the library and runs the axiom audit from a fresh Linux
checkout using the Mathlib cache.
