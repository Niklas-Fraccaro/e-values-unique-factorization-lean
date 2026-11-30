import EValuesFactorization
import Lean.Util.CollectAxioms

/-! Kernel dependency checks for the formalized proof endpoints. -/

open Lean Elab Command EValuesFactorization

run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let endpoints := #[
    ``exponentialAlgebra_eq_adjoin,
    ``exponentialEquiv,
    ``algebraicExponentialGroupAlgebraEquiv,
    ``exponentialToStrict_injective,
    ``exponentialToWide_injective,
    ``exists_fg_exponentialSubgroupAlgebra,
    ``exponentialSubgroup_exists_integer_exponent_model,
    ``laurentLattice_isLocalization,
    ``uniqueFactorizationMonoid_of_isLocalization,
    ``exponentialSubgroup_factorial,
    ``exponentialSubgroupExtension_free,
    ``exponentialSubgroupExtension_faithfullyFlat,
    ``exponentialSubgroup_gcd_map_associated,
    ``dvd_exponentialSubgroup_gcd_iff,
    ``exists_exponential_finset_gcd,
    ``prime_of_irreducible_exponential,
    ``prime_of_irreducible_in_exponentialAlgebra,
    ``supportDirection_single_mul,
    ``supportDirection_mul,
    ``isSimpleOnLine_span_iff,
    ``IsSimpleOnLine.mul,
    ``IsSimpleOnLine.of_dvd,
    ``IsSimpleOnLine.isUnit_common_dvd_of_ne,
    ``IsSimpleOnLine.not_dvd_of_irreducible,
    ``SimpleClassOnLine.line_unique,
    ``SimpleClassOnLine.dvd_component,
    ``ritt_mixedFactorization_unique,
    ``ritt_existsUnique_mixedFactorization,
    ``IsSimpleOnLine.not_irreducible,
    ``strict_not_uniqueFactorizationMonoid,
    ``wide_not_uniqueFactorizationMonoid,
    ``scalar_dvd_iff_dvd_coefficientGcd,
    ``coefficientGcd_mul_of_prime_image,
    ``scalarIntersection_of_tensorDecomposition,
    ``exponentialTensorContent,
    ``content_of_tensorDecomposition,
    ``gcd_map_associated_of_goingDown,
    ``factorEquiv,
    ``prime_of_irreducible_of_factorEquiv,
    ``wideFactorEquiv,
    ``strictFactorEquiv,
    ``wide_prime_of_irreducible,
    ``strict_prime_of_irreducible,
    ``wide_existsUnique_mixedFactorization,
    ``strict_existsUnique_mixedFactorization,
    ``existsUnique_mixedFactorization_of_tensorDecomposition,
    ``uniqueFactorizationMonoid_of_primeStages,
    ``prime_tensorProduct_of_field_baseChange,
    ``exists_const_coverMultiplier,
    ``coverStep_pow_eq_one_of_lift,
    ``coverCyclicAction_semiconj,
    ``coverSemidirectKernelEquiv,
    ``prime_of_irreducible_of_factorialStages,
    ``exponentialEliminationCoefficient_ne_zero,
    ``exists_empty_stage_of_no_compatible_pair,
    ``ramification_exponent_eq_of_map,
    ``irreducible_map_of_reduced_uniformizer_quotient,
    ``isDiscreteValuationRing_of_stable_uniformizer,
    ``exists_limit_height_one_prime_of_compatible_stages,
    ``exists_stage_for_primitive_minpoly,
    ``normalization_of_tensor_model,
    ``mem_units_image_iff_all_positive_powers,
    ``unit_power_surjective_of_exponential_units]
  for endpoint in endpoints do
    let axioms ← collectAxioms endpoint
    let extra := axioms.filter (fun name => !allowed.contains name)
    unless extra.isEmpty do
      throwError m!"{endpoint} depends on unexpected axioms {extra.toList}"
  logInfo m!"Checked the axioms of {endpoints.size} declarations."
