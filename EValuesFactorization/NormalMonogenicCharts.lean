import Mathlib.RingTheory.DedekindDomain.IntegralClosure

/-! Normality of the monogenic integral charts with invertible derivative. -/

namespace EValuesFactorization

open Polynomial

/-- In the fraction field of an integral extension of a normal domain, an
integral power-basis generator with invertible derivative forces the upper
domain to be normal. The dual power basis is contained in the upper domain. -/
theorem isIntegrallyClosed_of_unit_minpoly_derivative
    {R B K L : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [CommRing B] [IsDomain B] [Field K] [Field L]
    [Algebra R K] [IsFractionRing R K] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
    [Algebra R B] [Algebra B L] [IsScalarTower R B L] [IsFractionRing B L]
    [Algebra.IsIntegral R B] [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (pb : PowerBasis K L) (θ : B) (hθ : algebraMap B L θ = pb.gen)
    (f : R[X]) (hf : minpoly K pb.gen = f.map (algebraMap R K))
    (hUnit : IsUnit (aeval θ f.derivative)) :
    IsIntegrallyClosed B := by
  let g := f.map (algebraMap R B) /ₘ (X - C θ)
  have hg : g.map (algebraMap B L) = minpolyDiv K pb.gen := by
    rw [show g = f.map (algebraMap R B) /ₘ (X - C θ) from rfl,
      Polynomial.map_divByMonic _ (monic_X_sub_C θ), Polynomial.map_map,
      ← IsScalarTower.algebraMap_eq R B L, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C, hθ, minpolyDiv, hf, Polynomial.map_map,
      ← IsScalarTower.algebraMap_eq R K L]
  let u := hUnit.unit
  have hu : algebraMap B L (u : B) = aeval pb.gen (derivative (minpoly K pb.gen)) := by
    rw [show (u : B) = aeval θ f.derivative from hUnit.unit_spec, hf, Polynomial.derivative_map]
    simp only [aeval_def]
    rw [Polynomial.hom_eval₂, hθ, ← IsScalarTower.algebraMap_eq R B L,
      Polynomial.eval₂_map, ← IsScalarTower.algebraMap_eq R K L]
  have huInv : algebraMap B L (↑u⁻¹ : B) = (algebraMap B L (u : B))⁻¹ :=
    Units.val_inv_eq_inv_val (Units.map (algebraMap B L).toMonoidHom u)
  let b := (Algebra.traceForm K L).dualBasis (traceForm_nondegenerate K L) pb.basis
  let m := (Algebra.linearMap B L).restrictScalars R
  have hb : Submodule.span R (Set.range b) ≤ LinearMap.range m := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    refine ⟨g.coeff i * (↑u⁻¹ : B), ?_⟩
    change algebraMap B L (g.coeff i * (↑u⁻¹ : B)) = b i
    rw [map_mul, huInv, hu, ← Polynomial.coeff_map, hg]
    simpa only [div_eq_mul_inv] using (traceForm_dualBasis_powerBasis_eq pb i).symm
  have hInt : ∀ i, IsIntegral R (pb.basis i) := by
    intro i
    rw [pb.basis_eq_pow, ← hθ]
    exact (Algebra.IsIntegral.isIntegral (R := R) θ).algebraMap.pow _
  apply (isIntegrallyClosed_iff L).mpr
  intro x hx
  have hxR : IsIntegral R x := isIntegral_trans x hx
  exact hb (integralClosure_le_span_dualBasis pb.basis hInt hxR)

/-- A finite unit radical chart is normal when the generic power basis has
the expected polynomial. The radical and the degree are units in the chart. -/
theorem isIntegrallyClosed_of_unit_radical_generator
    {k R B K L : Type*} [Field k] [CharZero k]
    [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [CommRing B] [IsDomain B] [Field K] [Field L] [Algebra k B]
    [Algebra R K] [IsFractionRing R K] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
    [Algebra R B] [Algebra B L] [IsScalarTower R B L] [IsFractionRing B L]
    [Algebra.IsIntegral R B] [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (pb : PowerBasis K L) (θ : B) (hθ : algebraMap B L θ = pb.gen)
    (m : ℕ) (hm : 0 < m) (u : Rˣ)
    (hf : minpoly K pb.gen = (X ^ m - C (u : R)).map (algebraMap R K)) :
    IsIntegrallyClosed B := by
  have hRoot : pb.gen ^ m = algebraMap R L (u : R) := by
    have h := minpoly.aeval K pb.gen
    rw [hf, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
      map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero, ← IsScalarTower.algebraMap_apply] at h
    exact h
  have hPow : θ ^ m = algebraMap R B (u : R) := by
    apply IsFractionRing.injective B L
    rw [map_pow, hθ, ← IsScalarTower.algebraMap_apply, hRoot]
  have hUnitθ : IsUnit θ := (isUnit_pow_iff hm.ne').mp
    (hPow.symm ▸ u.isUnit.map (algebraMap R B))
  have hUnitM : IsUnit (m : B) := by
    have h : IsUnit (m : k) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hm.ne')
    simpa only [map_natCast] using h.map (algebraMap k B)
  apply isIntegrallyClosed_of_unit_minpoly_derivative pb θ hθ (X ^ m - C (u : R)) hf
  have hDerivative : aeval θ (derivative (X ^ m - C (u : R))) = (m : B) * θ ^ (m - 1) := by
    simp [Polynomial.derivative_X_pow]
  rw [hDerivative]
  exact hUnitM.mul (hUnitθ.pow _)

end EValuesFactorization
