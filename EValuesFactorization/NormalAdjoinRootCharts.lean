import EValuesFactorization.NormalMonogenicCharts
import Mathlib.RingTheory.AdjoinRoot

/-! Normality of literal monic presentations with invertible derivative. -/

namespace EValuesFactorization

open Polynomial
open scoped nonZeroDivisors

section GenericChart

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] (f : R[X])

private theorem aeval_adjoinRoot_map (q : R[X]) :
    aeval (AdjoinRoot.root (f.map (algebraMap R K))) q =
      AdjoinRoot.mk (f.map (algebraMap R K)) (q.map (algebraMap R K)) := by
  rw [← AdjoinRoot.aeval_eq, aeval_def, aeval_def, Polynomial.eval₂_map,
    ← IsScalarTower.algebraMap_eq R K (AdjoinRoot (f.map (algebraMap R K)))]

/-- The monic chart's natural map to the chart with coefficients in the fraction field. -/
noncomputable def adjoinRootGenericMap :
    AdjoinRoot f →ₐ[R] AdjoinRoot (f.map (algebraMap R K)) :=
  AdjoinRoot.liftHom f (AdjoinRoot.root (f.map (algebraMap R K)))
    ((aeval_adjoinRoot_map f f).trans AdjoinRoot.mk_self)

theorem adjoinRootGenericMap_mk (q : R[X]) :
    adjoinRootGenericMap (K := K) f (AdjoinRoot.mk f q) =
      AdjoinRoot.mk (f.map (algebraMap R K)) (q.map (algebraMap R K)) :=
  (AdjoinRoot.liftHom_mk f _).trans (aeval_adjoinRoot_map f q)

variable [IsFractionRing R K]

theorem adjoinRootGenericMap_injective (hf : f.Monic) :
    Function.Injective (adjoinRootGenericMap (K := K) f) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x
  refine AdjoinRoot.induction_on f x fun q => ?_
  rw [adjoinRootGenericMap_mk, AdjoinRoot.mk_eq_zero, AdjoinRoot.mk_eq_zero]
  exact (Polynomial.map_dvd_map (algebraMap R K) (IsFractionRing.injective R K) hf).mp

variable [IsDomain R]

/-- The generic chart is the fraction field of the monic chart when the generic polynomial is irreducible. -/
theorem isFractionRing_adjoinRootGenericMap (hf : f.Monic)
    [Fact (Irreducible (f.map (algebraMap R K)))] :
    letI : Algebra (AdjoinRoot f) (AdjoinRoot (f.map (algebraMap R K))) :=
      (adjoinRootGenericMap f).toRingHom.toAlgebra
    IsFractionRing (AdjoinRoot f) (AdjoinRoot (f.map (algebraMap R K))) := by
  let g := f.map (algebraMap R K)
  let B := AdjoinRoot f
  let L := AdjoinRoot g
  let j : B →ₐ[R] L := adjoinRootGenericMap f
  have hj : Function.Injective j := adjoinRootGenericMap_injective f hf
  letI : Algebra B L := j.toRingHom.toAlgebra
  letI : IsDomain B := Function.Injective.isDomain j hj
  refine ⟨?_, ?_, ?_⟩
  · intro s
    exact isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ hj).2
      (mem_nonZeroDivisors_iff_ne_zero.mp s.property))
  · intro z
    refine AdjoinRoot.induction_on g z fun q => ?_
    obtain ⟨r, hr⟩ := IsLocalization.integerNormalization_map_to_map R⁰ q
    let s : B := algebraMap R B r
    have hjs : j s = algebraMap R L r := j.commutes _
    have hs : s ≠ 0 := by
      have hImage : algebraMap R L (r : R) ≠ 0 := by
        rw [IsScalarTower.algebraMap_apply R K L]
        exact (map_ne_zero_iff _ (RingHom.injective (algebraMap K L))).2
          ((map_ne_zero_iff _ (IsFractionRing.injective R K)).2
            (mem_nonZeroDivisors_iff_ne_zero.mp r.property))
      exact fun hs => hImage (hjs.symm.trans (hs ▸ map_zero j))
    refine ⟨⟨AdjoinRoot.mk f (IsLocalization.integerNormalization R⁰ q),
      ⟨s, mem_nonZeroDivisors_iff_ne_zero.mpr hs⟩⟩, ?_⟩
    change AdjoinRoot.mk g q * j s = adjoinRootGenericMap f (AdjoinRoot.mk f _)
    have hCoe : (r : R) • q = C (algebraMap R K r) * q := by
      rw [Polynomial.C_mul', IsScalarTower.algebraMap_smul K]
    rw [adjoinRootGenericMap_mk, hr, hCoe, map_mul, AdjoinRoot.mk_C, ← AdjoinRoot.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply R K L, hjs, mul_comm]
  · intro x y heq
    exact ⟨1, by rw [hj heq]⟩

end GenericChart

/-- A monic polynomial chart whose generic polynomial is irreducible is
normal if its derivative is a unit. The generic chart is its fraction field. -/
theorem isIntegrallyClosed_adjoinRoot_of_unit_derivative
    {R K : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]
    (f : R[X]) (hf : f.Monic) [Fact (Irreducible (f.map (algebraMap R K)))]
    (hUnit : IsUnit (aeval (AdjoinRoot.root f) f.derivative)) :
    IsIntegrallyClosed (AdjoinRoot f) := by
  let g := f.map (algebraMap R K)
  let B := AdjoinRoot f
  let L := AdjoinRoot g
  let j : B →ₐ[R] L := adjoinRootGenericMap f
  letI : Algebra B L := j.toRingHom.toAlgebra
  letI : IsDomain B := Function.Injective.isDomain j (adjoinRootGenericMap_injective f hf)
  letI : IsScalarTower R B L := IsScalarTower.of_algHom j
  letI : IsFractionRing B L := isFractionRing_adjoinRootGenericMap f hf
  have hg : g.Monic := hf.map _
  letI : Module.Finite R B := hf.finite_adjoinRoot
  letI : Module.Finite K L := hg.finite_adjoinRoot
  let pb := AdjoinRoot.powerBasis' hg
  have hMin : minpoly K pb.gen = g := by
    rw [show pb.gen = AdjoinRoot.root g from rfl, AdjoinRoot.minpoly_root hg.ne_zero,
      hg.leadingCoeff, inv_one, Polynomial.C_1, mul_one]
  exact isIntegrallyClosed_of_unit_minpoly_derivative pb (AdjoinRoot.root f)
    (AdjoinRoot.liftHom_root f _) f hMin hUnit

/-- The derivative of a radical of a unit is invertible over a characteristic-zero field. -/
theorem isUnit_derivative_adjoinRoot_unit_radical
    {k R : Type*} [Field k] [CharZero k] [CommRing R] [Algebra k R]
    (m : ℕ) (hm : 0 < m) (u : Rˣ) :
    IsUnit (aeval (AdjoinRoot.root (X ^ m - C (u : R))) (X ^ m - C (u : R)).derivative) := by
  let f := X ^ m - C (u : R)
  let B := AdjoinRoot f
  let θ := AdjoinRoot.root f
  have hPow : θ ^ m = algebraMap R B (u : R) := by
    have h : aeval θ f = 0 := (AdjoinRoot.aeval_eq _).trans (AdjoinRoot.mk_self)
    simpa only [f, map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] using h
  have hUnitθ : IsUnit θ := (isUnit_pow_iff hm.ne').mp
    (hPow.symm ▸ u.isUnit.map (algebraMap R B))
  have hUnitM : IsUnit (m : B) := by
    have h : IsUnit (m : k) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hm.ne')
    simpa only [map_natCast] using (h.map (algebraMap k R)).map (algebraMap R B)
  have hDerivative : aeval θ f.derivative = (m : B) * θ ^ (m - 1) := by
    simp [f, Polynomial.derivative_X_pow]
  change IsUnit (aeval θ f.derivative)
  rw [hDerivative]
  exact hUnitM.mul (hUnitθ.pow _)

/-- Adjoining a root of a unit over a normal algebra in characteristic
zero gives a normal chart when its defining polynomial stays irreducible
in the generic field. -/
theorem isIntegrallyClosed_adjoinRoot_unit_radical
    {k R K : Type*} [Field k] [CharZero k] [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [Algebra k R]
    [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]
    (m : ℕ) (hm : 0 < m) (u : Rˣ)
    [Fact (Irreducible ((X ^ m - C (u : R)).map (algebraMap R K)))] :
    IsIntegrallyClosed (AdjoinRoot (X ^ m - C (u : R))) :=
  isIntegrallyClosed_adjoinRoot_of_unit_derivative (K := K) _ (monic_X_pow_sub_C _ hm.ne')
    (isUnit_derivative_adjoinRoot_unit_radical (k := k) m hm u)

end EValuesFactorization
