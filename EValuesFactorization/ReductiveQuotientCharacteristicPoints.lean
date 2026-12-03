import EValuesFactorization.ReductiveQuotientCharacteristicLie
import EValuesFactorization.HopfPointTower
import EValuesFactorization.HopfMapFromPoints
import WideE.HopfConnectedDomain
import WideE.TorsorWeightDescent

/-! Relative automorphisms descend to the actual algebraic reductive quotient. -/

noncomputable section

open Function LieAlgebra WideE
open scoped TensorProduct Polynomial

namespace EValuesFactorization
namespace UnitriangularKernelQuotient

universe u

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing H] [HopfAlgebra k H] [IsDomain H] [Algebra.FiniteType k H]

set_option maxHeartbeats 1300000 in
/-- The polynomial powers of every point of the actual unitriangular kernel
remain in the kernel after relative conjugation. -/
theorem reductiveKernelPoint_preserved
    (Q : UnitriangularKernelQuotient k H) (hQ : Q.HasReductiveMatrixData)
    (b : H →ₐc[k] H) (hb : Surjective (hopfInvariantDerivationsMap b)) :
    letI := Q.isHopf.hopfAlgebra
    let K := H ⧸ hopfKernelIdeal Q.projection
    letI := (hopfKernelIdeal_isHopf Q.projection).quotientHopf
    let π := (hopfKernelIdeal_isHopf Q.projection).quotientBialgHom
    ∀ p : K →ₐ[k] k, p.comp ((π.comp (b.comp Q.projection)) : Q.base →ₐ[k] K) =
      Bialgebra.counitAlgHom k Q.base := by
  letI : HopfAlgebra k Q.base := Q.isHopf.hopfAlgebra
  let K := H ⧸ hopfKernelIdeal Q.projection
  letI : HopfAlgebra k K := (hopfKernelIdeal_isHopf Q.projection).quotientHopf
  letI : Group (Q.base →ₐ[k] k) := hopfPointGroup
  let π := (hopfKernelIdeal_isHopf Q.projection).quotientBialgHom
  let c := π.comp (b.comp Q.projection)
  have hP : ∃ n, Nonempty (UnitriangularHopfPresentation k K n) := Q.unitriangular
  obtain ⟨n, ⟨P⟩⟩ := hP
  change ∀ p : K →ₐ[k] k, p.comp (c : Q.base →ₐ[k] K) = Bialgebra.counitAlgHom k Q.base
  intro p
  let γ := (P.powerCurve p).comp (c : Q.base →ₐ[k] K)
  have hγ := (P.powerCurve_isPower p).precompose c
  have hx : hopfInvariantDerivationsMap Q.projection
      (hopfInvariantDerivationsMap π (P.logarithm p)) = 0 :=
    (hopfInvariantDerivationsMap_exact_kernel Q.projection _).mpr ⟨P.logarithm p, rfl⟩
  have hLog : polynomialPowerLogarithm hγ = 0 := by
    rw [← polynomialPowerLogarithm_natural]
    change hopfInvariantDerivationsMap c (P.logarithm p) = 0
    rw [hopfInvariantDerivationsMap_comp_apply, hopfInvariantDerivationsMap_comp_apply]
    exact reductiveLieKernel_preserved Q hQ b hb _ hx
  let η := (Algebra.ofId k k[X]).comp (Bialgebra.counitAlgHom k Q.base)
  have hEq : γ = η := by
    apply polynomialAlgHom_eq_of_derivative_eq (0 : Q.base → Q.base)
    · have h₀ : (Polynomial.aeval (0 : k)).comp γ = Bialgebra.counitAlgHom k Q.base := by
        simpa only [Nat.cast_zero, pow_zero] using hγ 0
      rw [h₀]
      apply AlgHom.ext
      intro a
      change Bialgebra.counitAlgHom k Q.base a =
        (Polynomial.aeval (0 : k)) (Polynomial.C (Bialgebra.counitAlgHom k Q.base a))
      rw [Polynomial.aeval_C]
      rfl
    · intro a
      change (γ a).derivative = γ 0
      rw [map_zero]
      have h := polynomialPower_derivative hγ a
      rw [hLog, show (0 : hopfInvariantDerivations k Q.base).val a = 0 from rfl, map_zero] at h
      exact h
    · intro a
      change (Polynomial.C (Bialgebra.counitAlgHom k Q.base a)).derivative = η 0
      rw [Polynomial.derivative_C, map_zero]
  have h₁ : (Polynomial.aeval (1 : k)).comp γ = p.comp (c : Q.base →ₐ[k] K) := by
    simpa only [Nat.cast_one, pow_one] using hγ 1
  rw [← h₁, hEq]
  apply AlgHom.ext
  intro a
  change (Polynomial.aeval (1 : k)) (Polynomial.C (Bialgebra.counitAlgHom k Q.base a)) =
    Bialgebra.counitAlgHom k Q.base a
  rw [Polynomial.aeval_C]
  rfl

set_option maxHeartbeats 1900000 in
/-- Each relative bialgebra endomorphism with surjective differential
acts regularly on the same actual reductive quotient. The factorization
is through the original quotient coordinate inclusion. -/
theorem exists_reductiveQuotientBialgMap
    (Q : UnitriangularKernelQuotient k H) (hQ : Q.HasReductiveMatrixData)
    (b : H →ₐc[k] H) (hb : Surjective (hopfInvariantDerivationsMap b)) :
    letI := Q.isHopf.hopfAlgebra
    ∃ B : Q.base →ₐc[k] Q.base, Q.projection.comp B = b.comp Q.projection := by
  classical
  letI : HopfAlgebra k Q.base := Q.isHopf.hopfAlgebra
  letI : Algebra.FiniteType k Q.base := Q.finiteType
  letI : IsDomain Q.base := Function.Injective.isDomain Q.base.val Subtype.val_injective
  letI : Group (H →ₐ[k] k) := hopfPointGroup
  letI : Group (Q.base →ₐ[k] k) := hopfPointGroup
  let j := Q.projection
  let f : Q.base →ₐ[k] H := j
  have hf : Injective f := Q.projection_injective
  let K := H ⧸ hopfKernelIdeal j
  letI : HopfAlgebra k K := (hopfKernelIdeal_isHopf j).quotientHopf
  let π := (hopfKernelIdeal_isHopf j).quotientBialgHom
  letI : Algebra.FiniteType k K := Algebra.FiniteType.of_surjective inferInstance
    (π : H →ₐ[k] K) (Ideal.Quotient.mkₐ_surjective k (hopfKernelIdeal j))
  letI : Algebra Q.base H := f.toRingHom.toAlgebra
  letI : IsScalarTower k Q.base H := IsScalarTower.of_algHom f
  have hFlat : Module.FaithfullyFlat Q.base H := affineGroupQuotient_faithfullyFlat j hf
  let T := regularKernelTorsor j hFlat
  letI : IsReduced K := hopfKernel_isReduced_of_domain j hf hFlat
  have hP : ∃ n, Nonempty (UnitriangularHopfPresentation k K n) := Q.unitriangular
  obtain ⟨n, ⟨P⟩⟩ := hP
  letI : ConnectedSpace (PrimeSpectrum K) := unitriangular_connectedSpace P.matrix.val
    P.comul P.counit P.upper P.diagonal P.generates
  letI : IsDomain K := hopfDomain_of_connected_reduced (k := k) (H := K)
  let c := π.comp (b.comp j)
  have hc : (c : Q.base →ₐ[k] K) = hopfPointOne := by
    apply AlgHom.ext
    intro x
    by_contra h
    obtain ⟨p, hp⟩ := exists_algHom_ne_zero_of_finiteType (k := k) (sub_ne_zero.mpr h)
    apply hp
    rw [map_sub]
    exact sub_eq_zero.mpr ((AlgHom.congr_fun (reductiveKernelPoint_preserved Q hQ b hb p) x).trans
      (p.commutes (Bialgebra.counitAlgHom k Q.base x)).symm)
  have hFixed (x : Q.base) : T.coaction ((b.comp j) x) = (b.comp j) x ⊗ₜ[k] (1 : K) := by
    let A := H ⊗[k] K
    letI : Group (H →ₐ[k] A) := hopfPointGroup
    letI : Group (Q.base →ₐ[k] A) := hopfPointGroup
    let l : H →ₐ[k] A := Algebra.TensorProduct.includeLeft
    let u : K →ₐ[k] A := Algebra.TensorProduct.includeRight
    let p : H →ₐ[k] A := u.comp (π : H →ₐ[k] K)
    let F := hopfPointPrecompose (A := A) (b.comp j)
    have hp : F p = 1 := by
      change (u.comp (π : H →ₐ[k] K)).comp ((b.comp j) : Q.base →ₐ[k] H) = _
      rw [AlgHom.comp_assoc, show (π : H →ₐ[k] K).comp ((b.comp j) : Q.base →ₐ[k] H) = (c : Q.base →ₐ[k] K) from rfl,
        hc, hopfPointOne_postcompose]
      rfl
    have hM : F (l * p) = F l := by rw [map_mul, hp, mul_one]
    have ht : tensorPoint l p = Algebra.TensorProduct.map (AlgHom.id k H) (π : H →ₐ[k] K) := by
      apply Algebra.TensorProduct.ext'
      intro y z
      rw [tensorPoint_tmul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
      change (y ⊗ₜ[k] (1 : K)) * ((1 : H) ⊗ₜ[k] π z) = _
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rfl
    have hx := AlgHom.congr_fun hM x
    change tensorPoint l p (Bialgebra.comulAlgHom k H ((b.comp j) x)) = _ at hx
    rw [ht] at hx
    exact hx
  have hRange (x : Q.base) : (b.comp j) x ∈ f.range := T.exists_baseScalar_of_invariant _ (hFixed x)
  let e : Q.base ≃ₐ[k] f.range := AlgEquiv.ofInjective f hf
  let B : Q.base →ₐ[k] Q.base :=
    e.symm.toAlgHom.comp (((b.comp j) : Q.base →ₐ[k] H).codRestrict f.range hRange)
  have hB (x : Q.base) : f (B x) = (b.comp j) x :=
    congrArg Subtype.val (e.apply_symm_apply ⟨(b.comp j) x, hRange x⟩)
  have hEq : f.comp B = (b.comp j : Q.base →ₐ[k] H) := AlgHom.ext hB
  let R := hopfPointPrecompose (A := k) j
  let S := hopfPointPrecompose (A := k) b
  have hE (p : H →ₐ[k] k) : (R p).comp B = R (S p) := by
    change (p.comp f).comp B = _
    rw [AlgHom.comp_assoc, hEq]
    rfl
  have hε : (Bialgebra.counitAlgHom k Q.base).comp B = Bialgebra.counitAlgHom k Q.base := by
    change (1 : Q.base →ₐ[k] k).comp B = 1
    simpa only [map_one] using hE (1 : H →ₐ[k] k)
  have hSurj : Surjective R := hopfPointRestriction_surjective_of_injective j hf
  have hMul (p q : Q.base →ₐ[k] k) : (hopfPointMul p q).comp B = hopfPointMul (p.comp B) (q.comp B) := by
    obtain ⟨u, rfl⟩ := hSurj p
    obtain ⟨v, rfl⟩ := hSurj q
    change (R u * R v).comp B = (R u).comp B * (R v).comp B
    rw [← map_mul R, hE, hE, hE, map_mul S, map_mul R]
  exact ⟨bialgHom_of_groupPoints B hε hMul, BialgHom.ext hB⟩

end UnitriangularKernelQuotient
end EValuesFactorization
