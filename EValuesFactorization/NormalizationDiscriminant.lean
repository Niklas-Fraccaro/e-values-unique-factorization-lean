import EValuesFactorization.EtaleScalarMorphisms
import EValuesFactorization.NormalizationEtaleCriterion
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.TensorProduct.Basic

/-! Trace and discriminant after base change of a finite free algebra. -/

namespace EValuesFactorization

open scoped BigOperators TensorProduct

variable {R A S : Type*} [CommRing R] [CommRing A] [CommRing S]
  [Algebra R A] [Algebra R S] [Module.Free R S] [Module.Finite R S]

/-- The algebra trace after base change agrees with the image of the original
trace on elements of the original finite free algebra. -/
theorem algebraTrace_baseChange (s : S) :
    Algebra.trace A (A ⊗[R] S) ((1 : A) ⊗ₜ[R] s) = algebraMap R A (Algebra.trace R S s) := by
  rw [Algebra.trace_apply, Algebra.trace_apply, ← LinearMap.trace_baseChange]
  congr 1
  apply TensorProduct.AlgebraTensorModule.ext
  intro a t
  rw [LinearMap.baseChange_tmul]
  change ((1 : A) ⊗ₜ[R] s) * (a ⊗ₜ[R] t) = a ⊗ₜ[R] (s * t)
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]

/-- The discriminant of the base-changed family is the image of the original
discriminant. This includes base change to residue fields. -/
theorem algebraDiscriminant_baseChange {ι : Type*} [Fintype ι] [DecidableEq ι] (b : ι → S) :
    Algebra.discr A (fun i => (1 : A) ⊗ₜ[R] b i) = algebraMap R A (Algebra.discr R b) := by
  rw [Algebra.discr_def, Algebra.discr_def, RingHom.map_det]
  congr 1
  ext i j
  simp only [Matrix.map_apply, Algebra.traceMatrix_apply, Algebra.traceForm_apply,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, algebraTrace_baseChange]
  rfl

/-- A basis has nonzero discriminant when the generic fiber is a separable
field extension. -/
theorem algebraDiscriminant_ne_zero_of_separable_genericFiber
    {K L ι : Type*} [Field K] [Field L] [Algebra R K] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] [Fintype ι] [DecidableEq ι]
    (b : Basis ι R S) (e : K ⊗[R] S ≃ₐ[K] L) : Algebra.discr R b ≠ 0 := by
  intro h
  have hK := algebraDiscriminant_baseChange (R := R) (S := S) (A := K) (⇑b)
  rw [h, map_zero] at hK
  have he := Algebra.discr_eq_discr_of_algEquiv (A := K) (fun i => (1 : K) ⊗ₜ[R] b i) e
  have hL : Algebra.discr K ((b.baseChange K).map e.toLinearEquiv) = 0 := by
    rw [← hK, he]
    congr 1
    ext i
    simp only [Basis.map_apply, Basis.baseChange_apply, AlgEquiv.toLinearEquiv_apply, Function.comp_apply]
  exact Algebra.discr_not_zero_of_basis K ((b.baseChange K).map e.toLinearEquiv) hL

/-- The algebra trace on a finite product of the coefficient field is the sum of its entries. -/
theorem algebraTrace_pi {K ι : Type} [Field K] [Fintype ι] (s : ι → K) :
    Algebra.trace K (ι → K) s = ∑ i, s i := by
  classical
  rw [Algebra.trace_eq_matrix_trace (Pi.basisFun K ι)]
  apply Finset.sum_congr rfl
  intro i _
  change Algebra.leftMulMatrix (Pi.basisFun K ι) s i i = s i
  rw [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
  change ((Pi.basisFun K ι).repr (s * (Pi.basisFun K ι) i)) i = s i
  simp

private theorem nondegenerate_traceForm_pi {K ι : Type} [Field K] [Fintype ι] :
    (Algebra.traceForm K (ι → K)).Nondegenerate := by
  classical
  intro x hx
  funext i
  have h := hx (Pi.single i (1 : K))
  rw [Algebra.traceForm_apply, algebraTrace_pi] at h
  simpa [Pi.mul_apply, Pi.single_apply, mul_ite, Finset.sum_ite_eq'] using h

/-- A basis of a finite étale algebra over a field has nonzero discriminant,
including when the algebra has several field factors. -/
theorem algebraDiscriminant_ne_zero_of_etale_field
    {K D ι : Type} [Field K] [CommRing D] [Algebra K D] [Algebra.Etale K D]
    [Fintype ι] [DecidableEq ι] (b : Basis ι K D) : Algebra.discr K b ≠ 0 := by
  letI : Module.Free K D := Module.Free.of_basis b
  letI : Module.Finite K D := Module.Finite.of_basis b
  let Ω := AlgebraicClosure K
  obtain ⟨n, ⟨e⟩⟩ := finiteEtale_split_of_isAlgClosed (k := Ω) (C := Ω ⊗[K] D)
  let b' := (b.baseChange Ω).map e.toLinearEquiv
  have hNZ : Algebra.discr Ω b' ≠ 0 := by
    rw [Algebra.discr_def, Algebra.traceMatrix_of_basis, ← LinearMap.BilinForm.nondegenerate_iff_det_ne_zero]
    exact nondegenerate_traceForm_pi
  intro h
  apply hNZ
  have hΩ := algebraDiscriminant_baseChange (R := K) (S := D) (A := Ω) (⇑b)
  rw [h, map_zero] at hΩ
  have he := Algebra.discr_eq_discr_of_algEquiv (A := Ω) (fun i => (1 : Ω) ⊗ₜ[K] b i) e
  rw [← hΩ, he]
  congr 1
  ext i
  simp only [b', Basis.map_apply, Basis.baseChange_apply, AlgEquiv.toLinearEquiv_apply, Function.comp_apply]

/-- In the finite free case, a nonzero discriminant is a unit if its images in
all height-one fibers are nonzero. -/
theorem algebraDiscriminant_isUnit_of_heightOneFibers
    {ι : Type*} [IsDomain R] [UniqueFactorizationMonoid R] [Fintype ι] [DecidableEq ι]
    (b : Basis ι R S) (h : Algebra.discr R b ≠ 0)
    (hFib : ∀ (P : Ideal R) [P.IsPrime], P.height = 1 →
      Algebra.discr P.ResidueField (fun i => (1 : P.ResidueField) ⊗ₜ[R] b i) ≠ 0) :
    IsUnit (Algebra.discr R b) := by
  apply isUnit_of_avoids_heightOnePrimes _ h
  intro P _ hP hm
  apply hFib P hP
  rw [algebraDiscriminant_baseChange, Ideal.algebraMap_residueField_eq_zero]
  exact hm

/-- A nonzero discriminant becomes a unit when the height-one fibers are
finite étale. -/
theorem algebraDiscriminant_isUnit_of_heightOneEtaleFibers
    {R S ι : Type} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    [CommRing S] [Algebra R S] [Fintype ι] [DecidableEq ι]
    (b : Basis ι R S) (h : Algebra.discr R b ≠ 0)
    (hFib : ∀ (P : Ideal R) [P.IsPrime], P.height = 1 →
      Algebra.Etale P.ResidueField (P.ResidueField ⊗[R] S)) : IsUnit (Algebra.discr R b) := by
  letI : Module.Free R S := Module.Free.of_basis b
  letI : Module.Finite R S := Module.Finite.of_basis b
  apply algebraDiscriminant_isUnit_of_heightOneFibers b h
  intro P _ hP
  letI : Algebra.Etale P.ResidueField (P.ResidueField ⊗[R] S) := hFib P hP
  have hb : ⇑(b.baseChange P.ResidueField) = fun i => (1 : P.ResidueField) ⊗ₜ[R] b i :=
    funext (Basis.baseChange_apply P.ResidueField b)
  rw [← hb]
  exact algebraDiscriminant_ne_zero_of_etale_field (K := P.ResidueField) (D := P.ResidueField ⊗[R] S)
    (b.baseChange P.ResidueField)

end EValuesFactorization
