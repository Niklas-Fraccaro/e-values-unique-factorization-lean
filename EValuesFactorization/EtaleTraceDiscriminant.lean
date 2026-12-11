import EValuesFactorization.EtaleSeparabilityTensor
import EValuesFactorization.NormalizationDiscriminant

/-! A unit discriminant gives a separability tensor and formal étaleness. -/

namespace EValuesFactorization

open scoped BigOperators TensorProduct Matrix

universe u

variable {R S : Type u} {ι : Type*} [CommRing R] [CommRing S] [Algebra R S] [Fintype ι] [DecidableEq ι]

/-- The columns of the inverse trace matrix, written in the original basis. -/
noncomputable def traceDualFamily (b : Basis ι R S) (j : ι) : S :=
  ∑ i, ((Algebra.traceMatrix R b)⁻¹) i j • b i

theorem traceDualFamily_pair (b : Basis ι R S) (hDiscr : IsUnit (Algebra.discr R b)) (i j : ι) :
    Algebra.trace R S (b i * traceDualFamily b j) = if i = j then 1 else 0 := by
  let M := Algebra.traceMatrix R b
  have h := congrArg (fun N : Matrix ι ι R => N i j) (Matrix.mul_nonsing_inv M hDiscr)
  change (M * M⁻¹) i j = (1 : Matrix ι ι R) i j at h
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  change Algebra.trace R S (b i * ∑ k, (M⁻¹) k j • b k) = _
  rw [Finset.mul_sum, map_sum]
  simpa only [M, Algebra.traceMatrix_apply, Algebra.traceForm_apply, mul_smul_comm,
    map_smul, smul_eq_mul, mul_comm] using h

set_option maxHeartbeats 750000 in
/-- A finite free algebra with unit discriminant is formally étale. -/
theorem formallyEtale_of_isUnit_discriminant
    {R S : Type u} {ι : Type*} [CommRing R] [CommRing S] [Algebra R S] [Fintype ι] [DecidableEq ι]
    (b : Basis ι R S) (hDiscr : IsUnit (Algebra.discr R b)) : Algebra.FormallyEtale R S := by
  letI : Module.Free R S := Module.Free.of_basis b
  letI : Module.Finite R S := Module.Finite.of_basis b
  let M := Algebra.traceMatrix R b
  let c := traceDualFamily b
  let t := Algebra.trace R S
  have hDual (i j : ι) : t (b i * c j) = if i = j then 1 else 0 := traceDualFamily_pair b hDiscr i j
  have hCoord (x : S) (j : ι) : t (x * c j) = b.repr x j := by
    nth_rw 1 [← b.sum_repr x]
    rw [Finset.sum_mul, map_sum]
    simp only [smul_mul_assoc, map_smul, hDual, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hTest {x y : S} (h : ∀ i, t (b i * x) = t (b i * y)) : x = y := by
    apply b.repr.injective
    ext j
    rw [← hCoord, ← hCoord, mul_comm x, mul_comm y]
    change t ((∑ i, (M⁻¹) i j • b i) * x) = t ((∑ i, (M⁻¹) i j • b i) * y)
    simp only [Finset.sum_mul, map_sum, smul_mul_assoc, map_smul, h]
  have hExpand (x : S) : (∑ i, t (b i * x) • c i) = x := by
    apply hTest
    intro j
    rw [Finset.mul_sum, map_sum]
    simp only [mul_smul_comm, map_smul, hDual, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hOne : ∑ i, b i * c i = 1 := by
    apply hTest
    intro j
    rw [Finset.mul_sum, map_sum, mul_one]
    change _ = Algebra.trace R S (b j)
    rw [Algebra.trace_eq_matrix_trace b]
    apply Finset.sum_congr rfl
    intro i _
    change t (b j * (b i * c i)) = Algebra.leftMulMatrix b (b j) i i
    rw [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply, ← mul_assoc]
    exact hCoord (b j * b i) i
  have hComm (s : S) : (∑ i, (s * b i) ⊗ₜ[R] c i) = ∑ i, b i ⊗ₜ[R] (c i * s) := by
    calc
      (∑ i, (s * b i) ⊗ₜ[R] c i) = ∑ i, ∑ j, (t ((s * b i) * c j) • b j) ⊗ₜ[R] c i := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [hCoord, ← TensorProduct.sum_tmul, b.sum_repr]
      _ = ∑ j, b j ⊗ₜ[R] (∑ i, t (b i * (c j * s)) • c i) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        rw [TensorProduct.tmul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul]
        rw [show (s * b i) * c j = b i * (c j * s) by ac_rfl]
      _ = _ := by simp only [hExpand]
  exact formallyEtale_of_projective_of_separabilityTensor b c hOne hComm

/-- Finite free algebras with a unit discriminant and finite presentation are étale. -/
theorem etale_of_isUnit_discriminant
    {R S : Type u} {ι : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Fintype ι] [DecidableEq ι] [Algebra.FinitePresentation R S]
    (b : Basis ι R S) (hDiscr : IsUnit (Algebra.discr R b)) : Algebra.Etale R S :=
  ⟨formallyEtale_of_isUnit_discriminant b hDiscr, inferInstance⟩

/-- A finite free algebra with separable generic field and étale height-one
fibers is étale over its factorial base. -/
theorem etale_of_separable_genericFiber_of_heightOneEtaleFibers
    {R S K L ι : Type} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    [CommRing S] [Algebra R S] [Algebra.FinitePresentation R S]
    [Field K] [Field L] [Algebra R K] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] [Fintype ι] [DecidableEq ι]
    (b : Basis ι R S) (e : K ⊗[R] S ≃ₐ[K] L)
    (hFib : ∀ (P : Ideal R) [P.IsPrime], P.height = 1 →
      Algebra.Etale P.ResidueField (P.ResidueField ⊗[R] S)) : Algebra.Etale R S := by
  letI : Module.Free R S := Module.Free.of_basis b
  letI : Module.Finite R S := Module.Finite.of_basis b
  exact etale_of_isUnit_discriminant b (algebraDiscriminant_isUnit_of_heightOneEtaleFibers b
    (algebraDiscriminant_ne_zero_of_separable_genericFiber b e) hFib)

end EValuesFactorization
