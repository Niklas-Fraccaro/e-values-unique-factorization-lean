import EValuesFactorization.RationalFourierConnection
import Mathlib.LinearAlgebra.StdBasis

/-! Original Laurent solution functionals descend to the actual Fourier quotient. -/

noncomputable section

open LaurentPolynomial
open scoped Matrix

namespace EValuesFactorization

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

local notation "F" => RatFunc K
local notation "V" => ι → LaurentPolynomial K
local notation "VF" => ι → LaurentPolynomial F

private def rationalLaurentCoefficientAlgHom : LaurentPolynomial K →ₐ[K] LaurentPolynomial F where
  __ := mapLaurentPolynomialCoefficients (algebraMap K F)
  commutes' c := by
    rw [IsScalarTower.algebraMap_apply K F (LaurentPolynomial F)]
    change mapLaurentPolynomialCoefficients (algebraMap K F) (C c) = C (algebraMap K F c)
    simpa only [T_zero, mul_one] using
      mapLaurentPolynomialCoefficients_C_mul_T (algebraMap K F) c 0

/-- Regard each Laurent polynomial coordinate as having rational-function coefficients. -/
def rationalLaurentVectorMap : V →ₗ[K] VF :=
  LinearMap.pi fun i => (rationalLaurentCoefficientAlgHom (K := K)).toLinearMap.comp
    (LinearMap.proj (R := K) (φ := fun _ : ι => LaurentPolynomial K) i)

private theorem rationalLaurentVectorMap_apply (v : V) (i : ι) :
    rationalLaurentVectorMap v i = mapLaurentPolynomialCoefficients (algebraMap K F) (v i) := rfl

private def laurentVectorMonomialBasis (k : Type*) [Field k] :
    Basis (Σ _ : ι, ℤ) k (ι → LaurentPolynomial k) :=
  Pi.basis fun _ : ι => (Finsupp.basisSingleOne : Basis ℤ k (ℤ →₀ k))

private theorem rationalLaurentVectorMap_basis (j : Σ _ : ι, ℤ) :
    rationalLaurentVectorMap (laurentVectorMonomialBasis K j) = laurentVectorMonomialBasis F j := by
  simp only [laurentVectorMonomialBasis, Pi.basis_apply, Finsupp.coe_basisSingleOne]
  funext i
  rw [rationalLaurentVectorMap_apply]
  by_cases hi : i = j.1
  · subst i
    rw [Pi.single_eq_same, Pi.single_eq_same]
    change Finsupp.mapRange (algebraMap K F) (map_zero _) (Finsupp.single j.2 1) = _
    rw [Finsupp.mapRange_single, map_one]
    exact congrFun (Finsupp.coe_basisSingleOne (R := F) (ι := ℤ)).symm j.2
  · rw [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hi, map_zero]

private theorem rationalLaurentVectorMap_connection (A : Matrix ι ι (LaurentPolynomial K)) (v : V) :
    rationalLaurentVectorMap (laurentConnectionOperator A v) =
      laurentConnectionOperator (rationalFourierMatrix A) (rationalLaurentVectorMap v) := by
  let e := mapLaurentPolynomialCoefficients (algebraMap K F)
  have hDeriv (p : LaurentPolynomial K) : e (finiteLaurentDerivation p) = finiteLaurentDerivation (e p) := by
    apply Finsupp.ext
    intro n
    simp only [e, mapLaurentPolynomialCoefficients_apply, finiteLaurentDerivation_coeff, map_mul, map_intCast]
  funext i
  simp only [rationalLaurentVectorMap_apply, laurentConnectionOperator_apply, map_add]
  change e (finiteLaurentDerivation (v i)) + e ((A *ᵥ v) i) =
    finiteLaurentDerivation (e (v i)) + (A.map e *ᵥ fun j => e (v j)) i
  rw [hDeriv, RingHom.map_mulVec]
  rfl

variable {W : Type*} [AddCommGroup W] [Module K W] [Module (RatFunc K) W]
  [IsScalarTower K (RatFunc K) W]

omit [Module K W] [IsScalarTower K (RatFunc K) W] in
/-- Laurent vectors over the constant field span their rational extension. -/
theorem rationalLaurentVectorMap_linearMap_ext (f g : VF →ₗ[F] W)
    (h : ∀ v, f (rationalLaurentVectorMap v) = g (rationalLaurentVectorMap v)) : f = g := by
  apply (laurentVectorMonomialBasis F).ext
  intro a
  rw [← rationalLaurentVectorMap_basis]
  exact h _

/-- A solution functional for the transformed multiplication relation
extends uniquely from Laurent vectors to the rational Fourier connection. -/
theorem existsUnique_rationalFourier_solutionLift
    (A : Matrix ι ι (LaurentPolynomial K)) (s : V →ₗ[K] W)
    (hs : ∀ v, s (laurentConnectionOperator A v) = -((RatFunc.X : F) • s v)) :
    ∃! q : RationalFourierSpace A →ₗ[F] W, ∀ v,
      q ((LinearMap.range (rationalFourierRelation A)).mkQ (rationalLaurentVectorMap v)) = s v := by
  let b₀ : Basis (Σ _ : ι, ℤ) K V := laurentVectorMonomialBasis K
  let b : Basis (Σ _ : ι, ℤ) F VF := laurentVectorMonomialBasis F
  let sF : VF →ₗ[F] W := b.constr F (fun a => s (b₀ a))
  have hBasis (a : Σ _ : ι, ℤ) : rationalLaurentVectorMap (b₀ a) = b a :=
    rationalLaurentVectorMap_basis a
  have hEvalBasis (a : Σ _ : ι, ℤ) : sF (b a) = s (b₀ a) := b.constr_basis F _ a
  have hEval : (sF.restrictScalars K).comp rationalLaurentVectorMap = s := b₀.ext fun a => by
    change sF (rationalLaurentVectorMap (b₀ a)) = _
    rw [hBasis, hEvalBasis]
  have hApply (v : V) : sF (rationalLaurentVectorMap v) = s v := LinearMap.congr_fun hEval v
  let D := laurentConnectionOperator (rationalFourierMatrix A)
  have hRel : sF.comp D = -((RatFunc.X : F) • sF) := b.ext fun a => by
    change sF (D (b a)) = -((RatFunc.X : F) • sF (b a))
    rw [← hBasis, ← rationalLaurentVectorMap_connection, hApply, hApply, hs]
  obtain ⟨q, hq, hUnique⟩ := existsUnique_genericFourier_lift D (RatFunc.X : F) sF
    (LinearMap.congr_fun hRel)
  refine ⟨q, fun v => (LinearMap.congr_fun hq (rationalLaurentVectorMap v)).trans (hApply v), ?_⟩
  intro q' hq'
  apply hUnique q'
  apply b.ext
  intro a
  rw [← hBasis]
  exact (hq' (b₀ a)).trans (hApply (b₀ a)).symm

end EValuesFactorization
