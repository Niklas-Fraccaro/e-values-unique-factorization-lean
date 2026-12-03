import EValuesFactorization.MatrixLinearCoordinate
import EValuesFactorization.PrimitiveCoordinateFromPoints
import EValuesFactorization.UnitriangularRootRemoval
import Mathlib.Algebra.Polynomial.Roots

/-! The selected simple root gives a primitive coordinate on the strict block subgroup. -/

noncomputable section

open LieAlgebra WideE
open scoped Matrix Polynomial TensorProduct

namespace EValuesFactorization

variable {k A ι : Type*} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing A] [HopfAlgebra k A] [IsDomain A] [Algebra.FiniteType k A]
  [Fintype ι] [DecidableEq ι]

local notation "Mat" => Matrix ι ι k

/-- The lowest-weight coordinate of the strict block group is primitive.
Its restriction to the selected root family is the literal affine parameter. -/
theorem lowestRootPrimitiveCoordinate
    (U : (Matrix ι ι A)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
    (h : Mat) (ℓ : Mat →ₗ[k] k)
    (hDeep : ∀ X ∈ kostantWeightFiltration (k := k) h 2, ℓ X = 0)
    (hPoint : ∀ p : A →ₐ[k] k, U.val.map p - 1 ∈ kostantWeightFiltration (k := k) h 1)
    (E : Mat) (hE : E ∈ kostantWeightFiltration (k := k) h 1) (hℓ : ℓ E = 1)
    (γ : A →ₐ[k] k[X])
    (hγ : ∀ c : k, U.val.map ((Polynomial.aeval c).comp γ) = IsNilpotent.exp (c • E)) :
    let x := matrixLinearCoordinate ℓ (U.val - 1)
    Coalgebra.comul (R := k) x = x ⊗ₜ[k] (1 : A) + (1 : A) ⊗ₜ[k] x ∧
      Coalgebra.counit (R := k) x = 0 ∧ γ x = Polynomial.X := by
  intro x
  have hEval (p : A →ₐ[k] k) : p x = ℓ (U.val.map p - 1) := by
    change p (matrixLinearCoordinate ℓ (U.val - 1)) = _
    rw [matrixLinearCoordinate_algHom, Matrix.map_sub p p.map_sub,
      Matrix.map_one p p.map_zero p.map_one, matrixLinearCoordinate_self]
  have hAdd (p q : A →ₐ[k] k) : hopfPointMul p q x = p x + q x := by
    letI : Group (A →ₐ[k] k) := hopfPointGroup
    let f := hopfPointMatrix (A := k) U hΔ hε
    have hMul : U.val.map (p * q) = U.val.map p * U.val.map q :=
      congrArg Units.val (map_mul f p q)
    change (p * q) x = p x + q x
    rw [hEval, hEval, hEval, hMul]
    exact linear_mul_sub_one_of_weightFiltration h ℓ hDeep (hPoint p) (hPoint q)
  obtain ⟨hPrimitive, hZero⟩ := primitive_of_additiveOnPoints x hAdd
  refine ⟨hPrimitive, hZero, ?_⟩
  letI : Infinite k := Infinite.of_injective (fun n : ℕ => (n : k)) Nat.cast_injective
  apply Polynomial.funext
  intro c
  change ((Polynomial.aeval c).comp γ) x = (Polynomial.aeval c) Polynomial.X
  rw [hEval, hγ, Polynomial.aeval_X,
    linear_exp_sub_one_of_weightFiltration h ℓ hDeep ((kostantWeightFiltration h 1).smul_mem c hE),
    map_smul, hℓ, smul_eq_mul, mul_one]

end EValuesFactorization
