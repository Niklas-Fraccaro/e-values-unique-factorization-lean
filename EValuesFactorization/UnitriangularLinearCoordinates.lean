import EValuesFactorization.UnitriangularMatrixLogarithm
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Dual.Defs
import WideE.ConnectedTensor
import WideE.HopfCartier

/-! Linear functions on the Lie algebra give natural regular coordinates
on the unitriangular group. -/

namespace EValuesFactorization.UnitriangularHopfPresentation

noncomputable section

open Function WideE
open scoped Matrix BigOperators

universe u

variable {k H A : Type u} [Field k] [CharZero k]
  [CommRing H] [HopfAlgebra k H] [CommRing A] [HopfAlgebra k A]
  {n m : ℕ} (P : UnitriangularHopfPresentation k H n)

local notation "𝔤" => hopfInvariantDerivations k H

include P in
omit [CharZero k] in
theorem finiteType : Algebra.FiniteType k H :=
  ⟨Subalgebra.fg_def.mpr ⟨_, Set.finite_range _, P.generates⟩⟩

omit [CharZero k] in
private theorem exists_lieMatrixRetraction :
    ∃ r : Matrix (Fin n) (Fin n) k →ₗ[k] 𝔤,
      r.comp (hopfLieMatrixHom P.matrix.val P.comul).toLinearMap = LinearMap.id :=
  LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.mpr
    (hopfLieMatrixHom_injective P.matrix.val P.comul P.generates))

omit [CharZero k] in
private def lieMatrixRetraction : Matrix (Fin n) (Fin n) k →ₗ[k] 𝔤 :=
  P.exists_lieMatrixRetraction.choose

omit [CharZero k] in
private theorem lieMatrixRetraction_apply (D : 𝔤) :
    P.lieMatrixRetraction (hopfLieMatrix P.matrix.val D) = D :=
  LinearMap.congr_fun P.exists_lieMatrixRetraction.choose_spec D

omit [CharZero k] in
/-- Take a linear functional of the finite matrix logarithm to get a regular
function on the group. -/
def logarithmCoordinates : Module.Dual k 𝔤 →ₗ[k] H where
  toFun ℓ :=
    ∑ i, ∑ j, ℓ (P.lieMatrixRetraction (Matrix.stdBasisMatrix i j (1 : k))) •
      P.matrixLogarithm i j
  map_add' ℓ r := by
    simp only [LinearMap.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c ℓ := by
    simp only [RingHom.id_apply, LinearMap.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

/-- On group points, the regular function is the given linear functional of
the canonical Lie logarithm. -/
theorem logarithmCoordinates_eval (ℓ : Module.Dual k 𝔤) (p : H →ₐ[k] k) :
    p (P.logarithmCoordinates ℓ) = ℓ (P.logarithm p) := by
  let M := hopfLieMatrix P.matrix.val (P.logarithm p)
  let L := ℓ.comp P.lieMatrixRetraction
  have hRet : L M = ℓ (P.logarithm p) := by
    change ℓ (P.lieMatrixRetraction M) = _
    rw [P.lieMatrixRetraction_apply]
  have hSum : L M = ∑ i, ∑ j, (M i j) * L (Matrix.stdBasisMatrix i j (1 : k)) := by
    calc
      _ = L (∑ i, ∑ j, Matrix.stdBasisMatrix i j (M i j)) :=
        congrArg L (Matrix.matrix_eq_sum_stdBasisMatrix M)
      _ = _ := by
        simp only [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        have h : (M i j) • Matrix.stdBasisMatrix i j (1 : k) = Matrix.stdBasisMatrix i j (M i j) := by
          rw [Matrix.smul_stdBasisMatrix, smul_eq_mul, mul_one]
        rw [← h, map_smul, smul_eq_mul]
  change p (∑ i, ∑ j, L (Matrix.stdBasisMatrix i j (1 : k)) • P.matrixLogarithm i j) = _
  rw [← hRet, hSum]
  simp only [map_sum, map_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have h := congrArg (fun z : Matrix (Fin n) (Fin n) k => z i j) (P.matrixLogarithm_map p)
  change p (P.matrixLogarithm i j) = M i j at h
  rw [h, mul_comm]

/-- All linear forms are detected as functions, because every tangent has
a corresponding group point. -/
theorem logarithmCoordinates_injective : Injective P.logarithmCoordinates := by
  intro ℓ r h
  ext D
  obtain ⟨p, rfl⟩ := P.logarithm_surjective D
  have he := congrArg p h
  rwa [P.logarithmCoordinates_eval, P.logarithmCoordinates_eval] at he

/-- Pullback of regular logarithmic coordinates is the dual of the linear
differential. -/
theorem logarithmCoordinates_natural [IsAlgClosed k]
    (Q : UnitriangularHopfPresentation k A m) (f : A →ₐc[k] H)
    (ℓ : Module.Dual k (hopfInvariantDerivations k A)) :
    f (Q.logarithmCoordinates ℓ) =
      P.logarithmCoordinates (ℓ.comp (hopfInvariantDerivationsMap f).toLinearMap) := by
  letI : Algebra.FiniteType k H := P.finiteType
  letI : IsReduced H := hopfIsReduced_of_charZero k H
  apply sub_eq_zero.mp
  apply IsNilpotent.eq_zero
  apply isNilpotent_of_eq_zero_at_points (k := k)
  intro p
  rw [map_sub]
  apply sub_eq_zero.mpr
  change (p.comp (f : A →ₐ[k] H)) (Q.logarithmCoordinates ℓ) =
    p (P.logarithmCoordinates (ℓ.comp (hopfInvariantDerivationsMap f).toLinearMap))
  rw [Q.logarithmCoordinates_eval, P.logarithmCoordinates_eval, P.logarithm_natural Q f p]; rfl

end

end EValuesFactorization.UnitriangularHopfPresentation
