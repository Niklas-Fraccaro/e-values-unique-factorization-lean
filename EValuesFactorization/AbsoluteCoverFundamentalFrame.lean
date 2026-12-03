import EValuesFactorization.PositiveCoverHopfMatrix
import WideE.TorsorRepresentationDescent
import WideE.TorsorWeightDescent
import FundamentalMatrixConstants

/-! An affine differential torsor over the Laurent base has a generating fundamental frame. -/

noncomputable section

namespace EValuesFactorization

open StrictEUnit WideE
open scoped TensorProduct Matrix

variable {k B S H : Type*} [Field k] [CommRing B] [CommRing S] [CommRing H]
  [Algebra k B] [Algebra k S] [Algebra B S] [IsScalarTower k B S] [HopfAlgebra k H]
  [IsDomain B] [IsPrincipalIdealRing B] [Algebra.FiniteType k H]

set_option maxHeartbeats 1300000 in
/-- A faithful representation in positive rank gives a fundamental matrix
whose differential connection has entries in the original base. -/
theorem exists_absoluteCoverPositiveFundamentalFrame (T : AffineHopfTorsor k B S H)
    (D : Derivation k S S)
    (hT : ∀ s, tensorDerivation D (T.coaction s) = T.coaction (D s)) :
    ∃ (d : ℕ) (U : (Matrix (Fin (d + 1)) (Fin (d + 1)) H)ˣ)
      (Y : (Matrix (Fin (d + 1)) (Fin (d + 1)) S)ˣ) (A : Matrix (Fin (d + 1)) (Fin (d + 1)) B),
      Algebra.adjoin k (Set.range fun ij : Fin (d + 1) × Fin (d + 1) => U.val ij.1 ij.2) = ⊤ ∧
      Y.val.map T.coaction.toRingHom =
        Y.val.map (Algebra.TensorProduct.includeLeft : S →ₐ[k] S ⊗[k] H).toRingHom *
        U.val.map (Algebra.TensorProduct.includeRight : H →ₐ[k] S ⊗[k] H).toRingHom ∧
      matrixDerivative D Y.val = (algebraMap B S).mapMatrix A * Y.val := by
  obtain ⟨d, U, hU, hGen⟩ := exists_positiveGeneratingHopfMatrix k H
  let n := d + 1
  obtain ⟨g, hg⟩ := T.exists_equivariantRepresentationFrame U hU
  let Y := g⁻¹
  let L : S →+* S ⊗[k] H := (Algebra.TensorProduct.includeLeft : S →ₐ[k] S ⊗[k] H).toRingHom
  let R : H →+* S ⊗[k] H := (Algebra.TensorProduct.includeRight : H →ₐ[k] S ⊗[k] H).toRingHom
  let ρ := T.coaction.toRingHom
  let δ : Derivation k (S ⊗[k] H) (S ⊗[k] H) := tensorDerivation D
  have hg' : ρ.mapMatrix g.val = R.mapMatrix U.inv * L.mapMatrix g.val := hg
  have hY : ρ.mapMatrix Y.val = L.mapMatrix Y.val * R.mapMatrix U.val := by
    apply (g.isUnit.map ρ.mapMatrix).mul_right_cancel
    rw [← map_mul ρ.mapMatrix, show Y.val * g.val = 1 from g.inv_mul, map_one, hg']
    rw [← mul_assoc, mul_assoc (L.mapMatrix Y.val), ← map_mul R.mapMatrix,
      show U.val * U.inv = 1 from U.mul_inv, map_one, mul_one, ← map_mul L.mapMatrix,
      show Y.val * g.val = 1 from g.inv_mul, map_one]
  let C := matrixDerivative D Y.val * Y.inv
  have hCY : C * Y.val = matrixDerivative D Y.val := by
    change (matrixDerivative D Y.val * Y.inv) * Y.val = _
    rw [mul_assoc, show Y.inv * Y.val = 1 from Y.inv_mul, mul_one]
  have hDρ : matrixDerivative δ (ρ.mapMatrix Y.val) = ρ.mapMatrix (matrixDerivative D Y.val) :=
    Matrix.ext fun i j => hT (Y.val i j)
  have hDL : matrixDerivative δ (L.mapMatrix Y.val) = L.mapMatrix (matrixDerivative D Y.val) :=
    Matrix.ext fun i j => tensorDerivation_tmul D (Y.val i j) 1
  have hDR : matrixDerivative δ (R.mapMatrix U.val) = 0 := by
    apply Matrix.ext
    intro i j
    change δ ((1 : S) ⊗ₜ[k] U.val i j) = 0
    rw [tensorDerivation_tmul, Derivation.map_one_eq_zero, TensorProduct.zero_tmul]
  have hC : ρ.mapMatrix C = L.mapMatrix C := by
    apply (Y.isUnit.map ρ.mapMatrix).mul_right_cancel
    calc
      ρ.mapMatrix C * ρ.mapMatrix Y.val = ρ.mapMatrix (C * Y.val) := (map_mul ρ.mapMatrix _ _).symm
      _ = matrixDerivative δ (ρ.mapMatrix Y.val) := by rw [hCY, hDρ]
      _ = L.mapMatrix C * ρ.mapMatrix Y.val := by
        rw [hY, matrixDerivative_mul, hDL, hDR, mul_zero, add_zero, ← mul_assoc,
          ← map_mul L.mapMatrix, hCY]
  have hBase (i j : Fin n) : ∃ a : B, algebraMap B S a = C i j := by
    apply T.exists_baseScalar_of_invariant
    exact congrArg (fun M : Matrix (Fin n) (Fin n) (S ⊗[k] H) => M i j) hC
  choose A hA using hBase
  refine ⟨d, U, Y, A, hGen, hY, ?_⟩
  have hAC : (algebraMap B S).mapMatrix (A : Matrix (Fin n) (Fin n) B) = C := Matrix.ext hA
  rw [hAC, hCY]

/-- The absolute affine torsor supplies a fundamental matrix for a faithful
representation, and its differential connection has entries in the original base. -/
theorem exists_absoluteCoverFundamentalFrame (T : AffineHopfTorsor k B S H)
    (D : Derivation k S S)
    (hT : ∀ s, tensorDerivation D (T.coaction s) = T.coaction (D s)) :
    ∃ (n : ℕ) (U : (Matrix (Fin n) (Fin n) H)ˣ) (Y : (Matrix (Fin n) (Fin n) S)ˣ)
      (A : Matrix (Fin n) (Fin n) B),
      Algebra.adjoin k (Set.range fun ij : Fin n × Fin n => U.val ij.1 ij.2) = ⊤ ∧
      Y.val.map T.coaction.toRingHom =
        Y.val.map (Algebra.TensorProduct.includeLeft : S →ₐ[k] S ⊗[k] H).toRingHom *
        U.val.map (Algebra.TensorProduct.includeRight : H →ₐ[k] S ⊗[k] H).toRingHom ∧
      matrixDerivative D Y.val = (algebraMap B S).mapMatrix A * Y.val := by
  obtain ⟨d, U, Y, A, hGen, hY, hA⟩ := exists_absoluteCoverPositiveFundamentalFrame T D hT
  exact ⟨d + 1, U, Y, A, hGen, hY, hA⟩

end EValuesFactorization
