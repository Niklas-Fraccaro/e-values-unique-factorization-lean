import EValuesFactorization.TorusCharacterRestriction
import Mathlib.Algebra.Lie.CartanExists
import Mathlib.Algebra.Polynomial.Degree.Units
import WideE.HopfPolynomialTangent

/-! Nilpotent tangent matrices are invisible to characters, and the Engel
subalgebra covers the Lie algebra modulo its derived ideal. -/

namespace EValuesFactorization

noncomputable section

open LieAlgebra WideE
open scoped Matrix Polynomial TensorProduct

section NilpotentTangent

variable {k H ι : Type*} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Fintype ι] [DecidableEq ι]

/-- Every regular unit has zero differential on a nilpotent tangent matrix.
Its pullback along the tangent's polynomial exponential is a constant unit. -/
theorem counit_derivation_unit_eq_zero_of_nilpotent_hopfLieMatrix
    (U : Matrix ι ι H)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U i j) = ∑ l, U i l ⊗ₜ[k] U l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U i j) = if i = j then 1 else 0)
    (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => U ij.1 ij.2) = ⊤)
    (D : hopfInvariantDerivations k H) (hN : IsNilpotent (hopfLieMatrix U D)) (u : Hˣ) :
    Bialgebra.counitAlgHom k H (D.val (u : H)) = 0 := by
  let N := hopfLieMatrix U D
  have hD : StrictEUnit.matrixDerivative D.val U = U * (algebraMap k H).mapMatrix N := by
    ext i j
    exact hopfInvariantDerivation_matrixCoefficient U hΔ D i j
  have hOne : U.map (Bialgebra.counitAlgHom k H) = 1 := Matrix.ext fun i j =>
    (hε i j).trans (Matrix.one_apply (i := i) (j := j)).symm
  obtain ⟨q, hq, hq0⟩ := exists_hopfPolynomialPoint_matrixExponential U hGen hOne D.val N hN hD
  obtain ⟨a, _, ha⟩ := Polynomial.isUnit_iff.mp (u.isUnit.map q)
  have hZero : q (D.val (u : H)) = 0 := by
    rw [← polynomialExponential_intertwines_derivation U hGen D.val N hN hD q hq,
      ← ha, Polynomial.derivative_C]
  have h := congrArg (Polynomial.aeval (0 : k)) hZero
  change ((Polynomial.aeval (0 : k)).comp q) (D.val (u : H)) = Polynomial.aeval (0 : k) 0 at h
  rw [hq0, map_zero] at h
  exact h

end NilpotentTangent

section Engel

variable {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]

/-- The generalized zero eigenspace of an adjoint map surjects onto the
abelianization of the Lie algebra. -/
theorem engelSubalgebra_sup_derived_eq_top (x : L) :
    (LieSubalgebra.engel k x).toSubmodule ⊔ (derivedSeries k L 1).toSubmodule = ⊤ := by
  let A := ad k L x
  have hFitting := A.isCompl_iSup_ker_pow_iInf_range_pow
  have hEngel : (⨆ n : ℕ, LinearMap.ker (A ^ n)) ≤ (LieSubalgebra.engel k x).toSubmodule :=
    iSup_le fun n _ h => (LieSubalgebra.mem_engel_iff k x _).mpr ⟨n, h⟩
  have hDerived : (⨅ n : ℕ, LinearMap.range (A ^ n)) ≤ (derivedSeries k L 1).toSubmodule := by
    refine (iInf_le _ 1).trans ?_
    rw [pow_one]
    rintro _ ⟨y, rfl⟩
    change ⁅x, y⁆ ∈ ⁅(⊤ : LieIdeal k L), (⊤ : LieIdeal k L)⁆
    exact LieSubmodule.lie_mem_lie (R := k) (LieSubmodule.mem_top x) (LieSubmodule.mem_top y)
  exact top_unique (hFitting.sup_eq_top ▸ sup_le_sup hEngel hDerived)

end Engel

end

end EValuesFactorization
