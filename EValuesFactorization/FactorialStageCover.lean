import EValuesFactorization.CompatibleReductiveQuotientTower
import EValuesFactorization.FactorialRelativeEtaleCover
import EValuesFactorization.ReductiveFactorialCover

/-! An actual affine group stage admits a finite étale factorial Hopf cover. -/

namespace EValuesFactorization

noncomputable section

open Function LieAlgebra WideE
open scoped Matrix TensorProduct

attribute [local instance] tensorProduct_isDomain_of_isAlgClosed

variable {k H : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing H] [HopfAlgebra k H] [IsDomain H] [Algebra.FiniteType k H]

set_option maxHeartbeats 2400000 in
/-- The literal reductive quotient of a finite-type Hopf domain gives an
actual finite étale cover that is integral and factorial over all scalar fields. -/
theorem exists_factorialEtaleStageCover :
    ∃ (P : Type) (R : CommRing P),
      letI : CommRing P := R
      ∃ (I : HopfAlgebra k P) (hDom : IsDomain P),
        letI : Algebra k P := I.toBialgebra.toAlgebra
        letI : HopfAlgebra k P := I
        letI : IsDomain P := hDom
        Algebra.FiniteType k P ∧
        ∃ i : H →ₐc[k] P, Injective i ∧ (i : H →ₐ[k] P).toRingHom.Finite ∧
          (letI : Algebra H P := (i : H →ₐ[k] P).toRingHom.toAlgebra; Algebra.Etale H P) ∧
          ∀ (K : Type) [Field K] [Algebra k K], UniqueFactorizationMonoid (K ⊗[k] P) := by
  obtain ⟨Q, hQ⟩ := UnitriangularKernelQuotient.exists_reductiveMatrixData (k := k) (H := H)
  letI : HopfAlgebra k Q.base := Q.isHopf.hopfAlgebra
  letI : Algebra.FiniteType k Q.base := Q.finiteType
  obtain ⟨⟨J, hK, hComp⟩, ⟨ι, _, _, M, hGen, hDiag⟩, _⟩ := hQ
  letI : IsKilling k J := hK
  have hNil (D : hopfInvariantDerivations k Q.base) (hD : D ∈ center k _)
      (hN : IsNilpotent (hopfLieMatrix M.matrix.val D)) : D = 0 := by
    obtain ⟨d, hd⟩ := hDiag D hD
    obtain ⟨n, hn⟩ := hN
    rw [hd, Matrix.diagonal_pow] at hn
    have hd₀ (a : ι) : d a = 0 := by
      have h := congrArg (fun M : Matrix ι ι k => M a a) hn
      change (Matrix.diagonal (d ^ n)) a a = (0 : Matrix ι ι k) a a at h
      rw [Matrix.diagonal_apply_eq, Matrix.zero_apply] at h
      exact IsNilpotent.eq_zero ⟨n, h⟩
    apply hopfLieMatrixHom_injective M.matrix.val M.comul hGen
    change hopfLieMatrix M.matrix.val D = (hopfLieMatrixHom M.matrix.val M.comul) 0
    rw [LieHom.map_zero, hd, funext hd₀, Matrix.diagonal_zero]
  obtain ⟨B, RB, IB, hBDom, hBType, j, hj, hFin, hEtale, hFactorial⟩ :=
    show HasFactorialEtaleCover k Q.base from
      exists_finiteEtaleFactorialCover_of_reductiveMatrix M.matrix M.comul M.counit hGen J hComp hNil
  letI : CommRing B := RB
  letI : IsDomain B := hBDom
  letI : Algebra k B := IB.toBialgebra.toAlgebra
  letI : HopfAlgebra k B := IB
  letI : Algebra.FiniteType k B := hBType
  obtain ⟨n, ⟨U⟩⟩ := Q.unitriangular
  exact exists_factorialRelativeEtaleCover j hj hFin hEtale Q.projection Q.projection_injective U hFactorial

end

end EValuesFactorization
