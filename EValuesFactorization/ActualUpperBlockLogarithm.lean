import EValuesFactorization.BlockUnitriangularCoordinates
import EValuesFactorization.PrincipalBlockLogarithms
import WideE.BlockExponential

/-! Points of the actual closed upper subgroup exponentiate the negative root span. -/

namespace EValuesFactorization

noncomputable section

open Function LieAlgebra LieAlgebra.IsKilling LieModule WideE
open scoped Matrix TensorProduct

universe u

variable {k H : Type u} {L ι : Type*} [Field k] [CharZero k]
  [CommRing H] [HopfAlgebra k H] [Fintype ι] [DecidableEq ι]
  [LieRing L] [LieAlgebra k L] [IsKilling k L] [FiniteDimensional k L]
  {C : LieSubalgebra k L} [C.IsCartanSubalgebra] [IsTriangularizable k C L]

local notation "Φ" => LieAlgebra.IsKilling.rootSystem C
local notation "g" => hopfInvariantDerivations k H

set_option maxHeartbeats 2100000 in
/-- The literal strict block Hopf quotient yields the matrix exponential of
a Lie element in the negative root span of the actual principal Cartan. -/
theorem exists_negativeRootLogarithm_of_actualUpper
    (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
    (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => U.val ij.1 ij.2) = ⊤)
    (F : L →ₗ⁅k⁆ g) (b : (Φ).Base) (w : ι → ℤ)
    (hDiag : hopfLieMatrix U.val (F (principalCartanElement b : L)) = Matrix.diagonal (fun i => (w i : k)))
    (hCompl : ∀ D : g, ∃ d z, z ∈ center k g ∧ D = F d + z)
    (p : H ⧸ blockUnitriangularIdeal w U.val →ₐ[k] k) :
    ∃ x ∈ ⨆ i : {i : C.root // -(Φ).root i ∈ AddSubmonoid.closure ((Φ).root '' b.support)},
      (rootSpace C (((Φ).root i.val : C →ₗ[k] k) : C → k)).toSubmodule,
      IsNilpotent (hopfLieMatrix U.val (F x)) ∧
      U.val.map (p.comp (Ideal.Quotient.mkₐ k (blockUnitriangularIdeal w U.val))) =
        IsNilpotent.exp (hopfLieMatrix U.val (F x)) := by
  let I := blockUnitriangularIdeal w U.val
  let Q := H ⧸ I
  let hI := blockUnitriangularIdeal_isHopf w U hΔ hε
  letI : HopfAlgebra k Q := hI.quotientHopf
  let q : H →ₐc[k] Q := hI.quotientBialgHom
  obtain ⟨e, he⟩ := exists_equivFin_of_weights w
  let P := blockUnitriangularQuotientPresentation w U hΔ hε hGen e he
  let D := hopfInvariantDerivationsMap q (P.logarithm p)
  let N := hopfLieMatrix U.val D
  have hCounit (a : H) :
      Bialgebra.counitAlgHom k H (D.val a) = Bialgebra.counitAlgHom k Q ((P.logarithm p).val (q a)) :=
    hopfInvariantDerivationsMap_counit q (P.logarithm p) a
  have hStrict (i j : ι) (hij : ¬w i < w j) : N i j = 0 := by
    have hEntry : q (U.val i j) = (1 : Matrix ι ι Q) i j :=
      (blockUnitriangular_iff_eq_one_on_nonstrict w _).mp
        (blockUnitriangular_quotientMatrix (k := k) w U) i j hij
    change Bialgebra.counitAlgHom k H (D.val (U.val i j)) = 0
    rw [hCounit, hEntry, Matrix.one_apply]
    split_ifs <;> simp
  have hNil : IsNilpotent N := isNilpotent_of_strictBlockTriangular w N hStrict
  obtain ⟨x, hx, hx'⟩ := exists_negativeRootLogarithm_of_strictUpper U hΔ hGen F b w hDiag hCompl D hStrict
  let E := Matrix.reindexAlgEquiv k k e
  have hN : hopfLieMatrix P.matrix.val (P.logarithm p) = E N := by
    apply Matrix.ext
    intro i j
    change Bialgebra.counitAlgHom k Q ((P.logarithm p).val (q (U.val (e.symm i) (e.symm j)))) =
      Bialgebra.counitAlgHom k H (D.val (U.val (e.symm i) (e.symm j)))
    exact (hCounit (U.val (e.symm i) (e.symm j))).symm
  have hLog : U.val.map (p.comp (Ideal.Quotient.mkₐ k I)) = IsNilpotent.exp N := by
    apply E.injective
    change P.matrix.val.map p = E (IsNilpotent.exp N)
    rw [IsNilpotent.map_exp hNil E, ← hN]
    exact P.pointMatrix_eq_exp_logarithm p
  refine ⟨x, hx, ?_, ?_⟩
  · rw [hx']
    exact hNil
  · rw [hx']
    exact hLog

end

end EValuesFactorization
