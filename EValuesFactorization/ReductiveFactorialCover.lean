import EValuesFactorization.ReductiveChartFactorialCover
import EValuesFactorization.ActualCartanCoverLattice
import EValuesFactorization.ActualPrincipalGaussChart
import Mathlib.Algebra.Lie.CartanExists
import WideE.ReductiveCartanTorus
import WideE.RootBaseExistence

/-! A reductive Hopf group admits a finite étale factorial cover from its actual matrix and Cartan. -/

namespace EValuesFactorization

noncomputable section

open Function LieAlgebra LieAlgebra.IsKilling LieModule WideE
open scoped Matrix TensorProduct

variable {k H ι : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing H] [HopfAlgebra k H] [IsDomain H] [Algebra.FiniteType k H]
  [Fintype ι] [DecidableEq ι]

local notation "g" => hopfInvariantDerivations k H

set_option maxHeartbeats 6500000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- The literal reductive Hopf algebra embeds by a finite étale Hopf map in
an integral finite-type Hopf algebra factorial after extending scalars to
any field. The cover is constructed using the principal chart of the
diagonalized faithful representation. -/
theorem exists_finiteEtaleFactorialCover_of_reductiveMatrix
    (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
    (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => U.val ij.1 ij.2) = ⊤)
    (S : LieIdeal k g) [IsKilling k S] (hCompl : IsCompl S (center k g))
    (hNil : ∀ x ∈ center k g, IsNilpotent (hopfLieMatrix U.val x) → x = 0) :
    HasFactorialEtaleCover k H := by
  classical
  letI : FiniteDimensional k (HopfCotangent k H) := hopfCotangent_finiteDimensional k H
  let Θ := hopfLieVectorInvariantDerivations (k := k) (H := H)
  letI : FiniteDimensional k g := Θ.finiteDimensional
  letI : FiniteDimensional k S := FiniteDimensional.of_injective S.toSubmodule.subtype Subtype.val_injective
  obtain ⟨x, hx⟩ := LieAlgebra.exists_isCartanSubalgebra_engel (K := k) (L := S)
  let C := LieSubalgebra.engel k x
  letI : C.IsCartanSubalgebra := hx
  letI : IsTriangularizable k C S := inferInstance
  obtain ⟨b⟩ := rootSystem_nonempty_base (LieAlgebra.IsKilling.rootSystem C)
  obtain ⟨l₀, r₀, P₀, d, π, hπ, hTorus, hLift₀, rank, ⟨basis⟩⟩ :=
    exists_diagonalTorus_of_reductiveCartan U hΔ hε hGen hNil S hCompl C
  let V := conjugateMatrixUnit P₀ U
  obtain ⟨hΔV, hεV⟩ := conjugateMatrixUnit_hopf P₀ U hΔ hε
  have hGenV := conjugateMatrixUnit_generating P₀ U hGen
  let Λ := diagonalCharacterLattice d
  let Q := diagonalWeightAlgebra k d
  letI : NoZeroSMulDivisors ℤ k := NoZeroSMulDivisors.int_of_charZero k k
  letI : Module.Free ℤ Λ := Module.Free.of_basis basis
  letI : Module.Finite ℤ Λ := Module.Finite.of_basis basis
  let toAdd : Q ≃ₐ[k] AddMonoidAlgebra k Λ :=
    (AddMonoidAlgebra.toMultiplicativeAlgEquiv (R := k) (k := k) (G := Λ)).symm
  let eT := toAdd.trans (AddMonoidAlgebra.domCongr k k basis.repr.toAddEquiv)
  letI : IsDomain Q := Equiv.isDomain eT.toRingEquiv
  have hOff (a j : ι) (h : a ≠ j) : π (V.val a j) = 0 := (hTorus a j).trans (if_neg h)
  have hLift (z : C) : ∃ v : hopfInvariantDerivations k Q, hopfInvariantDerivationsMap π v = S.incl z := by
    simpa only [cartanCenterDirection, ZeroMemClass.coe_zero, add_zero] using hLift₀ z 0
  have hCenter (z : center k g) : ∃ v : hopfInvariantDerivations k Q,
      hopfInvariantDerivationsMap π v = z.val := by
    simpa only [cartanCenterDirection, ZeroMemClass.coe_zero, zero_add] using hLift₀ 0 z
  obtain ⟨ν₀, m, hm, hν₀, hExt⟩ := exists_actualCartanCoverLattice
    V hΔV hεV hGenV S C b d π hTorus hLift
  obtain ⟨w, hDiag, hεf, l, r, chart, ⟨cL⟩, ⟨cR⟩, hChart⟩ :=
    exists_actualPrincipalGaussChart V hΔV hεV hGenV S C b hCompl π hπ hOff hLift hCenter
  let f := blockLeadingDetProduct (OrderDual.toDual ∘ w : ι → ℤᵒᵈ) V.val
  have hf : Bialgebra.counitAlgHom k H f ≠ 0 := hεf.trans_ne one_ne_zero
  let v := simpleCorootPairingMap ν₀
  let W' := CorootCharacterExtension v m
  let incl : Λ →+ W' := (corootCharacterInclusion v m).toAddMonoidHom
  let ν := extendedCorootPairingCoordinate v m
  let lattice : PrimitiveLatticeChart k Λ W' b.support incl ν :=
    primitiveLatticeChart (k := k) ν₀ m hm hExt
  have hPair (s : b.support) (i : ι) : (ν s (incl (diagonalCharacter d i)) : k) =
      hopfLieMatrix V.val (S.incl ((LieAlgebra.IsKilling.rootSystem C).coroot s.val : C)) i i :=
    (congrArg (fun z : ℤ => (z : k))
      (extendedCorootPairingCoordinate_inclusion v m s (diagonalCharacter d i))).trans (hν₀ s i)
  exact exists_finiteEtaleFactorialCover_of_primitiveChart
    (k := k) (H := H) (W' := W') V hΔV hεV hGenV S C b w hDiag hCompl d π hπ hTorus hLift hCenter
    basis incl ν lattice hPair f hf l r cL cR chart hChart

end

end EValuesFactorization
