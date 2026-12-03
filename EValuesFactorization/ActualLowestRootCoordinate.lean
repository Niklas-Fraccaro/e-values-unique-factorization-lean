import EValuesFactorization.ActualUpperBlockFiltration
import EValuesFactorization.LowestRootPrimitiveCoordinate

/-! The lowest negative-root coordinate on the literal strict upper quotient. -/

namespace EValuesFactorization

noncomputable section

open Function LieAlgebra LieAlgebra.IsKilling LieModule WideE
open scoped Matrix Polynomial TensorProduct
universe u

variable {k H : Type u} {L ι : Type*} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [Fintype ι] [DecidableEq ι]
  [LieRing L] [LieAlgebra k L] [IsKilling k L] [FiniteDimensional k L]
  {C : LieSubalgebra k L} [C.IsCartanSubalgebra] [IsTriangularizable k C L]

local notation "Φ" => LieAlgebra.IsKilling.rootSystem C
local notation "g" => hopfInvariantDerivations k H
local notation "Mat" => Matrix ι ι k

set_option maxHeartbeats 2300000 in
/-- The first principal-weight coordinate on the literal strict quotient
is primitive and restricts to the parameter of its selected root curve. -/
theorem actualLowestRootCoordinate
    (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
    (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => U.val ij.1 ij.2) = ⊤)
    (F : L →ₗ⁅k⁆ g) (b : (Φ).Base) (w : ι → ℤ)
    (hDiag : hopfLieMatrix U.val (F (principalCartanElement b : L)) = Matrix.diagonal (fun i => (w i : k)))
    (hCompl : ∀ D : g, ∃ d z, z ∈ center k g ∧ D = F d + z)
    (ℓ : Mat →ₗ[k] k)
    (hDeep : ∀ X ∈ kostantWeightFiltration (k := k)
      (hopfLieMatrix U.val (F (principalCartanElement b : L))) 2, ℓ X = 0)
    (E : Mat) (hE : E ∈ kostantWeightFiltration (k := k)
      (hopfLieMatrix U.val (F (principalCartanElement b : L))) 1) (hℓ : ℓ E = 1)
    (γ : (H ⧸ blockUnitriangularIdeal w U.val) →ₐ[k] k[X])
    (hγ : ∀ t : k, U.val.map (((Polynomial.aeval t).comp γ).comp
        (Ideal.Quotient.mkₐ k (blockUnitriangularIdeal w U.val))) = IsNilpotent.exp (t • E)) :
    let I := blockUnitriangularIdeal w U.val
    let A := H ⧸ I
    letI : HopfAlgebra k A := (blockUnitriangularIdeal_isHopf w U hΔ hε).quotientHopf
    let ξ := matrixLinearCoordinate ℓ (U.val.map (Ideal.Quotient.mkₐ k I) - 1)
    Coalgebra.comul (R := k) ξ = ξ ⊗ₜ[k] (1 : A) + (1 : A) ⊗ₜ[k] ξ ∧
      Bialgebra.counitAlgHom k A ξ = 0 ∧ γ ξ = Polynomial.X := by
  let I := blockUnitriangularIdeal w U.val
  let A := H ⧸ I
  let hI := blockUnitriangularIdeal_isHopf w U hΔ hε
  letI : HopfAlgebra k A := hI.quotientHopf
  let α : H →ₐc[k] A := hI.quotientBialgHom
  let V := U.map (α : H →ₐ[k] A).toRingHom.mapMatrix.toMonoidHom
  have hVΔ (j l : ι) : Coalgebra.comul (R := k) (V.val j l) = ∑ m, V.val j m ⊗ₜ[k] V.val m l := by
    change Coalgebra.comul (R := k) (α (U.val j l)) = ∑ m, α (U.val j m) ⊗ₜ[k] α (U.val m l)
    have h := (CoalgHomClass.map_comp_comul_apply (R := k) α (U.val j l)).symm
    rw [hΔ, map_sum] at h
    simpa only [TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul] using h
  have hVε (j l : ι) : Coalgebra.counit (R := k) (V.val j l) = if j = l then 1 else 0 := by
    change Coalgebra.counit (R := k) (α (U.val j l)) = _
    rw [CoalgHomClass.counit_comp_apply, hε]
  let h := hopfLieMatrix U.val (F (principalCartanElement b : L))
  have hPt (p : A →ₐ[k] k) : V.val.map p - 1 ∈ kostantWeightFiltration (k := k) h 1 :=
    actualUpperPoint_sub_one_mem_principalFiltration U hΔ hε hGen F b w hDiag hCompl p
  letI : Algebra.FiniteType k A := Algebra.FiniteType.of_surjective inferInstance
    (α : H →ₐ[k] A) (Ideal.Quotient.mkₐ_surjective k I)
  obtain ⟨o, ho⟩ := exists_equivFin_of_weights w
  obtain ⟨_, ⟨χ⟩⟩ := blockUnitriangularQuotient_polynomial w U hΔ hε hGen o ho
  letI : IsDomain A := Equiv.isDomain χ.symm.toRingEquiv
  exact lowestRootPrimitiveCoordinate V hVΔ hVε h ℓ hDeep hPt E hE hℓ γ hγ

end

end EValuesFactorization
