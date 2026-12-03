import EValuesFactorization.ActualPrimitiveBoundaryFactorial
import EValuesFactorization.ActualSimpleBoundaryPrimes
import EValuesFactorization.ActualSimpleGaussBoundaryCurve
import EValuesFactorization.CartanCorootPairingLift

/-! Factoriality of the literal reductive stage with a primitive Cartan lattice. -/

namespace EValuesFactorization

noncomputable section

open Function LieAlgebra LieAlgebra.IsKilling LieModule WideE
open scoped Matrix Polynomial TensorProduct
universe u

attribute [local instance] tensorProduct_isDomain_of_isAlgClosed

variable {k H W K : Type u} {ι η σ τ : Type*} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing H] [HopfAlgebra k H] [IsDomain H] [Algebra.FiniteType k H]
  [CommRing K] [Algebra k K] [IsDomain K] [IsNoetherianRing K] [UniqueFactorizationMonoid K]
  [AddCommGroup W] [Fintype ι] [DecidableEq ι] [Fintype η] [DecidableEq η] [Fintype σ] [Fintype τ]

local notation "g" => hopfInvariantDerivations k H
local notation "Points" => (H →ₐ[k] k)

set_option maxHeartbeats 4900000 in
/-- The literal reductive matrix stage is factorial after tensoring once
the chosen Cartan torus admits characters dual to the opposite simple
coroots. The chart, boundary curves, and prime equations are constructed
from the given literal stage. -/
theorem uniqueFactorizationMonoid_tensor_of_actualPrimitiveReductiveStage
    (c : Basis η k (HopfCotangent k H)) (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
    (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => U.val ij.1 ij.2) = ⊤)
    (S : LieIdeal k g) [IsKilling k S] [FiniteDimensional k S]
    (C : LieSubalgebra k S) [C.IsCartanSubalgebra] [IsTriangularizable k C S]
    (b : (LieAlgebra.IsKilling.rootSystem C).Base) (w : ι → ℤ)
    (hDiag : hopfLieMatrix U.val (S.incl (principalCartanElement b : S)) = Matrix.diagonal (fun i => (w i : k)))
    (hCartanDiagonal : ∀ z : C, ∃ d : ι → k, hopfLieMatrix U.val (S.incl z) = Matrix.diagonal d)
    (hCompl : ∀ D : g, ∃ d z, z ∈ center k g ∧ D = S.incl d + z)
    (d : ι → W) {rank : ℕ} (eQ : Basis (Fin rank) ℤ (diagonalCharacterLattice d))
    (π : H →ₐc[k] diagonalWeightAlgebra k d) (hπ : Surjective π)
    (hTorus : ∀ i j, π (U.val i j) = if i = j then diagonalWeightMonomial k d i else 0)
    (hLift : ∀ z : C, ∃ v : hopfInvariantDerivations k (diagonalWeightAlgebra k d),
      hopfInvariantDerivationsMap π v = S.incl z)
    (xL : σ → HopfLieVector k H k) (xR : τ → HopfLieVector k H k)
    (hxL : ∀ r i j, ¬w j < w i → hopfCotangentMatrix U.val (xL r) i j = 0)
    (hxR : ∀ r i j, ¬w i < w j → hopfCotangentMatrix U.val (xR r) i j = 0)
    (hSpan : Surjective fun z : (HopfLieVector k (diagonalWeightAlgebra k d) k) × (σ → k) × (τ → k) =>
      (∑ r, z.2.1 r • xL r) +
        hopfLiePullback (π : H →ₐ[k] diagonalWeightAlgebra k d) (BialgHomClass.counitAlgHom_comp π) z.1 +
        ∑ r, z.2.2 r • xR r)
    (hPrimitive : ∀ ν : b.support → diagonalCharacterLattice d →+ ℤ,
      (∀ i j, (ν i (diagonalCharacter d j) : k) =
        hopfLieMatrix U.val (S.incl (-(LieAlgebra.IsKilling.rootSystem C).coroot i.val : C)) j j) →
      ∃ χ : b.support → diagonalCharacterLattice d,
        (∀ i, ν i (χ i) = 1) ∧ ∀ i j, i ≠ j → ν j (χ i) = 0) :
    UniqueFactorizationMonoid (K ⊗[k] H) := by
  classical
  letI : Group Points := hopfPointGroup
  let Q := diagonalWeightAlgebra k d
  letI : Algebra.FiniteType k Q := Algebra.FiniteType.of_surjective inferInstance (π : H →ₐ[k] Q) hπ
  let eT : Q ≃ₐ[k] LaurentLattice (Fin rank) k :=
    (AddMonoidAlgebra.toMultiplicativeAlgEquiv
      (R := k) (k := k) (G := diagonalCharacterLattice d)).symm.trans
      (AddMonoidAlgebra.domCongr k k eQ.repr.toAddEquiv)
  letI : IsDomain Q := Equiv.isDomain eT.toRingEquiv
  let Rp (i : b.support) := Classical.choice
    (nonempty_actualBruhatRootFamily c U hΔ hε hGen S C hCartanDiagonal i.val)
  let n (i : b.support) := (Rp i).negativePoint 1 * (Rp i).positivePoint (-1) * (Rp i).negativePoint 1
  let Φ₀ := LieAlgebra.IsKilling.rootSystem C
  have hPair (i : b.support) :
      ∃ ν : diagonalCharacterLattice d →+ ℤ, ∀ j, (ν (diagonalCharacter d j) : k) =
        hopfLieMatrix U.val (S.incl (-Φ₀.coroot i.val : C)) j j := by
    obtain ⟨v, hv⟩ := hLift (-Φ₀.coroot i.val)
    obtain ⟨u, hu, _⟩ := (Rp i).coroot_weight
    have hπDiag (j : ι) : π (U.val j j) = diagonalWeightMonomial k d j := (hTorus j j).trans (if_pos rfl)
    have hU (j : ι) : hopfLieMatrix U.val (S.incl (-Φ₀.coroot i.val : C)) j j = (u j : k) :=
      (congrArg (fun M : Matrix ι ι k => M j j) hu).trans (Matrix.diagonal_apply_eq _ _)
    obtain ⟨ν, _, _, h⟩ := exists_diagonalWeightPairing_of_CartanLift U.val d π hπDiag
      (S.incl (-Φ₀.coroot i.val : C)) v hv u hU
    exact ⟨ν, h⟩
  choose ν hν using hPair
  obtain ⟨χ, hχ₁, hχ₀⟩ := hPrimitive ν hν
  have hχ (i j : b.support) : ν j (χ i) = (if i = j then 1 else 0 : ℤ) := by
    by_cases h : i = j
    · subst j
      rw [if_pos rfl]
      exact hχ₁ i
    · rw [if_neg h]
      exact hχ₀ i j h
  choose γ hCenter hGauss using fun i : b.support =>
    exists_actualSimpleGaussBoundaryCurve c U hΔ hε hGen S.incl b w hDiag i (Rp i) d
      (π : H →ₐ[k] Q) hTorus (ν i) (hν i)
  have hOff (i j : ι) (h : i ≠ j) : π (U.val i j) = 0 := (hTorus i j).trans (if_neg h)
  have hBlock (i j : ι) (h : w i ≠ w j) : π (U.val i j) = 0 := hOff i j fun e => h (congrArg w e)
  obtain ⟨P, hP, hDetect⟩ := exists_actualSimpleBoundaryPrimes_of_rootFamilies c U hΔ hε hGen S C b w
    hDiag hCartanDiagonal hCompl π hπ hOff xL xR hxL hxR hSpan Rp
  let wL : ι → ℤᵒᵈ := OrderDual.toDual ∘ w
  let IL := blockUnitriangularIdeal wL U.val
  let IR := blockUnitriangularIdeal w U.val
  let LQ := H ⧸ IL
  let RQ := H ⧸ IR
  let HL := blockUnitriangularIdeal_isHopf wL U hΔ hε
  let HR := blockUnitriangularIdeal_isHopf w U hΔ hε
  letI : HopfAlgebra k LQ := HL.quotientHopf
  letI : HopfAlgebra k RQ := HR.quotientHopf
  let πL : H →ₐc[k] LQ := HL.quotientBialgHom
  let πR : H →ₐc[k] RQ := HR.quotientBialgHom
  obtain ⟨eL, heL⟩ := exists_equivFin_of_weights wL
  obtain ⟨eR, heR⟩ := exists_equivFin_of_weights w
  obtain ⟨mL, ⟨cL⟩⟩ := blockUnitriangularQuotient_polynomial wL U hΔ hε hGen eL heL
  obtain ⟨mR, ⟨cR⟩⟩ := blockUnitriangularQuotient_polynomial w U hΔ hε hGen eR heR
  letI : IsDomain LQ := Equiv.isDomain cL.symm.toRingEquiv
  letI : IsDomain RQ := Equiv.isDomain cR.symm.toRingEquiv
  letI : Algebra.FiniteType k LQ := Algebra.FiniteType.of_surjective inferInstance
    (Ideal.Quotient.mkₐ k IL) Ideal.Quotient.mk_surjective
  letI : Algebra.FiniteType k RQ := Algebra.FiniteType.of_surjective inferInstance
    (Ideal.Quotient.mkₐ k IR) Ideal.Quotient.mk_surjective
  letI : IsDomain (LQ ⊗[k] Q) := tensorProduct_isDomain_of_isAlgClosed
  letI : IsDomain ((LQ ⊗[k] Q) ⊗[k] RQ) := tensorProduct_isDomain_of_isAlgClosed
  let d₀ := blockLeadingDetProduct w U.val
  choose yL hyL using fun j => exists_blockUnitriangularLieLift wL U hΔ hε (xL j) (hxL j)
  choose yR hyR using fun j => exists_blockUnitriangularLieLift w U hΔ hε (xR j) (hxR j)
  have hPullL (j : σ) : hopfLiePullback (πL : H →ₐ[k] LQ) (BialgHomClass.counitAlgHom_comp πL) (yL j) = xL j :=
    hyL j
  have hPullR (j : τ) : hopfLiePullback (πR : H →ₐ[k] RQ) (BialgHomClass.counitAlgHom_comp πR) (yR j) = xR j :=
    hyR j
  have hSpan₀ (t : HopfLieVector k H k) :
      ∃ (l : HopfLieVector k LQ k) (q : HopfLieVector k Q k) (r : HopfLieVector k RQ k),
        hopfLiePullback (πL : H →ₐ[k] LQ) (BialgHomClass.counitAlgHom_comp πL) l +
          hopfLiePullback (π : H →ₐ[k] Q) (BialgHomClass.counitAlgHom_comp π) q +
          hopfLiePullback (πR : H →ₐ[k] RQ) (BialgHomClass.counitAlgHom_comp πR) r = t := by
    obtain ⟨⟨q, l, r⟩, h⟩ := hSpan t
    refine ⟨∑ j, l j • yL j, q, ∑ j, r j • yR j, ?_⟩
    rw [map_sum, map_sum]
    simp only [map_smul, hPullL, hPullR]
    exact h
  obtain ⟨mulChart, hmChart⟩ := exists_tripleHopfMulChart w U hΔ hε hGen πL π πR
    Ideal.Quotient.mk_surjective hπ Ideal.Quotient.mk_surjective
    (blockUnitriangular_quotientMatrix (k := k) (β := ℤᵒᵈ) wL U) hBlock
    (blockUnitriangular_quotientMatrix (k := k) w U) hSpan₀
  have hd₀ : d₀ ≠ 0 := by
    let ε := Bialgebra.counitAlgHom k H
    have hεd : ε d₀ = 1 := by
      change ε.toRingHom (blockLeadingDetProduct w U.val) = 1
      rw [blockLeadingDetProduct_map w ε.toRingHom]
      have hU : U.val.map ε.toRingHom = 1 :=
        Matrix.ext fun i j => (hε i j).trans Matrix.one_apply.symm
      rw [hU, blockLeadingDetProduct]
      simp only [Matrix.toBlock_one_self, Matrix.det_one, Finset.prod_const_one]
    intro h
    exact zero_ne_one ((map_zero ε).symm.trans (h ▸ hεd))
  let cMid : LQ ⊗[k] Q ≃ₐ[k] MvPolynomial (Fin mL) Q :=
    ((Algebra.TensorProduct.comm k LQ Q).trans
      (Algebra.TensorProduct.congr (AlgEquiv.refl : Q ≃ₐ[k] Q) cL.symm)).trans
      ((MvPolynomial.algebraTensorAlgEquiv k Q).restrictScalars k)
  let cPoly : ((LQ ⊗[k] Q) ⊗[k] RQ) ≃ₐ[k] MvPolynomial (Fin mR) (MvPolynomial (Fin mL) Q) :=
    (Algebra.TensorProduct.congr cMid cR.symm).trans
      ((MvPolynomial.algebraTensorAlgEquiv k (MvPolynomial (Fin mL) Q)).restrictScalars k)
  let chart := (mulChart.trans cPoly).trans
    (MvPolynomial.mapAlgEquiv (Fin mR) (MvPolynomial.mapAlgEquiv (Fin mL) eT))
  letI : UniqueFactorizationMonoid (LaurentLattice (Fin rank) k) :=
    uniqueFactorizationMonoid_of_isLocalization (laurentMonomialDenominators (Fin rank) k)
  letI : IsNoetherianRing H := Algebra.FiniteType.isNoetherianRing k H
  letI : IsIntegrallyClosed H := isIntegrallyClosed_of_factorial_principalOpen k hd₀ (by
    letI : IsDomain (Localization.Away d₀) := away_isDomain hd₀
    exact MulEquiv.uniqueFactorizationMonoid
      (α := MvPolynomial (Fin mR) (MvPolynomial (Fin mL) (LaurentLattice (Fin rank) k)))
      (β := Localization.Away d₀) chart.symm.toMulEquiv inferInstance)
  have hL (p : Points) : BlockUnitriangular wL (U.val.map p) ↔
      ∃ q : LQ →ₐ[k] k, q.comp (πL : H →ₐ[k] LQ) = p := by
    constructor
    · intro h
      exact ⟨blockUnitriangularPointLift wL U.val p h, rfl⟩
    · rintro ⟨q, rfl⟩
      exact (blockUnitriangular_quotientMatrix (k := k) wL U).map q.toRingHom
  have hR (p : Points) : BlockUnitriangular w (U.val.map p) ↔
      ∃ q : RQ →ₐ[k] k, q.comp (πR : H →ₐ[k] RQ) = p := by
    constructor
    · intro h
      exact ⟨blockUnitriangularPointLift w U.val p h, rfl⟩
    · rintro ⟨q, rfl⟩
      exact (blockUnitriangular_quotientMatrix (k := k) w U).map q.toRingHom
  have hDualSpan : Surjective fun z : (HopfLieVector k Q k) × (τ → k) × (σ → k) =>
      (∑ r, z.2.1 r • xR r) +
        hopfLiePullback (π : H →ₐ[k] Q) (BialgHomClass.counitAlgHom_comp π) z.1 +
        ∑ r, z.2.2 r • xL r := by
    intro x
    obtain ⟨⟨q, l, r⟩, h⟩ := hSpan x
    refine ⟨(q, r, l), ?_⟩
    dsimp only at h ⊢
    rw [← h]
    abel
  have hPL := mem_blockBorel_iff_exists_orbitParameter wL U hΔ hε hGen π hπ
    (fun i j h => hBlock i j h) xR xL hxR hxL hDualSpan
  have hPR := mem_blockBorel_iff_exists_orbitParameter w U hΔ hε hGen π hπ hBlock xL xR hxL hxR hSpan
  exact uniqueFactorizationMonoid_tensor_of_actualPrimitiveBoundary w U hΔ hε d π hOff πL πR
    hL hR hPL hPR d₀ hd₀ chart mulChart hmChart ν χ hχ n γ hCenter hGauss P
    (fun i => (hP i).1) (fun i => (hP i).2) hDetect

end

end EValuesFactorization
