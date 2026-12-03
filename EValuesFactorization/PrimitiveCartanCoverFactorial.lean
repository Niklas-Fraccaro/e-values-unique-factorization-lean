import EValuesFactorization.ActualSplitTorusWeightBasis
import EValuesFactorization.CartanBaseTransport
import EValuesFactorization.CoveredCartanCharacterPairing
import EValuesFactorization.HopfDominantDifferential
import EValuesFactorization.PrimitiveStageFromCartan
import WideE.AffineGroupRepresentation

/-! Factoriality of the actual affine Hopf cover associated to a primitive Cartan enlargement. -/

namespace EValuesFactorization

noncomputable section

open Function LieAlgebra LieAlgebra.IsKilling LieModule WideE
open scoped Matrix TensorProduct

universe u

attribute [local instance] tensorProduct_isDomain_of_isAlgClosed

variable {k H H' W W' K : Type u} {ι : Type*} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [CommRing H'] [HopfAlgebra k H'] [IsDomain H'] [Algebra.FiniteType k H']
  [CommRing K] [Algebra k K] [IsDomain K] [IsNoetherianRing K] [UniqueFactorizationMonoid K]
  [AddCommGroup W] [AddCommGroup W'] [NoZeroSMulDivisors ℤ W'] [Fintype ι] [DecidableEq ι]

local notation "g" => hopfInvariantDerivations k H
local notation "g'" => hopfInvariantDerivations k H'

set_option maxHeartbeats 6500000 in
/-- An actual Hopf cover with unchanged Lie algebra and a torus that realizes
the primitive lattice enlargement is factorial over factorial coefficients. -/
theorem uniqueFactorizationMonoid_tensor_of_primitiveCartanCover
    (U : Matrix ι ι H)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U i j) = ∑ l, U i l ⊗ₜ[k] U l j)
    (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => U ij.1 ij.2) = ⊤)
    (S : LieIdeal k g) [IsKilling k S] [FiniteDimensional k S]
    (C : LieSubalgebra k S) [C.IsCartanSubalgebra] [IsTriangularizable k C S]
    (b : (LieAlgebra.IsKilling.rootSystem C).Base) (hCompl : IsCompl S (center k g))
    (d : ι → W) (π : H →ₐc[k] diagonalWeightAlgebra k d) (hπ : Surjective π)
    (hTorus : ∀ i j, π (U i j) = if i = j then diagonalWeightMonomial k d i else 0)
    (hLift : ∀ z : C, ∃ v : hopfInvariantDerivations k (diagonalWeightAlgebra k d),
      hopfInvariantDerivationsMap π v = S.incl z)
    (hCenter : ∀ z : center k g, ∃ v : hopfInvariantDerivations k (diagonalWeightAlgebra k d),
      hopfInvariantDerivationsMap π v = z.val)
    (j : H →ₐc[k] H')
    (hj : Bijective (hopfLiePullback (A := k) (j : H →ₐ[k] H') (BialgHomClass.counitAlgHom_comp j)))
    (p : H' →ₐc[k] MonoidAlgebra k (Multiplicative W')) (hp : Surjective p)
    (i : diagonalCharacterLattice d →+ W') (hi : Injective i)
    (hSquare : p.comp j = (MonoidAlgebra.mapDomainBialgHom k i.toMultiplicative).comp π)
    (q : b.support → W' →+ ℤ) (χ : b.support → W')
    (hχ₁ : ∀ s, q s (χ s) = 1) (hχ₀ : ∀ s t, s ≠ t → q t (χ s) = 0)
    (hPair : ∀ s l, (q s (i (diagonalCharacter d l)) : k) =
      hopfLieMatrix U (S.incl ((LieAlgebra.IsKilling.rootSystem C).coroot s.val : C)) l l) :
    UniqueFactorizationMonoid (K ⊗[k] H') := by
  classical
  obtain ⟨n, M, hMΔ, hMε, hMGen⟩ := exists_generatingHopfMatrix k H'
  obtain ⟨P, d', E, π', hE, hπ', hπ'p, hTorus'⟩ :=
    exists_actualSplitTorus_weightBasis M hMΔ hMε hMGen p hp
  let V := conjugateMatrixUnit P M
  obtain ⟨hVΔ, hVε⟩ := conjugateMatrixUnit_hopf P M hMΔ hMε
  have hVGen := conjugateMatrixUnit_generating P M hMGen
  let Q := diagonalWeightAlgebra k d
  let Q' := diagonalWeightAlgebra k d'
  let a := E.symm.toAddMonoidHom.comp i
  have ha (v : diagonalCharacterLattice d) : (a v).val = i v :=
    (hE (E.symm (i v))).symm.trans (E.apply_symm_apply (i v))
  let φ : Q →ₐc[k] Q' := MonoidAlgebra.mapDomainBialgHom k a.toMultiplicative
  have hφ : Injective φ := Finsupp.mapDomain_injective (E.symm.injective.comp hi)
  have hφSquare : π'.comp j = φ.comp π := by
    rw [hπ'p, BialgHom.comp_assoc, hSquare, ← BialgHom.comp_assoc,
      ← MonoidAlgebra.mapDomainBialgHom_comp]
    rfl
  letI : Algebra.FiniteType k Q := Algebra.FiniteType.of_surjective inferInstance (π : H →ₐ[k] Q) hπ
  letI : Algebra.FiniteType k Q' := Algebra.FiniteType.of_surjective inferInstance (π' : H' →ₐ[k] Q') hπ'
  obtain ⟨r, ⟨B⟩⟩ := diagonalWeightLattice_exists_basis d'
  letI : UniqueSums (diagonalCharacterLattice d') :=
    (B.equivFun.toAddEquiv.uniqueSums_iff).mpr (inferInstance : UniqueSums (Fin r → ℤ))
  letI : IsDomain Q' := MonoidAlgebra.instIsDomainOfUniqueProds
  have hφLie := hopfLiePullback_surjective_of_injective φ hφ
  have hOff (l m : ι) (h : l ≠ m) : π (U l m) = 0 := (hTorus l m).trans (if_neg h)
  have hMatrix (t : b.support) :
      hopfLieMatrix U (S.incl ((LieAlgebra.IsKilling.rootSystem C).coroot t.val : C)) =
        Matrix.diagonal (fun l => (q t (i (diagonalCharacter d l)) : k)) := by
    let Z : C := (LieAlgebra.IsKilling.rootSystem C).coroot t.val
    obtain ⟨v, hv⟩ := hLift Z
    obtain ⟨x, hx⟩ := hopfLieMatrix_diagonal_of_coveringTorusLift U π hOff v
    rw [hv] at hx
    refine hx.trans (congrArg Matrix.diagonal (funext fun l => ?_))
    have hDiagAt := congrArg (fun A : Matrix ι ι k => A l l) hx
    exact (Matrix.diagonal_apply_eq x l).symm.trans (hDiagAt.symm.trans (hPair t l).symm)
  let e := hopfInvariantDerivationsEquiv_of_cotangentPullback j hj
  have hJ : Injective (hopfInvariantDerivationsMap j) := e.injective
  let S₀ := LieIdeal.comap e.toLieHom S
  let eS := lieIdealComapEquiv e S
  let C₀ := C.comap eS.toLieHom
  obtain ⟨hCompl₀, hK₀, hF₀, hC₀, hTr₀, hLift₀, hCenter₀⟩ :=
    reductiveCartanPullback_of_torusSquare j hj S hCompl C π π' φ hφSquare hφLie hLift hCenter
  letI : IsKilling k S₀ := hK₀
  letI : FiniteDimensional k S₀ := hF₀
  letI : C₀.IsCartanSubalgebra := hC₀
  letI : IsTriangularizable k C₀ S₀ := hTr₀
  let eC := lieSubalgebraComapEquiv eS C
  let heC : ∀ z : C₀, eS z.val = (eC z).val := fun _ => rfl
  let b₀ := pullbackCartanBase eS eC heC b
  let s := pullbackCartanBaseSupportEquiv eS eC heC b
  let G (t : b₀.support) : g' := S₀.incl ((LieAlgebra.IsKilling.rootSystem C₀).coroot t.val : C₀)
  have hG (t : b₀.support) : hopfInvariantDerivationsMap j (G t) =
      S.incl ((LieAlgebra.IsKilling.rootSystem C).coroot (s t).val : C) :=
    congrArg (fun z : C => S.incl z) (pullbackCartanBase_coroot eS eC heC b t)
  have hCoroot (t : b₀.support) : hopfLieMatrix V.val (G t) =
      Matrix.diagonal (fun l => (q (s t) (d' l) : k)) := by
    let ν := (q (s t)).comp i
    have hν (v : diagonalCharacterLattice d) : q (s t) ((a v).val) = ν v :=
      congrArg (q (s t)) (ha v)
    have hD : hopfLieMatrix U (hopfInvariantDerivationsMap j (G t)) =
        Matrix.diagonal (fun l => (ν (diagonalCharacter d l) : k)) :=
      (congrArg (hopfLieMatrix U) (hG t)).trans (hMatrix (s t))
    exact hopfLieMatrix_diagonal_of_transferredCartanPairing U V.val hΔ hGen d d' π π'
      hTorus hTorus' a j hJ hφSquare (G t) (q (s t)) ν hν hD
  have hPrimitive := primitivePairings_of_transferredCartanCharacters V.val d' E hE s G q χ hχ₁ hχ₀ hCoroot
  exact uniqueFactorizationMonoid_tensor_of_primitiveCartan V hVΔ hVε hVGen S₀ C₀ b₀ hCompl₀
    d' π' hπ' hTorus' hLift₀ hCenter₀ hPrimitive

end

end EValuesFactorization
