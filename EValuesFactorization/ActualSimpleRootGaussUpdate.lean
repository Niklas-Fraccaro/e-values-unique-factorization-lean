import EValuesFactorization.ActualSimpleRootGaussData
import EValuesFactorization.ActualTorusRootConjugation
import EValuesFactorization.LiftedCorootPoint
import EValuesFactorization.RootGaussChartUpdate
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-! The actual positive simple root curves update the enlarged literal Gauss chart. -/

namespace EValuesFactorization

noncomputable section

open Function LieAlgebra LieAlgebra.IsKilling LieModule WideE
open scoped Matrix Polynomial TensorProduct
universe u

variable {k H W : Type u} {J W' ι η : Type*}
  [Field k] [CharZero k] [IsAlgClosed k] [Field J] [CharZero J] [Algebra k J]
  [CommRing H] [HopfAlgebra k H] [IsDomain H] [Algebra.FiniteType k H]
  [AddCommGroup W] [AddCommGroup W'] [Fintype ι] [DecidableEq ι] [Fintype η] [DecidableEq η]

local notation "g" => hopfInvariantDerivations k H
local notation "Φ" => LieAlgebra.IsKilling.rootSystem
local notation "T" => AddMonoidAlgebra k W'
local notation "exp" => IsNilpotent.exp

set_option maxHeartbeats 1300000 in
omit [IsAlgClosed k] [IsDomain H] [Algebra.FiniteType k H] in
private theorem affineExponential_add_and_zero
    (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
    (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => U.val ij.1 ij.2) = ⊤)
    (x : k → H →ₐ[k] k) (N : Matrix ι ι k) (hN : IsNilpotent N)
    (hx : ∀ a, U.val.map (x a) = exp (a • N)) :
    (∀ a b, hopfPointMul (x a) (x b) = x (a + b)) ∧ x 0 = hopfPointOne := by
  letI : Group (H →ₐ[k] k) := hopfPointGroup
  let M := hopfPointMatrix (A := k) U hΔ hε
  have hFaithful {p q : H →ₐ[k] k} (h : U.val.map p = U.val.map q) : p = q := by
    apply AlgHom.ext_of_adjoin_eq_top hGen
    rintro _ ⟨⟨j, l⟩, rfl⟩
    exact congrArg (fun A : Matrix ι ι k => A j l) h
  constructor
  · intro a b
    apply hFaithful
    have hMul : U.val.map (hopfPointMul (x a) (x b)) = U.val.map (x a) * U.val.map (x b) :=
      congrArg Units.val (map_mul M (x a) (x b))
    have hComm : Commute (a • N) (b • N) := ((Commute.refl N).smul_left a).smul_right b
    rw [hMul, hx a, hx b, hx (a + b), add_smul, IsNilpotent.exp_add_of_commute hComm (hN.smul a) (hN.smul b)]
  · apply hFaithful
    have hOne : U.val.map (hopfPointOne : H →ₐ[k] k) = 1 := congrArg Units.val (map_one M)
    rw [hx, zero_smul, IsNilpotent.exp_zero, hOne]

set_option maxHeartbeats 3000000 in
/-- The actual positive simple root family alters the first and last
unipotent factors by the rank-one Gauss formula. Its torus multiplier is
the chosen lifted coroot of the enlarged character lattice. -/
theorem exists_actualSimpleRootGaussUpdate
    (c : Basis η k (HopfCotangent k H)) (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
    (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => U.val ij.1 ij.2) = ⊤)
    (S : LieIdeal k g) [IsKilling k S] [FiniteDimensional k S]
    (C : LieSubalgebra k S) [C.IsCartanSubalgebra] [IsTriangularizable k C S]
    (b : (Φ C).Base) (w : ι → ℤ)
    (hDiag : hopfLieMatrix U.val (S.incl (principalCartanElement b : S)) = Matrix.diagonal (fun i => (w i : k)))
    (hCartanDiagonal : ∀ z : C, ∃ d : ι → k, hopfLieMatrix U.val (S.incl z) = Matrix.diagonal d)
    (hCompl : ∀ D : g, ∃ d z, z ∈ center k g ∧ D = S.incl d + z)
    (d : ι → W) [IsDomain (diagonalWeightAlgebra k d)]
    (πD : H →ₐc[k] diagonalWeightAlgebra k d) (hπD : Surjective πD)
    (hTorus : ∀ i j, πD (U.val i j) = if i = j then diagonalWeightMonomial k d i else 0)
    (incl : diagonalCharacterLattice d →+ W') (j : diagonalWeightAlgebra k d →ₐc[k] T)
    (hIncl : ∀ a : diagonalCharacterLattice d,
      j (MonoidAlgebra.of k _ (Multiplicative.ofAdd a)) = AddMonoidAlgebra.single (incl a) 1)
    (i : b.support) (ν : W' →+ ℤ)
    (hPair : ∀ l, (ν (incl (diagonalCharacter d l)) : k) =
      hopfLieMatrix U.val (S.incl ((Φ C).coroot i.val : C)) l l) :
    let w' := (OrderDual.toDual ∘ w : ι → ℤᵒᵈ)
    let I := blockUnitriangularIdeal w U.val
    let I' := blockUnitriangularIdeal w' U.val
    let A := H ⧸ I
    let P := H ⧸ I'
    let hL := blockUnitriangularIdeal_isHopf w U hΔ hε
    let hR := blockUnitriangularIdeal_isHopf w' U hΔ hε
    letI : HopfAlgebra k A := hL.quotientHopf
    letI : HopfAlgebra k P := hR.quotientHopf
    let πL : H →ₐc[k] A := hL.quotientBialgHom
    let πR : H →ₐc[k] P := hR.quotientBialgHom
    ∃ (ξ : A) (γ : P →ₐ[k] k[X]),
      let x (t : k) := ((Polynomial.aeval t).comp γ).comp (πR : H →ₐ[k] P)
      let xJ (t : J) := ((Polynomial.aeval t).comp γ).comp (πR : H →ₐ[k] P)
      Bialgebra.counitAlgHom k A ξ = 0 ∧
      (∃ e ∈ rootVectorSpace i.val, e ≠ 0 ∧ ∀ t : k,
        U.val.map (x t) = exp (t • hopfLieMatrix U.val (S.incl e))) ∧
      (∀ a b, hopfPointMul (x a) (x b) = x (a + b)) ∧ x 0 = hopfPointOne ∧
      ∀ (L : A →ₐ[k] J) (D : T →ₐ[k] J) (R : P →ₐ[k] J) (a : J) (v : Jˣ),
        (v : J) = 1 + a * L ξ →
        ∃ (L' : A →ₐ[k] J) (R' : P →ₐ[k] J), L' ξ = L ξ / ↑v ∧
          hopfPointMul (xJ a)
            ((tripleChartPoint L (D.comp (j : diagonalWeightAlgebra k d →ₐ[k] T)) R).comp
              (tripleHopfProduct πL πD πR)) =
          (tripleChartPoint L'
            ((hopfPointMul (latticeCorootPoint ν v) D).comp (j : diagonalWeightAlgebra k d →ₐ[k] T))
            R').comp (tripleHopfProduct πL πD πR) := by
  let w' := (OrderDual.toDual ∘ w : ι → ℤᵒᵈ)
  let I := blockUnitriangularIdeal w U.val
  let I' := blockUnitriangularIdeal w' U.val
  let A := H ⧸ I
  let P := H ⧸ I'
  let Q := diagonalWeightAlgebra k d
  let hL := blockUnitriangularIdeal_isHopf w U hΔ hε
  let hR := blockUnitriangularIdeal_isHopf w' U hΔ hε
  letI : HopfAlgebra k A := hL.quotientHopf
  letI : HopfAlgebra k P := hR.quotientHopf
  let πL : H →ₐc[k] A := hL.quotientBialgHom
  let πR : H →ₐc[k] P := hR.quotientBialgHom
  obtain ⟨u, E, F, ξ, γx, γy, hu, ⟨e, he, he₀, hE, hBase⟩, hSl2, hEn, hFn, hx, hy,
    hξ, hξ₀, hYξ, hy₀, hyΔ, hClosed⟩ :=
    exists_actualSimpleRootGaussData (J := J) c U hΔ hε hGen S C b w hDiag hCartanDiagonal hCompl i
  let X := hopfLieMatrix U.val (S.incl e)
  let M : Matrix ι ι k →+* Matrix ι ι J := (algebraMap k J).mapMatrix
  have hM : Injective M := fun _ _ h => Matrix.ext fun j l =>
    (algebraMap k J).injective (congrArg (fun A : Matrix ι ι J => A j l) h)
  have hN : IsNilpotent X := by
    obtain ⟨r, hr⟩ := hEn
    refine ⟨r, hM ?_⟩
    rw [map_pow, map_zero, show M X = E from hE.symm, hr]
  let x (t : k) := ((Polynomial.aeval t).comp γx).comp (πR : H →ₐ[k] P)
  obtain ⟨hAdd, hZero⟩ := affineExponential_add_and_zero U hΔ hε hGen x X hN hBase
  obtain ⟨χ, hχ⟩ :=
    exists_actualTorusRootCharacter U hΔ hGen S C hCartanDiagonal hCompl d πD hπD hTorus e he₀
      (fun z => (Φ C).root i.val z) (lie_eq_smul_of_mem_rootSpace he)
  have hPairInt (l : ι) : ν (incl (diagonalCharacter d l)) = u l := by
    apply (show Function.Injective (Int.cast : ℤ → k) from Int.cast_injective)
    simpa only [hu, Matrix.diagonal_apply_eq] using hPair l
  have hz (v : Jˣ) :
      U.val.map (((latticeCorootPoint (k := k) ν v).comp (j : Q →ₐ[k] T)).comp (πD : H →ₐ[k] Q)) =
        integralWeightDiagonal u v := by
    apply Matrix.ext
    intro r l
    change latticeCorootPoint (k := k) ν v (j (πD (U.val r l))) = _
    rw [hTorus, integralWeightDiagonal, Matrix.diagonal_apply]
    split_ifs with h
    · change latticeCorootPoint (k := k) ν v
        (j (MonoidAlgebra.of k _ (Multiplicative.ofAdd (diagonalCharacter d r)))) = _
      rw [hIncl (diagonalCharacter d r), latticeCorootPoint_single, hPairInt]
    · rw [map_zero, map_zero]
  letI : Algebra.FiniteType k A := Algebra.FiniteType.of_surjective inferInstance
    (πL : H →ₐ[k] A) (Ideal.Quotient.mkₐ_surjective k I)
  obtain ⟨o, ho⟩ := exists_equivFin_of_weights w
  obtain ⟨_, ⟨eq⟩⟩ := blockUnitriangularQuotient_polynomial w U hΔ hε hGen o ho
  letI : IsDomain A := Equiv.isDomain eq.symm.toRingEquiv
  refine ⟨ξ, γx, hξ₀, ⟨e, he, he₀, hBase⟩, hAdd, hZero, ?_⟩
  intro L D R a v hv
  let δ := D.comp (j : Q →ₐ[k] T)
  let scale := δ (MonoidAlgebra.of k _ (Multiplicative.ofAdd (-χ)))
  have hX (t : J) : U.val.map ((Polynomial.aeval t).comp (γx.comp (πR : H →ₐ[k] P))) =
      exp (t • X.map (algebraMap k J)) := by
    rw [← AlgHom.comp_assoc, ← hE]
    exact hx t
  have hD (t : J) :
      hopfPointMul (((Polynomial.aeval t).comp γx).comp (πR : H →ₐ[k] P))
          (δ.comp (πD : H →ₐ[k] Q)) =
        hopfPointMul (δ.comp (πD : H →ₐ[k] Q))
          (((Polynomial.aeval (scale * t)).comp γx).comp (πR : H →ₐ[k] P)) := by
    simpa only [← AlgHom.comp_assoc] using
      rootPolynomial_mul_torusPoint_of_character U hΔ hε hGen d πD hTorus X
        (hE ▸ hEn) χ hχ (γx.comp (πR : H →ₐ[k] P)) hX δ t
  obtain ⟨L', hL', hUpdate⟩ := exists_rootGaussChartUpdate U hΔ hε hGen πL
    (Ideal.Quotient.mkₐ_surjective k I) πD πR j u E F hSl2 hEn hFn ξ hξ γx γy hYξ
    hy₀ hyΔ (latticeCorootPoint ν) hx hy hz hClosed L D R a scale v hv hD
  exact ⟨L', _, hL', hUpdate⟩

end

end EValuesFactorization
