import EValuesFactorization.ReductiveQuotientCharacteristicLie
import EValuesFactorization.ReductiveInnerPolynomialPoint
import EValuesFactorization.PolynomialMatrixNormalizerTangent

/-! The descended additive action on the literal reductive derived Lie
algebra is implemented by an actual polynomial-valued point. -/

noncomputable section

open Function LieAlgebra WideE
open scoped Matrix Polynomial

namespace EValuesFactorization

universe u v

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing H] [HopfAlgebra k H] [IsDomain H] [Algebra.FiniteType k H]
  {ι : Type v} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 2400000 in
/-- The marked polynomial additive deck conjugation on the original
relative faithful matrices is inner after the actual reductive quotient,
on its derived Lie ideal. Its multiplier is regular over the polynomial
parameter ring and specializes to the counit at zero. -/
theorem exists_reductivePolynomialInnerPoint_of_matrixDeck
    (Q : UnitriangularKernelQuotient k H) (hQ : Q.HasReductiveMatrixData)
    (U : FiniteHopfMatrix k H ι) (hU : U.Generates)
    (G : (Matrix ι ι k[X])ˣ)
    (hOne : G.val.map (Polynomial.aeval (0 : k)) = 1)
    (hMul : ∀ t u : k, G.val.map (Polynomial.aeval (t + u)) =
      G.val.map (Polynomial.aeval t) * G.val.map (Polynomial.aeval u))
    (b : k → H →ₐc[k] H)
    (hConj : ∀ (t : k) (y : hopfInvariantDerivations k H),
      let M := hopfLieMatrixHom U.matrix.val U.comul
      let A := Units.map (Polynomial.aeval t).toRingHom.mapMatrix.toMonoidHom G
      A.val * M y * A.inv = M (hopfInvariantDerivationsMap (b t) y)) :
    letI := Q.isHopf.hopfAlgebra
    let f := hopfInvariantDerivationsMap Q.projection
    let E := hopfLieVectorInvariantDerivations (k := k) (H := Q.base)
    ∃ p : Q.base →ₐ[k] k[X],
      (Polynomial.aeval (0 : k)).comp p = Bialgebra.counitAlgHom k Q.base ∧
      (∀ (t : k) (y : hopfInvariantDerivations k H),
        f y ∈ derivedSeries k (hopfInvariantDerivations k Q.base) 1 →
        f (hopfInvariantDerivationsMap (b t) y) =
          E (hopfAdjoint ((Polynomial.aeval t).comp p) (E.symm (f y)))) ∧
      ∀ t u : k, hopfPointMul ((Polynomial.aeval t).comp p) ((Polynomial.aeval u).comp p) =
        (Polynomial.aeval (t + u)).comp p := by
  letI : HopfAlgebra k Q.base := Q.isHopf.hopfAlgebra
  letI : Algebra.FiniteType k Q.base := Q.finiteType
  letI : FiniteDimensional k (HopfCotangent k Q.base) := hopfCotangent_finiteDimensional k Q.base
  let E := hopfLieVectorInvariantDerivations (k := k) (H := Q.base)
  letI : FiniteDimensional k (hopfInvariantDerivations k Q.base) := E.finiteDimensional
  let f := hopfInvariantDerivationsMap Q.projection
  let g (t : k) := hopfInvariantDerivationsMap (b t)
  let M := hopfLieMatrixHom U.matrix.val U.comul
  let A (t : k) := Units.map (Polynomial.aeval t).toRingHom.mapMatrix.toMonoidHom G
  let L := hopfInvariantDerivations k H
  let R := hopfInvariantDerivations k Q.base
  letI : LieAlgebra ℚ L := inferInstanceAs (LieAlgebra ℚ (RestrictScalars ℚ k L))
  letI : LieAlgebra ℚ R := inferInstanceAs (LieAlgebra ℚ (RestrictScalars ℚ k R))
  have hConj' (t : k) (y : L) : (A t).val * M y * (A t).inv = M (g t y) := hConj t y
  have hM : Injective M := hopfLieMatrixHom_injective U.matrix.val U.comul hU
  let N := polynomialMatrixCoefficient 1 G.val
  have hNdef : N = Matrix.of (fun i j => (G.val i j).derivative.eval 0) := by
    apply Matrix.ext
    intro i j
    change (G.val i j).coeff 1 = (G.val i j).derivative.eval 0
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative, zero_add, Nat.cast_zero, zero_add, mul_one]
  obtain ⟨hN, hExp⟩ : IsNilpotent N ∧ G.val = polynomialMatrixExponential N := by
    rw [hNdef]
    exact polynomial_additive_matrix_eq_exponential G.val hOne hMul
  have hA (t : k) : (A t).val = IsNilpotent.exp (t • N) := by
    change G.val.map (Polynomial.aeval t) = _
    rw [hExp, polynomialMatrixExponential_eval N hN]
  have hAi (t : k) : (A t).inv = IsNilpotent.exp (-(t • N)) := by
    calc
      _ = (A t).inv * ((A t).val * IsNilpotent.exp (-(t • N))) := by
        rw [hA, (hN.smul t).exp_mul_exp_neg_self, mul_one]
      _ = _ := by rw [← mul_assoc, (A t).inv_val, one_mul]
  have hNeg (t : k) : (A (-t)).val = (A t).inv := by rw [hA, hAi, neg_smul]
  have hNegInv (t : k) : (A (-t)).inv = (A t).val := by
    have h := hNeg (-t)
    rw [neg_neg] at h
    exact h.symm
  have hg (t : k) : Surjective (g t) := by
    intro y
    refine ⟨g (-t) y, hM ?_⟩
    rw [← hConj' t (g (-t) y), ← hConj' (-t) y, hNeg, hNegInv]
    calc
      _ = ((A t).val * (A t).inv) * M y * ((A t).val * (A t).inv) := by simp only [mul_assoc]
      _ = _ := by rw [(A t).val_inv, one_mul, mul_one]
  have hf : Surjective f := hopfInvariantDerivationsMap_surjective_of_injective Q.projection Q.projection_injective
  have hNK (t : k) (y : hopfInvariantDerivations k H) (hy : f y = 0) : f (g t y) = 0 :=
    Q.reductiveLieKernel_preserved hQ (b t) (hg t) y hy
  have hNFull (y : hopfInvariantDerivations k H) : ⁅N, M y⁆ ∈ Set.range M := by
    change N * M y - M y * N ∈ Set.range M.toLinearMap
    exact commutator_polynomialMatrixTangent_mem_range M.toLinearMap hM G hOne (fun t x =>
      ⟨g t x, (hConj t x).symm⟩) y
  obtain ⟨D, hD, hAt⟩ := exists_nilpotent_lieDerivation_of_matrix_normalizer M hM N hN hNFull
  have hKer (y : hopfInvariantDerivations k H) (hy : f y = 0) : f (D y) = 0 := by
    let m : f.ker →ₗ[k] Matrix ι ι k := M.toLinearMap.comp f.ker.incl.toLinearMap
    have hm : Injective m := hM.comp Subtype.val_injective
    have hNorm (t : k) (z : f.ker) :
        (A t).val * m z * (A t).inv ∈ Set.range m :=
      ⟨⟨g t z.val, LieHom.mem_ker.mpr (hNK t z.val (LieHom.mem_ker.mp z.property))⟩,
        (hConj t z.val).symm⟩
    let z : f.ker := ⟨y, LieHom.mem_ker.mpr hy⟩
    have hz := commutator_polynomialMatrixTangent_mem_range m hm G hOne hNorm z
    obtain ⟨w, hw⟩ := hz
    have he : w.val = D y := hM ((show M w.val = ⁅N, M y⁆ from hw).trans (hAt y).symm)
    exact he ▸ LieHom.mem_ker.mp w.property
  obtain ⟨δ, hδ, hRelation⟩ := exists_lieDerivation_factor_of_stable_kernel f hf D hD hKer
  let S := derivedSeries k (hopfInvariantDerivations k Q.base) 1
  letI : FiniteDimensional k S := FiniteDimensional.of_injective S.toSubmodule.subtype Subtype.val_injective
  letI : LieAlgebra ℚ S := inferInstanceAs (LieAlgebra ℚ (RestrictScalars ℚ k S))
  obtain ⟨⟨J, hJ, hComp⟩, ⟨κ, _, _, V, hV, _⟩, _⟩ := hQ
  letI : IsKilling k J := hJ
  letI : IsKilling k S := by
    change IsKilling k (derivedSeries k (hopfInvariantDerivations k Q.base) 1)
    rw [reductiveDerived_eq_killingComplement J hComp]
    exact hJ
  let δₛ := lieDerivationDerivedRestriction δ
  have hδₛ := lieDerivationDerivedRestriction_nilpotent δ hδ
  let basis := Module.finBasis k (HopfCotangent k Q.base)
  obtain ⟨p, hp₀, hp, hMulP⟩ := exists_hopfPolynomialInnerPoint_of_derivedDerivation basis V hV δₛ hδₛ
  refine ⟨p, hp₀, fun t y hy => ?_, hMulP⟩
  let z : S := ⟨f y, hy⟩
  have hG : g t y = IsNilpotent.exp (t • D.toLinearMap) y := by
    apply hM
    rw [← hConj' t y, hA, hAi]
    exact matrixNormalizer_conjugation_eq_derivation_exp M N hN D hD hAt t y
  have hQInter : (t • δ.toLinearMap).comp f.toLinearMap = f.toLinearMap.comp (t • D.toLinearMap) := by
    apply LinearMap.ext
    intro x
    change t • δ (f x) = f (t • D x)
    rw [hRelation, LieHom.map_smul]
  have hQExp := DFunLike.congr_fun
    (Module.End.commute_exp_left_of_commute (hD.smul t) (hδ.smul t) hQInter) y
  have hSInter : (t • δ.toLinearMap).comp S.incl.toLinearMap =
      S.incl.toLinearMap.comp (t • δₛ.toLinearMap) := rfl
  have hSExp := DFunLike.congr_fun
    (Module.End.commute_exp_left_of_commute (hδₛ.smul t) (hδ.smul t) hSInter) z
  have hp' := hp t z
  rw [hopfAdjointInvariantDerivationsLieEquiv_apply] at hp'
  change f (g t y) = E (hopfAdjoint ((Polynomial.aeval t).comp p) (E.symm z.val))
  rw [hG]
  exact hQExp.symm.trans (hSExp.trans hp'.symm)

end EValuesFactorization
