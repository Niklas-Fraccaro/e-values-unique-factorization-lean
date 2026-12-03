import EValuesFactorization.AbsoluteRelativeRestriction
import EValuesFactorization.ReductiveAbsoluteInnerMultiplier
import EValuesFactorization.RelativeConjugationLieNormalizer

/-! The regular inner multiplier uses the literal additive branch of the
absolute deck chart and the same original faithful matrix. -/

noncomputable section

open Function LieAlgebra WideE
open scoped BigOperators Matrix TensorProduct Polynomial

namespace EValuesFactorization

universe u v

variable {k G H : Type u} {σ ι C : Type*} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing G] [HopfAlgebra k G] [CommRing H] [HopfAlgebra k H] [IsDomain H]
  [Algebra.FiniteType k H] [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι] [Group C]

local instance absoluteDeckReductiveAbsolutePoints : Group (G →ₐ[k] k) := hopfPointGroup
local instance absoluteDeckReductiveRelativePoints : Group (H →ₐ[k] k) := hopfPointGroup

omit [CharZero k] [IsAlgClosed k] [IsDomain H] [Algebra.FiniteType k H]
  [Fintype σ] [DecidableEq σ] in
/-- Evaluating the polynomial additive restriction is the marked identity
cyclic branch with the relative counit point. -/
theorem absoluteDeckAdditiveRestriction_eq_polynomialDeckPoint
    (j : (σ → H[X]) ≃ₐ[k] G) (i₀ : σ) (t : k) :
    (Polynomial.aeval t).comp (absoluteDeckAdditiveRestriction j i₀) =
      (polynomialDeckPoint i₀ t (Bialgebra.counitAlgHom k H)).comp j.symm.toAlgHom := by
  rw [absoluteDeckAdditiveRestriction_apply_point]
  apply AlgHom.ext
  intro a
  let x := j.symm a i₀
  let f := Bialgebra.counitAlgHom k H
  change f (x.eval (algebraMap k H t)) = x.eval₂ f.toRingHom t
  calc
    _ = x.eval₂ f.toRingHom (f (algebraMap k H t)) :=
      (Polynomial.eval₂_hom (p := x) f.toRingHom (algebraMap k H t)).symm
    _ = _ := congrArg (fun y => x.eval₂ f.toRingHom y) (f.commutes t)

set_option maxHeartbeats 2100000 in
/-- The marked semidirect deck splitting gives the polynomial-valued point
of the same reductive quotient that realizes the additive inner action on
the derived Lie algebra. The original relative conjugation maps witnessing
that action are preserved. -/
theorem exists_absoluteDeckReductiveInnerMultiplier
    (Q : UnitriangularKernelQuotient k H) (hQ : Q.HasReductiveMatrixData)
    (j : (σ → H[X]) ≃ₐ[k] G) (i₀ : σ)
    (φ : C →* MulAut (H →ₐ[k] k)) (F : ((H →ₐ[k] k) ⋊[φ] C) ≃* (G →ₐ[k] k))
    (add : Multiplicative k →* C)
    (hRel : ∀ p : H →ₐ[k] k, F ⟨p, 1⟩ = (polynomialDeckPoint i₀ 0 p).comp j.symm.toAlgHom)
    (hA : ∀ t : k, F ⟨1, add (Multiplicative.ofAdd t)⟩ =
      (polynomialDeckPoint i₀ t (Bialgebra.counitAlgHom k H)).comp j.symm.toAlgHom)
    (U : FiniteHopfMatrix k G ι) (hU : U.Generates) :
    letI := Q.isHopf.hopfAlgebra
    let f := hopfInvariantDerivationsMap Q.projection
    let E := hopfLieVectorInvariantDerivations (k := k) (H := Q.base)
    ∃ (r : G →ₐc[k] H) (b : k → H →ₐc[k] H) (p : Q.base →ₐ[k] k[X]),
      (r : G →ₐ[k] H) = absoluteDeckRelativeRestriction j i₀ ∧ Surjective r ∧
      (∀ t : k, (b t : H →ₐ[k] H).comp (r : G →ₐ[k] H) =
        (tensorPoint ((Algebra.ofId k H).comp ((Polynomial.aeval t).comp (absoluteDeckAdditiveRestriction j i₀)))
          (r : G →ₐ[k] H)).comp (hopfConjugation k G)) ∧
      (Polynomial.aeval (0 : k)).comp p = Bialgebra.counitAlgHom k Q.base ∧
      (∀ (t : k) (y : hopfInvariantDerivations k H),
        f y ∈ derivedSeries k (hopfInvariantDerivations k Q.base) 1 →
        f (hopfInvariantDerivationsMap (b t) y) =
          E (hopfAdjoint ((Polynomial.aeval t).comp p) (E.symm (f y)))) ∧
      ∀ t u : k, hopfPointMul ((Polynomial.aeval t).comp p) ((Polynomial.aeval u).comp p) =
        (Polynomial.aeval (t + u)).comp p := by
  letI : HopfAlgebra k Q.base := Q.isHopf.hopfAlgebra
  obtain ⟨r, hr, hSurj⟩ := exists_absoluteRelativeBialgRestriction j i₀ φ F hRel
  let a (t : k) := (Polynomial.aeval t).comp (absoluteDeckAdditiveRestriction j i₀)
  let l := F.toMonoidHom.comp ((SemidirectProduct.inr (φ := φ)).comp add)
  have hl (t : k) : a t = l (Multiplicative.ofAdd t) := by
    change (Polynomial.aeval t).comp (absoluteDeckAdditiveRestriction j i₀) =
      F ⟨1, add (Multiplicative.ofAdd t)⟩
    rw [hA, absoluteDeckAdditiveRestriction_eq_polynomialDeckPoint]
  have hNorm (t : k) (p : H →ₐ[k] k) : ∃ q : H →ₐ[k] k,
      (tensorPoint (a t) (p.comp (r : G →ₐ[k] H))).comp (hopfConjugation k G) =
        q.comp (r : G →ₐ[k] H) := by
    refine ⟨(φ (add (Multiplicative.ofAdd t))) p, ?_⟩
    rw [hl]
    exact absoluteRelativeBialgRestriction_deckConjugation r φ F (fun q => by
      rw [hr, absoluteDeckRelativeRestriction_comp_point, ← hRel]
      rfl) (add (Multiplicative.ofAdd t)) p
  choose b hb using fun t => exists_relativeConjugationBialgHom r hSurj (a t) (hNorm t)
  let V := U.map r
  have hGenV : V.Generates := by
    change Algebra.adjoin k (Set.range fun ij : ι × ι =>
      (deckMatrixSpecialization (r : G →ₐ[k] H) U.matrix).val ij.1 ij.2) = ⊤
    rw [hr]
    exact absoluteDeckRelativeMatrix_generates j i₀ U.matrix hU
  let W := deckMatrixSpecialization (absoluteDeckAdditiveRestriction j i₀) U.matrix
  let ρ := hopfPointMatrix (A := k) U.matrix U.comul U.counit
  have hPoint (t : k) : Units.map (Polynomial.aeval t).toRingHom.mapMatrix.toMonoidHom W = ρ (a t) :=
    (deckMatrixSpecialization_comp (Polynomial.aeval t) (absoluteDeckAdditiveRestriction j i₀) U.matrix).symm
  have hOne : W.val.map (Polynomial.aeval (0 : k)) = 1 := by
    have h := hPoint 0
    have hL : l (Multiplicative.ofAdd (0 : k)) = 1 := map_one l
    rw [hl, hL, map_one] at h
    exact congrArg Units.val h
  have hMul (t u : k) : W.val.map (Polynomial.aeval (t + u)) =
      W.val.map (Polynomial.aeval t) * W.val.map (Polynomial.aeval u) := by
    change (deckMatrixSpecialization (Polynomial.aeval (t + u)) W).val =
      ((deckMatrixSpecialization (Polynomial.aeval t) W) *
        (deckMatrixSpecialization (Polynomial.aeval u) W)).val
    apply congrArg Units.val
    change (Units.map (Polynomial.aeval (t + u)).toRingHom.mapMatrix.toMonoidHom W) =
      (Units.map (Polynomial.aeval t).toRingHom.mapMatrix.toMonoidHom W) *
        (Units.map (Polynomial.aeval u).toRingHom.mapMatrix.toMonoidHom W)
    rw [hPoint, hPoint, hPoint, hl, hl, hl, ← map_mul ρ, ← map_mul l]
    rfl
  have hConj (t : k) (y : hopfInvariantDerivations k H) :
      let M := hopfLieMatrixHom V.matrix.val V.comul
      let A := Units.map (Polynomial.aeval t).toRingHom.mapMatrix.toMonoidHom W
      A.val * M y * A.inv = M (hopfInvariantDerivationsMap (b t) y) := by
    dsimp only
    rw [hPoint]
    exact relativeLieMatrix_conjugation r (a t) (b t) (hb t) U.matrix U.comul U.counit V.matrix rfl V.comul y
  obtain ⟨p, hp₀, hp, hMulP⟩ :=
    exists_reductivePolynomialInnerPoint_of_matrixDeck Q hQ V hGenV W hOne hMul b hConj
  exact ⟨r, b, p, hr, hSurj, hb, hp₀, hp, hMulP⟩

end EValuesFactorization
