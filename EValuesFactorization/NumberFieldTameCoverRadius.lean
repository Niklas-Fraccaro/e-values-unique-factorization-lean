import EValuesFactorization.TameCoverRadiusComparison
import EValuesFactorization.NumberFieldLaurentRadiusComparison

/-! The tame radius comparison on the literal normalized finite-place completion. -/

noncomputable section

open NumberField StrictEUnit WideE
open scoped LaurentSeries Matrix Polynomial TensorProduct

namespace EValuesFactorization

variable {K : Type*} [Field K] [NumberField K]

local notation "F" => RatFunc K⸨X⸩
local notation "rad" => matrixLaurentRadius

set_option synthInstance.maxHeartbeats 85000 in
set_option maxHeartbeats 1500000 in
/-- The two number-field Frobenius frames satisfy the common local radius
inequality at every good place with tame cover degree. -/
theorem finitePlace_min_laurentRadii_le_of_differentialCover
    (v : FinitePlace K) {B R S H ι : Type*} {d₀ d₁ : ℕ}
    [CommRing B] [CommRing R] [CommRing S] [CommRing H] [Fintype ι]
    [Algebra B R] [Algebra K R] [Algebra K S] [Algebra R S] [IsScalarTower K R S] [HopfAlgebra K H]
    [Algebra.FormallyUnramified R S]
    (T : AffineHopfTorsor K R S H) (n : ι → ℕ)
    (splitIn : ∀ i, MuCoordinateAlgebra K (n i) →ₐc[K] H)
    (splitOut : ∀ i, H →ₐc[K] MuCoordinateAlgebra K (n i))
    (hSplit : ∀ i, Function.LeftInverse (splitOut i) (splitIn i))
    (hGroup : Function.Bijective (finiteTensorLift
      (fun i => (splitIn i : MuCoordinateAlgebra K (n i) →ₐ[K] H))))
    {q m : ℕ} (hq : 0 < q) (hm : 0 < m) (htame : ¬ finitePlaceRationalPrime v ∣ m) (hn : ∀ i, n i ∣ m)
    (δ : Derivation K R R) (D : Derivation K S S)
    (hD : ∀ a, D (algebraMap R S a) = algebraMap R S (δ a))
    (hT : ∀ a, tensorDerivation D (T.coaction a) = T.coaction (D a))
    (b₀ : R →ₐ[K] F) (b₁ : S →ₐ[K] F)
    (hb₀ : ∀ a, formalAmbientDerivation q hq.ne' (b₀ a) = b₀ (δ a))
    (hb₁ : ∀ a, formalAmbientDerivation (q * m) (Nat.mul_pos hq hm).ne' (b₁ a) = b₁ (D a))
    (hMatch : ∀ a : R, b₁ (algebraMap R S a) = TateDisk.formalRatFuncExpand K m hm (b₀ a))
    (base : B →+* LaurentLogBase K)
    (hBase : ∀ a : B, b₀ (algebraMap B R a) = formalBaseEmbedding (base a))
    (Y₀ : Matrix (Fin d₀) (Fin d₀) R)
    (hGen : Algebra.adjoin B (Set.range fun ij : Fin d₀ × Fin d₀ => Y₀ ij.1 ij.2) = ⊤)
    (F₀ : (Matrix (Fin d₀) (Fin d₀) K⸨X⸩)ˣ)
    (W₀ V₀ : (Matrix (Fin d₀) (Fin d₀) (LaurentLogBase K))ˣ)
    (hNorm₀ : Y₀.map b₀.toRingHom = W₀.val.map formalBaseEmbedding.toRingHom *
      F₀.val.map ((RatFunc.C : K⸨X⸩ →+* F).comp (TateDisk.formalLaurentExpand K q hq)) *
        V₀.val.map formalBaseEmbedding.toRingHom)
    (U : (Matrix (Fin d₁) (Fin d₁) H)ˣ) (Y₁ : (Matrix (Fin d₁) (Fin d₁) S)ˣ)
    (hY : Y₁.val.map T.coaction.toRingHom =
      Y₁.val.map (Algebra.TensorProduct.includeLeft : S →ₐ[K] S ⊗[K] H).toRingHom *
        U.val.map (Algebra.TensorProduct.includeRight : H →ₐ[K] S ⊗[K] H).toRingHom)
    (F₁ : (Matrix (Fin d₁) (Fin d₁) K⸨X⸩)ˣ)
    (W₁ : (Matrix (Fin d₁) (Fin d₁) (LaurentLogBase K))ˣ)
    (hNorm₁ : Y₁.val.map b₁.toRingHom * W₁.val.map formalBaseEmbedding.toRingHom =
      F₁.val.map ((RatFunc.C : K⸨X⸩ →+* F).comp
        (TateDisk.formalLaurentExpand K (q * m) (Nat.mul_pos hq hm)))) :
    min (rad (finitePlaceLaurentUnit v F₀).val) (rad ((finitePlaceLaurentUnit v F₀)⁻¹).val) ≤
      min (rad (finitePlaceLaurentUnit v F₁).val) (rad ((finitePlaceLaurentUnit v F₁)⁻¹).val) := by
  let L := FinitePlacePadicCompletion v
  letI coefficientGround : Algebra K L := (finitePlacePadicEmbedding v).toAlgebra
  letI : SMul K L := coefficientGround.toSMul
  letI ground : Algebra K (RatFunc L⸨X⸩) := ((algebraMap L (RatFunc L⸨X⸩)).comp (algebraMap K L)).toAlgebra
  letI : SMul K (RatFunc L⸨X⸩) := ground.toSMul
  letI : SMul L (RatFunc L⸨X⸩) := (inferInstanceAs (Algebra L (RatFunc L⸨X⸩))).toSMul
  letI : IsScalarTower K L (RatFunc L⸨X⸩) :=
    IsScalarTower.of_algebraMap_eq (R := K) (S := L) (A := RatFunc L⸨X⸩) fun _ => rfl
  let φ : F →ₐ[K] RatFunc L⸨X⸩ :=
    { toRingHom := formalRatFuncCoefficientMap (algebraMap K L)
      commutes' := formalRatFuncCoefficientMap_scalar }
  let mapBase := Polynomial.mapRingHom (laurentPolynomialCoefficientMap (algebraMap K L))
  let Wlift {d : ℕ} (W : (Matrix (Fin d) (Fin d) (LaurentLogBase K))ˣ) :=
    Units.map mapBase.mapMatrix.toMonoidHom W
  have hW {d : ℕ} (W : (Matrix (Fin d) (Fin d) (LaurentLogBase K))ˣ) :
      (Wlift W).val.map (formalBaseEmbedding (k := L)).toRingHom =
        (W.val.map (formalBaseEmbedding (k := K)).toRingHom).map φ.toRingHom :=
    Matrix.ext fun i j => formalBaseEmbedding_coefficientMap (algebraMap K L) (W.val i j)
  have hF {d s : ℕ} (hs : 0 < s) (M : (Matrix (Fin d) (Fin d) K⸨X⸩)ˣ) :
      (finitePlaceLaurentUnit v M).val.map ((RatFunc.C : L⸨X⸩ →+* RatFunc L⸨X⸩).comp
        (TateDisk.formalLaurentExpand L s hs)) =
      (M.val.map ((RatFunc.C : K⸨X⸩ →+* F).comp (TateDisk.formalLaurentExpand K s hs))).map φ.toRingHom := by
    ext i j : 1
    change RatFunc.C (TateDisk.formalLaurentExpand L s hs
      (laurentSeriesMap (algebraMap K L) (M.val i j))) =
      formalRatFuncCoefficientMap (algebraMap K L) (RatFunc.C (TateDisk.formalLaurentExpand K s hs (M.val i j)))
    rw [formalRatFuncCoefficientMap_C, laurentSeriesMap_formalLaurentExpand]
  have hLower (a : R) : formalAmbientDerivation q hq.ne' ((φ.comp b₀) a) = (φ.comp b₀) (δ a) := by
    change formalAmbientDerivation q hq.ne' (formalRatFuncCoefficientMap (algebraMap K L) (b₀ a)) =
      formalRatFuncCoefficientMap (algebraMap K L) (b₀ (δ a))
    rw [formalAmbientDerivation_coefficientMap, hb₀]
  have hUpper (a : S) : formalAmbientDerivation (q * m) (Nat.mul_pos hq hm).ne' ((φ.comp b₁) a) =
      (φ.comp b₁) (D a) := by
    change formalAmbientDerivation (q * m) (Nat.mul_pos hq hm).ne'
      (formalRatFuncCoefficientMap (algebraMap K L) (b₁ a)) =
        formalRatFuncCoefficientMap (algebraMap K L) (b₁ (D a))
    rw [formalAmbientDerivation_coefficientMap, hb₁]
  refine TateDisk.min_laurentRadii_le_of_tameDifferentialCover (K := L) (p := finitePlaceRationalPrime v)
    T n splitIn splitOut hSplit hGroup hq hm htame hn δ D hD hT (φ.comp b₀) (φ.comp b₁)
    hLower hUpper ?_ (mapBase.comp base) ?_ Y₀ hGen (finitePlaceLaurentUnit v F₀)
    (Wlift W₀) (Wlift V₀) ?_ U Y₁ hY (finitePlaceLaurentUnit v F₁) (Wlift W₁) ?_
  · intro a
    exact (congrArg φ (hMatch a)).trans
      (formalRatFuncCoefficientMap_formalRatFuncExpand (algebraMap K L) m hm (b₀ a))
  · intro a
    exact (congrArg φ (hBase a)).trans (formalBaseEmbedding_coefficientMap (algebraMap K L) (base a)).symm
  · have hh := congrArg (fun M : Matrix (Fin d₀) (Fin d₀) F => M.map φ.toRingHom) hNorm₀
    simp only [Matrix.map_mul] at hh
    rw [← hW W₀, ← hF hq F₀, ← hW V₀] at hh
    exact hh
  · have hh := congrArg (fun M : Matrix (Fin d₁) (Fin d₁) F => M.map φ.toRingHom) hNorm₁
    simp only [Matrix.map_mul] at hh
    rw [← hW W₁, ← hF (Nat.mul_pos hq hm) F₁] at hh
    exact hh

end EValuesFactorization
