import EValuesFactorization.TameCoverRadiusComparison

/-! The tame radius comparison after mapping the original formal coefficient field. -/

noncomputable section

open StrictEUnit WideE
open scoped LaurentSeries Matrix Polynomial TensorProduct

namespace EValuesFactorization

universe u

/-- Map both members of a Laurent matrix unit by the coefficient embedding. -/
def mapLaurentMatrixUnit {k V ι : Type*} [Field k] [Field V] [Algebra k V]
    [Fintype ι] [DecidableEq ι]
    (M : (Matrix ι ι k⸨X⸩)ˣ) : (Matrix ι ι V⸨X⸩)ˣ :=
  Units.map (laurentSeriesMap (algebraMap k V)).mapMatrix.toMonoidHom M

@[simp] theorem mapLaurentMatrixUnit_inv {k V ι : Type*} [Field k] [Field V] [Algebra k V]
    [Fintype ι] [DecidableEq ι] (M : (Matrix ι ι k⸨X⸩)ˣ) :
    (mapLaurentMatrixUnit (V := V) M)⁻¹ = mapLaurentMatrixUnit M⁻¹ :=
  Units.ext rfl

theorem mapLaurentMatrixUnit_tower {k L V ι : Type*} [Field k] [Field L] [Field V]
    [Algebra k L] [Algebra L V] [Algebra k V] [IsScalarTower k L V]
    [Fintype ι] [DecidableEq ι] (M : (Matrix ι ι k⸨X⸩)ˣ) :
    mapLaurentMatrixUnit (V := V) (mapLaurentMatrixUnit (V := L) M) =
      mapLaurentMatrixUnit (V := V) M := by
  apply Units.ext
  ext i j n
  change algebraMap L V (algebraMap k L ((M.val i j).coeff n)) =
    algebraMap k V ((M.val i j).coeff n)
  exact (IsScalarTower.algebraMap_apply k L V _).symm

variable {k V : Type*} [Field k] [CharZero k] [NontriviallyNormedField V]
  [IsUltrametricDist V] [CompleteSpace V] [CharZero V] [Algebra k V] {p : ℕ} [Fact p.Prime]

local notation "F" => RatFunc k⸨X⸩
local notation "rad" => matrixLaurentRadius

set_option synthInstance.maxHeartbeats 85000 in
set_option maxHeartbeats 1500000 in
/-- Compare the original formal frames in a complete p-adic coefficient
field, where scalar roots may be supplied by that field or an extension. -/
theorem min_mapped_laurentRadii_le_of_differentialCover
    {B R S H ι : Type*} {j₀ j₁ : Type u} [CommRing B] [CommRing R] [CommRing S] [CommRing H]
    [Fintype ι] [Fintype j₀] [DecidableEq j₀] [Fintype j₁] [DecidableEq j₁]
    [Algebra B R] [Algebra k R] [Algebra k S] [Algebra R S] [IsScalarTower k R S] [HopfAlgebra k H]
    [Algebra.FormallyUnramified R S]
    (T : AffineHopfTorsor k R S H) (n : ι → ℕ)
    (splitIn : ∀ i, MuCoordinateAlgebra k (n i) →ₐc[k] H)
    (splitOut : ∀ i, H →ₐc[k] MuCoordinateAlgebra k (n i))
    (hSplit : ∀ i, Function.LeftInverse (splitOut i) (splitIn i))
    (hGroup : Function.Bijective (finiteTensorLift
      (fun i => (splitIn i : MuCoordinateAlgebra k (n i) →ₐ[k] H))))
    {q m : ℕ} (hq : 0 < q) (hm : 0 < m) (htame : ¬ p ∣ m) (hn : ∀ i, n i ∣ m)
    (δ : Derivation k R R) (D : Derivation k S S)
    (hD : ∀ a, D (algebraMap R S a) = algebraMap R S (δ a))
    (hT : ∀ a, tensorDerivation D (T.coaction a) = T.coaction (D a))
    (b₀ : R →ₐ[k] F) (b₁ : S →ₐ[k] F)
    (hb₀ : ∀ a, formalAmbientDerivation q hq.ne' (b₀ a) = b₀ (δ a))
    (hb₁ : ∀ a, formalAmbientDerivation (q * m) (Nat.mul_pos hq hm).ne' (b₁ a) = b₁ (D a))
    (hMatch : ∀ a : R, b₁ (algebraMap R S a) = TateDisk.formalRatFuncExpand k m hm (b₀ a))
    (base : B →+* LaurentLogBase k)
    (hBase : ∀ a : B, b₀ (algebraMap B R a) = formalBaseEmbedding (base a))
    (Y₀ : Matrix j₀ j₀ R)
    (hGen : Algebra.adjoin B (Set.range fun ij : j₀ × j₀ => Y₀ ij.1 ij.2) = ⊤)
    (F₀ : (Matrix j₀ j₀ k⸨X⸩)ˣ) (W₀ V₀ : (Matrix j₀ j₀ (LaurentLogBase k))ˣ)
    (hNorm₀ : Y₀.map b₀.toRingHom = W₀.val.map formalBaseEmbedding.toRingHom *
      F₀.val.map ((RatFunc.C : k⸨X⸩ →+* F).comp (TateDisk.formalLaurentExpand k q hq)) *
        V₀.val.map formalBaseEmbedding.toRingHom)
    (U : (Matrix j₁ j₁ H)ˣ) (Y₁ : (Matrix j₁ j₁ S)ˣ)
    (hY : Y₁.val.map T.coaction.toRingHom =
      Y₁.val.map (Algebra.TensorProduct.includeLeft : S →ₐ[k] S ⊗[k] H).toRingHom *
        U.val.map (Algebra.TensorProduct.includeRight : H →ₐ[k] S ⊗[k] H).toRingHom)
    (F₁ : (Matrix j₁ j₁ k⸨X⸩)ˣ) (W₁ : (Matrix j₁ j₁ (LaurentLogBase k))ˣ)
    (hNorm₁ : Y₁.val.map b₁.toRingHom * W₁.val.map formalBaseEmbedding.toRingHom =
      F₁.val.map ((RatFunc.C : k⸨X⸩ →+* F).comp
        (TateDisk.formalLaurentExpand k (q * m) (Nat.mul_pos hq hm))))
    (takeRoots : (c : ι → V) → TameScalarRootField V p c m) :
    min (rad (mapLaurentMatrixUnit (V := V) F₀).val)
        (rad ((mapLaurentMatrixUnit (V := V) F₀)⁻¹).val) ≤
      min (rad (mapLaurentMatrixUnit (V := V) F₁).val)
        (rad ((mapLaurentMatrixUnit (V := V) F₁)⁻¹).val) := by
  letI : SMul k V := (inferInstance : Algebra k V).toSMul
  letI ground : Algebra k (RatFunc V⸨X⸩) := ((algebraMap V (RatFunc V⸨X⸩)).comp (algebraMap k V)).toAlgebra
  letI : SMul k (RatFunc V⸨X⸩) := ground.toSMul
  letI : SMul V (RatFunc V⸨X⸩) := (inferInstanceAs (Algebra V (RatFunc V⸨X⸩))).toSMul
  letI : IsScalarTower k V (RatFunc V⸨X⸩) :=
    IsScalarTower.of_algebraMap_eq (R := k) (S := V) (A := RatFunc V⸨X⸩) fun _ => rfl
  let φ : F →ₐ[k] RatFunc V⸨X⸩ :=
    { toRingHom := formalRatFuncCoefficientMap (algebraMap k V)
      commutes' := formalRatFuncCoefficientMap_scalar }
  let mapBase := Polynomial.mapRingHom (laurentPolynomialCoefficientMap (algebraMap k V))
  let Wlift {j : Type u} [Fintype j] [DecidableEq j] (W : (Matrix j j (LaurentLogBase k))ˣ) :
      (Matrix j j (LaurentLogBase V))ˣ :=
    Units.map (mapBase.mapMatrix (m := j)).toMonoidHom W
  have hW {j : Type u} [Fintype j] [DecidableEq j] (W : (Matrix j j (LaurentLogBase k))ˣ) :
      (Wlift (j := j) W).val.map (formalBaseEmbedding (k := V)).toRingHom =
        (W.val.map (formalBaseEmbedding (k := k)).toRingHom).map φ.toRingHom := by
    apply Matrix.ext
    intro row col
    exact formalBaseEmbedding_coefficientMap (algebraMap k V) (W.val row col)
  have hF {j : Type u} [Fintype j] [DecidableEq j] {s : ℕ} (hs : 0 < s) (M : (Matrix j j k⸨X⸩)ˣ) :
      (mapLaurentMatrixUnit (V := V) M).val.map ((RatFunc.C : V⸨X⸩ →+* RatFunc V⸨X⸩).comp
        (TateDisk.formalLaurentExpand V s hs)) =
      (M.val.map ((RatFunc.C : k⸨X⸩ →+* F).comp (TateDisk.formalLaurentExpand k s hs))).map φ.toRingHom := by
    ext i j : 1
    change RatFunc.C (TateDisk.formalLaurentExpand V s hs (laurentSeriesMap (algebraMap k V) (M.val i j))) =
      formalRatFuncCoefficientMap (algebraMap k V) (RatFunc.C (TateDisk.formalLaurentExpand k s hs (M.val i j)))
    rw [formalRatFuncCoefficientMap_C, laurentSeriesMap_formalLaurentExpand]
  have hLower (a : R) : formalAmbientDerivation q hq.ne' ((φ.comp b₀) a) = (φ.comp b₀) (δ a) := by
    change formalAmbientDerivation q hq.ne' (formalRatFuncCoefficientMap (algebraMap k V) (b₀ a)) =
      formalRatFuncCoefficientMap (algebraMap k V) (b₀ (δ a))
    rw [formalAmbientDerivation_coefficientMap, hb₀]
  have hUpper (a : S) : formalAmbientDerivation (q * m) (Nat.mul_pos hq hm).ne' ((φ.comp b₁) a) =
      (φ.comp b₁) (D a) := by
    change formalAmbientDerivation (q * m) (Nat.mul_pos hq hm).ne'
      (formalRatFuncCoefficientMap (algebraMap k V) (b₁ a)) =
        formalRatFuncCoefficientMap (algebraMap k V) (b₁ (D a))
    rw [formalAmbientDerivation_coefficientMap, hb₁]
  refine TateDisk.min_laurentRadii_le_of_tameDifferentialCover_of_rootField (K := V) (p := p)
    T n splitIn splitOut hSplit hGroup hq hm htame hn δ D hD hT (φ.comp b₀) (φ.comp b₁)
    hLower hUpper ?_ (mapBase.comp base) ?_ Y₀ hGen (mapLaurentMatrixUnit F₀)
    (Wlift W₀) (Wlift V₀) ?_ U Y₁ hY (mapLaurentMatrixUnit F₁) (Wlift W₁) ?_ takeRoots
  · intro a
    exact (congrArg φ (hMatch a)).trans
      (formalRatFuncCoefficientMap_formalRatFuncExpand (algebraMap k V) m hm (b₀ a))
  · intro a
    exact (congrArg φ (hBase a)).trans (formalBaseEmbedding_coefficientMap (algebraMap k V) (base a)).symm
  · have hh := congrArg (fun M : Matrix j₀ j₀ F => M.map φ.toRingHom) hNorm₀
    simp only [Matrix.map_mul] at hh
    rw [← hW W₀, ← hF hq F₀, ← hW V₀] at hh
    exact hh
  · have hh := congrArg (fun M : Matrix j₁ j₁ F => M.map φ.toRingHom) hNorm₁
    simp only [Matrix.map_mul] at hh
    rw [← hW W₁, ← hF (Nat.mul_pos hq hm) F₁] at hh
    exact hh

end EValuesFactorization
