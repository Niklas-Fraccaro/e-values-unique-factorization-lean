import EValuesFactorization.NumberFieldTameCoverPrefactorArithmetic
import EValuesFactorization.NumberFieldTameCoverRadius

/-! Actual Laurent E-prefactors on a finite tame cover, including the dual. -/

noncomputable section

open NumberField StrictEUnit WideE
open scoped LaurentSeries Matrix Polynomial TensorProduct Classical

namespace EValuesFactorization

local notation "κ" => WideE.AlgebraicComplex
local notation "I" d:max => Fin (d + 1)

variable {K b₀ b₁ b₂ : Type*} [Field K] [NumberField K]
  [Fintype b₀] [Fintype b₁] [Fintype b₂] {d₀ d₁ : ℕ}

local notation "F" => RatFunc K⸨X⸩
local notation "rad" => matrixLaurentRadius

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 85000 in
/-- The tame differential cover realizes both the lifted prefactor and its
inverse in the original E-class. The dual Fourier frame describes the
inverse-transpose prefactor. -/
theorem rationalFourierPrefactors_realization_of_tameDifferentialCover
    (lower : RankedFourierLaurentLogFrame K b₀ d₀)
    (upper : RankedFourierLaurentLogFrame K b₁ d₁) (dual : RankedFourierLaurentLogFrame K b₂ d₁)
    (hDual : dual.prefactor.val = (upper.prefactor⁻¹).valᵀ)
    (e : K →ₐ[ℚ] κ)
    {B R S H ι : Type*} [CommRing B] [CommRing R] [CommRing S] [CommRing H] [Fintype ι]
    [Algebra B R] [Algebra K R] [Algebra K S] [Algebra R S] [IsScalarTower K R S] [HopfAlgebra K H]
    [Algebra.FormallyUnramified R S]
    (T : AffineHopfTorsor K R S H) (n : ι → ℕ)
    (splitIn : ∀ i, MuCoordinateAlgebra K (n i) →ₐc[K] H)
    (splitOut : ∀ i, H →ₐc[K] MuCoordinateAlgebra K (n i))
    (hSplit : ∀ i, Function.LeftInverse (splitOut i) (splitIn i))
    (hGroup : Function.Bijective (finiteTensorLift
      (fun i => (splitIn i : MuCoordinateAlgebra K (n i) →ₐ[K] H))))
    {q m : ℕ} (hq : 0 < q) (hm : 0 < m) (hn : ∀ i, n i ∣ m)
    (δ : Derivation K R R) (D : Derivation K S S)
    (hD : ∀ a, D (algebraMap R S a) = algebraMap R S (δ a))
    (hT : ∀ a, tensorDerivation D (T.coaction a) = T.coaction (D a))
    (b₀ : R →ₐ[K] F) (b₁ : S →ₐ[K] F)
    (hb₀ : ∀ a, formalAmbientDerivation q hq.ne' (b₀ a) = b₀ (δ a))
    (hb₁ : ∀ a, formalAmbientDerivation (q * m) (Nat.mul_pos hq hm).ne' (b₁ a) = b₁ (D a))
    (hMatch : ∀ a : R, b₁ (algebraMap R S a) = TateDisk.formalRatFuncExpand K m hm (b₀ a))
    (base : B →+* LaurentLogBase K)
    (hBase : ∀ a : B, b₀ (algebraMap B R a) = formalBaseEmbedding (base a))
    (Y₀ : Matrix (I d₀) (I d₀) R)
    (hGen : Algebra.adjoin B (Set.range fun ij : I d₀ × I d₀ => Y₀ ij.1 ij.2) = ⊤)
    (W₀ V₀ : (Matrix (I d₀) (I d₀) (LaurentLogBase K))ˣ)
    (hNorm₀ : Y₀.map b₀.toRingHom = W₀.val.map formalBaseEmbedding.toRingHom *
      lower.prefactor.val.map ((RatFunc.C : K⸨X⸩ →+* F).comp (TateDisk.formalLaurentExpand K q hq)) *
        V₀.val.map formalBaseEmbedding.toRingHom)
    (U : (Matrix (I d₁) (I d₁) H)ˣ) (Y₁ : (Matrix (I d₁) (I d₁) S)ˣ)
    (hY : Y₁.val.map T.coaction.toRingHom =
      Y₁.val.map (Algebra.TensorProduct.includeLeft : S →ₐ[K] S ⊗[K] H).toRingHom *
        U.val.map (Algebra.TensorProduct.includeRight : H →ₐ[K] S ⊗[K] H).toRingHom)
    (W₁ : (Matrix (I d₁) (I d₁) (LaurentLogBase K))ˣ)
    (hNorm₁ : Y₁.val.map b₁.toRingHom * W₁.val.map formalBaseEmbedding.toRingHom =
      upper.prefactor.val.map ((RatFunc.C : K⸨X⸩ →+* F).comp
        (TateDisk.formalLaurentExpand K (q * m) (Nat.mul_pos hq hm)))) :
    ((∀ i j, ∃ u : strictInWideLaurent,
        wideLaurentTaylor u.val = laurentSeriesMap e.toRingHom (lower.prefactor.val i j)) →
      (∀ i j, ∃ u : strictInWideLaurent,
        wideLaurentTaylor u.val = laurentSeriesMap e.toRingHom (upper.prefactor.val i j)) ∧
      (∀ i j, ∃ u : strictInWideLaurent,
        wideLaurentTaylor u.val = laurentSeriesMap e.toRingHom ((upper.prefactor⁻¹).val i j))) ∧
    ((∀ i j, ∃ u : WidePunctured,
        wideLaurentTaylor u = laurentSeriesMap e.toRingHom (lower.prefactor.val i j)) →
      (∀ i j, ∃ u : WidePunctured,
        wideLaurentTaylor u = laurentSeriesMap e.toRingHom (upper.prefactor.val i j)) ∧
      (∀ i j, ∃ u : WidePunctured,
        wideLaurentTaylor u = laurentSeriesMap e.toRingHom ((upper.prefactor⁻¹).val i j))) := by
  let bad := (finitePlacesUpTo (numberFieldPrimeFiber K) m).filter
    (fun v => finitePlaceRationalPrime v ∣ m)
  have hTame (v : FinitePlace K) (hv : v ∉ bad) : ¬ finitePlaceRationalPrime v ∣ m := by
    intro hdvd
    have hPrime : finitePlaceRationalPrime v ∈ rationalPrimesUpTo m :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd hm hdvd)),
        finitePlaceRationalPrime_prime v⟩
    have hFiber := (mem_numberFieldPrimeFiber_iff (finitePlaceRationalPrime v) v).mpr rfl
    exact hv (Finset.mem_filter.mpr
      ⟨Finset.mem_biUnion.mpr ⟨finitePlaceRationalPrime v, hPrime, hFiber⟩, hdvd⟩)
  have hCompare (v : FinitePlace K) (hv : v ∉ bad) :
      min (rad (finitePlaceLaurentUnit v lower.prefactor).val)
        (rad ((finitePlaceLaurentUnit v lower.prefactor)⁻¹).val) ≤
      min (rad (finitePlaceLaurentUnit v upper.prefactor).val)
        (rad ((finitePlaceLaurentUnit v upper.prefactor)⁻¹).val) :=
    finitePlace_min_laurentRadii_le_of_differentialCover v T n splitIn splitOut hSplit hGroup
      hq hm (hTame v hv) hn δ D hD hT b₀ b₁ hb₀ hb₁ hMatch base hBase
      Y₀ hGen lower.prefactor W₀ V₀ hNorm₀ U Y₁ hY upper.prefactor W₁ hNorm₁
  obtain ⟨hStrict, hWide⟩ := rationalFourierPrefactor_realization_of_tameRadiusComparison
    lower upper e bad hCompare
  obtain ⟨hStrictInv, hWideInv⟩ := rationalFourierPrefactor_inverse_realization_of_tameRadiusComparison
    lower upper.prefactor dual hDual e bad hCompare
  exact ⟨fun h => ⟨hStrict h, hStrictInv h⟩, fun h => ⟨hWide h, hWideInv h⟩⟩

end EValuesFactorization
