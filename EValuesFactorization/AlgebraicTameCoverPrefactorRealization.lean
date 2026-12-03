import EValuesFactorization.NumberFieldAlgebraicCompletion
import EValuesFactorization.NumberFieldCommonRankedDeckFrames
import EValuesFactorization.TameCoverRadiusCoefficientTransport

/-! Arithmetic transfer along the prescribed algebraic differential cover. -/

noncomputable section

open NumberField StrictEUnit WideE
open scoped LaurentSeries Matrix TensorProduct Classical EValuesFactorization.AlgebraicCompletion

namespace EValuesFactorization

local notation "κ" => WideE.AlgebraicComplex
local notation "I" d:max => Fin (d + 1)
local notation "F" => RatFunc κ⸨X⸩
local notation "rad" => matrixLaurentRadius

set_option maxHeartbeats 2300000 in
set_option synthInstance.maxHeartbeats 85000 in
/-- The actual algebraic differential cover transfers realization of the
prescribed lower prefactor to the upper prefactor and its inverse. The
number-field model is used for the Fourier budgets and the actual torsor
and both local maps are retained over the original algebraic ground. -/
theorem rationalFourierPrefactors_realization_of_algebraicTameDeckCover
    {d₀ d₁ : ℕ} (lower : FourierCoverDeckFrame κ d₀) (upper : FourierCoverDeckFrame κ d₁)
    {Base R S H ι : Type*} [CommRing Base] [CommRing R] [CommRing S] [CommRing H] [Fintype ι]
    [Algebra Base R] [Algebra κ R] [Algebra κ S] [Algebra R S] [IsScalarTower κ R S] [HopfAlgebra κ H]
    [Algebra.FormallyUnramified R S]
    (T : AffineHopfTorsor κ R S H) (n : ι → ℕ)
    (splitIn : ∀ i, MuCoordinateAlgebra κ (n i) →ₐc[κ] H)
    (splitOut : ∀ i, H →ₐc[κ] MuCoordinateAlgebra κ (n i))
    (hSplit : ∀ i, Function.LeftInverse (splitOut i) (splitIn i))
    (hGroup : Function.Bijective (finiteTensorLift
      (fun i => (splitIn i : MuCoordinateAlgebra κ (n i) →ₐ[κ] H))))
    {m : ℕ} (hm : 0 < m) (hn : ∀ i, n i ∣ m)
    (δ : Derivation κ R R) (D : Derivation κ S S)
    (hD : ∀ a, D (algebraMap R S a) = algebraMap R S (δ a))
    (hT : ∀ a, tensorDerivation D (T.coaction a) = T.coaction (D a))
    (b₀ : R →ₐ[κ] F) (b₁ : S →ₐ[κ] F)
    (hb₀ : ∀ a, formalAmbientDerivation lower.originDegree lower.originDegree_pos.ne' (b₀ a) = b₀ (δ a))
    (hb₁ : ∀ a, formalAmbientDerivation (lower.originDegree * m)
        (Nat.mul_pos lower.originDegree_pos hm).ne' (b₁ a) = b₁ (D a))
    (hMatch : ∀ a : R, b₁ (algebraMap R S a) = TateDisk.formalRatFuncExpand κ m hm (b₀ a))
    (base : Base →+* LaurentLogBase κ)
    (hBase : ∀ a : Base, b₀ (algebraMap Base R a) = formalBaseEmbedding (base a))
    (Y₀ : Matrix (I d₀) (I d₀) R)
    (hGen : Algebra.adjoin Base (Set.range fun ij : I d₀ × I d₀ => Y₀ ij.1 ij.2) = ⊤)
    (W₀ V₀ : (Matrix (I d₀) (I d₀) (LaurentLogBase κ))ˣ)
    (hNorm₀ : Y₀.map b₀.toRingHom = W₀.val.map formalBaseEmbedding.toRingHom *
      lower.prefactor.val.map ((RatFunc.C : κ⸨X⸩ →+* F).comp
        (TateDisk.formalLaurentExpand κ lower.originDegree lower.originDegree_pos)) *
        V₀.val.map formalBaseEmbedding.toRingHom)
    (U : (Matrix (I d₁) (I d₁) H)ˣ) (Y₁ : (Matrix (I d₁) (I d₁) S)ˣ)
    (hY : Y₁.val.map T.coaction.toRingHom =
      Y₁.val.map (Algebra.TensorProduct.includeLeft : S →ₐ[κ] S ⊗[κ] H).toRingHom *
        U.val.map (Algebra.TensorProduct.includeRight : H →ₐ[κ] S ⊗[κ] H).toRingHom)
    (W₁ : (Matrix (I d₁) (I d₁) (LaurentLogBase κ))ˣ)
    (hNorm₁ : Y₁.val.map b₁.toRingHom * W₁.val.map formalBaseEmbedding.toRingHom =
      upper.prefactor.val.map ((RatFunc.C : κ⸨X⸩ →+* F).comp
        (TateDisk.formalLaurentExpand κ (lower.originDegree * m) (Nat.mul_pos lower.originDegree_pos hm)))) :
    ((∀ i j, ∃ u : strictInWideLaurent, wideLaurentTaylor u.val = lower.prefactor.val i j) →
      (∀ i j, ∃ u : strictInWideLaurent, wideLaurentTaylor u.val = upper.prefactor.val i j) ∧
      (∀ i j, ∃ u : strictInWideLaurent, wideLaurentTaylor u.val = (upper.prefactor⁻¹).val i j)) ∧
    ((∀ i j, ∃ u : WidePunctured, wideLaurentTaylor u = lower.prefactor.val i j) →
      (∀ i j, ∃ u : WidePunctured, wideLaurentTaylor u = upper.prefactor.val i j) ∧
      (∀ i j, ∃ u : WidePunctured, wideLaurentTaylor u = (upper.prefactor⁻¹).val i j)) := by
  obtain ⟨K, lower', upper', dual, hK, hLower, hUpper, hDual⟩ :=
    exists_numberFieldCommonRankedDeckFrames lower upper
  letI : NumberField K := { to_finiteDimensional := hK }
  letI : Algebra.IsAlgebraic K κ := Algebra.IsAlgebraic.tower_top (K := ℚ) K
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
      min (rad (finitePlaceLaurentUnit v lower'.prefactor).val)
        (rad ((finitePlaceLaurentUnit v lower'.prefactor)⁻¹).val) ≤
      min (rad (finitePlaceLaurentUnit v upper'.prefactor).val)
        (rad ((finitePlaceLaurentUnit v upper'.prefactor)⁻¹).val) := by
    let L := FinitePlaceAlgebraicCompletion v
    let p := finitePlaceRationalPrime v
    letI : NormedAlgebra ℚ_[p] L :=
      AlgebraicCompletion.coefficientsNormedAlgebraOfTower (K := FinitePlacePadicCompletion v) ℚ_[p]
    letI : Algebra κ L := (finitePlaceAlgebraicEmbedding v κ).toAlgebra
    have hLowerRadius := min_matrixLaurentRadius_finitePlaceAlgebraicEmbedding v
      lower'.prefactor lower.prefactor hLower
    have hUpperRadius := min_matrixLaurentRadius_finitePlaceAlgebraicEmbedding v
      upper'.prefactor upper.prefactor hUpper
    have h := min_mapped_laurentRadii_le_of_differentialCover (V := L) (p := p)
      T n splitIn splitOut hSplit hGroup lower.originDegree_pos hm (hTame v hv) hn
      δ D hD hT b₀ b₁ hb₀ hb₁ hMatch base hBase Y₀ hGen lower.prefactor W₀ V₀ hNorm₀
      U Y₁ hY upper.prefactor W₁ hNorm₁
      (fun c => sameTameScalarRootField c (finitePlaceAlgebraicCompletion_tameRoots v hm (hTame v hv)))
    rw [← hLowerRadius, ← hUpperRadius]
    exact h
  obtain ⟨hStrict, hWide⟩ := rationalFourierPrefactor_realization_of_tameRadiusComparison
    lower' upper' K.val bad hCompare
  obtain ⟨hStrictInv, hWideInv⟩ := rationalFourierPrefactor_inverse_realization_of_tameRadiusComparison
    lower' upper'.prefactor dual hDual K.val bad hCompare
  have hUpperInv : (upper.prefactor⁻¹).val = (upper'.prefactor⁻¹).val.map
      (laurentSeriesMap K.toSubfield.subtype) := by
    let e := (laurentSeriesMap K.toSubfield.subtype).mapMatrix (m := I d₁) |>.toMonoidHom
    have hUnits : upper.prefactor = Units.map e upper'.prefactor := Units.ext hUpper
    have hInv : upper.prefactor⁻¹ = Units.map e (upper'.prefactor⁻¹) :=
      (congrArg Inv.inv hUnits).trans (map_inv (Units.map e) _).symm
    exact congrArg Units.val hInv
  simp_rw [hLower, hUpper, hUpperInv, Matrix.map_apply]
  exact ⟨fun h => ⟨hStrict h, hStrictInv h⟩, fun h => ⟨hWide h, hWideInv h⟩⟩

end EValuesFactorization
