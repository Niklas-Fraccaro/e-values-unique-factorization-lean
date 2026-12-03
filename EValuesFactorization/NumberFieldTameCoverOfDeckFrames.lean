import EValuesFactorization.NumberFieldRankedFourierCoverPrefactors
import EValuesFactorization.NumberFieldTameCoverPrefactorRealization

/-! Tame-cover realization for the prescribed lower and upper deck prefactors. -/

noncomputable section

open HahnSeries NumberField StrictEUnit WideE
open scoped LaurentSeries Matrix Polynomial TensorProduct

namespace EValuesFactorization

local notation "I" d:max => Fin (d + 1)
local notation "B" K:max => (LaurentSeries K)[X]
local notation "κ" => WideE.AlgebraicComplex

local instance tameDeckFrameCharZero (K : Type*) [Field K] [CharZero K] : CharZero (LaurentSeries K) :=
  charZero_of_injective_algebraMap (algebraMap K (LaurentSeries K)).injective

/-- Local deck equations and the prescribed Laurent prefactor at the origin. -/
structure FourierCoverDeckFrame (K : Type*) [Field K] [CharZero K] (d : ℕ) where
  originDegree : ℕ
  infinityDegree : ℕ
  originDegree_pos : 0 < originDegree
  infinityDegree_pos : 0 < infinityDegree
  originRoot : Kˣ
  infinityRoot : Kˣ
  originPrimitive : IsPrimitiveRoot (originRoot : K) originDegree
  infinityPrimitive : IsPrimitiveRoot (infinityRoot : K) infinityDegree
  originWeight : I d → Fin originDegree
  infinityWeight : I d → Fin infinityDegree
  connection : Matrix (I d) (I d) (LaurentPolynomial K)
  phase : I d → K
  origin : (Matrix (I d) (I d) (B K))ˣ
  infinity : (Matrix (I d) (I d) (B K))ˣ
  originEquation : matrixDerivative (formalLaurentLogDerivation originDegree) origin.val =
    (((single (1 : ℤ) (1 : K) • (connection.map laurentPolynomialToSeries)ᵀ).map
      (TateDisk.formalLaurentExpand K originDegree originDegree_pos)).map Polynomial.C) * origin.val
  originDeck : origin.val.map (formalLogRescale originRoot) =
    origin.val * Matrix.diagonal (fun j => algebraMap K (B K) ((originRoot : K) ^ (originWeight j).val))
  infinityEquation : matrixDerivative (formalInfinityLaurentLogDerivation infinityDegree) infinity.val +
    infinity.val * Matrix.diagonal (fun j => algebraMap K (B K) (phase j)) =
      ((connectionᵀ.map laurentPolynomialToSeriesAtInfinity).map
        (TateDisk.formalLaurentExpand K infinityDegree infinityDegree_pos)).map Polynomial.C * infinity.val
  infinityDeck : infinity.val.map (formalLogRescale infinityRoot) =
    infinity.val * Matrix.diagonal (fun j => algebraMap K (B K) ((infinityRoot : K) ^ (infinityWeight j).val))
  prefactor : (Matrix (I d) (I d) K⸨X⸩)ˣ
  logGenerator : Matrix (I d) (I d) K
  nilpotentGenerator : IsNilpotent logGenerator
  originFactorization : origin.val =
    ((prefactor.val.map (TateDisk.formalLaurentExpand K originDegree originDegree_pos)) *
        Matrix.diagonal (fun j => single ((originWeight j).val : ℤ) 1)).map Polynomial.C *
      finiteLogMatrixExponential (logGenerator.map (algebraMap K K⸨X⸩))

set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 85000 in
/-- The selected Fourier primal and dual use the prescribed origin
prefactor and its inverse transpose. -/
theorem FourierCoverDeckFrame.exists_rankedPrefactorAndDual
    {K : Type*} [Field K] [CharZero K] {d : ℕ} (frame : FourierCoverDeckFrame K d) :
    ∃ primal dual : RankedFourierLaurentLogFrame K (Fin frame.originDegree) d,
      primal.prefactor = frame.prefactor ∧ dual.prefactor.val = (frame.prefactor⁻¹).valᵀ := by
  obtain ⟨primal, _, _, _, _, hLiteral, _, _, hRankDual⟩ :=
    exists_rankedFourierLaurentLogFrame_of_coverDeckFrames frame.originDegree_pos frame.infinityDegree_pos
      frame.originRoot frame.infinityRoot frame.originPrimitive frame.infinityPrimitive
      frame.originWeight frame.infinityWeight frame.connection frame.phase frame.origin frame.infinity
      frame.originEquation frame.originDeck frame.infinityEquation frame.infinityDeck
  obtain ⟨dual, _, _, _, hDual⟩ := exists_rankedFourierLaurentLogFrame_inverseTranspose primal hRankDual
  have hZero : primal.logFrame.map (fun f => f.coeff 0) = primal.prefactor.val := by
    have h := sourceLogFrame_coeff_of_finiteLogMatrixExponential
      primal.prefactor.val primal.logGenerator primal.nilpotentGenerator 0
    rw [← primal.logFactorization] at h
    simpa only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, pow_zero, map_one, mul_one] using h
  have hPrefactorCoefficient (i j : I d) (n : ℤ) :
      (RingHom.id K) ((primal.prefactor.val i j).coeff n) =
        ((frame.origin.val i j).coeff 0).coeff ((frame.originDegree : ℤ) * n + (frame.originWeight j).val) := by
    rw [RingHom.id_apply, ← hZero]
    exact hLiteral i j 0 n
  have hAlign := map_laurentPrefactor_eq_of_deckFactorization
    (RingHom.id K) frame.originDegree_pos frame.originWeight frame.origin.val primal.prefactor.val
    frame.prefactor.val frame.logGenerator frame.nilpotentGenerator hPrefactorCoefficient frame.originFactorization
  have hMapIdentity : primal.prefactor.val.map (laurentSeriesMap (RingHom.id K)) = primal.prefactor.val := by
    apply Matrix.ext
    intro i j
    ext n
    simp only [Matrix.map_apply, laurentSeriesMap_coeff, RingHom.id_apply]
  have hPrimal : primal.prefactor = frame.prefactor := Units.ext (hMapIdentity.symm.trans hAlign)
  exact ⟨primal, dual, hPrimal, by simpa only [hPrimal] using hDual⟩

variable {K : Type*} [Field K] [NumberField K] {d₀ d₁ : ℕ}

local notation "F" => RatFunc K⸨X⸩

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 85000 in
/-- For a common-ground tame differential cover, actual realization of the
prescribed lower deck prefactor transfers to the prescribed upper prefactor
and its inverse, in either E-class. -/
theorem rationalFourierPrefactors_realization_of_tameDeckCover
    (lower : FourierCoverDeckFrame K d₀) (upper : FourierCoverDeckFrame K d₁) (e : K →ₐ[ℚ] κ)
    {Base R S H ι : Type*} [CommRing Base] [CommRing R] [CommRing S] [CommRing H] [Fintype ι]
    [Algebra Base R] [Algebra K R] [Algebra K S] [Algebra R S] [IsScalarTower K R S] [HopfAlgebra K H]
    [Algebra.FormallyUnramified R S]
    (T : AffineHopfTorsor K R S H) (n : ι → ℕ)
    (splitIn : ∀ i, MuCoordinateAlgebra K (n i) →ₐc[K] H)
    (splitOut : ∀ i, H →ₐc[K] MuCoordinateAlgebra K (n i))
    (hSplit : ∀ i, Function.LeftInverse (splitOut i) (splitIn i))
    (hGroup : Function.Bijective (finiteTensorLift
      (fun i => (splitIn i : MuCoordinateAlgebra K (n i) →ₐ[K] H))))
    {m : ℕ} (hm : 0 < m) (hn : ∀ i, n i ∣ m)
    (δ : Derivation K R R) (D : Derivation K S S)
    (hD : ∀ a, D (algebraMap R S a) = algebraMap R S (δ a))
    (hT : ∀ a, tensorDerivation D (T.coaction a) = T.coaction (D a))
    (b₀ : R →ₐ[K] F) (b₁ : S →ₐ[K] F)
    (hb₀ : ∀ a, formalAmbientDerivation lower.originDegree lower.originDegree_pos.ne' (b₀ a) = b₀ (δ a))
    (hb₁ : ∀ a, formalAmbientDerivation (lower.originDegree * m)
        (Nat.mul_pos lower.originDegree_pos hm).ne' (b₁ a) = b₁ (D a))
    (hMatch : ∀ a : R, b₁ (algebraMap R S a) = TateDisk.formalRatFuncExpand K m hm (b₀ a))
    (base : Base →+* LaurentLogBase K)
    (hBase : ∀ a : Base, b₀ (algebraMap Base R a) = formalBaseEmbedding (base a))
    (Y₀ : Matrix (I d₀) (I d₀) R)
    (hGen : Algebra.adjoin Base (Set.range fun ij : I d₀ × I d₀ => Y₀ ij.1 ij.2) = ⊤)
    (W₀ V₀ : (Matrix (I d₀) (I d₀) (LaurentLogBase K))ˣ)
    (hNorm₀ : Y₀.map b₀.toRingHom = W₀.val.map formalBaseEmbedding.toRingHom *
      lower.prefactor.val.map ((RatFunc.C : K⸨X⸩ →+* F).comp
        (TateDisk.formalLaurentExpand K lower.originDegree lower.originDegree_pos)) *
        V₀.val.map formalBaseEmbedding.toRingHom)
    (U : (Matrix (I d₁) (I d₁) H)ˣ) (Y₁ : (Matrix (I d₁) (I d₁) S)ˣ)
    (hY : Y₁.val.map T.coaction.toRingHom =
      Y₁.val.map (Algebra.TensorProduct.includeLeft : S →ₐ[K] S ⊗[K] H).toRingHom *
        U.val.map (Algebra.TensorProduct.includeRight : H →ₐ[K] S ⊗[K] H).toRingHom)
    (W₁ : (Matrix (I d₁) (I d₁) (LaurentLogBase K))ˣ)
    (hNorm₁ : Y₁.val.map b₁.toRingHom * W₁.val.map formalBaseEmbedding.toRingHom =
      upper.prefactor.val.map ((RatFunc.C : K⸨X⸩ →+* F).comp
        (TateDisk.formalLaurentExpand K (lower.originDegree * m) (Nat.mul_pos lower.originDegree_pos hm)))) :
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
  obtain ⟨lower', _, hLower, _⟩ := lower.exists_rankedPrefactorAndDual
  obtain ⟨upper', dual, hUpper, hDual⟩ := upper.exists_rankedPrefactorAndDual
  have h := rationalFourierPrefactors_realization_of_tameDifferentialCover lower' upper' dual
    (by simpa only [hUpper] using hDual) e T n splitIn splitOut hSplit hGroup lower.originDegree_pos hm hn
    δ D hD hT b₀ b₁ hb₀ hb₁ hMatch base hBase Y₀ hGen W₀ V₀
    (by simpa only [hLower] using hNorm₀) U Y₁ hY W₁ (by simpa only [hUpper] using hNorm₁)
  simpa only [hLower, hUpper] using h

end EValuesFactorization
