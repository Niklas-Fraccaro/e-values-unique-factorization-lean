import EValuesFactorization.AlgebraicTameCoverPrefactorRealization
import EValuesFactorization.FormalCoverDeckArithmeticNormalization
import Stage16AlgebraicCoefficientField

/-! Arithmetic realization of the upper frame used in the actual cover. -/

noncomputable section

open HahnSeries StrictEUnit WideE
open scoped LaurentSeries Matrix Polynomial TensorProduct

namespace EValuesFactorization

local notation "κ" => WideE.AlgebraicComplex
local notation "I" d:max => Fin (d + 1)
local notation "B" => (LaurentSeries κ)[X]
local notation "F" => RatFunc κ⸨X⸩

set_option maxHeartbeats 2300000 in
set_option synthInstance.maxHeartbeats 85000 in
/-- The horizontal origin and infinity evaluations of the original upper
equivariant frame determine one prefactor and one finite right factor.
Arithmetic realization of the prescribed lower prefactor realizes this
same upper prefactor and its inverse in either E-class. -/
theorem exists_realizedCoverDeckFrame_of_formalCoverPoints
    {d₀ d₁ : ℕ} (lower : FourierCoverDeckFrame κ d₀)
    {Base R S H ι α : Type*} [CommRing Base] [CommRing R] [CommRing S] [CommRing H] [Fintype ι]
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
    {qi : ℕ} (hqi : 0 < qi) (ζ ζi : κˣ)
    (hζ : IsPrimitiveRoot (ζ : κ) (lower.originDegree * m)) (hζi : IsPrimitiveRoot (ζi : κ) qi)
    (wt : (α →₀ ℤ) →+ κ) (hwt : Function.Injective wt)
    (A : Matrix (I d₁) (I d₁) (LaurentPolynomial κ))
    (YOrigin : (Matrix (I d₁) (I d₁) B)ˣ) (YInf : (Matrix (I d₁) (I d₁) (LaurentLattice α B))ˣ)
    (hImage : Y₁.val.map b₁.toRingHom = YOrigin.val.map stage38_logAmbient)
    (hOrigin : matrixDerivative (formalLaurentLogDerivation (lower.originDegree * m)) YOrigin.val =
      (((single (1 : ℤ) (1 : κ) • (A.map laurentPolynomialToSeries)ᵀ).map
        (TateDisk.formalLaurentExpand κ (lower.originDegree * m) (Nat.mul_pos lower.originDegree_pos hm))).map
        Polynomial.C) * YOrigin.val)
    (hInf : matrixDerivative (phaseDerivation (formalInfinityLaurentLogDerivation qi) wt) YInf.val =
      (AddMonoidAlgebra.singleZeroRingHom : B →+* LaurentLattice α B).mapMatrix
        (((Aᵀ.map laurentPolynomialToSeriesAtInfinity).map
          (TateDisk.formalLaurentExpand κ qi hqi)).map Polynomial.C) * YInf.val) :
    ∃ (upper : FourierCoverDeckFrame κ d₁) (W : (Matrix (I d₁) (I d₁) (LaurentLogBase κ))ˣ),
      upper.originDegree = lower.originDegree * m ∧ upper.infinityDegree = qi ∧ upper.connection = A ∧
      (YOrigin.val = upper.prefactor.val.map (fun x => Polynomial.C
        (TateDisk.formalLaurentExpand κ (lower.originDegree * m) (Nat.mul_pos lower.originDegree_pos hm) x)) *
          W.val.map laurentLogToSeriesPolynomial) ∧
      (((∀ i j, ∃ u : strictInWideLaurent, wideLaurentTaylor u.val = lower.prefactor.val i j) →
        (∀ i j, ∃ u : strictInWideLaurent, wideLaurentTaylor u.val = upper.prefactor.val i j) ∧
        (∀ i j, ∃ u : strictInWideLaurent, wideLaurentTaylor u.val = (upper.prefactor⁻¹).val i j)) ∧
      ((∀ i j, ∃ u : WidePunctured, wideLaurentTaylor u = lower.prefactor.val i j) →
        (∀ i j, ∃ u : WidePunctured, wideLaurentTaylor u = upper.prefactor.val i j) ∧
        (∀ i j, ∃ u : WidePunctured, wideLaurentTaylor u = (upper.prefactor⁻¹).val i j))) := by
  letI : IsAlgClosed κ := StrictEUnit.algebraicComplex_isAlgClosed
  let hq := Nat.mul_pos lower.originDegree_pos hm
  obtain ⟨upper, W, hq₀, hqi₀, hA, hFactor⟩ :=
    exists_fourierCoverDeckFrame_of_formalCoverPoints hq hqi ζ ζi hζ hζi wt hwt A YOrigin YInf hOrigin hInf
  let E := (RatFunc.C : κ⸨X⸩ →+* F).comp (TateDisk.formalLaurentExpand κ (lower.originDegree * m) hq)
  let r := (formalBaseEmbedding (k := κ)).toRingHom
  have hFormal : Y₁.val.map b₁.toRingHom = upper.prefactor.val.map E * r.mapMatrix W.val :=
    hImage.trans (formalCover_ambientFactorization hq YOrigin.val upper.prefactor.val W.val hFactor)
  have hNorm₁ : Y₁.val.map b₁.toRingHom * r.mapMatrix (W⁻¹).val = upper.prefactor.val.map E := by
    rw [hFormal, mul_assoc, ← map_mul r.mapMatrix, W.mul_inv, map_one, mul_one]
  refine ⟨upper, W, hq₀, hqi₀, hA, hFactor, ?_⟩
  exact rationalFourierPrefactors_realization_of_algebraicTameDeckCover lower upper T n splitIn splitOut
    hSplit hGroup hm hn δ D hD hT b₀ b₁ hb₀ hb₁ hMatch base hBase Y₀ hGen W₀ V₀ hNorm₀ U Y₁ hY W⁻¹ hNorm₁

end EValuesFactorization
