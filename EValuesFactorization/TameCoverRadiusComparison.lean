import EValuesFactorization.TameCoverLowerAnalyticPoint
import EValuesFactorization.TameCoverNormalizationBaseChange
import EValuesFactorization.TameCoverFiniteExtensionRadius
import EValuesFactorization.TameDifferentialCoverFiniteExtension

/-! The local radius comparison for the given lower and upper Frobenius frames. -/

noncomputable section

open scoped LaurentSeries Matrix NNReal ENNReal Polynomial TensorProduct

namespace EValuesFactorization.TateDisk

open StrictEUnit WideE

universe u

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [CharZero K] {p : ℕ} [Fact p.Prime]

local notation "Fₖ" => RatFunc K⸨X⸩
local notation "rad" => matrixLaurentRadius

local instance (priority := 2500) tameCoverGroundScalar : SMul K Fₖ :=
  (inferInstanceAs (Algebra K Fₖ)).toSMul

variable {k : Type*} [Field k] [Algebra k K] [groundK : Algebra k (RatFunc K⸨X⸩)]

local instance (priority := 2500) tameCoverBaseScalar : SMul k Fₖ := groundK.toSMul

set_option synthInstance.maxHeartbeats 85000 in
set_option maxHeartbeats 1500000 in
/-- At a tame place, the original radius of the lower frame and inverse is
a lower bound for the radius of the chosen upper frame and inverse. -/
theorem min_laurentRadii_le_of_tameDifferentialCover_of_rootField
    {B R S H ι j₀ j₁ : Type*} [CommRing B] [CommRing R] [CommRing S] [CommRing H]
    [IsScalarTower k K (RatFunc K⸨X⸩)]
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
    (b₀ : R →ₐ[k] Fₖ) (b₁ : S →ₐ[k] Fₖ)
    (hb₀ : ∀ a, formalAmbientDerivation q hq.ne' (b₀ a) = b₀ (δ a))
    (hb₁ : ∀ a, formalAmbientDerivation (q * m) (Nat.mul_pos hq hm).ne' (b₁ a) = b₁ (D a))
    (hMatch : ∀ a : R, b₁ (algebraMap R S a) = formalRatFuncExpand K m hm (b₀ a))
    (base : B →+* LaurentLogBase K)
    (hBase : ∀ a : B, b₀ (algebraMap B R a) = formalBaseEmbedding (base a))
    (Y₀ : Matrix j₀ j₀ R)
    (hGen : Algebra.adjoin B (Set.range fun ij : j₀ × j₀ => Y₀ ij.1 ij.2) = ⊤)
    (F₀ : (Matrix j₀ j₀ K⸨X⸩)ˣ) (W₀ V₀ : (Matrix j₀ j₀ (LaurentLogBase K))ˣ)
    (hNorm₀ : Y₀.map b₀.toRingHom = W₀.val.map formalBaseEmbedding.toRingHom *
      F₀.val.map ((RatFunc.C : K⸨X⸩ →+* Fₖ).comp (formalLaurentExpand K q hq)) *
        V₀.val.map formalBaseEmbedding.toRingHom)
    (U : (Matrix j₁ j₁ H)ˣ) (Y₁ : (Matrix j₁ j₁ S)ˣ)
    (hY : Y₁.val.map T.coaction.toRingHom =
      Y₁.val.map (Algebra.TensorProduct.includeLeft : S →ₐ[k] S ⊗[k] H).toRingHom *
        U.val.map (Algebra.TensorProduct.includeRight : H →ₐ[k] S ⊗[k] H).toRingHom)
    (F₁ : (Matrix j₁ j₁ K⸨X⸩)ˣ) (W₁ : (Matrix j₁ j₁ (LaurentLogBase K))ˣ)
    (hNorm₁ : Y₁.val.map b₁.toRingHom * W₁.val.map formalBaseEmbedding.toRingHom =
      F₁.val.map ((RatFunc.C : K⸨X⸩ →+* Fₖ).comp (formalLaurentExpand K (q * m) (Nat.mul_pos hq hm))))
    (takeRoots : (c : ι → K) → TameScalarRootField K p c m) :
    min (rad F₀.val) (rad F₀⁻¹.val) ≤ min (rad F₁.val) (rad F₁⁻¹.val) := by
  have hqm := Nat.mul_pos hq hm
  apply radius_le_of_all_innerPowerDisks hqm
  intro r hr hradius
  letI : Fact (0 < r) := ⟨hr⟩
  letI : Fact (0 < r ^ m) := ⟨pow_pos hr m⟩
  let A₀ := Localization.Away (coordinate (K := K) (r ^ m))
  letI : Algebra k A₀[X] := ((algebraMap K A₀[X]).comp (algebraMap k K)).toAlgebra
  letI : IsScalarTower k K A₀[X] := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hbBase (a : B) : b₀ (algebraMap B R a) ∈ (laurentLogTaylor (K := K) (r ^ m) A₀).range :=
    ⟨laurentLogBaseToDisk (r := r ^ m) A₀ (base a),
      (laurentLogBaseToDisk_taylor (r := r ^ m) A₀ (base a)).trans (hBase a).symm⟩
  have hLowerRadius : ((((r ^ m) ^ q : ℝ≥0)) : ℝ≥0∞) < min (rad F₀.val) (rad F₀⁻¹.val) := by
    rw [← pow_mul, mul_comm m]
    exact hradius
  obtain ⟨a, ha⟩ := exists_analyticPoint_of_formalFrame (K := K) (r := r ^ m) A₀ hq b₀ Y₀ hGen
    hbBase F₀ W₀ V₀ hLowerRadius hNorm₀
  have haD (x : R) : formalAmbientDerivation q hq.ne' (laurentLogTaylor (K := K) (r ^ m) A₀ (a x)) =
      laurentLogTaylor (K := K) (r ^ m) A₀ (a (δ x)) := by
    rw [ha x, ha (δ x), hb₀ x]
  obtain ⟨c, hSection⟩ := exists_tameDifferentialCoverPoint_over_rootField (r := r) A₀
    T n splitIn splitOut hSplit hGroup a hq hm htame hn δ D hD haD takeRoots
  let rootField := takeRoots c
  let L := rootField.Coeff
  letI : NontriviallyNormedField L := rootField.normedField
  letI : NormedAlgebra K L := rootField.normedAlgebra
  letI : IsUltrametricDist L := rootField.ultrametric
  letI : CompleteSpace L := rootField.complete
  letI : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  letI lowerGround : Algebra k L := ((algebraMap K L).comp (algebraMap k K)).toAlgebra
  letI : SMul k L := lowerGround.toSMul
  let A₁ := Localization.Away (coordinate (K := L) r)
  obtain ⟨s, e₀, hs, he₀, hDiff⟩ := hSection
  let Fₗ := RatFunc L⸨X⸩
  letI ground : Algebra k (RatFunc L⸨X⸩) := ((algebraMap L Fₗ).comp (algebraMap k L)).toAlgebra
  letI : SMul k (RatFunc L⸨X⸩) := ground.toSMul
  letI : SMul L (RatFunc L⸨X⸩) := (inferInstanceAs (Algebra L Fₗ)).toSMul
  letI : IsScalarTower k L (RatFunc L⸨X⸩) :=
    IsScalarTower.of_algebraMap_eq (R := k) (S := L) (A := RatFunc L⸨X⸩) fun _ => rfl
  let ϕ : Fₖ →ₐ[k] Fₗ :=
    { toRingHom := formalRatFuncCoefficientMap (algebraMap K L)
      commutes' := fun c => by
        change formalRatFuncCoefficientMap (algebraMap K L) (algebraMap k Fₖ c) =
          algebraMap L Fₗ (algebraMap K L (algebraMap k K c))
        rw [IsScalarTower.algebraMap_apply k K Fₖ]
        exact formalRatFuncCoefficientMap_scalar (algebraMap k K c) }
  let pK := ϕ.comp b₁
  let β := pK.comp (IsScalarTower.toAlgHom k R S)
  letI baseL : Algebra R (RatFunc L⸨X⸩) := β.toRingHom.toAlgebra
  letI : SMul R (RatFunc L⸨X⸩) := baseL.toSMul
  letI : IsScalarTower k R (RatFunc L⸨X⸩) := IsScalarTower.of_algHom β
  let P : S →ₐ[R] Fₗ := { toRingHom := pK.toRingHom, commutes' := fun _ => rfl }
  have hRestrict (x : R) : e₀ (algebraMap R S x) = algebraMap R Fₗ x := by
    change e₀ (algebraMap R S x) = ϕ (b₁ (algebraMap R S x))
    rw [hMatch]
    exact (RingHom.congr_fun he₀ _).trans
      ((congrArg (laurentLogTaylor (K := L) r A₁) (RingHom.congr_fun hs x)).trans
        ((laurentLogTaylor_expandCoefficients A₀ A₁ hm (a x)).trans
          (congrArg (fun y => ϕ (formalRatFuncExpand K m hm y)) (ha x))))
  let E : S →ₐ[R] Fₗ := { toRingHom := e₀, commutes' := hRestrict }
  have hP (x : S) : formalAmbientDerivation (q * m) hqm.ne' (P x) = P (D x) := by
    change formalAmbientDerivation (q * m) hqm.ne'
      (formalRatFuncCoefficientMap (algebraMap K L) (b₁ x)) =
        formalRatFuncCoefficientMap (algebraMap K L) (b₁ (D x))
    rw [formalAmbientDerivation_coefficientMap, hb₁]
  obtain ⟨W, hW⟩ := exists_laurentLogBaseUnit_toDisk_of_coefficients (r := r) A₁ (algebraMap K L) W₁
  have hNorm : Y₁.val.map P.toRingHom * W.val.map (laurentLogTaylor (K := L) r A₁) =
      F₁.val.map ((formalRatFuncCoefficientMap (algebraMap K L)).comp
        ((RatFunc.C : K⸨X⸩ →+* Fₖ).comp (formalLaurentExpand K (q * m) hqm))) := by
    have hMapped := congrArg (fun M : Matrix j₁ j₁ Fₖ => M.map ϕ.toRingHom) hNorm₁
    simp only [Matrix.map_mul, Matrix.map_map] at hMapped
    rw [hW]
    exact hMapped
  exact pow_le_laurentRadii_of_tameCoverLift_of_coefficients (K := K) (L := L) (r := r)
    A₁ T δ D hD hT s P E hqm.ne' hqm hP hDiff (RingHom.congr_fun he₀) U Y₁ hY W F₁ hNorm

variable [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]

set_option maxHeartbeats 850000 in
/-- The finite p-adic radius comparison uses the finite splitting fields as
the coefficient root fields. -/
theorem min_laurentRadii_le_of_tameDifferentialCover
    {B R S H ι j₀ j₁ : Type*} [CommRing B] [CommRing R] [CommRing S] [CommRing H]
    [IsScalarTower k K (RatFunc K⸨X⸩)]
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
    (b₀ : R →ₐ[k] Fₖ) (b₁ : S →ₐ[k] Fₖ)
    (hb₀ : ∀ a, formalAmbientDerivation q hq.ne' (b₀ a) = b₀ (δ a))
    (hb₁ : ∀ a, formalAmbientDerivation (q * m) (Nat.mul_pos hq hm).ne' (b₁ a) = b₁ (D a))
    (hMatch : ∀ a : R, b₁ (algebraMap R S a) = formalRatFuncExpand K m hm (b₀ a))
    (base : B →+* LaurentLogBase K)
    (hBase : ∀ a : B, b₀ (algebraMap B R a) = formalBaseEmbedding (base a))
    (Y₀ : Matrix j₀ j₀ R)
    (hGen : Algebra.adjoin B (Set.range fun ij : j₀ × j₀ => Y₀ ij.1 ij.2) = ⊤)
    (F₀ : (Matrix j₀ j₀ K⸨X⸩)ˣ) (W₀ V₀ : (Matrix j₀ j₀ (LaurentLogBase K))ˣ)
    (hNorm₀ : Y₀.map b₀.toRingHom = W₀.val.map formalBaseEmbedding.toRingHom *
      F₀.val.map ((RatFunc.C : K⸨X⸩ →+* Fₖ).comp (formalLaurentExpand K q hq)) *
        V₀.val.map formalBaseEmbedding.toRingHom)
    (U : (Matrix j₁ j₁ H)ˣ) (Y₁ : (Matrix j₁ j₁ S)ˣ)
    (hY : Y₁.val.map T.coaction.toRingHom =
      Y₁.val.map (Algebra.TensorProduct.includeLeft : S →ₐ[k] S ⊗[k] H).toRingHom *
        U.val.map (Algebra.TensorProduct.includeRight : H →ₐ[k] S ⊗[k] H).toRingHom)
    (F₁ : (Matrix j₁ j₁ K⸨X⸩)ˣ) (W₁ : (Matrix j₁ j₁ (LaurentLogBase K))ˣ)
    (hNorm₁ : Y₁.val.map b₁.toRingHom * W₁.val.map formalBaseEmbedding.toRingHom =
      F₁.val.map ((RatFunc.C : K⸨X⸩ →+* Fₖ).comp (formalLaurentExpand K (q * m) (Nat.mul_pos hq hm)))) :
    min (rad F₀.val) (rad F₀⁻¹.val) ≤ min (rad F₁.val) (rad F₁⁻¹.val) :=
  min_laurentRadii_le_of_tameDifferentialCover_of_rootField
    T n splitIn splitOut hSplit hGroup hq hm htame hn δ D hD hT b₀ b₁ hb₀ hb₁ hMatch
    base hBase Y₀ hGen F₀ W₀ V₀ hNorm₀ U Y₁ hY F₁ W₁ hNorm₁
    (fun c : ι → K => finiteTameScalarRootField c hm)

end EValuesFactorization.TateDisk
