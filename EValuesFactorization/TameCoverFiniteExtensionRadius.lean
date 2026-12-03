import EValuesFactorization.FormalLaurentCoefficientBaseChange
import EValuesFactorization.TameCoverRadius

/-! Radius bounds in the original coefficient field from a tame lift over an extension. -/

noncomputable section

open scoped LaurentSeries TensorProduct NNReal ENNReal Polynomial

namespace EValuesFactorization.TateDisk

open WideE StrictEUnit

set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 85000

variable {K L : Type*} [NontriviallyNormedField K] [NontriviallyNormedField L]
  [IsUltrametricDist L] [CompleteSpace L] [CharZero L] [NormedAlgebra K L]
  {r : ℝ≥0} [Fact (0 < r)]

local notation "FK" => RatFunc K⸨X⸩
local notation "FL" => RatFunc L⸨X⸩

variable {k R : Type*} [Field k] [CommRing R]
  [groundAlgebra : Algebra k (RatFunc (LaurentSeries L))]
  [baseAlgebra : Algebra R (RatFunc (LaurentSeries L))]

local instance : SMul k FL := groundAlgebra.toSMul
local instance : SMul R FL := baseAlgebra.toSMul
local instance : SMul L FL := (inferInstanceAs (Algebra L FL)).toSMul

/-- A tame lift over an isometric coefficient extension gives the same
radius bounds for the original formal Laurent prefactor and its inverse. -/
theorem pow_le_laurentRadii_of_tameCoverLift_of_coefficients
    (A : Type*) [CommRing A] [Algebra (TateDisk L r) A] [Algebra L A]
    [IsScalarTower L (TateDisk L r) A] [IsLocalization.Away (coordinate (K := L) r) A]
    {S H ι : Type*} [Algebra k L] [CommRing S] [CommRing H]
    [Fintype ι] [DecidableEq ι] [Algebra k R] [Algebra k S] [Algebra R S]
    [IsScalarTower k R S] [HopfAlgebra k H] [IsScalarTower k L FL] [IsScalarTower k R FL]
    (T : AffineHopfTorsor k R S H) (δ : Derivation k R R) (D : Derivation k S S)
    (hD : ∀ a, D (algebraMap R S a) = algebraMap R S (δ a))
    (hT : ∀ a, tensorDerivation D (T.coaction a) = T.coaction (D a))
    (s : S →+* A[X]) (p e : S →ₐ[R] FL) {q m : ℕ} (hq : q ≠ 0) (hm : 0 < m)
    (hp : ∀ a, formalAmbientDerivation q hq (p a) = p (D a))
    (he : ∀ a, formalAmbientDerivation q hq (e a) = e (D a))
    (hEval : ∀ a, e a = laurentLogTaylor r A (s a))
    (U : (Matrix ι ι H)ˣ) (Y : (Matrix ι ι S)ˣ)
    (hY : Y.val.map T.coaction.toRingHom =
      Y.val.map (Algebra.TensorProduct.includeLeft : S →ₐ[k] S ⊗[k] H).toRingHom *
        U.val.map (Algebra.TensorProduct.includeRight : H →ₐ[k] S ⊗[k] H).toRingHom)
    (W : (Matrix ι ι A[X])ˣ) (F : (Matrix ι ι K⸨X⸩)ˣ)
    (hNorm : Y.val.map p.toRingHom * W.val.map (laurentLogTaylor r A) =
      F.val.map ((formalRatFuncCoefficientMap (algebraMap K L)).comp
        ((RatFunc.C : K⸨X⸩ →+* FK).comp (formalLaurentExpand K m hm)))) :
    ((r ^ m : ℝ≥0) : ℝ≥0∞) ≤ min (matrixLaurentRadius F.val) (matrixLaurentRadius (F⁻¹).val) := by
  let eF := (laurentSeriesMap (algebraMap K L)).mapMatrix (m := ι) |>.toMonoidHom
  let F' := Units.map eF F
  have hNorm' : Y.val.map p.toRingHom * W.val.map (laurentLogTaylor r A) =
      F'.val.map ((RatFunc.C : L⸨X⸩ →+* FL).comp (formalLaurentExpand L m hm)) := by
    rw [hNorm]
    ext i j
    change formalRatFuncCoefficientMap (algebraMap K L) (RatFunc.C (formalLaurentExpand K m hm (F.val i j))) =
      RatFunc.C (formalLaurentExpand L m hm (laurentSeriesMap (algebraMap K L) (F.val i j)))
    rw [formalRatFuncCoefficientMap_C, laurentSeriesMap_formalLaurentExpand]
  have h := pow_le_laurentRadii_of_tameCoverLift_of_algebra A T δ D hD hT s p e hq hm hp he
    hEval U Y hY W F' hNorm'
  rwa [min_matrixLaurentRadius_units_map_algebraMap (L := L) F] at h

end EValuesFactorization.TateDisk
