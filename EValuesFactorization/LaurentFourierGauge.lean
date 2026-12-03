import EValuesFactorization.GenericFourierQuotient
import EValuesFactorization.LaurentGaugeFiltration
import EValuesFactorization.LaurentWeylConnection
import LaurentOrdinaryDerivation

/-! Changing the local frame of a Laurent connection transports the Fourier relation. -/

noncomputable section

open HahnSeries StrictEUnit
open scoped LaurentSeries Matrix

namespace EValuesFactorization

variable {K ι : Type*} [Field K] [Fintype ι]

local notation "P" => LaurentPolynomial K
local notation "S" => K⸨X⸩

/-- Ordinary differentiation in the original coordinate, expressed at infinity. -/
def laurentInfinityDerivation : Derivation K S S where
  toFun f := -(single (1 : ℤ) (1 : K) * laurentEuler f)
  map_add' a b := by
    rw [show laurentEuler (a + b) = laurentEuler a + laurentEuler b from
      (laurentEulerLinear (k := K)).map_add a b, mul_add, neg_add]
  map_smul' c f := by
    ext n
    change (-(single (1 : ℤ) (1 : K) *
      laurentEuler (algebraMap K S c * f))).coeff n = _
    simp only [RingHom.id_apply, coeff_smul, smul_eq_mul, coeff_neg]
    have hCoeff (x : S) : (single (1 : ℤ) (1 : K) * x).coeff n = x.coeff (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, coeff_single_mul_add, one_mul]
    rw [hCoeff, hCoeff, laurentEuler_coeff, laurentEuler_coeff,
      LaurentSeries.algebraMap_apply, HahnSeries.C_apply]
    change -((↑(n - 1) : K) * (single (0 : ℤ) c * f).coeff (n - 1)) = _
    conv_lhs => rw [show n - 1 = (n - 1) + 0 by omega, coeff_single_mul_add]
    ring
  map_one_eq_zero' := by
    change -(single (1 : ℤ) (1 : K) * laurentEulerDerivation (k := K) 1) = 0
    rw [Derivation.map_one_eq_zero, mul_zero, neg_zero]
  leibniz' a b := by
    change -(single (1 : ℤ) (1 : K) * laurentEuler (a * b)) =
      a * -(single (1 : ℤ) (1 : K) * laurentEuler b) + b * -(single (1 : ℤ) (1 : K) * laurentEuler a)
    rw [laurentEuler_mul]
    ring

theorem laurentInfinityDerivation_apply (f : S) :
    laurentInfinityDerivation f = -(single (1 : ℤ) (1 : K) * laurentEuler f) := rfl

theorem laurentPolynomialToSeries_finiteLaurentDerivation (f : P) :
    laurentPolynomialToSeries (finiteLaurentDerivation f) =
      laurentOrdinaryDerivation (laurentPolynomialToSeries f) := by
  change laurentPolynomialToSeries ((LaurentPolynomial.T (-1) : P) * finiteLaurentEuler f) = _
  rw [map_mul, laurentPolynomialToSeries_finiteLaurentEuler,
    show laurentPolynomialToSeries (LaurentPolynomial.T (-1) : P) = single (-1 : ℤ) (1 : K) from
      laurentPolynomialToSeries_single (-1) 1]
  rfl

theorem laurentPolynomialToSeriesAtInfinity_finiteLaurentDerivation (f : P) :
    laurentPolynomialToSeriesAtInfinity (finiteLaurentDerivation f) =
      laurentInfinityDerivation (laurentPolynomialToSeriesAtInfinity f) := by
  ext j
  rw [laurentPolynomialToSeriesAtInfinity_coeff, finiteLaurentDerivation_coeff,
    laurentInfinityDerivation_apply, coeff_neg]
  have hCoeff (x : S) : (single (1 : ℤ) (1 : K) * x).coeff j = x.coeff (j - 1) := by
    conv_lhs => rw [show j = (j - 1) + 1 by omega, coeff_single_mul_add, one_mul]
  rw [hCoeff, laurentEuler_coeff, laurentPolynomialToSeriesAtInfinity_coeff, ← neg_mul,
    ← Int.cast_neg, show -(j - 1) = -j + 1 by omega]

private theorem derivation_mulVec (δ : Derivation K S S) (H : Matrix ι ι S) (v : ι → S) :
    (fun i => δ ((H *ᵥ v) i)) = H.map δ *ᵥ v + H *ᵥ fun i => δ (v i) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, map_sum δ, Derivation.leibniz, smul_eq_mul,
    Matrix.map_apply, Pi.add_apply, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- A matrix gauge equation induces the corresponding normal form on every
Laurent vector. The scalar term in the Fourier relation commutes with the gauge. -/
theorem laurentGaugeAction_fourierRelation
    (φ : P →ₐ[K] S) (δ : Derivation K S S)
    (hδ : ∀ f, φ (finiteLaurentDerivation f) = δ (φ f))
    (A : Matrix ι ι P) (H G : Matrix ι ι S) (ξ : K)
    (hG : H * A.map φ = H.map δ + G * H) (v : ι → P) :
    let f := laurentGaugeAction H φ v
    laurentGaugeAction H φ (fourierRelationOperator (laurentConnectionOperator A) ξ v) =
      (fun i => δ (f i)) + G *ᵥ f + ξ • f := by
  let w : ι → S := fun i => φ (v i)
  have hExpand : (fun i => φ (fourierRelationOperator (laurentConnectionOperator A) ξ v i)) =
      (fun i => δ (w i)) + A.map φ *ᵥ w + ξ • w := by
    funext i
    change φ (finiteLaurentDerivation (v i) + (A *ᵥ v) i + ξ • v i) = _
    have hMul : φ ((A *ᵥ v) i) = (A.map φ *ᵥ w) i :=
      RingHom.map_mulVec φ.toRingHom A v i
    have hξ : φ (ξ • v i) = ξ • φ (v i) := by
      rw [LaurentPolynomial.smul_eq_C_mul, map_mul, LaurentPolynomial.C_eq_algebraMap,
        φ.commutes, LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul]
    simp only [map_add, hδ, hMul, hξ, Pi.add_apply, Pi.smul_apply, w]
  have hSmul (x : ι → S) : ξ • x = (algebraMap K S ξ) • x := by
    funext i
    simpa only [Pi.smul_apply, smul_eq_mul, LaurentSeries.algebraMap_apply] using
      (HahnSeries.C_mul_eq_smul (r := ξ) (x := x i)).symm
  change H *ᵥ (fun i => φ (fourierRelationOperator (laurentConnectionOperator A) ξ v i)) =
    (fun i => δ ((H *ᵥ w) i)) + G *ᵥ (H *ᵥ w) + ξ • (H *ᵥ w)
  rw [hExpand, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_mulVec, hG,
    Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hSmul w, Matrix.mulVec_smul_assoc,
    ← hSmul (H *ᵥ w), derivation_mulVec]
  abel

end EValuesFactorization
