import EValuesFactorization.DifferentialRationalPole
import EValuesFactorization.DifferentialTrace
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

/-! Transcendence of an antiderivative of a simple pole. -/

namespace EValuesFactorization

noncomputable section

section RationalCoordinate

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Evaluation at a transcendental element identifies the actual rational-function field
with the simple intermediate field it generates. -/
def ratFuncSimpleAdjoinEquiv (z : L) (hz : Transcendental K z) :
    RatFunc K ≃ₐ[K] IntermediateField.adjoin K ({z} : Set L) :=
  let h := transcendental_iff_injective.mp hz
  let e := IsFractionRing.liftAlgHom (K := RatFunc K) h
  (show RatFunc K ≃ₐ[K] e.fieldRange from AlgEquiv.ofInjectiveField e).trans
    (IntermediateField.equivOfEq
      (IsFractionRing.liftAlgHom_fieldRange_eq_of_range_eq h
        (Algebra.adjoin_singleton_eq_range_aeval K z).symm))

@[simp] theorem ratFuncSimpleAdjoinEquiv_algebraMap_coe
    (z : L) (hz : Transcendental K z) (p : Polynomial K) :
    ((ratFuncSimpleAdjoinEquiv z hz
      (algebraMap (Polynomial K) (RatFunc K) p)) :
        L) = Polynomial.aeval z p := by
  change IsFractionRing.liftAlgHom (K := RatFunc K) (transcendental_iff_injective.mp hz)
    (algebraMap (Polynomial K) (RatFunc K) p) = _
  simp

@[simp] theorem ratFuncSimpleAdjoinEquiv_X_coe (z : L) (hz : Transcendental K z) :
    ((ratFuncSimpleAdjoinEquiv z hz (RatFunc.X : RatFunc K)) : L) = z := by
  rw [← RatFunc.algebraMap_X, ratFuncSimpleAdjoinEquiv_algebraMap_coe, Polynomial.aeval_X]

end RationalCoordinate

private def derivationThroughAlgEquiv {k A B : Type*} [Field k] [Field A] [Field B]
    [Algebra k A] [Algebra k B] (e : A ≃ₐ[k] B) (D : Derivation k B B) :
    Derivation k A A := by
  refine Derivation.mk'
    (e.symm.toLinearEquiv.toLinearMap ∘ₗ D.toLinearMap ∘ₗ e.toLinearEquiv.toLinearMap) ?_
  intro a b
  change e.symm (D (e (a * b))) =
    a * e.symm (D (e b)) + b * e.symm (D (e a))
  rw [map_mul, D.leibniz, smul_eq_mul, smul_eq_mul,
    map_add, map_mul, map_mul, e.symm_apply_apply, e.symm_apply_apply]

variable {k K L : Type*} [Field k] [Field K] [Field L]
  [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L] [CharZero K]
variable (δ : Derivation k K K) (D : Derivation k L L)
variable (hD : ∀ a : K, D (algebraMap K L a) = algebraMap K L (δ a))

include hD

/-- The antiderivative obstruction transferred along a rational-coordinate presentation. -/
theorem transcendental_of_derivative_eq_coefficient_div_of_ratFuncEquiv
    (F : IntermediateField K L) (hF : ∀ y ∈ F, D y ∈ F)
    (e : RatFunc K ≃ₐ[K] F) (hX : D (e (RatFunc.X : RatFunc K) : L) = 1)
    {c : K} (hc : c ≠ 0) {x : L}
    (hx : D x = algebraMap K L c / (e (RatFunc.X : RatFunc K) : L)) :
    Transcendental F x := by
  letI : IsScalarTower k F L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower k K (RatFunc K) := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply k (Polynomial K) (RatFunc K),
      IsScalarTower.algebraMap_apply K (Polynomial K) (RatFunc K),
      IsScalarTower.algebraMap_apply k K (Polynomial K)]
  letI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let DF := intermediateFieldDerivation D F hF
  let DR := derivationThroughAlgEquiv (e.restrictScalars k) DF
  let q : F := (algebraMap K F c) / e (RatFunc.X : RatFunc K)
  have hCompat (y : F) : D (algebraMap F L y) = algebraMap F L (DF y) := rfl
  have hDR (a : K) : DR (algebraMap K (RatFunc K) a) = algebraMap K (RatFunc K) (δ a) := by
    apply e.injective
    change e (e.symm (DF (e (algebraMap K (RatFunc K) a)))) = e (algebraMap K (RatFunc K) (δ a))
    rw [e.apply_symm_apply, e.commutes, e.commutes]
    exact Subtype.ext (hD a)
  have hDRX : DR (RatFunc.X : RatFunc K) = 1 := by
    apply e.injective
    change e (e.symm (DF (e (RatFunc.X : RatFunc K)))) = e 1
    rw [e.apply_symm_apply, map_one]
    exact Subtype.ext hX
  intro hAlg
  have hxq : D x = algebraMap F L q := hx
  obtain ⟨y, hy⟩ := exists_antiderivative_of_isAlgebraic DF D hCompat hAlg hxq
  apply rationalDerivation_ne_coefficient_div_X δ DR hDR hDRX hc (e.symm y)
  apply e.injective
  change e (e.symm (DF (e (e.symm y)))) = e (algebraMap K (RatFunc K) c / RatFunc.X)
  rw [e.apply_symm_apply, e.apply_symm_apply, hy, map_div₀, e.commutes]

/-- If `D z = 1` and `z` is transcendental over a stable coefficient field `K`,
an antiderivative of `c / z` with `c ≠ 0` is transcendental over `K(z)`. -/
theorem transcendental_of_derivative_eq_coefficient_div
    {z : L} (hz : Transcendental K z) (hZ : D z = 1)
    {c : K} (hc : c ≠ 0) {x : L} (hx : D x = algebraMap K L c / z) :
    Transcendental (IntermediateField.adjoin K ({z} : Set L)) x := by
  let F := IntermediateField.adjoin K ({z} : Set L)
  have hF (y : L) (hy : y ∈ F) : D y ∈ F := by
    apply derivation_mem_intermediateAdjoin δ D hD (s := {z}) _ hy
    intro w hw
    obtain rfl := Set.mem_singleton_iff.mp hw
    rw [hZ]
    exact F.one_mem
  refine transcendental_of_derivative_eq_coefficient_div_of_ratFuncEquiv δ D hD
    (IntermediateField.adjoin K ({z} : Set L)) hF (ratFuncSimpleAdjoinEquiv z hz) ?_ hc ?_
  · rw [ratFuncSimpleAdjoinEquiv_X_coe, hZ]
  · rw [ratFuncSimpleAdjoinEquiv_X_coe]
    exact hx

end

end EValuesFactorization
