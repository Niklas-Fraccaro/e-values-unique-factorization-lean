import EValuesFactorization.LatticeFlat
import EValuesFactorization.Units
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.RingTheory.Derivation.Basic

/-! Squarefreeness of the exponential binomial used in Theorem 12. -/

namespace EValuesFactorization

noncomputable section

local notation "k" => WideE.AlgebraicComplex
local notation "B" => exponentialAlgebra
local notation "G" => AddMonoidAlgebra k k
local instance exponentialSquarefreeAlgebra : Algebra k B := exponentialAlgebra.algebra
local instance exponentialSquarefreeSMul : SMul k B := exponentialAlgebra.algebra.toSMul
local instance exponentialSquarefreeModule : Module k B := exponentialAlgebra.algebra.toModule
local instance exponentialSquarefreeSelfModule : Module B B := Semiring.toModule

private def exponentialWeight : G →ₗ[k] G :=
  Finsupp.lsum k fun a => Finsupp.lsingle a ∘ₗ LinearMap.mul k k a

private theorem exponentialWeight_single (a c : k) :
    exponentialWeight (AddMonoidAlgebra.single a c) = AddMonoidAlgebra.single a (a * c) := by
  change Finsupp.lsum k _ (Finsupp.single a c) = _
  rw [Finsupp.lsum_single]
  rfl

private theorem exponentialWeight_mul (p q : G) :
    exponentialWeight (p * q) = p * exponentialWeight q + q * exponentialWeight p := by
  induction p using Finsupp.induction_linear generalizing q with
  | zero => simp
  | add p r hp hr =>
      simp only [add_mul, mul_add, map_add, hp, hr]
      abel
  | single a c =>
      change exponentialWeight (AddMonoidAlgebra.single a c * q) =
        AddMonoidAlgebra.single a c * exponentialWeight q +
          q * exponentialWeight (AddMonoidAlgebra.single a c)
      induction q using Finsupp.induction_linear with
      | zero => simp
      | add q r hq hr =>
          simp only [add_mul, mul_add, map_add, hq, hr]
          abel
      | single b d =>
          change exponentialWeight (AddMonoidAlgebra.single a c * AddMonoidAlgebra.single b d) =
            AddMonoidAlgebra.single a c * exponentialWeight (AddMonoidAlgebra.single b d) +
              AddMonoidAlgebra.single b d * exponentialWeight (AddMonoidAlgebra.single a c)
          simp only [AddMonoidAlgebra.single_mul_single, exponentialWeight_single]
          rw [add_comm b a, ← AddMonoidAlgebra.single_add]
          congr 1
          ring

/-- The exponential derivation multiplies the coefficient at each exponent by that exponent. -/
def exponentialDerivation : Derivation k B B := by
  let e := algebraicExponentialGroupAlgebraEquiv
  refine Derivation.mk' (e.toLinearEquiv.toLinearMap ∘ₗ exponentialWeight ∘ₗ
    e.symm.toLinearEquiv.toLinearMap) ?_
  intro a b
  change e (exponentialWeight (e.symm (a * b))) =
    a * e (exponentialWeight (e.symm b)) + b * e (exponentialWeight (e.symm a))
  rw [map_mul, exponentialWeight_mul, map_add, map_mul, map_mul,
    e.apply_symm_apply, e.apply_symm_apply]

@[simp] theorem exponentialDerivation_exponentialValue (b : k) :
    exponentialDerivation (exponentialValue b) = b • exponentialValue b := by
  let e := algebraicExponentialGroupAlgebraEquiv
  have h (a c : k) : e (AddMonoidAlgebra.single a c) = c • exponentialValue a := by
    apply Subtype.ext
    exact exponentialEval_single a c
  have hb : e.symm (exponentialValue b) = AddMonoidAlgebra.single b 1 := by
    apply e.injective
    rw [e.apply_symm_apply]
    apply Subtype.ext
    change Complex.exp (b : ℂ) = exponentialEval (AddMonoidAlgebra.single b 1)
    simpa only [exponentialEval_single] using (one_mul (Complex.exp (b : ℂ))).symm
  change e (exponentialWeight (e.symm (exponentialValue b))) = _
  rw [hb, exponentialWeight_single, mul_one, h]

private theorem isUnit_exponentialValue (b : k) : IsUnit (exponentialValue b) := by
  refine isUnit_of_mul_eq_one _ (exponentialValue (-b)) (Subtype.ext ?_)
  change Complex.exp (b : ℂ) * Complex.exp ((-b : k) : ℂ) = 1
  rw [← Complex.exp_add]
  rw [show ((-b : k) : ℂ) = -(b : ℂ) from rfl, add_neg_cancel, Complex.exp_zero]

private theorem squarefree_of_isUnit_derivation
    {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (D : Derivation R A A) {f : A} (hf : IsUnit (D f)) : Squarefree f := by
  intro q hq
  obtain ⟨r, rfl⟩ := hq
  apply isUnit_of_dvd_unit _ hf
  refine ⟨q * D r + r * (D q + D q), ?_⟩
  simp only [D.leibniz, smul_eq_mul]
  ring

/-- Every exponential binomial with a nonzero exponent is squarefree in the coefficient ring. -/
theorem squarefree_exponentialValue_sub_scalar {b : k} (hb : b ≠ 0) (c : k) :
    Squarefree (exponentialValue b - algebraMap k B c) := by
  apply squarefree_of_isUnit_derivation (R := k) (A := B) exponentialDerivation
  rw [map_sub, exponentialDerivation.map_algebraMap, sub_zero,
    exponentialDerivation_exponentialValue, Algebra.smul_def]
  exact ((isUnit_iff_ne_zero.mpr hb).map (algebraMap k B)).mul (isUnit_exponentialValue b)

/-- The coefficient `e - 1` used in Theorem 12 is squarefree in `B`. -/
theorem squarefree_e_sub_one : Squarefree (exponentialValue 1 - (1 : B)) := by
  simpa only [map_one] using squarefree_exponentialValue_sub_scalar (one_ne_zero : (1 : k) ≠ 0) 1

private def exponentialSquarefreeGCD : GCDMonoid B := by
  classical
  apply gcdMonoidOfExistsGCD
  intro x y
  obtain ⟨g, hg⟩ := exists_exponential_finset_gcd ({x, y} : Finset B) id
  exact ⟨g, fun z => by simpa [Finset.forall_mem_insert] using (hg z).symm⟩

/-- The exponential coefficient ring is integrally closed by its finite GCD property. -/
theorem exponentialAlgebra_isIntegrallyClosed : IsIntegrallyClosed B := by
  letI : Nonempty (GCDMonoid B) := ⟨exponentialSquarefreeGCD⟩
  exact GCDMonoid.toIsIntegrallyClosed (R := B)

set_option synthInstance.maxHeartbeats 120000 in
/-- The principal ideal generated by `e - 1` is radical in the exponential coefficient ring. -/
theorem isRadical_e_sub_one : IsRadical (exponentialValue 1 - (1 : B)) := by
  letI : Nonempty (GCDMonoid B) := ⟨exponentialSquarefreeGCD⟩
  exact Squarefree.isRadical (R := B) squarefree_e_sub_one

/-- A nontrivial exponential binomial has no square root in the fraction field of `B`. -/
theorem not_isSquare_fraction_exponentialValue_sub_scalar
    (K : Type*) [Field K] [Algebra B K] [IsFractionRing B K]
    {b c : k} (hb : b ≠ 0) (hc : c ≠ 0) :
    ¬ IsSquare (algebraMap B K (exponentialValue b - algebraMap k B c)) := by
  let f := exponentialValue b - algebraMap k B c
  rintro ⟨r, hr⟩
  change algebraMap B K f = r * r at hr
  letI : IsIntegrallyClosed B := exponentialAlgebra_isIntegrallyClosed
  have hrIntegral : IsIntegral B (r ^ 2) := by
    rw [pow_two, ← hr]
    exact isIntegral_algebraMap
  obtain ⟨y, hy⟩ :=
    IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (by decide : 0 < 2) hrIntegral
  have hyf : y * y = f := IsFractionRing.injective B K (by rw [map_mul, hy, ← hr])
  have hyUnit := squarefree_exponentialValue_sub_scalar hb c y ⟨1, by rw [mul_one, hyf]⟩
  apply not_isUnit_exponentialValue_sub_scalar exponentialIndependence hb hc
  change IsUnit f
  rw [← hyf]
  exact hyUnit.mul hyUnit

/-- The coefficient `e - 1` is nonsquare in the fraction field of `B`. -/
theorem not_isSquare_fraction_e_sub_one
    (K : Type*) [Field K] [Algebra B K] [IsFractionRing B K] :
    ¬ IsSquare (algebraMap B K (exponentialValue 1 - (1 : B))) := by
  simpa only [map_one] using
    not_isSquare_fraction_exponentialValue_sub_scalar K
      (one_ne_zero : (1 : k) ≠ 0) (one_ne_zero : (1 : k) ≠ 0)

end

end EValuesFactorization
