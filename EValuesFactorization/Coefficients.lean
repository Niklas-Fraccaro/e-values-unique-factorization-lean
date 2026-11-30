import EValuesFactorization.Localization
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.TensorProduct.Basic

/-! The coefficient test and the scalar intersection from Proposition 11. -/

namespace EValuesFactorization

section Basis

variable {B E ι : Type*} [CommRing B] [CommRing E] [Algebra B E]

/-- A scalar divides an element exactly when it divides each of its coordinates. -/
theorem scalar_dvd_iff_dvd_coefficients (basis : Basis ι B E) (x : E) (b : B) :
    algebraMap B E b ∣ x ↔ ∀ i, b ∣ basis.repr x i := by
  classical
  constructor
  · rintro ⟨y, hy⟩ i
    refine ⟨basis.repr y i, ?_⟩
    rw [hy, ← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul]
  · intro h
    let q : ι → B := fun i =>
      if i ∈ (basis.repr x).support then Classical.choose (h i) else 0
    let c : ι →₀ B := Finsupp.onFinset (basis.repr x).support q (by
      intro i hi
      by_contra hnot
      exact hi (if_neg hnot))
    refine ⟨basis.repr.symm c, basis.repr.injective ?_⟩
    rw [← Algebra.smul_def, map_smul, LinearEquiv.apply_symm_apply]
    ext i
    change basis.repr x i = (b • c) i
    rw [Finsupp.smul_apply, smul_eq_mul, Finsupp.onFinset_apply]
    by_cases hi : i ∈ (basis.repr x).support
    · simpa only [q, if_pos hi] using Classical.choose_spec (h i)
    · simp only [q, if_neg hi, mul_zero]
      exact Finsupp.not_mem_support_iff.mp hi

variable [IsDomain B]

/-- If the basis contains 1, a fraction of scalars lying in the algebra is itself a scalar. -/
theorem scalarIntersection_of_basis (basis : Basis ι B E) (i : ι) (hi : basis i = 1)
    (x : E) (a b : B) (hb : b ≠ 0) (h : algebraMap B E b * x = algebraMap B E a) :
    ∃ c : B, algebraMap B E c = x := by
  classical
  have hrepr : b • basis.repr x = a • Finsupp.single i 1 := by
    rw [← basis.repr.map_smul, Algebra.smul_def, h, ← mul_one (algebraMap B E a),
      ← Algebra.smul_def, basis.repr.map_smul, ← hi, basis.repr_self]
  refine ⟨basis.repr x i, ?_⟩
  apply basis.repr.injective
  rw [← mul_one (algebraMap B E _), ← Algebra.smul_def, map_smul, ← hi, basis.repr_self]
  ext j
  by_cases hj : j = i
  · subst j
    simp
  · have hzero : b * basis.repr x j = 0 := by
      simpa [Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply, Ne.symm hj]
        using congrArg (fun f : ι →₀ B => f j) hrepr
    simp [Finsupp.smul_apply, Finsupp.single_apply, Ne.symm hj,
      (mul_eq_zero.mp hzero).resolve_left hb]

variable [NormalizedGCDMonoid B]

/-- The gcd of the finite family of nonzero coordinates. -/
noncomputable def coefficientGcd (basis : Basis ι B E) (x : E) : B :=
  (basis.repr x).support.gcd (basis.repr x)

theorem scalar_dvd_iff_dvd_coefficientGcd (basis : Basis ι B E) (x : E) (b : B) :
    algebraMap B E b ∣ x ↔ b ∣ coefficientGcd basis x := by
  rw [scalar_dvd_iff_dvd_coefficients, coefficientGcd, Finset.dvd_gcd_iff]
  constructor
  · exact fun h i _ => h i
  · intro h i
    by_cases hi : i ∈ (basis.repr x).support
    · exact h i hi
    · rw [Finsupp.not_mem_support_iff.mp hi]
      exact dvd_zero _

/-- The remaining content input after the coefficient gcd is the Gauss identity. -/
noncomputable def contentOfBasis (basis : Basis ι B E)
    (gauss : ∀ x y, Associated (coefficientGcd basis (x * y))
      (coefficientGcd basis x * coefficientGcd basis y)) :
    Content (algebraMap B E) where
  value := coefficientGcd basis
  dvd_iff := scalar_dvd_iff_dvd_coefficientGcd basis
  mul_associated := gauss

theorem coefficientGcd_smul (basis : Basis ι B E) {a : B} (ha : a ≠ 0) (x : E) :
    coefficientGcd basis (a • x) = normalize a * coefficientGcd basis x := by
  classical
  simp only [coefficientGcd, map_smul, Finsupp.support_smul_eq ha, Finsupp.smul_apply, smul_eq_mul]
  exact Finset.gcd_mul_left

private theorem coefficientGcd_ne_zero (basis : Basis ι B E) {x : E} (hx : x ≠ 0) :
    coefficientGcd basis x ≠ 0 := by
  intro hz
  have hd : algebraMap B E (coefficientGcd basis x) ∣ x :=
    (scalar_dvd_iff_dvd_coefficientGcd basis x _).mpr
    (dvd_refl (coefficientGcd basis x))
  rw [hz, map_zero, zero_dvd_iff] at hd
  exact hx hd

private theorem exists_primitive_coefficientGcd (basis : Basis ι B E) {x : E} (hx : x ≠ 0) :
    ∃ y : E, x = algebraMap B E (coefficientGcd basis x) * y ∧
      IsUnit (coefficientGcd basis y) := by
  obtain ⟨y, hy⟩ := (scalar_dvd_iff_dvd_coefficientGcd basis x _).mpr
    (dvd_refl (coefficientGcd basis x))
  have hne := coefficientGcd_ne_zero basis hx
  refine ⟨y, hy, Associates.mk_eq_one.mp ?_⟩
  have hg := congrArg (coefficientGcd basis) hy
  rw [← Algebra.smul_def, coefficientGcd_smul basis hne] at hg
  have hmk : Associates.mk (coefficientGcd basis x) * Associates.mk (coefficientGcd basis y) =
      Associates.mk (coefficientGcd basis x) * 1 := by
    calc
      _ = Associates.mk (normalize (coefficientGcd basis x)) *
          Associates.mk (coefficientGcd basis y) :=
        congrArg (· * Associates.mk (coefficientGcd basis y)) (Associates.mk_normalize _).symm
      _ = _ := by rw [Associates.mk_mul_mk, ← hg, mul_one]
  exact mul_left_cancel₀ (Associates.mk_ne_zero.mpr hne) hmk

variable [IsDomain E] [UniqueFactorizationMonoid B]

private theorem primitive_mul_of_prime_image (basis : Basis ι B E)
    (prime_image : ∀ p : B, Prime p → Prime (algebraMap B E p))
    {x y : E} (hx : IsUnit (coefficientGcd basis x)) (hy : IsUnit (coefficientGcd basis y)) :
    IsUnit (coefficientGcd basis (x * y)) := by
  by_contra hn
  have hprimitive : ∀ p : B, Prime p → p ∣ coefficientGcd basis (x * y) → False := by
    intro p hp hd
    have hab : algebraMap B E p ∣ x ∨ algebraMap B E p ∣ y :=
      (prime_image p hp).dvd_mul.mp
        ((scalar_dvd_iff_dvd_coefficientGcd basis (x * y) p).mpr hd)
    rcases hab with ha | hb
    · exact hp.not_unit (isUnit_of_dvd_unit
        ((scalar_dvd_iff_dvd_coefficientGcd basis x p).mp ha) hx)
    · exact hp.not_unit (isUnit_of_dvd_unit
        ((scalar_dvd_iff_dvd_coefficientGcd basis y p).mp hb) hy)
  have hne : ∀ z : E, IsUnit (coefficientGcd basis z) → z ≠ 0 := by
    rintro z hz rfl
    simp [coefficientGcd] at hz
  have hp0 := coefficientGcd_ne_zero basis (mul_ne_zero (hne _ hx) (hne _ hy))
  obtain ⟨p, hp, hd⟩ := WfDvdMonoid.exists_irreducible_factor hn hp0
  exact hprimitive p (UniqueFactorizationMonoid.irreducible_iff_prime.mp hp) hd

/-- Gauss's content identity on a factorial stage whose primes remain prime in the algebra. -/
theorem coefficientGcd_mul_of_prime_image (basis : Basis ι B E)
    (prime_image : ∀ p : B, Prime p → Prime (algebraMap B E p)) (x y : E) :
    Associated (coefficientGcd basis (x * y))
      (coefficientGcd basis x * coefficientGcd basis y) := by
  by_cases hx : x = 0
  · simp [hx, coefficientGcd, Associated.refl]
  by_cases hy : y = 0
  · simp [hy, coefficientGcd, Associated.refl]
  obtain ⟨r, hr, hpr⟩ := exists_primitive_coefficientGcd basis hx
  obtain ⟨s, hs, hps⟩ := exists_primitive_coefficientGcd basis hy
  have hunit := primitive_mul_of_prime_image basis prime_image hpr hps
  set a := coefficientGcd basis x
  set b := coefficientGcd basis y
  have hab : a * b ≠ 0 := mul_ne_zero (coefficientGcd_ne_zero basis hx)
    (coefficientGcd_ne_zero basis hy)
  have heq : x * y = (a * b) • (r * s) := by
    rw [Algebra.smul_def, map_mul, ← mul_mul_mul_comm, ← hr, ← hs]
  rw [heq, coefficientGcd_smul basis hab]
  exact (associated_mul_unit_left _ _ hunit).trans (normalize_associated _)

end Basis

open scoped TensorProduct

/-- A tensor decomposition as in (1) implies the scalar intersection in Proposition 11. -/
theorem scalarIntersection_of_tensorDecomposition {k B C E : Type*}
    [Field k] [CommRing B] [IsDomain B] [CommRing C] [Nontrivial C] [CommRing E]
    [Algebra k B] [Algebra k C] [Algebra B E] (e : (B ⊗[k] C) ≃ₐ[B] E)
    (x : E) (a b : B) (hb : b ≠ 0) (h : algebraMap B E b * x = algebraMap B E a) :
    ∃ c : B, algebraMap B E c = x := by
  have hli : LinearIndepOn k id ({1} : Set C) :=
    (linearIndepOn_singleton_iff k).mpr one_ne_zero
  let i : hli.extend (Set.subset_univ _) := ⟨1, hli.subset_extend _ (by simp)⟩
  let basis := ((Basis.extend hli).baseChange B).map e.toLinearEquiv
  have hi : basis i = 1 := by
    change e (((Basis.extend hli).baseChange B) i) = 1
    rw [Basis.baseChange_apply, Basis.extend_apply_self, ← Algebra.TensorProduct.one_def, map_one]
  exact scalarIntersection_of_basis basis i hi x a b hb h

end EValuesFactorization
