import EValuesFactorization.UnitriangularLogarithm
import WideE.NegativeWeightSubgroup

/-! A coordinate on the lowest adjoint weight separates one root factor. -/

namespace EValuesFactorization

noncomputable section

open Function WideE
open scoped Matrix TensorProduct

section Filtration

variable {k R : Type*} [Field k] [CharZero k] [Ring R] [Algebra k R]
  [FiniteDimensional k R] [Algebra ℚ R] [IsScalarTower ℚ k R]

local notation "B" => kostantWeightFiltration (k := k)

/-- A linear form on the first filtration quotient reads the same coordinate
on a negative tangent and on its exponential minus the identity. -/
theorem linear_exp_sub_one_of_weightFiltration (h : R) (ℓ : R →ₗ[k] k)
    (hℓ : ∀ X ∈ B h 2, ℓ X = 0) {X : R} (hX : X ∈ B h 1) :
    ℓ (IsNilpotent.exp X - 1) = ℓ X := by
  obtain ⟨n, hn⟩ := isNilpotent_of_mem_kostantWeightFiltration h (by decide : 0 < 1) hX
  have hN : X ^ (n + 2) = 0 := pow_eq_zero_of_le (by omega) hn
  let T (i : ℕ) := ((Nat.factorial i : ℚ)⁻¹) • X ^ i
  have hSum : (∑ i ∈ Finset.range n, T (i + 1 + 1)) ∈ B h 2 := by
    apply Submodule.sum_mem
    intro i hi
    change ((Nat.factorial (i + 1 + 1) : ℚ)⁻¹) • X ^ (i + 1 + 1) ∈ B h 2
    rw [← IsScalarTower.algebraMap_smul k]
    apply Submodule.smul_mem
    exact kostantWeightFiltration_antitone h (by omega : 2 ≤ (i + 1 + 1) * 1)
      (pow_mem_kostantWeightFiltration h hX (i + 1 + 1))
  rw [IsNilpotent.exp_eq_sum hN]
  change ℓ ((∑ i ∈ Finset.range (n + 2), T i) - 1) = _
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have hT₀ : T 0 = 1 := by simp [T]
  have hT₁ : T (0 + 1) = X := by simp [T]
  rw [hT₀, add_sub_cancel_right, map_add, hT₁, hℓ _ hSum, zero_add]

omit [CharZero k] [FiniteDimensional k R] [Algebra ℚ R] [IsScalarTower ℚ k R] in
/-- The first weight coordinate adds under multiplication of units
congruent to the identity in the negative filtration. -/
theorem linear_mul_sub_one_of_weightFiltration (h : R) (ℓ : R →ₗ[k] k)
    (hℓ : ∀ X ∈ B h 2, ℓ X = 0) {X Y : R} (hX : X - 1 ∈ B h 1) (hY : Y - 1 ∈ B h 1) :
    ℓ (X * Y - 1) = ℓ (X - 1) + ℓ (Y - 1) := by
  have hDeep : (X - 1) * (Y - 1) ∈ B h 2 :=
    mul_mem_kostantWeightFiltration (k := k) (R := R) h (r := 1) (s := 1) hX hY
  have hZero : ℓ ((X - 1) * (Y - 1)) = 0 := hℓ _ hDeep
  have hEq : X * Y - 1 = (X - 1) + (Y - 1) + (X - 1) * (Y - 1) := by noncomm_ring
  rw [hEq, map_add, map_add, hZero, add_zero]

end Filtration

section Group

universe u

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] {n : ℕ}

local notation "G" => (H →ₐ[k] k)
local notation "g" => hopfInvariantDerivations k H
local notation "Mat" => Matrix (Fin n) (Fin n) k
local notation "B" => kostantWeightFiltration (k := k)

set_option maxHeartbeats 2300000 in
/-- If a linear coordinate on the lowest adjoint weight takes value one on
a root direction, every point factors into the kernel of that coordinate
and one point of the corresponding root family. -/
theorem exists_rootFactorization_of_lowestWeight
    (P : UnitriangularHopfPresentation k H n) (h : Mat) (ℓ : Mat →ₗ[k] k)
    (hWeight : ∀ D : g, hopfLieMatrix P.matrix.val D ∈ B h 1)
    (hℓ : ∀ X ∈ B h 2, ℓ X = 0)
    (x : g) (hx : ℓ (hopfLieMatrix P.matrix.val x) = 1) :
    letI : Group G := hopfPointGroup
    let e (t : k) := P.logarithmEquiv.symm (t • x)
    ∃ χ : G →* Multiplicative k,
      (∀ p : G, χ p = Multiplicative.ofAdd (ℓ (hopfLieMatrix P.matrix.val (P.logarithm p)))) ∧
      (∀ t : k, χ (e t) = Multiplicative.ofAdd t) ∧
      ∀ p : G, ∃ q ∈ χ.ker, ∃ t : k, p = q * e t := by
  letI : Group G := hopfPointGroup
  let ρ := hopfPointMatrix (A := k) P.matrix P.comul P.counit
  let e (t : k) := P.logarithmEquiv.symm (t • x)
  let N (p : G) := hopfLieMatrix P.matrix.val (P.logarithm p)
  let φ (p : G) := ℓ ((ρ p).val - 1)
  have hp (p : G) : (ρ p).val = IsNilpotent.exp (N p) := P.pointMatrix_eq_exp_logarithm p
  have hφ (p : G) : φ p = ℓ (N p) := by
    change ℓ ((ρ p).val - 1) = _
    rw [hp]
    exact linear_exp_sub_one_of_weightFiltration h ℓ hℓ (hWeight _)
  have hMem (p : G) : (ρ p).val - 1 ∈ B h 1 := by
    rw [hp]
    exact exp_sub_one_mem_kostantWeightFiltration h (by decide) (hWeight _)
  have hAdd (p q : G) : φ (p * q) = φ p + φ q := by
    change ℓ ((ρ (p * q)).val - 1) = ℓ ((ρ p).val - 1) + ℓ ((ρ q).val - 1)
    rw [map_mul, Units.val_mul]
    exact linear_mul_sub_one_of_weightFiltration h ℓ hℓ (X := (ρ p).val) (Y := (ρ q).val) (hMem p) (hMem q)
  have hOne : φ 1 = 0 := by
    change ℓ ((ρ 1).val - 1) = 0
    rw [map_one, Units.val_one, sub_self, map_zero]
  let χ : G →* Multiplicative k :=
    { toFun := fun p => Multiplicative.ofAdd (φ p)
      map_one' := hOne
      map_mul' := hAdd }
  have hχ (t : k) : χ (e t) = Multiplicative.ofAdd t := by
    change φ (e t) = t
    rw [hφ]
    have hlog : P.logarithm (e t) = t • x := P.logarithmEquiv.apply_symm_apply _
    have hN : N (e t) = t • hopfLieMatrix P.matrix.val x := by
      change (hopfLieMatrixHom P.matrix.val P.comul) (P.logarithm (e t)) = _
      rw [hlog]
      exact LieHom.map_smul (hopfLieMatrixHom P.matrix.val P.comul) t x
    rw [hN, map_smul, hx, smul_eq_mul, mul_one]
  refine ⟨χ, fun p => congrArg Multiplicative.ofAdd (hφ p), hχ, fun p => ?_⟩
  let t := Multiplicative.toAdd (χ p)
  refine ⟨p * (e t)⁻¹, ?_, t, by rw [mul_assoc, inv_mul_cancel, mul_one]⟩
  rw [MonoidHom.mem_ker, map_mul, map_inv, hχ]
  exact mul_inv_cancel (χ p)

end Group

end

end EValuesFactorization
