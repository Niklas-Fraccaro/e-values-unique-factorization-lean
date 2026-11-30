import WideE.PVTorsor
import PointedTorsor

/-! A unit satisfying a first-order equation gives a character of a
differential affine torsor. -/

noncomputable section

open scoped TensorProduct
open StrictEUnit

namespace EValuesFactorization

private theorem unit_inverse_firstOrder {k S : Type*} [CommRing k] [CommRing S] [Algebra k S]
    (d : Derivation k S S) (u : Sˣ) (c : S) (hu : d (u : S) = c * (u : S)) :
    d (↑u⁻¹ : S) = -c * (↑u⁻¹ : S) := by
  have hc : (↑u⁻¹ : S) * (c * (u : S)) = c := by
    rw [mul_left_comm, Units.inv_mul, mul_one]
  have hzero := d.leibniz (u : S) (↑u⁻¹ : S)
  rw [Units.mul_inv, d.map_one_eq_zero, smul_eq_mul, smul_eq_mul, hu, hc] at hzero
  have hneg := eq_neg_of_add_eq_zero_left hzero.symm
  calc
    d (↑u⁻¹ : S) = (↑u⁻¹ : S) * ((u : S) * d (↑u⁻¹ : S)) := by
      rw [← mul_assoc, Units.inv_mul, one_mul]
    _ = -c * (↑u⁻¹ : S) := by rw [hneg, mul_comm]

section Character

variable {k B S H : Type*} [Field k] [CommRing B] [CommRing S] [CommRing H] [Nontrivial S]
  [Algebra k B] [Algebra k S] [Algebra B S] [IsScalarTower k B S] [HopfAlgebra k H]

private theorem tmul_unit_left_injective {C : Type*} [CommRing C] [Algebra k C] (u : Sˣ) :
    Function.Injective (fun c : C => (u : S) ⊗ₜ[k] c) := by
  intro x y h
  apply (Algebra.TensorProduct.includeRight_injective (algebraMap k S).injective :
    Function.Injective (Algebra.TensorProduct.includeRight : C →ₐ[k] S ⊗[k] C))
  have hm := congrArg (fun z : S ⊗[k] C => ((↑u⁻¹ : S) ⊗ₜ[k] (1 : C)) * z) h
  simpa only [Algebra.TensorProduct.tmul_mul_tmul, Units.inv_mul, one_mul] using hm

variable (X : WideE.AffineHopfTorsor k B S H) (d : Derivation k S S)
  (hX : ∀ s, tensorDerivation d (X.coaction s) = X.coaction (d s))
  (hC : ∀ s, d s = 0 → ∃ c : k, algebraMap k S c = s)
  (u : Sˣ) (a : B) (hu : d (u : S) = algebraMap B S a * (u : S))

include hX hu in
omit [Nontrivial S] in
private theorem firstOrderRatio_constant :
    tensorDerivation d (X.coaction (u : S) * ((↑u⁻¹ : S) ⊗ₜ[k] (1 : H))) = 0 := by
  let c := algebraMap B S a
  let z := (↑u⁻¹ : S) ⊗ₜ[k] (1 : H)
  let t := c ⊗ₜ[k] (1 : H)
  have hz : tensorDerivation d z = -(t * z) := by
    change tensorDerivation d ((↑u⁻¹ : S) ⊗ₜ[k] (1 : H)) =
      -((c ⊗ₜ[k] (1 : H)) * ((↑u⁻¹ : S) ⊗ₜ[k] (1 : H)))
    rw [tensorDerivation_tmul, unit_inverse_firstOrder d u c hu, neg_mul,
      TensorProduct.neg_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  have ht : tensorDerivation d (X.coaction (u : S)) = t * X.coaction (u : S) := by
    rw [hX, hu, map_mul, X.coaction.commutes]
    rfl
  change tensorDerivation d (X.coaction (u : S) * z) = 0
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hz, ht]
  ring

private def firstOrderWeight : H :=
  (tensorConstantsEquiv d hC).symm
    ⟨X.coaction (u : S) * ((↑u⁻¹ : S) ⊗ₜ[k] (1 : H)),
      firstOrderRatio_constant X d hX u a hu⟩

local notation "χ" => firstOrderWeight X d hX hC u a hu

private theorem firstOrderWeight_ratio :
    (1 : S) ⊗ₜ[k] χ = X.coaction (u : S) * ((↑u⁻¹ : S) ⊗ₜ[k] (1 : H)) :=
  congrArg Subtype.val ((tensorConstantsEquiv d hC).apply_symm_apply _)

private theorem firstOrderWeight_coaction : X.coaction (u : S) = (u : S) ⊗ₜ[k] χ := by
  have hi : ((↑u⁻¹ : S) ⊗ₜ[k] (1 : H)) * ((u : S) ⊗ₜ[k] (1 : H)) = 1 := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, Units.inv_mul, mul_one]
    rfl
  calc
    _ = (X.coaction (u : S) * ((↑u⁻¹ : S) ⊗ₜ[k] (1 : H))) *
        ((u : S) ⊗ₜ[k] (1 : H)) := by rw [mul_assoc, hi, mul_one]
    _ = ((1 : S) ⊗ₜ[k] χ) * ((u : S) ⊗ₜ[k] (1 : H)) := by
      rw [firstOrderWeight_ratio]
    _ = (u : S) ⊗ₜ[k] χ := by rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

/-- The weight of a first-order unit is invertible. Its inverse is the weight
of the inverse unit, whose first-order coefficient is the negative. -/
def firstOrderCharacter : Hˣ := by
  have hi : d (↑u⁻¹ : S) = algebraMap B S (-a) * (↑u⁻¹ : S) := by
    rw [map_neg]
    exact unit_inverse_firstOrder d u (algebraMap B S a) hu
  let v := firstOrderWeight X d hX hC u⁻¹ (-a) hi
  have hmul : χ * v = 1 := by
    apply (Algebra.TensorProduct.includeRight_injective (algebraMap k S).injective :
      Function.Injective (Algebra.TensorProduct.includeRight : H →ₐ[k] S ⊗[k] H))
    change (1 : S) ⊗ₜ[k] (χ * v) = (1 : S) ⊗ₜ[k] (1 : H)
    have h := X.coaction.map_mul (u : S) (↑u⁻¹ : S)
    rw [Units.mul_inv, map_one] at h
    change (1 : S ⊗[k] H) = X.coaction (u : S) * X.coaction (↑u⁻¹ : S) at h
    rw [firstOrderWeight_coaction X d hX hC u a hu,
      firstOrderWeight_coaction X d hX hC u⁻¹ (-a) hi,
      Algebra.TensorProduct.tmul_mul_tmul, Units.mul_inv] at h
    exact h.symm
  exact ⟨χ, v, hmul, (mul_comm v χ).trans hmul⟩

local notation "ψ" => firstOrderCharacter X d hX hC u a hu

/-- The character is the normalized ratio of the action on the unit to the unit. -/
theorem firstOrderCharacter_ratio :
    (1 : S) ⊗ₜ[k] (ψ : H) = X.coaction (u : S) * ((↑u⁻¹ : S) ⊗ₜ[k] (1 : H)) :=
  firstOrderWeight_ratio X d hX hC u a hu

/-- The action on the first-order unit is multiplication by its character. -/
theorem firstOrderCharacter_coaction : X.coaction (u : S) = (u : S) ⊗ₜ[k] (ψ : H) :=
  firstOrderWeight_coaction X d hX hC u a hu

theorem firstOrderCharacter_counit : Bialgebra.counitAlgHom k H (ψ : H) = 1 := by
  have h := X.counital (u : S)
  rw [firstOrderCharacter_coaction X d hX hC u a hu] at h
  change (u : S) * algebraMap k S (Bialgebra.counitAlgHom k H (ψ : H)) = (u : S) at h
  apply (algebraMap k S).injective
  rw [map_one]
  exact (u.mul_right_inj).mp (h.trans (mul_one _).symm)

theorem firstOrderCharacter_comul :
    Bialgebra.comulAlgHom k H (ψ : H) = (ψ : H) ⊗ₜ[k] (ψ : H) := by
  apply tmul_unit_left_injective (k := k) (C := H ⊗[k] H) u
  have h := X.coassociative (u : S)
  simp only [firstOrderCharacter_coaction X d hX hC u a hu, Algebra.TensorProduct.map_tmul,
    AlgHom.restrictScalars_apply, AlgHom.id_apply, Algebra.TensorProduct.assoc_tmul] at h
  exact h.symm

theorem firstOrderCharacter_unique (b : H) (hb : X.coaction (u : S) = (u : S) ⊗ₜ[k] b) :
    b = (ψ : H) :=
  tmul_unit_left_injective u (hb.symm.trans (firstOrderCharacter_coaction X d hX hC u a hu))

/-- In coordinates from a rational point, the character is the unit divided
by its value at that point. -/
theorem firstOrderCharacter_point (p : S →ₐ[k] k) :
    (ψ : H) = algebraMap k H (p (u : S))⁻¹ * pointTensorEval p H (X.coaction (u : S)) := by
  have hp : p (u : S) ≠ 0 := (u.isUnit.map p).ne_zero
  rw [firstOrderCharacter_coaction X d hX hC u a hu, pointTensorEval_tmul, Algebra.smul_def,
    ← mul_assoc, ← map_mul, inv_mul_cancel₀ hp, map_one, one_mul]

end Character

end EValuesFactorization
