import EValuesFactorization.SL2ProductStages

/-! Finite products of split determinant-one factors form a factorial tower
with integral tensor complements. -/

namespace EValuesFactorization

noncomputable section

open scoped TensorProduct

universe u

variable (k : Type u) [CommRing k]

private def sl2ProductRingData : ℕ → Σ R : Type u, CommRing R
  | 0 => ⟨k, inferInstance⟩
  | n + 1 =>
    let c := sl2ProductRingData n
    letI : CommRing c.1 := c.2
    ⟨SL2CoordinateRing c.1, inferInstance⟩

/-- The coordinate ring of a finite product of split `SL₂` factors. -/
def SL2ProductCoordinateRing (n : ℕ) : Type u := (sl2ProductRingData k n).1

local notation "C" => SL2ProductCoordinateRing k

instance sl2ProductCommRing (n : ℕ) : CommRing (C n) := (sl2ProductRingData k n).2

private def sl2ProductCoefficientAlgebra : ∀ n, Algebra k (C n)
  | 0 => Algebra.id k
  | n + 1 =>
    letI : Algebra k (C n) := sl2ProductCoefficientAlgebra n
    ((algebraMap (C n) (SL2CoordinateRing (C n))).comp (algebraMap k (C n))).toAlgebra

instance sl2ProductAlgebra (n : ℕ) : Algebra k (C n) := sl2ProductCoefficientAlgebra k n

/-- Every finite product is integral over any integral coefficient domain. -/
theorem sl2Product_isDomain [IsDomain k] (n : ℕ) : IsDomain (C n) := by
  induction n with
  | zero => exact ‹IsDomain k›
  | succ n ih =>
    letI : IsDomain (C n) := ih
    exact sl2CoordinateRing_isDomain (C n)

/-- Finite products remain noetherian over a noetherian coefficient ring. -/
theorem sl2Product_isNoetherianRing [IsNoetherianRing k] (n : ℕ) : IsNoetherianRing (C n) := by
  induction n with
  | zero => exact ‹IsNoetherianRing k›
  | succ n ih =>
    letI : IsNoetherianRing (C n) := ih
    exact inferInstanceAs (IsNoetherianRing (SL2CoordinateRing (C n)))

/-- The product is factorial over a noetherian factorial domain. -/
theorem sl2Product_uniqueFactorizationMonoid [IsDomain k] [IsNoetherianRing k]
    [UniqueFactorizationMonoid k] (n : ℕ) :
    letI := sl2Product_isDomain k n
    UniqueFactorizationMonoid (C n) := by
  induction n with
  | zero =>
    exact ‹UniqueFactorizationMonoid k›
  | succ n ih =>
    letI := sl2Product_isDomain k n
    letI := sl2Product_isNoetherianRing k n
    letI : UniqueFactorizationMonoid (C n) := ih
    exact sl2CoordinateRing_uniqueFactorizationMonoid (C n)

/-- The map that adds one factor is the coefficient inclusion. -/
def sl2ProductStep (n : ℕ) : C n →ₐ[k] C (n + 1) :=
  ⟨algebraMap (C n) (SL2CoordinateRing (C n)), fun _ => rfl⟩

/-- Evaluation at the identity of the added factor splits the inclusion. -/
theorem sl2ProductStep_injective (n : ℕ) : Function.Injective (sl2ProductStep k n) := by
  let e := sl2CoordinateLift (RingHom.id (C n)) 1 0 0 1 (by simp)
  have h : Function.LeftInverse e (sl2ProductStep k n) :=
    fun x => sl2CoordinateLift_constants _ _ _ _ _ _ x
  exact h.injective

/-- Adding one factor identifies the next coordinate algebra with a tensor product. -/
def sl2ProductStepTensor (n : ℕ) : (C n ⊗[k] SL2CoordinateRing k) ≃ₐ[k] C (n + 1) :=
  AlgEquiv.ofRingEquiv (f := (sl2CoordinateBaseChange k (C n)).toRingEquiv) fun c => by
    change sl2CoordinateBaseChange k (C n)
        ((algebraMap k (C n) c) ⊗ₜ[k] (1 : SL2CoordinateRing k)) =
      sl2ProductStep k n (algebraMap k (C n) c)
    rw [sl2CoordinateBaseChange_tmul_one]
    rfl

theorem sl2ProductStepTensor_tmul_one (n : ℕ) (x : C n) :
    sl2ProductStepTensor k n (x ⊗ₜ[k] (1 : SL2CoordinateRing k)) = sl2ProductStep k n x :=
  sl2CoordinateBaseChange_tmul_one k (C n) x

private def sl2ProductZeroEquiv : C 0 ≃ₐ[k] k :=
  AlgEquiv.ofRingEquiv (f := RingEquiv.refl k) fun _ => rfl

/-- Compose the coefficient inclusions across the given number of factors. -/
def sl2ProductTransition (i : ℕ) : ∀ n, C i →ₐ[k] C (i + n)
  | 0 => AlgHom.id k (C i)
  | n + 1 => (sl2ProductStep k (i + n)).comp (sl2ProductTransition i n)

theorem sl2ProductTransition_injective (i n : ℕ) :
    Function.Injective (sl2ProductTransition k i n) := by
  induction n with
  | zero => exact Function.injective_id
  | succ n ih => exact (sl2ProductStep_injective k (i + n)).comp ih

/-- A finite transition is a tensor product with the product of the added factors. -/
def sl2ProductTransitionTensor (i : ℕ) : ∀ n, (C i ⊗[k] C n) ≃ₐ[k] C (i + n)
  | 0 => (Algebra.TensorProduct.congr (AlgEquiv.refl : C i ≃ₐ[k] C i)
      (sl2ProductZeroEquiv k)).trans (Algebra.TensorProduct.rid k k (C i))
  | n + 1 =>
    (Algebra.TensorProduct.congr (AlgEquiv.refl : C i ≃ₐ[k] C i) (sl2ProductStepTensor k n).symm).trans
      ((Algebra.TensorProduct.assoc k (C i) (C n) (SL2CoordinateRing k)).symm.trans
        ((Algebra.TensorProduct.congr (sl2ProductTransitionTensor i n)
          (AlgEquiv.refl : SL2CoordinateRing k ≃ₐ[k] SL2CoordinateRing k)).trans
          (sl2ProductStepTensor k (i + n))))

theorem sl2ProductTransitionTensor_tmul_one (i n : ℕ) (x : C i) :
    sl2ProductTransitionTensor k i n (x ⊗ₜ[k] (1 : C n)) = sl2ProductTransition k i n x := by
  induction n with
  | zero =>
    change Algebra.TensorProduct.rid k k (C i)
      ((Algebra.TensorProduct.congr (AlgEquiv.refl : C i ≃ₐ[k] C i) (sl2ProductZeroEquiv k))
        (x ⊗ₜ[k] (1 : C 0))) = x
    rw [Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul, map_one,
      Algebra.TensorProduct.rid_tmul, one_smul]
    rfl
  | succ n ih =>
    have hInner : (Algebra.TensorProduct.congr (AlgEquiv.refl : C i ≃ₐ[k] C i)
        (sl2ProductStepTensor k n).symm) (x ⊗ₜ[k] (1 : C (n + 1))) =
        x ⊗ₜ[k] ((1 : C n) ⊗ₜ[k] (1 : SL2CoordinateRing k)) := by
      rw [Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul, map_one]
      rfl
    change sl2ProductStepTensor k (i + n)
      ((Algebra.TensorProduct.congr (sl2ProductTransitionTensor k i n)
          (AlgEquiv.refl : SL2CoordinateRing k ≃ₐ[k] SL2CoordinateRing k))
        ((Algebra.TensorProduct.assoc k (C i) (C n) (SL2CoordinateRing k)).symm
          ((Algebra.TensorProduct.congr (AlgEquiv.refl : C i ≃ₐ[k] C i)
            (sl2ProductStepTensor k n).symm) (x ⊗ₜ[k] (1 : C (n + 1)))))) =
      sl2ProductStep k (i + n) (sl2ProductTransition k i n x)
    rw [hInner, Algebra.TensorProduct.assoc_symm_tmul, Algebra.TensorProduct.congr_apply,
      Algebra.TensorProduct.map_tmul, map_one, sl2ProductStepTensor_tmul_one]
    exact congrArg (sl2ProductStep k (i + n)) ih

section BaseChange

variable (S : Type*) [CommRing S] [Algebra k S]

private def sl2ProductTensorZero : S ⊗[k] C 0 ≃ₐ[k] S :=
  (Algebra.TensorProduct.congr (AlgEquiv.refl : S ≃ₐ[k] S) (sl2ProductZeroEquiv k)).trans
    (Algebra.TensorProduct.rid k k S)

private def sl2ProductTensorStep (n : ℕ) :
    (S ⊗[k] C (n + 1)) ≃ₐ[k] (S ⊗[k] C n) ⊗[k] SL2CoordinateRing k :=
  (Algebra.TensorProduct.congr (AlgEquiv.refl : S ≃ₐ[k] S) (sl2ProductStepTensor k n).symm).trans
    (Algebra.TensorProduct.assoc k S (C n) (SL2CoordinateRing k)).symm

/-- Every finite product remains integral after base change to an arbitrary domain. -/
theorem sl2ProductTensorBaseChange_isDomain [IsDomain S] (n : ℕ) :
    IsDomain (S ⊗[k] C n) := by
  induction n with
  | zero =>
    let e := sl2ProductTensorZero k S
    exact Function.Injective.isDomain e.toRingHom e.injective
  | succ n ih =>
    letI : IsDomain (S ⊗[k] C n) := ih
    letI := sl2TensorBaseChange_isDomain k (S ⊗[k] C n)
    let e := sl2ProductTensorStep k S n
    exact Function.Injective.isDomain e.toRingHom e.injective

private theorem sl2ProductTensorBaseChange_isNoetherianRing [IsNoetherianRing S] (n : ℕ) :
    IsNoetherianRing (S ⊗[k] C n) := by
  induction n with
  | zero => exact isNoetherianRing_of_ringEquiv S (sl2ProductTensorZero k S).symm.toRingEquiv
  | succ n ih =>
    letI : IsNoetherianRing (S ⊗[k] C n) := ih
    let e := (sl2ProductTensorStep k S n).toRingEquiv.trans
      (sl2CoordinateBaseChange k (S ⊗[k] C n)).toRingEquiv
    exact isNoetherianRing_of_ringEquiv _ e.symm

/-- The finite tensor stages are factorial after base change to any
noetherian factorial domain, in particular to the scalar fraction field. -/
theorem sl2ProductTensorBaseChange_uniqueFactorizationMonoid [IsDomain S]
    [IsNoetherianRing S] [UniqueFactorizationMonoid S] (n : ℕ) :
    letI := sl2ProductTensorBaseChange_isDomain k S n
    UniqueFactorizationMonoid (S ⊗[k] C n) := by
  induction n with
  | zero =>
    letI := sl2ProductTensorBaseChange_isDomain k S 0
    exact (sl2ProductTensorZero k S).symm.toMulEquiv.uniqueFactorizationMonoid inferInstance
  | succ n ih =>
    letI := sl2ProductTensorBaseChange_isDomain k S n
    letI := sl2ProductTensorBaseChange_isDomain k S (n + 1)
    letI := sl2ProductTensorBaseChange_isNoetherianRing k S n
    letI : UniqueFactorizationMonoid (S ⊗[k] C n) := ih
    letI := sl2TensorBaseChange_isDomain k (S ⊗[k] C n)
    exact (sl2ProductTensorStep k S n).symm.toMulEquiv.uniqueFactorizationMonoid
      (sl2TensorBaseChange_uniqueFactorizationMonoid k (S ⊗[k] C n))

end BaseChange

end

end EValuesFactorization
