import Mathlib.RingTheory.TensorProduct.Basic

/-! Maps on a relative tensor product over the original constant algebra. -/

namespace EValuesFactorization

noncomputable section

open scoped TensorProduct

variable {k R B C D : Type*} [CommRing k] [CommRing R] [CommRing B] [CommRing C] [CommRing D]
  [Algebra k R] [Algebra k B] [Algebra k C] [Algebra k D]
  [Algebra R B] [Algebra R C] [IsScalarTower k R B] [IsScalarTower k R C]

/-- The left map of a relative tensor product, regarded over the constants. -/
abbrev relativeTensorLeft : B →ₐ[k] B ⊗[R] C :=
  Algebra.TensorProduct.includeLeft

/-- The right map of a relative tensor product, regarded over the constants. -/
abbrev relativeTensorRight : C →ₐ[k] B ⊗[R] C :=
  (Algebra.TensorProduct.includeRight : C →ₐ[R] B ⊗[R] C).restrictScalars k

/-- The two factor maps of the relative tensor product agree on the base. -/
theorem relativeTensorLeft_comp_base :
    (relativeTensorLeft : B →ₐ[k] B ⊗[R] C).comp (IsScalarTower.toAlgHom k R B) =
      (relativeTensorRight : C →ₐ[k] B ⊗[R] C).comp (IsScalarTower.toAlgHom k R C) := by
  apply AlgHom.ext
  intro r
  change algebraMap R B r ⊗ₜ[R] (1 : C) = (1 : B) ⊗ₜ[R] algebraMap R C r
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
  exact TensorProduct.smul_tmul (R := R) r (1 : B) (1 : C)

/-- Compatible maps from the two factors give a map from the relative tensor
product without prescribing a separate base algebra structure on the target. -/
def relativeTensorLift (f : B →ₐ[k] D) (g : C →ₐ[k] D)
    (h : f.comp (IsScalarTower.toAlgHom k R B) = g.comp (IsScalarTower.toAlgHom k R C)) :
    B ⊗[R] C →ₐ[k] D := by
  let a := f.comp (IsScalarTower.toAlgHom k R B)
  letI : Algebra R D := a.toRingHom.toAlgebra
  letI : IsScalarTower k R D := IsScalarTower.of_algHom a
  let f' : B →ₐ[R] D := ⟨f.toRingHom, fun _ => rfl⟩
  let g' : C →ₐ[R] D := ⟨g.toRingHom, fun x => (AlgHom.congr_fun h x).symm⟩
  exact (Algebra.TensorProduct.lift f' g' fun _ _ => Commute.all _ _).restrictScalars k

@[simp]
theorem relativeTensorLift_tmul (f : B →ₐ[k] D) (g : C →ₐ[k] D)
    (h : f.comp (IsScalarTower.toAlgHom k R B) = g.comp (IsScalarTower.toAlgHom k R C))
    (x : B) (y : C) :
    relativeTensorLift f g h (x ⊗ₜ[R] y) = f x * g y :=
  rfl

@[simp]
theorem relativeTensorLift_comp_left (f : B →ₐ[k] D) (g : C →ₐ[k] D)
    (h : f.comp (IsScalarTower.toAlgHom k R B) = g.comp (IsScalarTower.toAlgHom k R C)) :
    (relativeTensorLift f g h).comp relativeTensorLeft = f := by
  apply AlgHom.ext
  intro x
  change relativeTensorLift f g h (x ⊗ₜ[R] (1 : C)) = _
  rw [relativeTensorLift_tmul, map_one, mul_one]

@[simp]
theorem relativeTensorLift_comp_right (f : B →ₐ[k] D) (g : C →ₐ[k] D)
    (h : f.comp (IsScalarTower.toAlgHom k R B) = g.comp (IsScalarTower.toAlgHom k R C)) :
    (relativeTensorLift f g h).comp relativeTensorRight = g := by
  apply AlgHom.ext
  intro x
  change relativeTensorLift f g h ((1 : B) ⊗ₜ[R] x) = _
  rw [relativeTensorLift_tmul, map_one, one_mul]

/-- The factors determine every algebra map on the relative tensor product. -/
theorem relativeTensorAlgHom_ext {f g : B ⊗[R] C →ₐ[k] D}
    (hL : f.comp relativeTensorLeft = g.comp relativeTensorLeft)
    (hR : f.comp relativeTensorRight = g.comp relativeTensorRight) : f = g := by
  apply AlgHom.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | add z w hz hw => rw [map_add, map_add, hz, hw]
  | tmul x y =>
    change f (x ⊗ₜ[R] y) = g (x ⊗ₜ[R] y)
    have h : (x ⊗ₜ[R] y) =
        (relativeTensorLeft : B →ₐ[k] B ⊗[R] C) x *
          (relativeTensorRight : C →ₐ[k] B ⊗[R] C) y := by
      change (x ⊗ₜ[R] y) = (x ⊗ₜ[R] (1 : C)) * ((1 : B) ⊗ₜ[R] y)
      simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [h, map_mul, map_mul]
    exact congrArg₂ (· * ·) (AlgHom.congr_fun hL x) (AlgHom.congr_fun hR y)

end

end EValuesFactorization
