import Mathlib.Algebra.Lie.CartanSubalgebra
import Mathlib.Algebra.Lie.Killing

/-! Pullback of a reductive Lie decomposition and its Cartan along a Lie equivalence. -/

namespace EValuesFactorization

noncomputable section

open Function LieAlgebra LieModule

variable {k L L' : Type*} [Field k]
  [LieRing L] [LieAlgebra k L] [LieRing L'] [LieAlgebra k L']

/-- A Lie equivalence restricts to the preimage of a Lie ideal. -/
def lieIdealComapEquiv (e : L ≃ₗ⁅k⁆ L') (I : LieIdeal k L') :
    LieIdeal.comap e.toLieHom I ≃ₗ⁅k⁆ I where
  toFun x := ⟨e x.val, x.prop⟩
  invFun y := ⟨e.symm y.val, by
    change e (e.symm y.val) ∈ I
    rw [e.apply_symm_apply]
    exact y.prop⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)
  map_add' x y := Subtype.ext (e.map_add x.val y.val)
  map_smul' a x := Subtype.ext (e.toLinearEquiv.map_smul a x.val)
  map_lie' := fun {x y} => Subtype.ext (e.map_lie x.val y.val)

@[simp]
theorem lieIdealComapEquiv_coe_apply (e : L ≃ₗ⁅k⁆ L') (I : LieIdeal k L')
    (x : LieIdeal.comap e.toLieHom I) :
    ((lieIdealComapEquiv e I x : I) : L') = e x.val := rfl

/-- A Lie equivalence restricts to the preimage of a Lie subalgebra. -/
def lieSubalgebraComapEquiv (e : L ≃ₗ⁅k⁆ L') (C : LieSubalgebra k L') :
    C.comap e.toLieHom ≃ₗ⁅k⁆ C where
  toFun x := ⟨e x.val, x.prop⟩
  invFun y := ⟨e.symm y.val, by
    change e (e.symm y.val) ∈ C
    rw [e.apply_symm_apply]
    exact y.prop⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)
  map_add' x y := Subtype.ext (e.map_add x.val y.val)
  map_smul' a x := Subtype.ext (e.toLinearEquiv.map_smul a x.val)
  map_lie' := fun {x y} => Subtype.ext (e.map_lie x.val y.val)

@[simp]
theorem lieSubalgebraComapEquiv_coe_apply (e : L ≃ₗ⁅k⁆ L') (C : LieSubalgebra k L')
    (x : C.comap e.toLieHom) :
    ((lieSubalgebraComapEquiv e C x : C) : L') = e x.val := rfl

/-- The preimage of a Cartan subalgebra under a Lie equivalence is Cartan. -/
theorem isCartanSubalgebra_comap_of_lieEquiv (e : L ≃ₗ⁅k⁆ L') (C : LieSubalgebra k L')
    [C.IsCartanSubalgebra] : (C.comap e.toLieHom).IsCartanSubalgebra := by
  let C₀ := C.comap e.toLieHom
  refine ⟨(lieSubalgebraComapEquiv e C).nilpotent_iff_equiv_nilpotent.mpr inferInstance, ?_⟩
  change C₀.normalizer = C₀
  apply le_antisymm ?_ C₀.le_normalizer
  intro x hx
  change e x ∈ C
  have hC : C.normalizer = C := LieSubalgebra.IsCartanSubalgebra.self_normalizing
  rw [← hC, C.mem_normalizer_iff]
  intro y hy
  have hy₀ : e.symm y ∈ C₀ := by
    change e (e.symm y) ∈ C
    rwa [e.apply_symm_apply]
  have hxy := (C₀.mem_normalizer_iff x).mp hx (e.symm y) hy₀
  change e ⁅x, e.symm y⁆ ∈ C at hxy
  rwa [e.map_lie, e.apply_symm_apply] at hxy

/-- A Lie equivalence takes the center onto the center. -/
theorem lieEquiv_mem_center_iff (e : L ≃ₗ⁅k⁆ L') (x : L) :
    e x ∈ center k L' ↔ x ∈ center k L := by
  constructor
  · intro h
    apply (mem_maxTrivSubmodule k L L x).mpr
    intro y
    apply e.injective
    change e ⁅y, x⁆ = e 0
    rw [e.map_lie]
    exact ((mem_maxTrivSubmodule k L' L' (e x)).mp h (e y)).trans e.map_zero.symm
  · intro h
    apply (mem_maxTrivSubmodule k L' L' (e x)).mpr
    intro y
    obtain ⟨z, rfl⟩ := e.surjective y
    change ⁅e z, e x⁆ = 0
    rw [← e.map_lie, (mem_maxTrivSubmodule k L L x).mp h z]
    exact e.map_zero

/-- A complement to the center pulls back to a complement to the center. -/
theorem isCompl_center_comap_of_lieEquiv (e : L ≃ₗ⁅k⁆ L') (I : LieIdeal k L')
    (hI : IsCompl I (center k L')) : IsCompl (LieIdeal.comap e.toLieHom I) (center k L) := by
  apply isCompl_iff.mpr
  constructor
  · apply disjoint_iff_inf_le.mpr
    intro x hx
    rcases (LieSubmodule.mem_inf _ _ _).mp hx with ⟨hxI, hxZ⟩
    have h : e x ∈ I ⊓ center k L' :=
      (LieSubmodule.mem_inf _ _ _).mpr ⟨hxI, (lieEquiv_mem_center_iff e x).mpr hxZ⟩
    have hz : e x = 0 := (LieSubmodule.mem_bot (e x)).mp (hI.disjoint.le_bot h)
    exact (LieSubmodule.mem_bot x).mpr (e.injective (hz.trans e.map_zero.symm))
  · apply codisjoint_iff_le_sup.mpr
    intro x _
    have h : e x ∈ I ⊔ center k L' := by
      rw [hI.sup_eq_top]
      exact LieSubmodule.mem_top _
    obtain ⟨a, ha, z, hz, hx⟩ := (LieSubmodule.mem_sup _ _ _).mp h
    have ha₀ : e.symm a ∈ LieIdeal.comap e.toLieHom I := by
      change e (e.symm a) ∈ I
      rwa [e.apply_symm_apply]
    have hz₀ : e.symm z ∈ center k L := by
      apply (lieEquiv_mem_center_iff e _).mp
      rwa [e.apply_symm_apply]
    refine (LieSubmodule.mem_sup _ _ _).mpr ⟨e.symm a, ha₀, e.symm z, hz₀, e.injective ?_⟩
    change e (e.symm a + e.symm z) = e x
    have hAdd : e (e.symm a + e.symm z) = e (e.symm a) + e (e.symm z) :=
      e.map_add (e.symm a) (e.symm z)
    rwa [hAdd, e.apply_symm_apply, e.apply_symm_apply]

end

end EValuesFactorization
