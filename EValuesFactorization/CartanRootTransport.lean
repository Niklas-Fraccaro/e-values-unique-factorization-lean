import Mathlib.Algebra.Lie.Weights.RootSystem

/-! A Lie equivalence aligned on the Cartan transports its roots and coroots. -/

namespace EValuesFactorization

noncomputable section

open Function LieAlgebra LieAlgebra.IsKilling LieModule

variable {k L L' : Type*} [Field k] [CharZero k]
  [LieRing L] [LieAlgebra k L] [IsKilling k L] [FiniteDimensional k L]
  [LieRing L'] [LieAlgebra k L'] [IsKilling k L'] [FiniteDimensional k L']
  {C : LieSubalgebra k L} {C' : LieSubalgebra k L'}
  [C.IsCartanSubalgebra] [C'.IsCartanSubalgebra]
  [IsTriangularizable k C L] [IsTriangularizable k C' L']

variable (e : L ≃ₗ⁅k⁆ L') (eC : C ≃ₗ⁅k⁆ C')
  (he : ∀ z : C, e z.val = (eC z).val)

include he

omit [IsKilling k L'] [FiniteDimensional k L'] [IsTriangularizable k C' L'] in
/-- Transport a root-space vector along the aligned Lie equivalence. -/
theorem rootSpace_mem_of_cartanLieEquiv (α : C → k) {x : L} (hx : x ∈ rootSpace C α) :
    e x ∈ rootSpace C' (α ∘ eC.symm) := by
  apply (mem_genWeightSpace L' (α ∘ eC.symm) (e x)).mpr
  intro z
  refine ⟨1, ?_⟩
  rw [pow_one]
  change ⁅z.val, e x⁆ - α (eC.symm z) • e x = 0
  apply sub_eq_zero.mpr
  have hz : e (eC.symm z).val = z.val :=
    (he (eC.symm z)).trans (congrArg Subtype.val (eC.apply_symm_apply z))
  have hLie : ⁅(eC.symm z).val, x⁆ = α (eC.symm z) • x :=
    lie_eq_smul_of_mem_rootSpace hx (eC.symm z)
  rw [← hz, ← e.map_lie, hLie]
  exact e.toLinearEquiv.map_smul _ _

omit [IsKilling k L'] [FiniteDimensional k L'] [IsTriangularizable k C' L'] in
private def cartanWeightTransport (α : Weight k C L) : Weight k C' L' :=
  ⟨(α : C → k) ∘ eC.symm, by
    intro h
    obtain ⟨x, hx, hx₀⟩ := α.exists_ne_zero
    have hX := rootSpace_mem_of_cartanLieEquiv e eC he (α : C → k) hx
    change e x ∈ genWeightSpace L' ((α : C → k) ∘ eC.symm) at hX
    rw [h] at hX
    have hZero : e x = 0 := (LieSubmodule.mem_bot (e x)).mp hX
    exact hx₀ (e.injective (hZero.trans e.map_zero.symm))⟩

private def cartanRootTransport (r : C.root) : C'.root :=
  ⟨cartanWeightTransport e eC he r.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    intro h
    apply (Finset.mem_filter.mp r.prop).2
    funext z
    have heq := congrFun h (eC z)
    change r.val (eC.symm (eC z)) = 0 at heq
    rwa [eC.symm_apply_apply] at heq⟩⟩

/-- The literal root indices are identified by transport of the weights. -/
def cartanRootEquiv_of_lieEquiv : C.root ≃ C'.root where
  toFun := cartanRootTransport e eC he
  invFun := cartanRootTransport e.symm eC.symm fun z => by
    apply e.injective
    change e (e.symm z.val) = e (eC.symm z).val
    rw [e.apply_symm_apply, he, eC.apply_symm_apply]
  left_inv r := Subtype.ext (Weight.ext fun z => by
    change r.val (eC.symm (eC z)) = r.val z
    rw [eC.symm_apply_apply])
  right_inv r := Subtype.ext (Weight.ext fun z => by
    change r.val (eC (eC.symm z)) = r.val z
    rw [eC.apply_symm_apply])

@[simp]
theorem cartanRootEquiv_weight_apply (r : C.root) (z : C') :
    (LieAlgebra.IsKilling.rootSystem C').root (cartanRootEquiv_of_lieEquiv e eC he r) z =
      (LieAlgebra.IsKilling.rootSystem C).root r (eC.symm z) :=
  rfl

set_option maxHeartbeats 1500000 in
/-- The coroot of the transported root is the original coroot transported
by the Cartan equivalence. -/
theorem cartanRootEquiv_coroot_apply (r : C.root) :
    eC ((LieAlgebra.IsKilling.rootSystem C).coroot r) =
      (LieAlgebra.IsKilling.rootSystem C').coroot (cartanRootEquiv_of_lieEquiv e eC he r) := by
  let α : Weight k C L := r.val
  let r' := cartanRootEquiv_of_lieEquiv e eC he r
  let α' : Weight k C' L' := r'.val
  have hα : α.IsNonZero := (Finset.mem_filter.mp r.prop).2
  have hα' : α'.IsNonZero := (Finset.mem_filter.mp r'.prop).2
  obtain ⟨h, x, y, hSl₂, hx, hy⟩ := exists_isSl2Triple_of_weight_isNonZero hα
  have hOld := hSl₂.h_eq_coroot hα hx hy
  have hx' : e x ∈ rootSpace C' α' := rootSpace_mem_of_cartanLieEquiv e eC he (α : C → k) hx
  have hy' : e y ∈ rootSpace C' (-↑α') :=
    rootSpace_mem_of_cartanLieEquiv e eC he (-(α : C → k)) hy
  have hSl₂' : IsSl2Triple (e h) (e x) (e y) := by
    let f := e.toLieHom
    change IsSl2Triple (f h) (f x) (f y)
    refine ⟨fun h₀ => hSl₂.h_ne_zero (e.injective (h₀.trans f.map_zero.symm)), ?_, ?_, ?_⟩
    · rw [← f.map_lie, hSl₂.lie_e_f]
    · rw [← f.map_lie, hSl₂.lie_h_e_nsmul, two_nsmul, f.map_add, two_nsmul]
    · rw [← f.map_lie, hSl₂.lie_h_f_nsmul, f.map_neg, two_nsmul, f.map_add, two_nsmul]
  have hNew := hSl₂'.h_eq_coroot hα' hx' hy'
  apply Subtype.val_injective
  change (eC (coroot α)).val = (coroot α').val
  rw [← he, ← hOld]
  exact hNew

end

end EValuesFactorization
