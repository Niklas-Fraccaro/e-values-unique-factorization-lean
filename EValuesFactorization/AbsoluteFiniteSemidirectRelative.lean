import EValuesFactorization.AbsoluteFiniteSemidirectCoordinate
import EValuesFactorization.AbsoluteRelativeRestriction

/-! The proper absolute quotient restricts to the derived adjoint group
on the literal identity component. -/

namespace EValuesFactorization

noncomputable section

open Function WideE
open scoped TensorProduct

variable {k H A D : Type*} [Field k] [IsAlgClosed k]
  [CommRing H] [HopfAlgebra k H] [IsDomain H] [Algebra.FiniteType k H]
  [CommRing A] [HopfAlgebra k A] [CommRing D] [HopfAlgebra k D]

set_option maxHeartbeats 850000 in
/-- A map into the image of an injective Hopf map is a Hopf map when the
composite is one. -/
private def bialgHom_of_injective_postcomp
    (j : D →ₐc[k] H) (hj : Injective j) (b : A →ₐ[k] D) (t : A →ₐc[k] H)
    (h : (j : D →ₐ[k] H).comp b = (t : A →ₐ[k] H)) : A →ₐc[k] D := by
  have hEval (x : A) : j (b x) = t x := AlgHom.congr_fun h x
  refine BialgHom.ofAlgHom b (LinearMap.ext fun x => ?_) (LinearMap.ext fun x => ?_)
  · change Bialgebra.counitAlgHom k D (b x) = Bialgebra.counitAlgHom k A x
    calc
      _ = Bialgebra.counitAlgHom k H (j (b x)) := (CoalgHomClass.counit_comp_apply j _).symm
      _ = Bialgebra.counitAlgHom k H (t x) := congrArg _ (hEval x)
      _ = _ := CoalgHomClass.counit_comp_apply t _
  · let J := Algebra.TensorProduct.map (j : D →ₐ[k] H) (j : D →ₐ[k] H)
    have hJ : Injective J := TensorProduct.map_injective_of_flat_flat _ _ hj hj
    apply hJ
    calc
      _ = (Algebra.TensorProduct.map (t : A →ₐ[k] H) (t : A →ₐ[k] H))
          (Coalgebra.comul (R := k) x) := by
        change (J.comp (Algebra.TensorProduct.map b b)) (Coalgebra.comul (R := k) x) = _
        rw [← Algebra.TensorProduct.map_comp, h]
      _ = Coalgebra.comul (R := k) (t x) := CoalgHomClass.map_comp_comul_apply (R := k) t x
      _ = J (Coalgebra.comul (R := k) (b x)) := by
        rw [← hEval x]
        exact (CoalgHomClass.map_comp_comul_apply (R := k) j (b x)).symm

section Relative

variable {G C : Type*} [CommRing G] [HopfAlgebra k G] [Group C]
local notation "J" => C → D

local instance absoluteFiniteSemidirectRelPoints : Group (H →ₐ[k] k) := hopfPointGroup
local instance absoluteFiniteSemidirectAbsPoints : Group (G →ₐ[k] k) := hopfPointGroup

set_option maxHeartbeats 1300000 in
/-- On the marked identity branch the proper quotient restricts to the
selected relative quotient. The restriction evaluates the original
finite-family coordinate at the identity component. -/
theorem exists_absoluteFiniteSemidirectRelativeRestriction (I : HopfAlgebra k (C → D)) :
    letI : Algebra k (C → D) := I.toBialgebra.toAlgebra
    letI : HopfAlgebra k (C → D) := I
    ∀ (f : J →ₐc[k] G) (r : G →ₐc[k] H) (j : D →ₐc[k] H) (hj : Injective j)
      (φ : C × Multiplicative k →* MulAut (H →ₐ[k] k))
      (F : ((H →ₐ[k] k) ⋊[φ] (C × Multiplicative k)) ≃* (G →ₐ[k] k)),
      (∀ p : H →ₐ[k] k, p.comp (r : G →ₐ[k] H) = F (SemidirectProduct.inl (φ := φ) p)) →
      (∀ (p : H →ₐ[k] k) (a : C → D),
        (F ⟨p, (1, 1)⟩).comp (f : J →ₐ[k] G) a = p (j (a 1))) →
      ∃ π : J →ₐc[k] D, (∀ a, π a = a 1) ∧ Surjective π ∧ r.comp f = j.comp π := by
  intro f r j hj φ F hRel hEval
  letI : Algebra k (C → D) := I.toBialgebra.toAlgebra
  letI : HopfAlgebra k (C → D) := I
  let t := r.comp f
  have h (x : C → D) : t x = j (x 1) := by
    classical
    by_contra hn
    obtain ⟨p, hp⟩ := exists_algHom_ne_zero_of_finiteType (k := k) (sub_ne_zero.mpr hn)
    apply hp
    rw [map_sub, sub_eq_zero]
    have hP := AlgHom.congr_fun (hRel p) (f x)
    change p (t x) = (F ⟨p, (1, 1)⟩).comp (f : (C → D) →ₐ[k] G) x at hP
    exact hP.trans (hEval p x)
  let b : J →ₐ[k] D := ⟨Pi.evalRingHom (fun _ : C => D) 1, fun x => by
    apply hj
    change j ((algebraMap k J x) 1) = j (algebraMap k D x)
    rw [← h]
    exact ((t : J →ₐ[k] H).commutes x).trans ((j : D →ₐ[k] H).commutes x).symm⟩
  have hb : (j : D →ₐ[k] H).comp b = t := AlgHom.ext fun x => (h x).symm
  let π := bialgHom_of_injective_postcomp j hj b t hb
  exact ⟨π, fun _ => rfl, fun a => ⟨fun _ => a, rfl⟩, BialgHom.coe_algHom_injective hb.symm⟩

end Relative

end

end EValuesFactorization
