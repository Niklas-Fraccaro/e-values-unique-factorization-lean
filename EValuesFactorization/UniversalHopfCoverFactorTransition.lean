import EValuesFactorization.UniversalFiniteHopfCoverBaseMap

/-! A factor retained by an adjoint transition gives the same covered
factor under the original map of finite universal covers. -/

namespace EValuesFactorization

noncomputable section

open Function WideE

variable {k A A' D D' P P' U U' : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing A] [HopfAlgebra k A] [IsDomain A] [Algebra.FiniteType k A]
  [CommRing A'] [HopfAlgebra k A'] [IsDomain A'] [Algebra.FiniteType k A']
  [CommRing D] [HopfAlgebra k D] [CommRing D'] [HopfAlgebra k D']
  [CommRing P] [HopfAlgebra k P] [CommRing P'] [HopfAlgebra k P'] [IsDomain P']
  [CommRing U] [HopfAlgebra k U] [IsDomain U] [Algebra.FiniteType k U]
  [CommRing U'] [HopfAlgebra k U'] [IsDomain U'] [Algebra.FiniteType k U']

set_option maxHeartbeats 1500000 in
/-- The unique lift above an adjoint factor isomorphism is itself an
isomorphism. Its comparison with the ambient transition is exact. -/
theorem exists_universalCoverFactorTransition
    (j : A →ₐc[k] U) (j' : A' →ₐc[k] U')
    (hj : IsUniversalFiniteHopfCover j) (hj' : IsUniversalFiniteHopfCover j')
    (i : A →ₐc[k] D) (i' : A' →ₐc[k] D')
    (q : D →ₐc[k] P) (q' : D' →ₐc[k] P')
    (g : U →ₐc[k] P) (g' : U' →ₐc[k] P')
    (hg : g.comp j = q.comp i) (hg' : g'.comp j' = q'.comp i')
    (t : D →ₐc[k] D') (p : P →ₐc[k] P') (hSquare : p.comp q = q'.comp t)
    (e : A ≃ₐc[k] A') (he : i'.comp e.toBialgHom = t.comp i) :
    ∃ f : U →ₐc[k] U', Bijective f ∧ f.comp j = j'.comp e.toBialgHom ∧
      p.comp g = g'.comp f := by
  obtain ⟨f, hf, hfInj, _⟩ :=
    hj'.exists_lift_over_baseMap j hj.1 hj.2.1 e.toBialgHom
  obtain ⟨f', hf', _, _⟩ :=
    hj.exists_lift_over_baseMap j' hj'.1 hj'.2.1 e.symm.toBialgHom
  letI : Module.Finite k (U ⧸ hopfKernelIdeal j) := coverKernel_finite_of_finite j hj.2.1
  letI : Module.Finite k (U' ⧸ hopfKernelIdeal j') := coverKernel_finite_of_finite j' hj'.2.1
  have hInverse : f.comp f' = BialgHom.id k U' := by
    apply bialgHom_eq_of_comp_eq_of_finiteHopfKernel j'
    apply BialgHom.ext
    intro a
    have h₁ : f' (j' a) = j (e.symm a) := DFunLike.congr_fun hf' a
    have h₂ : f (j (e.symm a)) = j' (e (e.symm a)) := DFunLike.congr_fun hf (e.symm a)
    change f (f' (j' a)) = j' a
    rw [h₁, h₂]
    exact congrArg j' (e.toEquiv.apply_symm_apply a)
  refine ⟨f, ⟨hfInj e.injective, fun x => ⟨f' x, DFunLike.congr_fun hInverse x⟩⟩, hf, ?_⟩
  apply bialgHom_eq_of_comp_eq_of_finiteHopfKernel j
  rw [BialgHom.comp_assoc, BialgHom.comp_assoc, hg, hf, ← BialgHom.comp_assoc p q i,
    hSquare, BialgHom.comp_assoc, ← he, ← BialgHom.comp_assoc q' i' e.toBialgHom,
    ← hg', BialgHom.comp_assoc]

end

end EValuesFactorization
