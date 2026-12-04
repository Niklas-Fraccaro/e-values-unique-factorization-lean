import EValuesFactorization.CompatibleUnitriangularQuotients

/-! Literal inclusions between marked coordinate images give the
unique compatible Hopf maps between their sources. -/

namespace EValuesFactorization

noncomputable section

open Function

universe u

variable {k A B T : Type u} [Field k]
  [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]
  [CommRing T] [HopfAlgebra k T]

/-- Factor the given map through the prescribed injective coordinate
inclusion. Equal images make the factor surjective, and injectivity
is inherited through the exact composition square. -/
theorem exists_hopfFactor_of_range_le
    (f : A →ₐc[k] T) (g : B →ₐc[k] T) (hg : Injective g)
    (h : (f : A →ₐ[k] T).range ≤ (g : B →ₐ[k] T).range) :
    ∃ r : A →ₐc[k] B, g.comp r = f ∧ (Injective f → Injective r) ∧
      ((f : A →ₐ[k] T).range = (g : B →ₐ[k] T).range → Surjective r) ∧
      ∀ r' : A →ₐc[k] B, g.comp r' = f → r' = r := by
  let F : A →ₐ[k] T := f
  let G : B →ₐ[k] T := g
  let e := AlgEquiv.ofInjective G hg
  have hRange (x : A) : F x ∈ G.range := h ⟨x, rfl⟩
  let a := e.symm.toAlgHom.comp (F.codRestrict G.range hRange)
  have ha (x : A) : G (a x) = F x :=
    congrArg Subtype.val (e.apply_symm_apply ⟨F x, hRange x⟩)
  let r := bialgHomFactorOfInjective g hg a f (AlgHom.ext ha)
  have hr : g.comp r = f := BialgHom.ext ha
  refine ⟨r, hr, ?_, ?_, ?_⟩
  · intro hf x y hxy
    exact hf ((ha x).symm.trans ((congrArg G hxy).trans (ha y)))
  · intro hEq y
    have hy : G y ∈ F.range := hEq.symm ▸ (show G y ∈ G.range from ⟨y, rfl⟩)
    obtain ⟨x, hx⟩ := hy
    exact ⟨x, hg ((ha x).trans hx)⟩
  · intro r' hr'
    apply BialgHom.ext
    intro x
    exact hg ((DFunLike.congr_fun hr' x).trans (ha x).symm)

end

end EValuesFactorization
