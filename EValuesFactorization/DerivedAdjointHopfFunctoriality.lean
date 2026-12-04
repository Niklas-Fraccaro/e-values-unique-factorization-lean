import EValuesFactorization.DerivedAdjointHopfTransition

/-! The adjoint transition is functorial, and the literal adjoint subalgebra
is independent of the chosen faithful representation and Lie basis. -/

namespace EValuesFactorization.DerivedAdjointMatrixImage

noncomputable section

open Function WideE

universe u

variable {k H A B : Type u} {ι κ μ : Type*} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]
  [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]

/-- Restriction of the original coordinate map to the derived adjoint images. -/
def transition [IsDomain A] (M : DerivedAdjointMatrixImage k H ι)
    (N : DerivedAdjointMatrixImage k A κ) (q : H →ₐc[k] A) (hq : Injective q) :
    letI := M.isHopf.hopfAlgebra
    letI := N.isHopf.hopfAlgebra
    M.base →ₐc[k] N.base :=
  (existsUnique_derivedAdjointMatrixImage_transition q hq M N).exists.choose

theorem transition_injective [IsDomain A] (M : DerivedAdjointMatrixImage k H ι)
    (N : DerivedAdjointMatrixImage k A κ) (q : H →ₐc[k] A) (hq : Injective q) :
    Injective (M.transition N q hq) :=
  (existsUnique_derivedAdjointMatrixImage_transition q hq M N).exists.choose_spec.1

theorem transition_square [IsDomain A] (M : DerivedAdjointMatrixImage k H ι)
    (N : DerivedAdjointMatrixImage k A κ) (q : H →ₐc[k] A) (hq : Injective q) :
    letI := M.isHopf.hopfAlgebra
    letI := N.isHopf.hopfAlgebra
    N.isHopf.bialgHom.comp (M.transition N q hq) = q.comp M.isHopf.bialgHom :=
  (existsUnique_derivedAdjointMatrixImage_transition q hq M N).exists.choose_spec.2

@[simp]
theorem transition_id [IsDomain H] (M : DerivedAdjointMatrixImage k H ι) :
    letI := M.isHopf.hopfAlgebra
    M.transition M (BialgHom.id k H) (fun _ _ h => h) = BialgHom.id k M.base := by
  letI := M.isHopf.hopfAlgebra
  apply BialgHom.ext
  intro x
  apply Subtype.ext
  exact DFunLike.congr_fun (M.transition_square M (BialgHom.id k H) (fun _ _ h => h)) x

theorem transition_comp [IsDomain A] [IsDomain B]
    (M : DerivedAdjointMatrixImage k H ι) (N : DerivedAdjointMatrixImage k A κ)
    (P : DerivedAdjointMatrixImage k B μ)
    (q : H →ₐc[k] A) (hq : Injective q) (r : A →ₐc[k] B) (hr : Injective r) :
    letI := M.isHopf.hopfAlgebra
    letI := N.isHopf.hopfAlgebra
    letI := P.isHopf.hopfAlgebra
    (N.transition P r hr).comp (M.transition N q hq) =
      M.transition P (r.comp q) (hr.comp hq) := by
  letI := M.isHopf.hopfAlgebra
  letI := N.isHopf.hopfAlgebra
  letI := P.isHopf.hopfAlgebra
  have h : P.isHopf.bialgHom.comp ((N.transition P r hr).comp (M.transition N q hq)) =
      P.isHopf.bialgHom.comp (M.transition P (r.comp q) (hr.comp hq)) := by
    rw [← BialgHom.comp_assoc, N.transition_square, BialgHom.comp_assoc,
      M.transition_square, ← BialgHom.comp_assoc, M.transition_square]
  apply BialgHom.ext
  intro x
  apply Subtype.ext
  exact DFunLike.congr_fun h x

private theorem base_le [IsDomain H] (M : DerivedAdjointMatrixImage k H ι)
    (N : DerivedAdjointMatrixImage k H κ) : M.base ≤ N.base := by
  intro x hx
  letI := M.isHopf.hopfAlgebra
  letI := N.isHopf.hopfAlgebra
  let y : M.base := ⟨x, hx⟩
  let z := M.transition N (BialgHom.id k H) (fun _ _ h => h) y
  have hz : z.val = x :=
    DFunLike.congr_fun (M.transition_square N (BialgHom.id k H) (fun _ _ h => h)) y
  exact hz ▸ z.property

/-- Any two adjoint models generate the same subalgebra of the original
coordinate algebra. -/
theorem base_eq [IsDomain H] (M : DerivedAdjointMatrixImage k H ι)
    (N : DerivedAdjointMatrixImage k H κ) : M.base = N.base :=
  le_antisymm (M.base_le N) (N.base_le M)

end
end EValuesFactorization.DerivedAdjointMatrixImage
