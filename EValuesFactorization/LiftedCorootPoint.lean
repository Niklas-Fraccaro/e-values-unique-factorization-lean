import Mathlib.Algebra.MonoidAlgebra.Basic

/-! Coroot points on the two character lattices agree under restriction. -/

noncomputable section

namespace EValuesFactorization

variable {k J G H : Type*} [CommRing k] [CommRing J] [Algebra k J]
  [AddCommGroup G] [AddCommGroup H]

/-- Evaluate the character of exponent x on the coroot at a unit u
by taking the pairing of x with the coroot as its exponent. -/
def latticeCorootPoint (ν : H →+ ℤ) (u : Jˣ) : AddMonoidAlgebra k H →ₐ[k] J :=
  MonoidAlgebra.lift k (Multiplicative H) J
    { toFun := fun x => ↑(u ^ ν x.toAdd)
      map_one' := by change (↑(u ^ ν 0) : J) = 1; rw [map_zero, zpow_zero]; rfl
      map_mul' := fun x y => by
        change (↑(u ^ ν (x.toAdd + y.toAdd)) : J) = ↑(u ^ ν x.toAdd) * ↑(u ^ ν y.toAdd)
        rw [map_add, zpow_add]; rfl }

@[simp] theorem latticeCorootPoint_single (ν : H →+ ℤ) (u : Jˣ) (x : H) :
    latticeCorootPoint (k := k) ν u (AddMonoidAlgebra.single x 1) = ↑(u ^ ν x) :=
  MonoidAlgebra.lift_of _ _

/-- The coroot on the larger torus lifts the original coroot over every
coefficient algebra, including the field of rational big-cell coordinates. -/
theorem latticeCorootPoint_comp (i : G →+ H) (ν₀ : G →+ ℤ) (ν₁ : H →+ ℤ)
    (hν : ν₁.comp i = ν₀) (u : Jˣ) :
    (latticeCorootPoint ν₁ u).comp (AddMonoidAlgebra.mapDomainAlgHom k k i) =
      latticeCorootPoint ν₀ u := by
  apply AddMonoidAlgebra.algHom_ext
  intro x
  change latticeCorootPoint ν₁ u (AddMonoidAlgebra.mapDomain i (AddMonoidAlgebra.single x 1)) =
    latticeCorootPoint ν₀ u (AddMonoidAlgebra.single x 1)
  rw [AddMonoidAlgebra.mapDomain_single, latticeCorootPoint_single, latticeCorootPoint_single,
    show ν₁ (i x) = ν₀ x from DFunLike.congr_fun hν x]

end EValuesFactorization
