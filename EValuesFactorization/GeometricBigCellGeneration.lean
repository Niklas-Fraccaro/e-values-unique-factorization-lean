import EValuesFactorization.GeometricOpenGeneration
import EValuesFactorization.PointwiseLDUChart

/-! The three literal factors of the big cell generate over each algebraically closed coefficient field. -/

noncomputable section

open WideE
open scoped TensorProduct

namespace EValuesFactorization

variable {k H A B C J : Type*} [Field k] [CharZero k] [IsAlgClosed k] [Field J] [IsAlgClosed J]
  [Algebra k J] [CommRing H] [HopfAlgebra k H] [IsDomain H] [Algebra.FiniteType k H]
  [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B] [CommRing C] [HopfAlgebra k C]

/-- Containing the three factors of the literal big cell suffices to
contain every group point over the same algebraically closed coefficient field. -/
theorem subgroup_eq_top_of_geometricBigCellFactors
    (πL : H →ₐc[k] A) (πD : H →ₐc[k] B) (πU : H →ₐc[k] C)
    {d : H} (hd : d ≠ 0) (chart : Localization.Away d ≃ₐ[k] ((A ⊗[k] B) ⊗[k] C))
    (hChart : ∀ a : H, chart (algebraMap H (Localization.Away d) a) = tripleHopfProduct πL πD πU a) :
    letI : Group (H →ₐ[k] J) := hopfPointGroup
    ∀ S : Subgroup (H →ₐ[k] J), (∀ l : A →ₐ[k] J, l.comp (πL : H →ₐ[k] A) ∈ S) →
      (∀ m : B →ₐ[k] J, m.comp (πD : H →ₐ[k] B) ∈ S) →
      (∀ u : C →ₐ[k] J, u.comp (πU : H →ₐ[k] C) ∈ S) → S = ⊤ := by
  letI : Group (H →ₐ[k] J) := hopfPointGroup
  intro S hL hD hU
  have hOpen (p : H →ₐ[k] J) (hp : p d ≠ 0) : p ∈ S := by
    obtain ⟨l, m, u, rfl⟩ := tripleFactorization_of_mulChart πL πD πU chart hChart p (isUnit_iff_ne_zero.mpr hp)
    exact S.mul_mem (hL l) (S.mul_mem (hD m) (hU u))
  apply top_unique
  intro p _
  obtain ⟨l, r, hl, hr, rfl⟩ := exists_mul_inv_of_principalOpen_over_extension hd p
  exact S.mul_mem (hOpen l hl) (S.inv_mem (hOpen r hr))

end EValuesFactorization
