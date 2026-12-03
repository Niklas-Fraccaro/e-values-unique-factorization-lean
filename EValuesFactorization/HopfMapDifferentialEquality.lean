import EValuesFactorization.HopfInvariantDifferentialTransport
import WideE.InvariantIdeal

/-! Equality of actual affine group maps follows from equality of their
Lie differentials when the source group is integral. -/

noncomputable section

open WideE

namespace EValuesFactorization

variable {k A H : Type*} [Field k] [CharZero k]
  [CommRing A] [HopfAlgebra k A] [CommRing H] [HopfAlgebra k H] [IsDomain H]
  [Algebra.FiniteType k H]

/-- Invariant derivations stabilize the ideal measuring the difference of
two coordinate maps with the same Lie differential, so the two actual
bialgebra maps agree. -/
theorem bialgHom_eq_of_equal_differential (f g : A →ₐc[k] H)
    (h : hopfInvariantDerivationsMap f = hopfInvariantDerivationsMap g) : f = g := by
  let ε := Bialgebra.counitAlgHom k H
  let J := Ideal.span (Set.range fun x : A => f x - g x)
  have hAug : J ≤ hopfAugmentationIdeal k H := by
    apply Ideal.span_le.mpr
    rintro a ⟨x, rfl⟩
    change ε (f x - g x) = 0
    rw [map_sub,
      show ε (f x) = Bialgebra.counitAlgHom k A x from
        AlgHom.congr_fun (BialgHomClass.counitAlgHom_comp f) x,
      show ε (g x) = Bialgebra.counitAlgHom k A x from
        AlgHom.congr_fun (BialgHomClass.counitAlgHom_comp g) x, sub_self]
  have hStable (D : hopfInvariantDerivations k H) (a : H) (ha : a ∈ J) : D.val a ∈ J := by
    refine Submodule.span_induction (p := fun z _ => D.val z ∈ J) ?_ ?_ ?_ ?_ ha
    · rintro a ⟨x, rfl⟩
      rw [map_sub, ← hopfInvariantDerivationsMap_commutes f D x,
        ← hopfInvariantDerivationsMap_commutes g D x,
        show hopfInvariantDerivationsMap f D = hopfInvariantDerivationsMap g D from DFunLike.congr_fun h D]
      exact Ideal.subset_span (Set.mem_range_self (((hopfInvariantDerivationsMap g) D).val x))
    · change D.val 0 ∈ J
      rw [map_zero]
      exact J.zero_mem
    · intro a b _ _ ha hb
      rw [map_add]
      exact J.add_mem ha hb
    · intro c a ha hD
      change D.val (c * a) ∈ J
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact J.add_mem (J.mul_mem_left c hD) (J.mul_mem_right (D.val c) ha)
  have hZero := hopfInvariantIdeal_eq_bot J hAug hStable
  apply BialgHom.ext
  intro x
  apply sub_eq_zero.mp
  have hx : f x - g x ∈ J := Ideal.subset_span (Set.mem_range_self x)
  rwa [hZero, Submodule.mem_bot] at hx

end EValuesFactorization
