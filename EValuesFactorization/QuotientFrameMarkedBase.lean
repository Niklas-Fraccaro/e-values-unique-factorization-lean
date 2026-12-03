import EValuesFactorization.QuotientFrameBaseChange

/-! A marked scalar subalgebra descends to the actual frame quotient. -/

open scoped TensorProduct Matrix

namespace EValuesFactorization

open WideE

section Membership

variable {B P : Type*} [CommRing B] [CommRing P] [Algebra B P]

/-- Faithfully flat scalar extension detects membership in an actual
subalgebra via its module quotient. -/
theorem mem_subalgebra_of_one_tmul_mem_range [Module.FaithfullyFlat B P]
    (R : Subalgebra B P) (a : P)
    (h : ∃ z : P ⊗[B] R, Algebra.TensorProduct.map (AlgHom.id P P) R.val z =
      (1 : P) ⊗ₜ[B] a) : a ∈ R := by
  obtain ⟨z, hz⟩ := h
  let q := R.toSubmodule.mkQ
  have hKill (w : P ⊗[B] R) : q.lTensor P
      (Algebra.TensorProduct.map (AlgHom.id P P) R.val w) = 0 := by
    induction w using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy =>
      simp only [map_add, hx, hy, add_zero]
    | tmul p r =>
      change p ⊗ₜ[B] q (r : P) = 0
      have hr : q (r : P) = 0 := (Submodule.Quotient.mk_eq_zero R.toSubmodule).mpr r.property
      rw [hr, TensorProduct.tmul_zero]
  have hZero : (1 : P) ⊗ₜ[B] q a = 0 := by
    have h' := hKill z
    rw [hz] at h'
    exact h'
  exact (Submodule.Quotient.mk_eq_zero R.toSubmodule).mp
    ((Module.FaithfullyFlat.one_tmul_eq_zero_iff B (P ⧸ R.toSubmodule) (A := P) (q a)).mp hZero)

end Membership

section Descent

variable {k B P J H Q ι : Type*}
  [Field k] [CommRing B] [CommRing P] [CommRing J] [CommRing H] [CommRing Q]
  [Algebra k B] [Algebra k P] [Algebra B P] [IsScalarTower k B P]
  [HopfAlgebra k H] [Algebra k J] [Algebra B Q] [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 850000 in
/-- A prescribed map whose coaction uses only the quotient group coordinates
has the same literal factorization through the generated frame algebra. -/
theorem exists_coverFrameSubalgebraFactor (X : AffineHopfTorsor k B P H)
    (j : J →ₐ[k] H) (hj : Function.Injective j)
    (U : (Matrix ι ι J)ˣ) (Y : (Matrix ι ι P)ˣ)
    (hU : Algebra.adjoin k (Set.range fun ij : ι × ι => U.val ij.1 ij.2) = ⊤)
    (hY : Y.val.map X.coaction.toRingHom =
      Y.val.map (Algebra.TensorProduct.includeLeft : P →ₐ[k] P ⊗[k] H).toRingHom *
        U.val.map ((Algebra.TensorProduct.includeRight : H →ₐ[k] P ⊗[k] H).comp j).toRingHom)
    (f : Q →ₐ[B] P)
    (hf : ∀ a, ∃ z : P ⊗[k] J, Algebra.TensorProduct.map (AlgHom.id P P) j z = X.coaction (f a)) :
    ∃ g : Q →ₐ[B] coverFrameSubalgebra B Y, (coverFrameSubalgebra B Y).val.comp g = f := by
  obtain ⟨e, he⟩ := exists_coverFrameBaseChangeChart X j hj U Y hU hY
  letI : Module.FaithfullyFlat B P := X.faithfullyFlat
  let R := coverFrameSubalgebra B Y
  have hMem (a : Q) : f a ∈ R := by
    obtain ⟨z, hz⟩ := hf a
    apply mem_subalgebra_of_one_tmul_mem_range R
    refine ⟨e.symm z, X.chart.symm.injective ?_⟩
    rw [X.chart_symm_apply, ← Algebra.TensorProduct.one_def, one_mul, ← he, AlgEquiv.apply_symm_apply]
    exact hz
  exact ⟨f.codRestrict R hMem, AlgHom.ext fun _ => rfl⟩

end Descent

end EValuesFactorization
