import EValuesFactorization.FiniteTensorBaseChange
import WideE.AffineGroupQuotient

/-! Changing rational points by automorphisms of coordinate algebras. -/

namespace EValuesFactorization

noncomputable section

open WideE
open scoped TensorProduct

/-- Every pair of rational points is related by a coordinate automorphism. -/
def HasTransitivePointAutomorphisms (k A : Type) [Field k] [CommRing A] [Algebra k A] : Prop :=
  ∀ p q : A →ₐ[k] k, ∃ e : A ≃ₐ[k] A, p.comp e.toAlgHom = q

theorem HasTransitivePointAutomorphisms.of_equiv
    {k A B : Type} [Field k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    (h : HasTransitivePointAutomorphisms k A) (u : A ≃ₐ[k] B) :
    HasTransitivePointAutomorphisms k B := by
  intro p q
  obtain ⟨e, he⟩ := h (p.comp u.toAlgHom) (q.comp u.toAlgHom)
  refine ⟨(u.symm.trans e).trans u, AlgHom.ext fun b => ?_⟩
  exact (AlgHom.congr_fun he (u.symm b)).trans (congrArg q (u.apply_symm_apply b))

theorem transitivePointAutomorphisms_of_hopfAlgebra
    (k H : Type) [Field k] [CommRing H] [HopfAlgebra k H] :
    HasTransitivePointAutomorphisms k H := by
  intro p q
  letI := hopfPointGroup (k := k) (H := H) (A := k)
  refine ⟨hopfTranslation (q * p⁻¹), ?_⟩
  rw [hopfTranslation_toAlgHom, ← hopfPointMul_eq_comp_translate]
  change (q * p⁻¹) * p = q
  rw [mul_assoc, inv_mul_cancel, mul_one]

theorem transitivePointAutomorphisms_mvPolynomial
    (k ι : Type) [Field k] : HasTransitivePointAutomorphisms k (MvPolynomial ι k) := by
  intro p q
  let a (i : ι) := q (MvPolynomial.X i) - p (MvPolynomial.X i)
  let f : MvPolynomial ι k →ₐ[k] MvPolynomial ι k :=
    MvPolynomial.aeval fun i => MvPolynomial.X i + MvPolynomial.C (a i)
  let g : MvPolynomial ι k →ₐ[k] MvPolynomial ι k :=
    MvPolynomial.aeval fun i => MvPolynomial.X i - MvPolynomial.C (a i)
  have hf : f.comp g = AlgHom.id k _ := by
    ext i
    simp [f, g, MvPolynomial.aeval_C]
  have hg : g.comp f = AlgHom.id k _ := by
    ext i
    simp [f, g, MvPolynomial.aeval_C]
  refine ⟨AlgEquiv.ofAlgHom f g hf hg, ?_⟩
  change p.comp f = q
  ext i
  simp [f, a, MvPolynomial.aeval_C, add_sub_cancel_left]

theorem HasTransitivePointAutomorphisms.tensor
    {k A B : Type} [Field k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    (hA : HasTransitivePointAutomorphisms k A) (hB : HasTransitivePointAutomorphisms k B) :
    HasTransitivePointAutomorphisms k (A ⊗[k] B) := by
  intro p q
  obtain ⟨u, hu⟩ := hA (p.comp Algebra.TensorProduct.includeLeft) (q.comp Algebra.TensorProduct.includeLeft)
  obtain ⟨v, hv⟩ := hB (p.comp Algebra.TensorProduct.includeRight) (q.comp Algebra.TensorProduct.includeRight)
  refine ⟨Algebra.TensorProduct.congr u v, ?_⟩
  apply Algebra.TensorProduct.ext
  · ext a
    change p (u a ⊗ₜ[k] v 1) = q (a ⊗ₜ[k] (1 : B))
    rw [map_one]
    exact AlgHom.congr_fun hu a
  · ext b
    change p (u 1 ⊗ₜ[k] v b) = q ((1 : A) ⊗ₜ[k] b)
    rw [map_one]
    exact AlgHom.congr_fun hv b

theorem transitivePointAutomorphisms_finiteTensor
    {k ι : Type} [Field k] [Fintype ι] [DecidableEq ι]
    {A : ι → Type} [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
    (h : ∀ i, HasTransitivePointAutomorphisms k (A i)) :
    HasTransitivePointAutomorphisms k (⨂[k] i, A i) := by
  intro p q
  choose e he using fun i => h i (p.comp (PiTensorProduct.singleAlgHom i))
    (q.comp (PiTensorProduct.singleAlgHom i))
  refine ⟨finiteTensorCongr e, ?_⟩
  apply PiTensorProduct.algHom_ext
  intro i
  ext x
  rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.coe_algHom, finiteTensorCongr_single]
  exact AlgHom.congr_fun (he i) x

end

end EValuesFactorization
