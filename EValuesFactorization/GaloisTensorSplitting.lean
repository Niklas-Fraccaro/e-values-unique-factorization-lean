import Mathlib.FieldTheory.Galois.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.TensorProduct.Basic

/-! Splitting a finite Galois field after base change to a field containing it. -/

namespace EValuesFactorization

noncomputable section

open Function
open scoped TensorProduct

attribute [local instance 4000] Algebra.toModule Algebra.toSMul

set_option maxHeartbeats 1300000 in
/-- Evaluation at the Galois conjugates of an embedding gives the
split tensor product over the larger field. -/
def galoisTensorSplit
    {F L K : Type} [Field F] [Field L] [Field K] [Algebra F L] [Algebra F K]
    [FiniteDimensional F L] [IsGalois F L] (j : L →ₐ[F] K) :
    K ⊗[F] L ≃ₐ[K] ((L ≃ₐ[F] L) → K) := by
  classical
  let T := K ⊗[F] L
  let G := L ≃ₐ[F] L
  letI : Fintype G := AlgEquiv.fintype F L
  let c (σ : G) : T →ₐ[K] K :=
    Algebra.TensorProduct.lift (AlgHom.id K K) (j.comp σ.toAlgHom) (fun _ _ => Commute.all _ _)
  let f : T →ₐ[K] (G → K) := Pi.algHom K (fun _ => K) c
  have hc (σ : G) : Surjective (c σ) := fun x => ⟨algebraMap K T x, (c σ).commutes x⟩
  let q (σ : G) : Ideal T := RingHom.ker (c σ)
  letI (σ : G) : (q σ).IsMaximal := RingHom.ker_isMaximal_of_surjective (c σ) (hc σ)
  have hd : Pairwise fun σ τ : G => IsCoprime (q σ) (q τ) := by
    intro σ τ hNe
    apply Ideal.isCoprime_of_isMaximal
    intro h
    apply hNe
    apply AlgEquiv.ext
    intro x
    apply j.injective
    let b : T := (1 : K) ⊗ₜ[F] x
    let a : T := b - algebraMap K T (c σ b)
    have hσ : a ∈ q σ := by
      change c σ (b - algebraMap K T (c σ b)) = 0
      rw [map_sub, (c σ).commutes]
      exact sub_self _
    have hτ : a ∈ q τ := h ▸ hσ
    change c τ (b - algebraMap K T (c σ b)) = 0 at hτ
    rw [map_sub, (c τ).commutes, sub_eq_zero] at hτ
    change (1 : K) * j (τ x) = (1 : K) * j (σ x) at hτ
    simpa only [one_mul] using hτ.symm
  let e (σ : G) : (T ⧸ q σ) ≃ₐ[K] K := Ideal.quotientKerAlgEquivOfSurjective (hc σ)
  have hf : Surjective f := by
    intro y
    obtain ⟨x, hx⟩ := Ideal.pi_quotient_surjective hd (fun σ => (e σ).symm (y σ))
    refine ⟨x, funext fun σ => ?_⟩
    change c σ x = y σ
    exact (congrArg (e σ) (hx σ)).trans ((e σ).apply_symm_apply (y σ))
  have hrank : Module.finrank K T = Module.finrank K (G → K) := by
    rw [Module.finrank_baseChange, Module.finrank_pi_fintype]
    simpa only [Module.finrank_self, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] using
      (IsGalois.card_aut_eq_finrank F L).symm
  exact AlgEquiv.ofBijective f
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f.toLinearMap) hrank).mpr hf, hf⟩

end

end EValuesFactorization
