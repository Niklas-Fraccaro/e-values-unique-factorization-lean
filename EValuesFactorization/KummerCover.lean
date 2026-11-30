import FiberTensorChart
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import WideE.KummerCoordinates
import WideE.KummerSections
import WideE.ConnectedTensor
import WideE.LaurentEtaleFiber

/-! Kummer lifts of multiplier morphisms in Proposition 8. -/

open scoped TensorProduct

noncomputable section

namespace EValuesFactorization

open LaurentPolynomial WideE

section AlgebraicKummer

local notation "k" => AlgebraicComplex
local notation "R" => LaurentPolynomial k

/-- Two successive Kummer covers compose by multiplying the degrees. -/
theorem kummerAlgHom_comp (q e : ℕ) :
    (kummerAlgHom k e).comp (kummerAlgHom k q) = kummerAlgHom k (q * e) := by
  apply laurentAlgHom_ext
  simp [mul_comm]

/-- The coordinate map from the degree `q` cover to its refinement of
degree `q * e`, as a map over the original Laurent line. -/
def kummerRefinement (q e : ℕ) : KummerExtension k q →ₐ[R] KummerExtension k (q * e) where
  toRingHom := (KummerExtension.toLaurent k (q * e)).symm.toRingHom.comp
    ((kummer k e).comp (KummerExtension.toLaurent k q).toRingHom)
  commutes' p := by
    change kummer k e (kummer k q p) = kummer k (q * e) p
    exact DFunLike.congr_fun (kummerAlgHom_comp q e) p

/-- A positive refinement is itself a finite étale cover. -/
theorem kummerRefinement_finiteEtale (q e : ℕ) (he : 0 < e) :
    letI : Algebra (KummerExtension k q) (KummerExtension k (q * e)) :=
      (kummerRefinement q e).toRingHom.toAlgebra
    Module.Finite (KummerExtension k q) (KummerExtension k (q * e)) ∧
      Algebra.Etale (KummerExtension k q) (KummerExtension k (q * e)) := by
  change Module.Finite R (KummerExtension k e) ∧ Algebra.Etale R (KummerExtension k e)
  exact ⟨KummerExtension.finite k e he, KummerExtension.etale k e he⟩

section Multiplier

variable {A B : Type} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
  [Algebra A B] [IsScalarTower k A B] [Module.Finite A B] [Algebra.Etale A B]
  [Module.FaithfullyFlat A B]

/-- Pulling back a finite étale, faithfully flat morphism along a Laurent
curve gives a multiplier lift after a positive Kummer power map. -/
theorem exists_kummerMultiplierLift (σ : A →ₐ[k] R) :
    ∃ e : ℕ, 0 < e ∧ ∃ τ : B →ₐ[k] R,
      τ.comp (IsScalarTower.toAlgHom k A B) = (kummerAlgHom k e).comp σ := by
  letI : Algebra A R := σ.toRingHom.toAlgebra
  let T := R ⊗[A] B
  haveI : Nontrivial T := Module.FaithfullyFlat.rTensor_nontrivial A B R
  obtain ⟨e, he, ⟨f⟩⟩ := finiteLaurentCoverHasKummerMap_algebraicComplex T
  let i : B →ₐ[A] T := Algebra.TensorProduct.includeRight
  let j := (KummerExtension.toLaurent k e).toRingHom.comp (f.toRingHom.comp i.toRingHom)
  have hj (x : A) : j (algebraMap A B x) = kummerAlgHom k e (σ x) := by
    change KummerExtension.toLaurent k e (f (i (algebraMap A B x))) = _
    rw [i.commutes, IsScalarTower.algebraMap_apply A R T, f.commutes]
    rfl
  let τ : B →ₐ[k] R :=
    { j with
      commutes' x := by
        change j (algebraMap k B x) = algebraMap k R x
        rw [IsScalarTower.algebraMap_apply k A B, hj, σ.commutes, (kummerAlgHom k e).commutes] }
  refine ⟨e, he, τ, ?_⟩
  apply AlgHom.ext
  intro x
  exact hj x

/-- Use the multiplier lift on the degree `q` cover in Proposition 8. The
new curve has degree `q * e` over the original base. -/
theorem exists_kummerRefinement_multiplierLift (q : ℕ) (σ : A →ₐ[k] KummerExtension k q) :
    ∃ e : ℕ, 0 < e ∧ ∃ τ : B →ₐ[k] KummerExtension k (q * e),
      τ.comp (IsScalarTower.toAlgHom k A B) = ((kummerRefinement q e).restrictScalars k).comp σ := by
  let eqr (n : ℕ) : KummerExtension k n ≃ₐ[k] R :=
    { KummerExtension.toLaurent k n with commutes' := fun _ => rfl }
  obtain ⟨e, he, τ, hτ⟩ := exists_kummerMultiplierLift (B := B) ((eqr q).toAlgHom.comp σ)
  refine ⟨e, he, (eqr (q * e)).symm.toAlgHom.comp τ, ?_⟩
  apply AlgHom.ext
  intro x
  exact DFunLike.congr_fun hτ x

end Multiplier

end AlgebraicKummer

section ConstantKernel

universe u

variable {K A S : Type u} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
  [Algebra.Etale K A] [CommRing S] [Nontrivial S] [Algebra K S]
  [PreconnectedSpace (PrimeSpectrum S)]

/-- A regular map from a nonempty connected affine scheme to a finite étale
kernel over an algebraically closed field factors through a constant point. -/
theorem algHom_eq_constant_of_etale_and_preconnected (f : A →ₐ[K] S) :
    ∃ p : A →ₐ[K] K, f = (Algebra.ofId K S).comp p := by
  classical
  let ι := A →ₐ[K] K
  letI : Finite ι := finite_etalePoints
  letI : Fintype ι := Fintype.ofFinite ι
  let E : A ≃ₐ[K] (ι → K) := etalePointProductEquiv
  let g := f.comp E.symm.toAlgHom
  have hone := map_one g
  rw [← Finset.univ_sum_single (1 : ι → K), map_sum] at hone
  obtain ⟨p, hp⟩ : ∃ p : ι, g (Pi.single p 1) ≠ 0 := by
    by_contra! h
    simp [h] at hone
  let e₀ : ι → K := Pi.single p 1
  have hIdem : IsIdempotentElem e₀ := by
    change e₀ * e₀ = e₀
    funext i
    by_cases hi : i = p <;> simp [e₀, Pi.single_apply, hi]
  have hp1 : g e₀ = 1 :=
    (idempotent_eq_zero_or_one_of_preconnected (hIdem.map g)).resolve_left hp
  refine ⟨p, AlgHom.ext fun a => ?_⟩
  have hprod : e₀ * E a = algebraMap K (ι → K) (p a) * e₀ := by
    funext i
    by_cases hi : i = p
    · subst i
      simp [e₀, E]
      rfl
    · simp [e₀, Pi.single_apply, hi]
  calc
    f a = g (E a) := by simp [g]
    _ = g (e₀ * E a) := by rw [map_mul, hp1, one_mul]
    _ = algebraMap K S (p a) := by rw [hprod, map_mul, g.commutes, hp1, mul_one]

end ConstantKernel

section ProductCover

variable {K A B C : Type} [CommRing K] [CommRing A] [CommRing B] [CommRing C]
  [Algebra K A] [Algebra K B] [Algebra K C] [Algebra A B] [IsScalarTower K A B]

/-- Taking the product with a fixed affine scheme preserves a finite étale
cover. The coordinate map is the tensor of the cover map and the identity. -/
theorem tensorLeft_finiteEtale [Module.Finite A B] [Algebra.Etale A B] :
    letI : Algebra (A ⊗[K] C) (B ⊗[K] C) :=
      (Algebra.TensorProduct.map (IsScalarTower.toAlgHom K A B) (AlgHom.id K C)).toAlgebra
    Module.Finite (A ⊗[K] C) (B ⊗[K] C) ∧ Algebra.Etale (A ⊗[K] C) (B ⊗[K] C) := by
  let j := Algebra.TensorProduct.map (IsScalarTower.toAlgHom K A B) (AlgHom.id K C)
  letI : Algebra (A ⊗[K] C) (B ⊗[K] C) := j.toAlgebra
  let mixed := StrictEUnit.fiberMixedAssoc (k := K) (B := A) (A := B) (R := A) (H := C)
  let e : ((A ⊗[K] C) ⊗[A] B) ≃ₐ[K] B ⊗[K] C :=
    ((Algebra.TensorProduct.comm A (A ⊗[K] C) B).restrictScalars K).trans
      ((mixed.symm.restrictScalars K).trans
        (Algebra.TensorProduct.congr ((Algebra.TensorProduct.rid A B B).restrictScalars K)
          (AlgEquiv.refl : C ≃ₐ[K] C)))
  have he (z : A ⊗[K] C) : e (z ⊗ₜ[A] (1 : B)) = j z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
    | tmul a c =>
        have ha : mixed.symm ((1 : B) ⊗ₜ[A] (a ⊗ₜ[K] c)) = ((1 : B) ⊗ₜ[A] a) ⊗ₜ[K] c := by
          apply mixed.injective
          rw [AlgEquiv.apply_symm_apply]
          rfl
        simp [e, j, ha, Algebra.smul_def]
  let e' : ((A ⊗[K] C) ⊗[A] B) ≃ₐ[A ⊗[K] C] B ⊗[K] C :=
    { e.toRingEquiv with commutes' := he }
  exact ⟨Module.Finite.equiv e'.toLinearEquiv, Algebra.Etale.of_equiv e'⟩

end ProductCover

end EValuesFactorization
