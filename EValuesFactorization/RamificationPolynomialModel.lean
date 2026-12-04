import EValuesFactorization.NormalizationFractionBaseChange
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Localization.BaseChange

/-! Polynomial models of the finite field extensions used at normalization stages. -/

namespace EValuesFactorization

open Polynomial
open scoped TensorProduct nonZeroDivisors

/-- Base change for a monogenic presentation, with the distinguished root
identified in the two presentations. This is the same universal-property
argument used privately in the relative Kummer stage. -/
noncomputable def tensorAdjoinRootEquiv {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (f : R[X]) :
    {e : S ⊗[R] AdjoinRoot f ≃ₐ[S] AdjoinRoot (f.map (algebraMap R S)) //
      e (1 ⊗ₜ[R] AdjoinRoot.root f) = AdjoinRoot.root (f.map (algebraMap R S))} := by
  let g := f.map (algebraMap R S)
  let T := S ⊗[R] AdjoinRoot f
  let ι : AdjoinRoot f →ₐ[R] T := Algebra.TensorProduct.includeRight
  have hroot : aeval (AdjoinRoot.root g) g = 0 :=
    (AdjoinRoot.aeval_eq _).trans (AdjoinRoot.mk_self)
  have ha : aeval (AdjoinRoot.root g) f = 0 := by
    simpa only [aeval_def, g, Polynomial.eval₂_map,
      ← IsScalarTower.algebraMap_eq R S (AdjoinRoot g)] using hroot
  let a := AdjoinRoot.liftHom f (AdjoinRoot.root g) ha
  let φ : T →ₐ[S] AdjoinRoot g :=
    Algebra.TensorProduct.lift (Algebra.ofId S _) a (fun _ _ => Commute.all _ _)
  have hb : aeval (ι (AdjoinRoot.root f)) g = 0 := by
    simpa only [aeval_def, g, Polynomial.eval₂_map, ← IsScalarTower.algebraMap_eq R S T]
      using AdjoinRoot.aeval_algHom_eq_zero f ι
  let ψ : AdjoinRoot g →ₐ[S] T := AdjoinRoot.liftHom g (ι (AdjoinRoot.root f)) hb
  have hφ : φ (ι (AdjoinRoot.root f)) = AdjoinRoot.root g := by
    change φ (1 ⊗ₜ[R] AdjoinRoot.root f) = AdjoinRoot.root g
    rw [show φ = Algebra.TensorProduct.lift (Algebra.ofId S _) a (fun _ _ => Commute.all _ _) from rfl,
      Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    exact AdjoinRoot.liftHom_root f ha
  have hψ : ψ (AdjoinRoot.root g) = ι (AdjoinRoot.root f) := AdjoinRoot.liftHom_root _ _
  refine ⟨AlgEquiv.ofAlgHom φ ψ ?_ ?_, hφ⟩
  · apply AdjoinRoot.algHom_ext
    change φ (ψ (AdjoinRoot.root g)) = AdjoinRoot.root g
    rw [hψ, hφ]
  · apply Algebra.TensorProduct.ext
    · exact Subsingleton.elim _ _
    · apply AdjoinRoot.algHom_ext
      change ψ (φ (ι (AdjoinRoot.root f))) = ι (AdjoinRoot.root f)
      rw [hφ, hψ]

/-- Over a higher fraction field, the polynomial description also computes
the generic tensor taken over the lower ring. -/
noncomputable def tensorAdjoinRootEquivOfFractionRing
    {R K J : Type*} [CommRing R] [Field K] [Field J]
    [Algebra R K] [IsFractionRing R K] [Algebra K J] [Algebra R J] [IsScalarTower R K J]
    (f : K[X]) :
    {e : J ⊗[R] AdjoinRoot f ≃ₐ[J] AdjoinRoot (f.map (algebraMap K J)) //
      e (1 ⊗ₜ[R] AdjoinRoot.root f) = AdjoinRoot.root (f.map (algebraMap K J))} := by
  let e₀ := (IsLocalization.algebraTensorEquiv R⁰ K J (AdjoinRoot f)).symm
  let e₁ : J ⊗[R] AdjoinRoot f ≃ₐ[J] J ⊗[K] AdjoinRoot f :=
    AlgEquiv.ofRingEquiv (f := e₀.toRingEquiv) (by intro j; rfl)
  let e₂ := tensorAdjoinRootEquiv (S := J) f
  exact ⟨e₁.trans e₂.1, e₂.2⟩

/-- The polynomial model supplies the generic field model for a finite
normalization after a flat stage transition. -/
theorem normalization_of_monic_polynomial_model
    {R B K J : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]
    [CommRing B] [IsDomain B] [Field K] [CharZero K] [Field J]
    [Algebra R K] [IsFractionRing R K] [Algebra K J] [Algebra R J] [IsScalarTower R K J]
    [Algebra R B] [Algebra B J] [IsScalarTower R B J] [IsFractionRing B J] [Module.Flat R B]
    (hRB : Function.Injective (algebraMap R B))
    (f : K[X]) (hf : f.Monic) [Fact (Irreducible f)]
    [Fact (Irreducible (f.map (algebraMap K J)))]
    [IsIntegrallyClosed (B ⊗[R] integralClosure R (AdjoinRoot f))] :
    letI : Algebra B (AdjoinRoot (f.map (algebraMap K J))) :=
      ((algebraMap J _).comp (algebraMap B J)).toAlgebra
    letI : Algebra (B ⊗[R] integralClosure R (AdjoinRoot f))
        (AdjoinRoot (f.map (algebraMap K J))) :=
      (normalizationTensorFieldMap (tensorAdjoinRootEquivOfFractionRing f).1).toAlgebra
    IsIntegralClosure (B ⊗[R] integralClosure R (AdjoinRoot f)) B
        (AdjoinRoot (f.map (algebraMap K J))) ∧
      Module.Finite B (integralClosure B (AdjoinRoot (f.map (algebraMap K J)))) ∧
      Algebra.FinitePresentation B (integralClosure B (AdjoinRoot (f.map (algebraMap K J)))) := by
  letI : Module.Finite K (AdjoinRoot f) := hf.finite_adjoinRoot
  let E := AdjoinRoot (f.map (algebraMap K J))
  letI : Algebra B E := ((algebraMap J E).comp (algebraMap B J)).toAlgebra
  letI : SMul B E := (inferInstance : Algebra B E).toSMul
  letI : IsScalarTower B J E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact normalization_of_flat_field_model (K := K) (L := AdjoinRoot f)
    (E := E) hRB (tensorAdjoinRootEquivOfFractionRing f).1

/-- The primitive polynomial descended to a finite stage gives a field model
whose canonical isomorphism with the limiting field sends the adjoined root
to the chosen primitive element. -/
theorem exists_stage_for_primitive_field_model
    {F L : Type*} [Field F] [Field L] [Algebra F L]
    [FiniteDimensional F L] [Algebra.IsSeparable F L]
    (A : ℕ → Subfield F) (hA : Monotone A) (cover : ∀ x : F, ∃ i, x ∈ A i) :
    ∃ (x : L) (i : ℕ) (f : (A i)[X]) (e : F ⊗[A i] AdjoinRoot f ≃ₐ[F] L),
      f.Monic ∧ Irreducible f ∧ f.map (A i).subtype = minpoly F x ∧
        e (1 ⊗ₜ[A i] AdjoinRoot.root f) = x ∧
        ∀ j (hij : i ≤ j), Irreducible (f.map (Subfield.inclusion (hA hij))) := by
  obtain ⟨x, i, f, hx, hMonic, hIrred, hMap, hLater⟩ :=
    exists_stage_for_primitive_minpoly (L := L) A hA cover
  let e₁ := tensorAdjoinRootEquiv (S := F) f
  have hMap' : f.map (algebraMap (A i) F) = minpoly F x := hMap
  let e₂ := AdjoinRoot.algEquivOfEq (hMonic.map (algebraMap (A i) F)).ne_zero hMap'
  let e₃ := IntermediateField.adjoinRootEquivAdjoin F (Algebra.IsSeparable.isIntegral F x)
  let e₄ := (IntermediateField.equivOfEq hx).trans (IntermediateField.topEquiv : _ ≃ₐ[F] L)
  refine ⟨x, i, f, e₁.1.trans (e₂.trans (e₃.trans e₄)), hMonic, hIrred, hMap, ?_, hLater⟩
  simp only [AlgEquiv.trans_apply, e₁.2, e₂, AdjoinRoot.algEquivOfEq_apply_root,
    e₃, IntermediateField.adjoinRootEquivAdjoin_apply_root]
  rfl

end EValuesFactorization
