import EValuesFactorization.SplitAlgebraEqualizer
import EValuesFactorization.TensorRightIdealQuotient
import Mathlib.RingTheory.Etale.Basic

/-! Étale descent along a coefficient inclusion with a linear retraction. -/

namespace EValuesFactorization

noncomputable section

open scoped TensorProduct

attribute [local instance 4000] Algebra.toModule Algebra.toSMul

universe u

private theorem tensorRight_injective
    {R B X : Type u} [CommRing R] [CommRing B] [CommRing X] [Algebra R B] [Algebra R X]
    (p : B →ₗ[R] R) (hp : p 1 = 1) :
    Function.Injective (Algebra.TensorProduct.includeRight : X →ₐ[R] B ⊗[R] X) := by
  intro x y h
  have h' := congrArg (tensorRightLinearRetraction p) h
  change tensorRightLinearRetraction p ((1 : B) ⊗ₜ[R] x) =
    tensorRightLinearRetraction p ((1 : B) ⊗ₜ[R] y) at h'
  simpa only [tensorRightLinearRetraction_tmul, hp, one_smul] using h'

set_option maxHeartbeats 2700000 in
set_option synthInstance.maxHeartbeats 110000 in
/-- Formal étaleness descends if the coefficient inclusion has a linear
retraction. The unique lift after base change agrees under the two maps
into the double tensor product, so the retraction recovers its descent. -/
theorem formallyEtale_of_tensor_of_linearRetraction
    {R B D : Type u} [CommRing R] [CommRing B] [CommRing D] [Algebra R B] [Algebra R D]
    [Algebra.FormallyEtale B (B ⊗[R] D)] (p : B →ₗ[R] R) (hp : p 1 = 1) :
    Algebra.FormallyEtale R D := by
  constructor
  intro X _ _ I hI
  let T := B ⊗[R] X
  let Q := X ⧸ I
  let TQ := B ⊗[R] Q
  let i : X →ₐ[R] T := Algebra.TensorProduct.includeRight
  let iD : D →ₐ[R] B ⊗[R] D := Algebra.TensorProduct.includeRight
  let iQ : Q →ₐ[R] TQ := Algebra.TensorProduct.includeRight
  let J := I.map i.toRingHom
  have hJ : J ^ 2 = ⊥ := by
    change (I.map i.toRingHom) ^ 2 = ⊥
    rw [← Ideal.map_pow, hI, Ideal.map_bot]
  obtain ⟨e, he⟩ := exists_tensorRightIdealQuotientEquiv (R := R) (B := B) I
  let baseMap {Y : Type u} [CommRing Y] [Algebra R Y] (f : D →ₐ[R] Y) :
      B ⊗[R] D →ₐ[B] B ⊗[R] Y :=
    { (Algebra.TensorProduct.map (AlgHom.id R B) f).toRingHom with
      commutes' := fun b => by
        change Algebra.TensorProduct.map (AlgHom.id R B) f (b ⊗ₜ[R] (1 : D)) = b ⊗ₜ[R] (1 : Y)
        rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one] }
  have hBase {Y : Type u} [CommRing Y] [Algebra R Y]
      (f : D →ₐ[R] Y) (b : B) (d : D) : baseMap f (b ⊗ₜ[R] d) = b ⊗ₜ[R] f d := by
    change Algebra.TensorProduct.map (AlgHom.id R B) f (b ⊗ₜ[R] d) = _
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  have hBij := Algebra.FormallyEtale.comp_bijective (R := B) (A := B ⊗[R] D) J hJ
  have hCompare (f : D →ₐ[R] X) :
      e.toAlgHom.comp ((Ideal.Quotient.mkₐ B J).comp (baseMap f)) =
        baseMap ((Ideal.Quotient.mkₐ R I).comp f) := by
    apply AlgHom.ext
    intro z
    change e (Ideal.Quotient.mk J (baseMap f z)) = baseMap ((Ideal.Quotient.mkₐ R I).comp f) z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul b d =>
        rw [hBase, he, hBase]
        rfl
  constructor
  · intro f g hfg
    have hf : (Ideal.Quotient.mkₐ B J).comp (baseMap f) =
        (Ideal.Quotient.mkₐ B J).comp (baseMap g) := by
      apply AlgHom.ext
      intro z
      apply e.injective
      exact (DFunLike.congr_fun (hCompare f) z).trans
        ((congrArg (fun a : D →ₐ[R] Q => baseMap a z) hfg).trans
          (DFunLike.congr_fun (hCompare g) z).symm)
    have heq := hBij.injective hf
    ext d
    apply tensorRight_injective (X := X) p hp
    have ht := DFunLike.congr_fun heq ((1 : B) ⊗ₜ[R] d)
    rw [hBase, hBase] at ht
    exact ht
  · intro g
    obtain ⟨v, hv⟩ := hBij.surjective (e.symm.toAlgHom.comp (baseMap g))
    let w : D →ₐ[R] T := (v.restrictScalars R).comp iD
    have hw (d : D) : e (Ideal.Quotient.mk J (w d)) = iQ (g d) := by
      have h := congrArg e (DFunLike.congr_fun hv ((1 : B) ⊗ₜ[R] d))
      change e (Ideal.Quotient.mk J (w d)) = e (e.symm (baseMap g ((1 : B) ⊗ₜ[R] d))) at h
      rw [e.apply_symm_apply, hBase] at h
      exact h
    let B₂ := B ⊗[R] B
    let T₂ := B₂ ⊗[R] X
    let u : B →ₐ[R] B₂ := Algebra.TensorProduct.includeLeft
    let vR : B →ₐ[R] B₂ := Algebra.TensorProduct.includeRight
    let i₂ : X →ₐ[R] T₂ := Algebra.TensorProduct.includeRight
    let J₂ := I.map i₂.toRingHom
    have hJ₂ : J₂ ^ 2 = ⊥ := by
      change (I.map i₂.toRingHom) ^ 2 = ⊥
      rw [← Ideal.map_pow, hI, Ideal.map_bot]
    obtain ⟨e₂, he₂⟩ := exists_tensorRightIdealQuotientEquiv (R := R) (B := B₂) I
    let ℓ := Algebra.TensorProduct.map u (AlgHom.id R X)
    let r := Algebra.TensorProduct.map vR (AlgHom.id R X)
    have hNatural (a : B →ₐ[R] B₂) (z : T) :
        e₂ (Ideal.Quotient.mk J₂ (Algebra.TensorProduct.map a (AlgHom.id R X) z)) =
          Algebra.TensorProduct.map a (AlgHom.id R Q) (e (Ideal.Quotient.mk J z)) := by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul b x => rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, he₂, he,
          Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    have hSquare (d : D) :
        Ideal.Quotient.mk J₂ (ℓ (w d)) = Ideal.Quotient.mk J₂ (r (w d)) := by
      apply e₂.injective
      simp only [ℓ, r, hNatural, hw]
      change Algebra.TensorProduct.map u (AlgHom.id R Q) ((1 : B) ⊗ₜ[R] g d) =
        Algebra.TensorProduct.map vR (AlgHom.id R Q) ((1 : B) ⊗ₜ[R] g d)
      simp only [Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]
    let j : B →ₐ[R] T₂ := (Algebra.TensorProduct.includeLeft : B₂ →ₐ[R] T₂).comp u
    letI : Algebra B T₂ := j.toRingHom.toAlgebra
    letI : IsScalarTower R B T₂ := IsScalarTower.of_algHom j
    let L : B ⊗[R] D →ₐ[B] T₂ :=
      Algebra.TensorProduct.lift (Algebra.ofId B T₂) (ℓ.comp w) (fun _ _ => Commute.all _ _)
    let M : B ⊗[R] D →ₐ[B] T₂ :=
      Algebra.TensorProduct.lift (Algebra.ofId B T₂) (r.comp w) (fun _ _ => Commute.all _ _)
    have hLM : (Ideal.Quotient.mkₐ B J₂).comp L = (Ideal.Quotient.mkₐ B J₂).comp M := by
      apply AlgHom.ext
      intro z
      change Ideal.Quotient.mk J₂ (L z) = Ideal.Quotient.mk J₂ (M z)
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul b d =>
          simp only [L, M, Algebra.TensorProduct.lift_tmul, map_mul]
          exact congrArg (fun z => Ideal.Quotient.mk J₂ (algebraMap B T₂ b) * z) (hSquare d)
    have hEq : L = M :=
      Algebra.FormallyUnramified.comp_injective (R := B) (A := B ⊗[R] D) J₂ hJ₂ hLM
    have hImage (d : D) : i (tensorRightLinearRetraction p (w d)) = w d := by
      apply eq_includeRight_of_eq_doubleBaseChange p hp
      have ht := DFunLike.congr_fun hEq ((1 : B) ⊗ₜ[R] d)
      simpa only [L, M, Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply, map_one, one_mul] using ht
    let t := AlgEquiv.ofInjective i (tensorRight_injective p hp)
    let f : D →ₐ[R] X :=
      t.symm.toAlgHom.comp (w.codRestrict i.range fun d => ⟨_, hImage d⟩)
    have hf (d : D) : i (f d) = w d := by
      exact congrArg Subtype.val (t.apply_symm_apply ((w.codRestrict i.range fun a => ⟨_, hImage a⟩) d))
    refine ⟨f, ?_⟩
    ext d
    apply tensorRight_injective (X := Q) p hp
    change (1 : B) ⊗ₜ[R] Ideal.Quotient.mk I (f d) = iQ (g d)
    exact (he 1 (f d)).symm.trans
      ((congrArg (fun x : T => e (Ideal.Quotient.mk J x)) (hf d)).trans (hw d))

/-- Étaleness descends along a linearly split coefficient inclusion for
an algebra that is already finitely presented. -/
theorem etale_of_tensor_of_linearRetraction
    {R B D : Type u} [CommRing R] [CommRing B] [CommRing D] [Algebra R B] [Algebra R D]
    [Algebra.FinitePresentation R D] [Algebra.Etale B (B ⊗[R] D)]
    (p : B →ₗ[R] R) (hp : p 1 = 1) : Algebra.Etale R D :=
  ⟨formallyEtale_of_tensor_of_linearRetraction p hp, inferInstance⟩

end

end EValuesFactorization
