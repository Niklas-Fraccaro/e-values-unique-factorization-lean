import EValuesFactorization.UnramifiedMapUniqueness
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Submodule

/-! Agreement on an unramified principal chart determines global maps. -/

noncomputable section

open scoped nonZeroDivisors

namespace EValuesFactorization

/-- Two maps of an integral affine ring lifting the same lower map are
equal when they agree at a point in a principal chart on which the extension
is unramified. -/
theorem ringHom_eq_of_unramifiedPrincipalChart_of_eval_eq
    {A S A' S' B E : Type*}
    [CommRing A] [CommRing S] [CommRing A'] [CommRing S'] [CommRing B] [CommRing E]
    [Nontrivial E] [IsNoetherianRing B] [IsDomain B]
    [Algebra A S] [Algebra A A'] [Algebra S S'] [Algebra A S'] [Algebra A' S']
    [IsScalarTower A A' S'] [IsScalarTower A S S'] [Algebra.FormallyUnramified A' S']
    (d : A) [IsLocalization.Away d A'] [IsLocalization.Away (algebraMap A S d) S']
    (f g : S →+* B) (hBase : f.comp (algebraMap A S) = g.comp (algebraMap A S))
    (p : B →+* E) (hPoint : p.comp f = p.comp g)
    (hPointUnit : IsUnit (p (f (algebraMap A S d)))) : f = g := by
  let a := algebraMap A S d
  have ha : f a = g a := RingHom.congr_fun hBase d
  let b := f a
  let T := Localization.Away b
  let j := algebraMap B T
  have hfb : IsUnit ((j.comp f) a) := IsLocalization.Away.algebraMap_isUnit b
  have hgb : IsUnit ((j.comp g) a) := by
    change IsUnit (j (g a))
    rw [← ha]
    exact IsLocalization.Away.algebraMap_isUnit b
  let f' : S' →+* T := IsLocalization.Away.lift (S := S') a hfb
  let g' : S' →+* T := IsLocalization.Away.lift (S := S') a hgb
  let p' : T →+* E := IsLocalization.Away.lift (S := T) b hPointUnit
  have hf' : f'.comp (algebraMap S S') = j.comp f := IsLocalization.Away.lift_comp a hfb
  have hg' : g'.comp (algebraMap S S') = j.comp g := IsLocalization.Away.lift_comp a hgb
  have hp' : p'.comp j = p := IsLocalization.Away.lift_comp b hPointUnit
  have hLower : f'.comp (algebraMap A' S') = g'.comp (algebraMap A' S') := by
    apply IsLocalization.ringHom_ext (Submonoid.powers d)
    apply RingHom.ext
    intro x
    change f' (algebraMap A' S' (algebraMap A A' x)) = g' (algebraMap A' S' (algebraMap A A' x))
    rw [← IsScalarTower.algebraMap_apply A A' S', IsScalarTower.algebraMap_apply A S S']
    exact (RingHom.congr_fun hf' (algebraMap A S x)).trans
      ((congrArg j (RingHom.congr_fun hBase x)).trans (RingHom.congr_fun hg' (algebraMap A S x)).symm)
  have hAug : p'.comp f' = p'.comp g' := by
    apply IsLocalization.ringHom_ext (Submonoid.powers a)
    apply RingHom.ext
    intro x
    change p' (f' (algebraMap S S' x)) = p' (g' (algebraMap S S' x))
    rw [show f' (algebraMap S S' x) = j (f x) from RingHom.congr_fun hf' x,
      show g' (algebraMap S S' x) = j (g x) from RingHom.congr_fun hg' x]
    exact (RingHom.congr_fun hp' (f x)).trans
      ((RingHom.congr_fun hPoint x).trans (RingHom.congr_fun hp' (g x)).symm)
  have hb₀ : b ≠ 0 := by
    intro h
    apply not_isUnit_zero (M₀ := E)
    change IsUnit (p b) at hPointUnit
    rw [h, map_zero] at hPointUnit
    exact hPointUnit
  have hPowers : Submonoid.powers b ≤ B⁰ := by
    rintro y ⟨n, rfl⟩
    exact mem_nonZeroDivisors_iff_ne_zero.mpr (pow_ne_zero n hb₀)
  letI : IsDomain T := IsLocalization.isDomain_of_le_nonZeroDivisors B hPowers
  letI : IsNoetherianRing T := IsLocalization.isNoetherianRing (Submonoid.powers b) T inferInstance
  have hEq := ringHom_eq_of_formallyUnramified_of_eval_eq f' g' hLower p' hAug
  apply RingHom.ext
  intro x
  apply IsLocalization.injective T hPowers
  exact (RingHom.congr_fun hf' x).symm.trans ((congrArg (fun h : S' →+* T => h (algebraMap S S' x))
    hEq).trans (RingHom.congr_fun hg' x))

/-- On a principal unramified chart the lifting property also applies to
infinitesimal evaluations, when the chart coordinate is already invertible
in the target. -/
theorem ringHom_eq_of_unramifiedPrincipalChart_of_infinitesimal_eval_eq
    {A S A' S' B E : Type*}
    [CommRing A] [CommRing S] [CommRing A'] [CommRing S'] [CommRing B] [CommRing E]
    [Algebra A S] [Algebra A A'] [Algebra S S'] [Algebra A S'] [Algebra A' S']
    [IsScalarTower A A' S'] [IsScalarTower A S S'] [Algebra.FormallyUnramified A' S']
    (d : A) [IsLocalization.Away d A'] [IsLocalization.Away (algebraMap A S d) S']
    (f g : S →+* B) (hBase : f.comp (algebraMap A S) = g.comp (algebraMap A S))
    (p : B →+* E) (hp : IsNilpotent (RingHom.ker p)) (hPoint : p.comp f = p.comp g)
    (hu : IsUnit (f (algebraMap A S d))) : f = g := by
  let a := algebraMap A S d
  have hg : IsUnit (g a) := RingHom.congr_fun hBase d ▸ hu
  let f' : S' →+* B := IsLocalization.Away.lift (S := S') a hu
  let g' : S' →+* B := IsLocalization.Away.lift (S := S') a hg
  have hf' : f'.comp (algebraMap S S') = f := IsLocalization.Away.lift_comp a hu
  have hg' : g'.comp (algebraMap S S') = g := IsLocalization.Away.lift_comp a hg
  have hLower : f'.comp (algebraMap A' S') = g'.comp (algebraMap A' S') := by
    apply IsLocalization.ringHom_ext (Submonoid.powers d)
    apply RingHom.ext
    intro x
    change f' (algebraMap A' S' (algebraMap A A' x)) = g' (algebraMap A' S' (algebraMap A A' x))
    rw [← IsScalarTower.algebraMap_apply A A' S', IsScalarTower.algebraMap_apply A S S']
    exact (RingHom.congr_fun hf' (algebraMap A S x)).trans
      ((RingHom.congr_fun hBase x).trans (RingHom.congr_fun hg' (algebraMap A S x)).symm)
  letI : Algebra A' B := (f'.comp (algebraMap A' S')).toAlgebra
  let f₀ : S' →ₐ[A'] B := { toRingHom := f', commutes' := fun _ => rfl }
  let g₀ : S' →ₐ[A'] B :=
    { toRingHom := g', commutes' := fun a => (RingHom.congr_fun hLower a).symm }
  have hEq : f₀ = g₀ := by
    apply Algebra.FormallyUnramified.ext' p hp
    intro x
    have hAug : p.comp f' = p.comp g' := by
      apply IsLocalization.ringHom_ext (Submonoid.powers a)
      rw [RingHom.comp_assoc, hf', RingHom.comp_assoc, hg', hPoint]
    exact RingHom.congr_fun hAug x
  have h' := congrArg (fun v : S' →ₐ[A'] B => v.toRingHom.comp (algebraMap S S')) hEq
  exact hf'.symm.trans (h'.trans hg')

end EValuesFactorization
