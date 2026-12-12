import EValuesFactorization.EtaleIntegralClosure
import EValuesFactorization.EtaleLocalMonogenic
import EValuesFactorization.EtaleNormalizationChart
import EValuesFactorization.EtalePrincipalOpenCover
import EValuesFactorization.NormalizationGoingDown
import EValuesFactorization.PurityFromNormalizations
import EValuesFactorization.RegularPairAdicLift
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Localization.AtPrime
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.TensorProduct.Pi

/-! Recovering a finite normal domain from an étale lift across a hypersurface. -/

namespace EValuesFactorization

open scoped Pointwise Polynomial TensorProduct

universe u

section LocalSurjectivity

variable {R B C : Type u} [CommRing R]
  [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C] [Module.Finite R C]

set_option maxHeartbeats 1300000 in
private theorem exists_smul_eq_of_surj_mod_atPrime
    (p : Ideal R) [p.IsPrime] {a : R} (ha : a ∈ p) (φ : B →ₗ[R] C)
    (h : ∀ c : C, ∃ t ∉ p, ∃ b : B, t • c - φ b ∈ a • (⊤ : Submodule R C)) :
    ∀ c : C, ∃ t ∉ p, ∃ b : B, t • c = φ b := by
  let Rₚ := Localization.AtPrime p
  let Cₚ := Rₚ ⊗[R] C
  let Bₚ := Rₚ ⊗[R] B
  let φₚ : Bₚ →ₗ[Rₚ] Cₚ := TensorProduct.AlgebraTensorModule.map (LinearMap.id : Rₚ →ₗ[Rₚ] Rₚ) φ
  let iB := TensorProduct.mk R Rₚ B 1
  let iC := TensorProduct.mk R Rₚ C 1
  have hφ (b : B) : φₚ (iB b) = iC (φ b) := by
    change TensorProduct.AlgebraTensorModule.map _ _ ((1 : Rₚ) ⊗ₜ[R] b) = _
    rw [TensorProduct.AlgebraTensorModule.map_tmul, LinearMap.id_apply]
    rfl
  let J := Ideal.span {algebraMap R Rₚ a}
  let N := LinearMap.range φₚ ⊔ J • (⊤ : Submodule Rₚ Cₚ)
  have hJac : J ≤ (⊥ : Ideal Rₚ).jacobson := by
    rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
    exact (Ideal.span_singleton_le_iff_mem _).mpr ((IsLocalization.AtPrime.to_map_mem_maximal_iff Rₚ p a).mpr ha)
  have hImage (c : C) : iC c ∈ N := by
    obtain ⟨t, ht, b, hb⟩ := h c
    obtain ⟨d, _, hd⟩ := hb
    change a • d = t • c - φ b at hd
    have htC : t • c = φ b + a • d := by rw [hd]; abel
    have hSmul : algebraMap R Rₚ t • iC c ∈ N := by
      rw [algebraMap_smul, ← map_smul, htC, map_add, map_smul, ← algebraMap_smul Rₚ a, ← hφ]
      exact Submodule.mem_sup.mpr ⟨_, LinearMap.mem_range_self _ _, _,
        Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) Submodule.mem_top, rfl⟩
    let u := (IsLocalization.map_units Rₚ (⟨t, ht⟩ : p.primeCompl)).unit
    have hu : (u : Rₚ) = algebraMap R Rₚ t := IsUnit.unit_spec _
    have hBack := N.smul_mem (↑u⁻¹ : Rₚ) (hu ▸ hSmul : (u : Rₚ) • iC c ∈ N)
    rwa [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul] at hBack
  have hN : (⊤ : Submodule Rₚ Cₚ) ≤ N := by
    intro z _
    induction z using TensorProduct.induction_on with
    | zero => exact N.zero_mem
    | add z₁ z₂ h₁ h₂ => exact N.add_mem (h₁ Submodule.mem_top) (h₂ Submodule.mem_top)
    | tmul t c =>
      have h := N.smul_mem t (hImage c)
      change t • ((1 : Rₚ) ⊗ₜ[R] c) ∈ N at h
      simpa only [TensorProduct.smul_tmul', smul_eq_mul, mul_one] using h
  have hOnto : Function.Surjective φₚ := LinearMap.range_eq_top.mp (top_unique
    (Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top hJac hN))
  intro c
  obtain ⟨z, hz⟩ := hOnto (iC c)
  obtain ⟨⟨b, t⟩, hbt⟩ := IsLocalizedModule.mk'_surjective p.primeCompl iB z
  have hb : iB b = (t : R) • z := (IsLocalizedModule.mk'_eq_iff (S := p.primeCompl) (f := iB)).mp hbt
  have hEq : iC (φ b) = iC ((t : R) • c) := by
    rw [← hφ, hb, ← algebraMap_smul Rₚ (t : R), map_smul, hz, algebraMap_smul, map_smul]
  obtain ⟨v, hv⟩ := IsLocalizedModule.exists_of_eq (S := p.primeCompl) (f := iC) hEq
  refine ⟨(v * t : p.primeCompl), (v * t).property, (v : R) • b, ?_⟩
  rw [Submonoid.coe_mul, mul_smul, map_smul]
  exact hv.symm

end LocalSurjectivity

section Normality

variable {R B C : Type u} [CommRing R]
  [CommRing B] [IsDomain B] [IsIntegrallyClosed B] [Algebra R B]
  [CommRing C] [Algebra R C] [Algebra.IsIntegral R C]

private theorem normal_algHom_surjective_of_generic
    (φ : B →ₐ[R] C) (hφ : Function.Injective φ)
    (hInject : Function.Injective (algebraMap R B))
    (hRegular : ∀ r : R, r ≠ 0 → IsSMulRegular C r)
    (hGeneric : ∀ c : C, ∃ r : R, r ≠ 0 ∧ ∃ b : B, r • c = φ b) : Function.Surjective φ := by
  intro c
  obtain ⟨r, hr, b, hb⟩ := hGeneric c
  obtain ⟨P, hP, hRoot⟩ := Algebra.IsIntegral.isIntegral (R := R) c
  have hScale : Polynomial.aeval b (P.scaleRoots r) = 0 := by
    apply hφ
    rw [map_zero, ← Polynomial.aeval_algHom_apply, ← hb, Algebra.smul_def]
    exact Polynomial.scaleRoots_aeval_eq_zero hRoot
  let K := FractionRing B
  have hrK : algebraMap R K r ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply R B K]
    exact (map_ne_zero_iff _ (IsFractionRing.injective B K)).mpr ((map_ne_zero_iff _ hInject).mpr hr)
  let z := algebraMap B K b / algebraMap R K r
  have hz : r • z = algebraMap B K b := by
    rw [Algebra.smul_def, mul_comm, div_mul_cancel₀ _ hrK]
  have hzInt : IsIntegral R z := by
    have h := congrArg (algebraMap B K) hScale
    change (IsScalarTower.toAlgHom R B K) (Polynomial.aeval b (P.scaleRoots r)) = _ at h
    rw [← Polynomial.aeval_algHom_apply, map_zero] at h
    change Polynomial.aeval (algebraMap B K b) (P.scaleRoots r) = 0 at h
    rw [← hz, Algebra.smul_def, Polynomial.aeval_def, Polynomial.scaleRoots_eval₂_mul] at h
    exact ⟨P, hP, (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hrK)⟩
  obtain ⟨d, hd⟩ := IsIntegrallyClosed.isIntegral_iff.mp (IsIntegral.tower_top (A := B) hzInt)
  have hd' : r • d = b := by
    apply IsFractionRing.injective B K
    change (IsScalarTower.toAlgHom R B K) (r • d) = _
    rw [map_smul, show (IsScalarTower.toAlgHom R B K) d = z from hd, hz]
  refine ⟨d, (hRegular r hr) ?_⟩
  change r • φ d = r • c
  rw [← map_smul, hd', hb]

end Normality

set_option maxHeartbeats 1300000 in
/-- A finite normal domain is étale if its map to the reduction of a
finite étale algebra is locally surjective along a regular hypersurface.
The successive lifts supply an algebra map, and integral closedness
recovers the algebra from its generic image. -/
theorem finiteEtale_of_regularHypersurface_lift
    {R B C : Type u} [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [CommRing B] [IsDomain B] [IsIntegrallyClosed B] [Algebra R B] [Module.Finite R B]
    [CommRing C] [Nontrivial C] [Algebra R C] [Module.Finite R C] [Algebra.Etale R C]
    {a x y : R} (ha : RingTheory.Sequence.IsRegular R [a, x, y]) (ham : a ∈ IsLocalRing.maximalIdeal R)
    [Algebra.FormallyEtale R (Localization.Away (algebraMap R B x))]
    [Algebra.FormallyEtale R (Localization.Away (algebraMap R B y))]
    [Algebra.FormallyUnramified R (Localization.Away (algebraMap R B (x * y)))]
    (p : Ideal R) [p.IsPrime] (hap : a ∈ p)
    (f₀ : B →ₐ[R] C ⧸ Ideal.span {algebraMap R C a})
    (hLocal : ∀ c : C ⧸ Ideal.span {algebraMap R C a}, ∃ t ∉ p, ∃ b : B, t • c = f₀ b) :
    Algebra.Etale R B := by
  let I := Ideal.span {algebraMap R C a}
  let q := Ideal.Quotient.mkₐ R I
  letI : Module.Flat R C := etale_flat_of_isNoetherianRing
  letI : Algebra.IsIntegral R B := Algebra.IsIntegral.of_finite R B
  letI : Algebra.IsIntegral R C := Algebra.IsIntegral.of_finite R C
  obtain ⟨f, hf⟩ := exists_algHom_lift_of_regularTriple_completeLocal ha ham f₀
  have hRegular (t : R) (ht : t ≠ 0) : IsSMulRegular C t := by
    have h : IsSMulRegular R t := by intro b c h; exact mul_left_cancel₀ ht h
    exact ((TensorProduct.lid R C).isSMulRegular_congr t).mp (h.rTensor C)
  have hBase : Function.Injective (algebraMap R C) := by
    intro r s hs
    by_contra hn
    have hz : (r - s) • (1 : C) = (r - s) • (0 : C) := by rw [smul_zero, Algebra.smul_def, mul_one, map_sub, hs, sub_self]
    exact one_ne_zero (hRegular (r - s) (sub_ne_zero.mpr hn) hz)
  have hInject : Function.Injective (algebraMap R B) := fun r s h => hBase (by
    simpa only [f.commutes] using congrArg f h)
  have hF : Function.Injective f := by
    apply (RingHom.injective_iff_ker_eq_bot f.toRingHom).mpr
    apply Ideal.eq_bot_of_comap_eq_bot (R := R)
    have hKer : (RingHom.ker f.toRingHom).comap (algebraMap R B) = RingHom.ker (algebraMap R C) := by
      ext r
      change f (algebraMap R B r) = 0 ↔ algebraMap R C r = 0
      rw [f.commutes]
    rw [hKer, (RingHom.injective_iff_ker_eq_bot _).mp hBase]
  have hMod (c : C) : ∃ t ∉ p, ∃ b : B, t • c - f b ∈ a • (⊤ : Submodule R C) := by
    obtain ⟨t, ht, b, hb⟩ := hLocal (q c)
    refine ⟨t, ht, b, ?_⟩
    have hq : q (t • c - f b) = 0 := by
      rw [map_sub, map_smul, hb, show q (f b) = f₀ b from AlgHom.congr_fun hf b, sub_self]
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hq)
    refine ⟨d, Submodule.mem_top, ?_⟩
    change a • d = t • c - f b
    rw [Algebra.smul_def, hd]
  have hSurj : Function.Surjective f := normal_algHom_surjective_of_generic f hF hInject hRegular fun c => by
    obtain ⟨t, ht, b, hb⟩ := exists_smul_eq_of_surj_mod_atPrime p hap f.toLinearMap hMod c
    exact ⟨t, fun hz => ht (hz.symm ▸ p.zero_mem), b, hb⟩
  let e := AlgEquiv.ofBijective f ⟨hF, hSurj⟩
  exact Algebra.Etale.of_equiv (R := R) (A := C) e.symm

set_option maxHeartbeats 1300000 in
/-- The hypersurface criterion constructs the finite étale target from
a monogenic model of the reduction with invertible derivative. -/
theorem finiteEtale_of_regularHypersurface_monogenic
    {R B : Type u} [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [CommRing B] [IsDomain B] [IsIntegrallyClosed B] [Algebra R B] [Module.Finite R B]
    {a x y : R} (ha : RingTheory.Sequence.IsRegular R [a, x, y]) (ham : a ∈ IsLocalRing.maximalIdeal R)
    [Algebra.FormallyEtale R (Localization.Away (algebraMap R B x))]
    [Algebra.FormallyEtale R (Localization.Away (algebraMap R B y))]
    [Algebra.FormallyUnramified R (Localization.Away (algebraMap R B (x * y)))]
    (p : Ideal R) [p.IsPrime] (hap : a ∈ p)
    (g : (R ⧸ Ideal.span {a})[X]) (hg : g.Monic) [Nontrivial (AdjoinRoot g)]
    (hDerivative : IsUnit (Polynomial.aeval (AdjoinRoot.root g) g.derivative))
    (f₀ : B →ₐ[R] AdjoinRoot g)
    (hLocal : ∀ c : AdjoinRoot g, ∃ t ∉ p, ∃ b : B, t • c = f₀ b) : Algebra.Etale R B := by
  let I := Ideal.span ({a} : Set R)
  obtain ⟨P, hP, hMap, hEtale⟩ := exists_etale_adjoinRoot_lift_of_unit_derivative I
    ((Ideal.span_singleton_le_iff_mem _).mpr ham) g hg hDerivative
  let C := AdjoinRoot P
  letI : Algebra.Etale R C := hEtale
  letI : Module.Finite R C := hP.finite_quotient
  let J := Ideal.span {algebraMap R C a}
  have hJ : I.map (AdjoinRoot.of P) = J := by
    rw [Ideal.map_span, Set.image_singleton]
    rfl
  have hEquiv : Nonempty ((C ⧸ J) ≃ₐ[R] AdjoinRoot (P.map (Ideal.Quotient.mk I))) :=
    ⟨(Ideal.quotientEquivAlgOfEq R hJ.symm).trans (AdjoinRoot.quotEquivQuotMap P I)⟩
  rw [hMap] at hEquiv
  obtain ⟨e⟩ := hEquiv
  have hSurj : Function.Surjective (fun c : C => e (Ideal.Quotient.mk J c)) :=
    e.surjective.comp Ideal.Quotient.mk_surjective
  letI : Nontrivial C := hSurj.nontrivial
  apply finiteEtale_of_regularHypersurface_lift ha ham p hap (e.symm.toAlgHom.comp f₀)
  intro c
  obtain ⟨t, ht, b, hb⟩ := hLocal (e c)
  refine ⟨t, ht, b, e.injective ?_⟩
  rw [map_smul]
  change t • e c = e (e.symm (f₀ b))
  rw [e.apply_symm_apply, hb]

set_option maxHeartbeats 1500000 in
/-- The complete-local hypersurface step applies once the generic fiber
of the reduction has a finite étale model over the normal hypersurface. -/
theorem finiteEtale_of_regularHypersurface_genericModel
    {R B B₀ C₀ : Type} [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [CommRing B] [IsDomain B] [IsIntegrallyClosed B] [Algebra R B] [Module.Finite R B]
    {a x y : R} (ha : RingTheory.Sequence.IsRegular R [a, x, y]) (ham : a ∈ IsLocalRing.maximalIdeal R)
    [Algebra.FormallyEtale R (Localization.Away (algebraMap R B x))]
    [Algebra.FormallyEtale R (Localization.Away (algebraMap R B y))]
    [Algebra.FormallyUnramified R (Localization.Away (algebraMap R B (x * y)))]
    [IsDomain (R ⧸ Ideal.span {a})] [IsLocalRing (R ⧸ Ideal.span {a})]
    [IsIntegrallyClosed (R ⧸ Ideal.span {a})] [Infinite (IsLocalRing.ResidueField (R ⧸ Ideal.span {a}))]
    [CommRing B₀] [CommRing C₀] [Nontrivial C₀] [Algebra R B₀] [Algebra R C₀]
    [Algebra (R ⧸ Ideal.span {a}) B₀] [Algebra (R ⧸ Ideal.span {a}) C₀]
    [IsScalarTower R (R ⧸ Ideal.span {a}) B₀] [IsScalarTower R (R ⧸ Ideal.span {a}) C₀]
    [Module.Finite (R ⧸ Ideal.span {a}) B₀] [Module.Finite (R ⧸ Ideal.span {a}) C₀]
    [Algebra.Etale (R ⧸ Ideal.span {a}) C₀]
    (q : B →ₐ[R] B₀) (hq : Function.Surjective q)
    (e : let A := R ⧸ Ideal.span ({a} : Set R); (FractionRing A ⊗[A] B₀) ≃ₐ[FractionRing A] (FractionRing A ⊗[A] C₀)) :
    Algebra.Etale R B := by
  let I := Ideal.span ({a} : Set R)
  let A := R ⧸ I
  letI : I.IsPrime := (Ideal.Quotient.isDomain_iff_prime I).mp inferInstance
  obtain ⟨f, hf⟩ := exists_algHom_of_finiteEtale_genericModel (R := A) e
  obtain ⟨C, _, _, hFinite, hEtale, ⟨j⟩⟩ := exists_finiteEtale_lift_over_local_quotient I
    ((Ideal.span_singleton_le_iff_mem _).mpr ham) (C₀ := C₀)
  letI : Module.Finite R C := hFinite
  letI : Algebra.Etale R C := hEtale
  let J := Ideal.span {algebraMap R C a}
  have hJ : I.map (algebraMap R C) = J := by rw [Ideal.map_span, Set.image_singleton]
  let v : (C ⧸ J) ≃ₐ[R] C₀ := (Ideal.quotientEquivAlgOfEq R hJ.symm).trans j
  have hv : Function.Surjective (fun c : C => v (Ideal.Quotient.mk J c)) :=
    v.surjective.comp Ideal.Quotient.mk_surjective
  letI : Nontrivial C := hv.nontrivial
  let f₀ := v.symm.toAlgHom.comp ((f.restrictScalars R).comp q)
  apply finiteEtale_of_regularHypersurface_lift ha ham I (Ideal.mem_span_singleton_self a) f₀
  intro c
  obtain ⟨t, ht, b₀, hb⟩ := hf (v c)
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective t
  obtain ⟨b, hb₀⟩ := hq b₀
  refine ⟨r, fun h => ht (hr ▸ Ideal.Quotient.eq_zero_iff_mem.mpr h), b, v.injective ?_⟩
  rw [map_smul]
  change r • v c = v (v.symm (f (q b)))
  rw [v.apply_symm_apply, hb₀, ← algebraMap_smul A r, show algebraMap R A r = t from hr]
  exact hb

open scoped nonZeroDivisors

set_option maxHeartbeats 2300000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- If the finite algebra is étale at each height-one localization of
the base, the normalizations of its generic field components are unramified
at height one. Each localized normalization is a quotient of the étale
model, using the coordinate projection on their common generic fiber. -/
theorem normalization_component_unramifiedAt_of_etale_heightOne
    {A B ι : Type} [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
    [CommRing B] [Algebra A B] [Module.Finite A B]
    (L : ι → Type) [∀ i, Field (L i)] [∀ i, Algebra (FractionRing A) (L i)]
    [∀ i, FiniteDimensional (FractionRing A) (L i)] [∀ i, Algebra.IsSeparable (FractionRing A) (L i)]
    [∀ i, Algebra A (L i)] [∀ i, IsScalarTower A (FractionRing A) (L i)]
    (e : FractionRing A ⊗[A] B ≃ₐ[FractionRing A] (∀ i, L i))
    (hLocal : ∀ (p : Ideal A) [p.IsPrime], p.height = 1 →
      Algebra.Etale (Localization.AtPrime p) (Localization.AtPrime p ⊗[A] B))
    (i : ι) (q : Ideal (integralClosure A (L i))) [q.IsPrime] (hq : q.height = 1) :
    Algebra.IsUnramifiedAt A q := by
  classical
  let F := FractionRing A
  let D := integralClosure A (L i)
  let p := q.under A
  letI : p.IsPrime := Ideal.IsPrime.comap _
  have hp : p.height = 1 := (normalization_height_eq (K := F) q).symm.trans hq
  let R := Localization.AtPrime p
  let S := R ⊗[A] B
  letI : IsNoetherianRing R := IsLocalization.isNoetherianRing p.primeCompl R inferInstance
  letI : IsIntegrallyClosed R := isIntegrallyClosed_of_isLocalization R p.primeCompl p.primeCompl_le_nonZeroDivisors
  letI : Algebra R F := inferInstanceAs (Algebra (Localization.AtPrime p) (FractionRing A))
  letI : IsFractionRing R F := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization p.primeCompl R F
  letI (j : ι) : Algebra R (L j) := ((algebraMap F (L j)).comp (algebraMap R F)).toAlgebra
  letI (j : ι) : IsScalarTower R F (L j) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI (j : ι) : IsScalarTower A R (L j) := IsScalarTower.of_algebraMap_eq fun a => by
    change algebraMap A (L j) a = algebraMap F (L j) (algebraMap R F (algebraMap A R a))
    rw [← IsScalarTower.algebraMap_apply A R F, IsScalarTower.algebraMap_apply A F (L j)]
  letI : Algebra.Etale R S := hLocal p hp
  let T := F ⊗[R] S
  letI : Algebra S T := Algebra.TensorProduct.rightAlgebra
  have hClosure : IsIntegralClosure S R T := finiteEtale_isIntegralClosure_of_localization (R := R) (S := S)
    (T := F) R⁰ le_rfl
  let u : T ≃ₐ[R] (∀ j, L j) := ((Algebra.TensorProduct.cancelBaseChange A R F F B).trans e).restrictScalars R
  let z : S →ₐ[R] T := Algebra.TensorProduct.includeRight
  let g : S →ₐ[R] L i := (Pi.evalAlgHom R L i).comp (u.toAlgHom.comp z)
  let f : S →ₐ[R] integralClosure R (L i) := g.codRestrict _ fun s =>
    (Algebra.IsIntegral.isIntegral (R := R) s).map g
  have hf : Function.Surjective f := by
    intro d
    let w : ∀ j, L j := Pi.single i (d : L i)
    obtain ⟨P, hP, hRoot⟩ := d.property
    have hw : IsIntegral R w := by
      refine ⟨Polynomial.X * P, Polynomial.monic_X.mul hP, ?_⟩
      rw [← Polynomial.aeval_def]
      funext j
      rw [Polynomial.aeval_pi_apply₂, map_mul, Polynomial.aeval_X]
      by_cases hj : j = i
      · subst j
        rw [show w i = (d : L i) from Pi.single_eq_same _ _, Polynomial.aeval_def, hRoot, mul_zero]
        rfl
      · have hZero : w j = 0 := by simp [w, Pi.single_apply, hj, Ne.symm hj]
        rw [hZero, zero_mul]
        rfl
    have hIntegral : IsIntegral R (u.symm w) := hw.map (u.symm.toAlgHom : (∀ j, L j) →ₐ[R] T)
    obtain ⟨s, hs⟩ := hClosure.isIntegral_iff.mp hIntegral
    refine ⟨s, Subtype.ext ?_⟩
    have h : u (z s) = w := (congrArg u hs).trans (u.apply_symm_apply w)
    exact (congrFun h i).trans (Pi.single_eq_same _ _)
  letI : Algebra.FormallyUnramified R (integralClosure R (L i)) :=
    Algebra.FormallyUnramified.of_surjective f hf
  letI : Module.Finite A D := IsIntegralClosure.finite A F (L i) D
  let v : R ⊗[A] D ≃ₐ[R] integralClosure R (L i) := localizedNormalizationEquiv p.primeCompl
  letI : Algebra.FormallyUnramified R (R ⊗[A] D) := Algebra.FormallyUnramified.of_equiv v.symm
  letI : Algebra D (R ⊗[A] D) := Algebra.TensorProduct.rightAlgebra
  letI : IsScalarTower A D (R ⊗[A] D) := Algebra.TensorProduct.right_isScalarTower
  letI : IsLocalization (Algebra.algebraMapSubmonoid D p.primeCompl) (R ⊗[A] D) := baseChange_isLocalization p.primeCompl
  apply isUnramifiedAt_of_formallyUnramified_localizationChart (R := R) (B := R ⊗[A] D) p.primeCompl q
  rintro _ ⟨t, ht, rfl⟩
  exact ht

set_option maxHeartbeats 1500000 in
/-- Purity on the hypersurface supplies a finite étale model from the
normalizations of the field components of the generic fiber. -/
theorem exists_finiteEtale_genericModel_of_unramified_components
    {A B ι : Type} [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
    [CommRing B] [Algebra A B] [Fintype ι] [Nonempty ι]
    (hPurity : HeightOnePurityForFiniteNormalDomains A)
    (L : ι → Type) [∀ i, Field (L i)] [∀ i, Algebra (FractionRing A) (L i)]
    [∀ i, FiniteDimensional (FractionRing A) (L i)] [∀ i, Algebra.IsSeparable (FractionRing A) (L i)]
    [∀ i, Algebra A (L i)] [∀ i, IsScalarTower A (FractionRing A) (L i)]
    (e : FractionRing A ⊗[A] B ≃ₐ[FractionRing A] (∀ i, L i))
    (hOne : ∀ i (Q : PrimeSpectrum (integralClosure A (L i))),
      Q.asIdeal.height = 1 → Algebra.IsUnramifiedAt A Q.asIdeal) :
    ∃ (C : Type) (_ : CommRing C) (_ : Algebra A C), Nontrivial C ∧ Module.Finite A C ∧ Algebra.Etale A C ∧
      Nonempty ((FractionRing A ⊗[A] B) ≃ₐ[FractionRing A] (FractionRing A ⊗[A] C)) := by
  classical
  let F := FractionRing A
  let D (i : ι) : Type := integralClosure A (L i)
  letI (i : ι) : Module.Finite A (D i) := IsIntegralClosure.finite A F (L i) (D i)
  letI (i : ι) : Algebra.Etale A (D i) :=
    (normalization_etale_iff_heightOne_of_heightOnePurity (L := L i) hPurity).mpr (hOne i)
  let eFactor (i : ι) : (F ⊗[A] D i) ≃ₐ[F] L i := by
    letI : IsLocalization (Algebra.algebraMapSubmonoid (D i) A⁰) (L i) :=
      IsIntegralClosure.isLocalization A F (L i) (D i)
    letI : Algebra.IsPushout A F (D i) (L i) := (Algebra.isPushout_of_isLocalization A⁰ F (D i) (L i)).symm
    exact Algebra.IsPushout.equiv A F (D i) (L i)
  let C := ∀ i, D i
  have hNontrivial : Nontrivial C := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact ⟨⟨0, 1, fun h => zero_ne_one (congrFun h i)⟩⟩
  letI : Algebra.FormallyEtale A (∀ i, D i) := (Algebra.FormallyEtale.pi_iff (R := A) D).mpr fun _ => inferInstance
  letI : Algebra.Etale A C := ⟨inferInstance, Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
  let eC := (Algebra.TensorProduct.piRight A F F D).trans (AlgEquiv.piCongrRight eFactor)
  exact ⟨C, inferInstance, inferInstance, hNontrivial, inferInstance, inferInstance, ⟨e.trans eC.symm⟩⟩

set_option maxHeartbeats 1500000 in
/-- Purity on a normal base extends a nonzero étale generic fiber to a
finite étale model when the original algebra is étale at height one. -/
theorem exists_finiteEtale_genericModel_of_etale_heightOne
    {A B : Type} [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
    [CommRing B] [Algebra A B] [Module.Finite A B] [Nontrivial (FractionRing A ⊗[A] B)]
    [Algebra.Etale (FractionRing A) (FractionRing A ⊗[A] B)]
    (hPurity : HeightOnePurityForFiniteNormalDomains A)
    (hLocal : ∀ (p : Ideal A) [p.IsPrime], p.height = 1 →
      Algebra.Etale (Localization.AtPrime p) (Localization.AtPrime p ⊗[A] B)) :
    ∃ (C : Type) (_ : CommRing C) (_ : Algebra A C), Nontrivial C ∧ Module.Finite A C ∧ Algebra.Etale A C ∧
      Nonempty ((FractionRing A ⊗[A] B) ≃ₐ[FractionRing A] (FractionRing A ⊗[A] C)) := by
  classical
  let F := FractionRing A
  let T := F ⊗[A] B
  obtain ⟨ι, _, L, _, _, e, hFactors⟩ := (Algebra.Etale.iff_exists_algEquiv_prod F T).mp inferInstance
  letI : Fintype ι := Fintype.ofFinite ι
  letI : Nontrivial (∀ i, L i) := e.injective.nontrivial
  letI : Nonempty ι := by
    by_cases hn : Nonempty ι
    · exact hn
    letI : IsEmpty ι := not_nonempty_iff.mp hn
    exact False.elim (zero_ne_one (Subsingleton.elim (0 : ∀ i, L i) 1))
  letI (i : ι) : FiniteDimensional F (L i) := (hFactors i).1
  letI (i : ι) : Algebra.IsSeparable F (L i) := (hFactors i).2
  letI (i : ι) : Algebra A (L i) := ((algebraMap F (L i)).comp (algebraMap A F)).toAlgebra
  letI (i : ι) : IsScalarTower A F (L i) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact exists_finiteEtale_genericModel_of_unramified_components hPurity L e fun i Q hQ =>
    normalization_component_unramifiedAt_of_etale_heightOne L e hLocal i Q.asIdeal hQ

private theorem etale_baseChange_atPrime_comap
    {R A B T : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing T]
    [Algebra R A] [Algebra R B] [Algebra A T] [Algebra R T] [IsScalarTower R A T]
    (p : Ideal A) [p.IsPrime] [IsLocalization p.primeCompl T]
    (h : let P := p.comap (algebraMap R A); letI : P.IsPrime := Ideal.IsPrime.comap _;
      Algebra.Etale (Localization.AtPrime P) (Localization.AtPrime P ⊗[R] B)) : Algebra.Etale T (T ⊗[R] B) := by
  let P := p.comap (algebraMap R A)
  letI : P.IsPrime := Ideal.IsPrime.comap _
  let Rₚ := Localization.AtPrime P
  have hUnits (s : P.primeCompl) : IsUnit (algebraMap R T s) := by
    rw [IsScalarTower.algebraMap_apply R A T]
    exact IsLocalization.map_units T (⟨algebraMap R A s, s.property⟩ : p.primeCompl)
  let f : Rₚ →+* T := IsLocalization.lift hUnits
  letI : Algebra Rₚ T := f.toAlgebra
  letI : IsScalarTower R Rₚ T := IsScalarTower.of_algebraMap_eq fun r =>
    (IsLocalization.lift_eq hUnits r).symm
  letI : Algebra.Etale Rₚ (Rₚ ⊗[R] B) := h
  let e : (T ⊗[Rₚ] (Rₚ ⊗[R] B)) ≃ₐ[T] (T ⊗[R] B) := Algebra.TensorProduct.cancelBaseChange R Rₚ T T B
  exact Algebra.Etale.of_equiv (A := T ⊗[Rₚ] (Rₚ ⊗[R] B)) e

private theorem nontrivial_genericFiber_quotient
    {R B : Type} [CommRing R] [CommRing B] [IsDomain B] [Algebra R B] [Module.Finite R B]
    (I : Ideal R) [I.IsPrime] (hInject : Function.Injective (algebraMap R B)) :
    Nontrivial (FractionRing (R ⧸ I) ⊗[R ⧸ I] ((R ⧸ I) ⊗[R] B)) := by
  let A := R ⧸ I
  let F := FractionRing A
  letI : Algebra.IsIntegral R B := Algebra.IsIntegral.of_finite R B
  have hKer : RingHom.ker (algebraMap R B) ≤ I := by
    rw [(RingHom.injective_iff_ker_eq_bot (algebraMap R B)).mp hInject]
    exact bot_le
  obtain ⟨Q, hQ, hOver⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain I hKer
  letI : Q.IsPrime := hQ
  let E := Q.ResidueField
  let f : F →ₐ[R] E :=
    (Ideal.ResidueField.mapₐ I Q hOver.symm).comp
      ((IsLocalization.algEquiv A⁰ F I.ResidueField).restrictScalars R).toAlgHom
  let g : (F ⊗[R] B) →ₐ[R] E :=
    Algebra.TensorProduct.lift f (IsScalarTower.toAlgHom R B E) fun _ _ => Commute.all _ _
  exact (g.toRingHom.comp (Algebra.TensorProduct.cancelBaseChange R A F F B).toRingHom).domain_nontrivial

set_option maxHeartbeats 2300000 in
set_option synthInstance.maxHeartbeats 160000 in
/-- The hypersurface induction over a complete local ring reduces
étaleness on the punctured spectrum to purity on the normal hypersurface. -/
theorem finiteEtale_of_puncturedSpectrum_regularHypersurface
    {R B : Type} [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [CommRing B] [IsDomain B] [IsIntegrallyClosed B] [Algebra R B] [Module.Finite R B]
    {a x y : R} (ha : RingTheory.Sequence.IsRegular R [a, x, y]) (ham : a ∈ IsLocalRing.maximalIdeal R)
    [IsDomain (R ⧸ Ideal.span {a})] [IsLocalRing (R ⧸ Ideal.span {a})]
    [IsIntegrallyClosed (R ⧸ Ideal.span {a})] [Infinite (IsLocalRing.ResidueField (R ⧸ Ideal.span {a}))]
    (hDim : 1 < (IsLocalRing.maximalIdeal (R ⧸ Ideal.span {a})).height)
    (hInject : Function.Injective (algebraMap R B))
    (hPurity : HeightOnePurityForFiniteNormalDomains (R ⧸ Ideal.span {a}))
    (hPunctured : ∀ (P : Ideal R) [P.IsPrime], P ≠ IsLocalRing.maximalIdeal R →
      Algebra.Etale (Localization.AtPrime P) (Localization.AtPrime P ⊗[R] B)) :
    Algebra.Etale R B := by
  let I := Ideal.span ({a} : Set R)
  let A := R ⧸ I
  let B₀ := A ⊗[R] B
  let F := FractionRing A
  letI : I.IsPrime := (Ideal.Quotient.isDomain_iff_prime I).mp (inferInstance : IsDomain A)
  letI : Nontrivial (F ⊗[A] B₀) := nontrivial_genericFiber_quotient I hInject
  letI : Algebra.FinitePresentation R B := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have hProper : Ideal.ofList [a, x, y] ≠ (⊤ : Ideal R) := by
    intro hTop
    apply ha.top_ne_smul
    rw [hTop]
    simp
  have hx : x ∈ IsLocalRing.maximalIdeal R := IsLocalRing.le_maximalIdeal hProper (Ideal.subset_span (by simp))
  have hy : y ∈ IsLocalRing.maximalIdeal R := IsLocalRing.le_maximalIdeal hProper (Ideal.subset_span (by simp))
  letI : Algebra.FormallyEtale R (Localization.Away (algebraMap R B x)) := formallyEtale_away_of_puncturedSpectrum hx hPunctured
  letI : Algebra.FormallyEtale R (Localization.Away (algebraMap R B y)) := formallyEtale_away_of_puncturedSpectrum hy hPunctured
  letI : Algebra.FormallyEtale R (Localization.Away (algebraMap R B (x * y))) :=
    formallyEtale_away_of_puncturedSpectrum ((IsLocalRing.maximalIdeal R).mul_mem_left x hy) hPunctured
  have hBase (p : Ideal A) [p.IsPrime] (hp : p.height ≤ 1) : p.comap (algebraMap R A) ≠ IsLocalRing.maximalIdeal R := by
    intro h
    letI : Algebra.IsIntegral R A := Algebra.IsIntegral.of_finite R A
    have hMaximal : (p.comap (algebraMap R A)).IsMaximal := by rw [h]; infer_instance
    have hMax : p.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_comap p hMaximal
    exact (not_le_of_gt hDim) (IsLocalRing.eq_maximalIdeal hMax ▸ hp)
  have hEtale (p : Ideal A) [p.IsPrime] (hp : p.height ≤ 1)
      (T : Type) [CommRing T] [Algebra A T] [Algebra R T] [IsScalarTower R A T]
      [IsLocalization p.primeCompl T] : Algebra.Etale T (T ⊗[A] B₀) := by
    letI : Algebra.Etale T (T ⊗[R] B) := etale_baseChange_atPrime_comap p
      (hPunctured (p.comap (algebraMap R A)) (hBase p hp))
    let e : (T ⊗[A] B₀) ≃ₐ[T] (T ⊗[R] B) := Algebra.TensorProduct.cancelBaseChange R A T T B
    exact Algebra.Etale.of_equiv (A := T ⊗[R] B) e.symm
  letI : (⊥ : Ideal A).IsPrime := Ideal.bot_prime
  have hBot : (⊥ : Ideal A).height ≤ 1 := by
    rw [Ideal.height_eq_primeHeight, Ideal.primeHeight]
    change Order.height (⊥ : PrimeSpectrum A) ≤ 1
    simp
  have hM : (⊥ : Ideal A).primeCompl = A⁰ := by
    ext t
    change t ∉ (⊥ : Ideal A) ↔ t ∈ A⁰
    rw [Ideal.mem_bot, mem_nonZeroDivisors_iff_ne_zero]
  letI : IsLocalization (⊥ : Ideal A).primeCompl F := hM.symm ▸ (inferInstance : IsLocalization A⁰ F)
  letI : Algebra.Etale F (F ⊗[A] B₀) := hEtale ⊥ hBot F
  obtain ⟨C₀, _, _, hNontrivial, hFinite, hEtale₀, ⟨e⟩⟩ :=
    exists_finiteEtale_genericModel_of_etale_heightOne (B := B₀) hPurity
      (fun p _ hp => hEtale p hp.le (Localization.AtPrime p))
  letI : Nontrivial C₀ := hNontrivial
  letI : Module.Finite A C₀ := hFinite
  letI : Algebra.Etale A C₀ := hEtale₀
  letI : Algebra R C₀ := ((algebraMap A C₀).comp (algebraMap R A)).toAlgebra
  letI : IsScalarTower R A C₀ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact finiteEtale_of_regularHypersurface_genericModel ha ham
    (Algebra.TensorProduct.includeRight : B →ₐ[R] B₀)
    (TensorProduct.mk_surjective R B A Ideal.Quotient.mk_surjective) e

end EValuesFactorization
