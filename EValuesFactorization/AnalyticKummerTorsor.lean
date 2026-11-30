import EValuesFactorization.InvertibleIdeal
import WideE.TorsorWeightDescent
import Mathlib.RingTheory.AdjoinRoot

/-! Character units and cyclic torsors over factorial bases, including the
fixed-radius Tate–Laurent logarithmic algebra. -/

noncomputable section

open scoped TensorProduct nonZeroDivisors
open TensorProduct

namespace EValuesFactorization

open StrictEUnit WideE

attribute [-instance] TensorProduct.leftModule
attribute [local instance 2000] Algebra.toModule

section Pairing

variable {B S : Type*} [CommRing B] [IsDomain B] [CommRing S] [Algebra B S]

private theorem flat_scalar_mul_injective [Module.Flat B S] {a : B} (ha : a ≠ 0) :
    Function.Injective (fun x : S => algebraMap B S a * x) := by
  let f : B →ₗ[B] B := LinearMap.mulRight B a
  have hf : Function.Injective f := fun _ _ h => mul_right_cancel₀ ha h
  have ht := Module.Flat.lTensor_preserves_injective_linearMap (M := S) f hf
  intro x y hxy
  have h : (f.lTensor S) (x ⊗ₜ[B] (1 : B)) = (f.lTensor S) (y ⊗ₜ[B] (1 : B)) := by
    apply (TensorProduct.rid B S).injective
    simpa only [LinearMap.lTensor_tmul, f, LinearMap.mulRight_apply, one_mul,
      TensorProduct.rid_tmul, Algebra.smul_def] using hxy
  simpa only [TensorProduct.rid_tmul, one_smul] using congrArg (TensorProduct.rid B S) (ht h)

private theorem ufd_unit_of_pairing [Module.Flat B S] [UniqueFactorizationMonoid B]
    (hinj : Function.Injective (algebraMap B S)) (M N : Submodule B S)
    (μ : M ⊗[B] N →ₗ[B] B) (hμ : Function.Surjective μ)
    (hprod : ∀ (x : M) (y : N), algebraMap B S (μ (x ⊗ₜ[B] y)) = (x : S) * (y : S)) :
    ∃ u : Sˣ, (u : S) ∈ M := by
  obtain ⟨x, y, hxy⟩ := exists_nonzero_pure_pairing M N μ hμ
  let f : M →ₗ[B] B := μ.comp ((TensorProduct.mk B M N).flip y)
  let g : N →ₗ[B] B := μ.comp (TensorProduct.mk B M N x)
  let a := μ (x ⊗ₜ[B] y)
  let I : Ideal B := LinearMap.range f
  let J : Ideal B := LinearMap.range g
  have hf : Function.Injective f := by
    intro v w he
    have h := congrArg (algebraMap B S) he
    change algebraMap B S (μ (v ⊗ₜ[B] y)) = algebraMap B S (μ (w ⊗ₜ[B] y)) at h
    rw [hprod, hprod] at h
    apply Subtype.ext
    apply flat_scalar_mul_injective (S := S) hxy
    rw [hprod]
    calc
      (x : S) * (y : S) * v = (x : S) * ((v : S) * y) := by ac_rfl
      _ = (x : S) * ((w : S) * y) := congrArg ((x : S) * ·) h
      _ = (x : S) * (y : S) * w := by ac_rfl
  have hIJ : I * J = Ideal.span {a} := pairing_range_ideals_mul hinj M N μ hμ hprod x y
  have hI := ideal_isPrincipal_of_fractional_isUnit I
    (integral_ideal_isUnit_of_product_principal I J a hxy hIJ)
  obtain ⟨b, hb⟩ := hI.principal
  have hbI : b ∈ I := hb.symm ▸ Submodule.mem_span_singleton_self b
  obtain ⟨v, hv⟩ := hbI
  have hgen (z : M) : ∃ c : B, z = c • v := by
    have hz : f z ∈ I := LinearMap.mem_range_self f z
    rw [hb] at hz
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hz
    refine ⟨c, hf ?_⟩
    rw [map_smul, hv, hc]
  obtain ⟨w, hw⟩ := pairing_attains_at_generator μ v hgen hμ 1
  have hmul : (v : S) * (w : S) = 1 := by rw [← hprod, hw, map_one]
  exact ⟨⟨v, w, hmul, (mul_comm _ _).trans hmul⟩, v.property⟩

end Pairing

section Torsor

variable {k B S H : Type*} [CommRing k] [CommRing B] [CommRing S] [CommRing H]
  [Algebra k B] [Algebra k S] [Algebra B S] [IsScalarTower k B S] [HopfAlgebra k H]

private theorem canonical_grouplike_unit [IsDomain B] [UniqueFactorizationMonoid B]
    {J : Type*} [CommRing J] [Bialgebra B J] [Module.FaithfullyFlat B S]
    (ρ : S →ₐ[B] S ⊗[B] J) (hcan : Function.Bijective (torsorCanonical ρ))
    (hcoassoc : ∀ s : S, Algebra.TensorProduct.assoc B S J J
      (Algebra.TensorProduct.map ρ (AlgHom.id B J) (ρ s)) =
      weightBaseChangeAlgHom S (Bialgebra.comulAlgHom B J) (ρ s))
    (χ : Jˣ) (hχ : Coalgebra.comul (R := B) (χ : J) = (χ : J) ⊗ₜ[B] (χ : J)) :
    ∃ u : Sˣ, ρ (u : S) = (u : S) ⊗ₜ[B] (χ : J) := by
  let ι : S →ₐ[B] S ⊗[B] J := Algebra.TensorProduct.includeLeft
  let ψ := extendedUnit (k := B) S χ
  let e := torsorCanonicalEquiv ρ hcan
  let E := torsorTargetChart e
  have heρ := torsorCanonicalEquiv_coaction ρ hcan hcoassoc
  have heι := torsorTargetChart_includeLeft e
  have hinjS := chart_base_injective e (extended_regular_base_injective (H := J) S)
  have hfixedS := chart_invariants_are_scalars e E _ _ _ _ heρ heι
    (extended_regular_invariants_are_scalars (H := J) S)
  have hinj := scalar_inclusion_injective_descends S ρ ι hinjS
  have hfixed := invariant_image_descends S ρ ι hfixedS
  have hunit : ∃ u : (S ⊗[B] S)ˣ, (u : S ⊗[B] S) ∈
      weightSpace (weightBaseChangeAlgHom S ρ) (weightBaseChangeAlgHom S ι)
        ((1 : S) ⊗ₜ[B] (ψ : S ⊗[B] J)) := by
    apply chart_weighted_unit e E _ _ _ _ heρ heι _ (extendedUnit (k := B) S χ)
    change (extendedUnit (k := B) S χ : S ⊗[B] J) ∈ weightSpace _ _
      (torsorTargetChart e ((1 : S) ⊗ₜ[B] ((1 : S) ⊗ₜ[B] (χ : J))))
    rw [torsorTargetChart_multiplier]
    exact extended_regular_unit_weight S χ hχ
  let ρS := weightBaseChangeAlgHom S ρ
  let ιS := weightBaseChangeAlgHom S ι
  let ψS := extendedUnit (k := B) S ψ
  let ν := scalarWeightPairing ρS ιS ψS hinjS hfixedS
  obtain ⟨u, hu⟩ := hunit
  let x : weightSpace ρS ιS (ψS : S ⊗[B] (S ⊗[B] J)) := ⟨u, hu⟩
  let y : weightSpace ρS ιS (↑ψS⁻¹ : S ⊗[B] (S ⊗[B] J)) :=
    ⟨↑u⁻¹, inverse_unit_opposite_weight ρS ιS ψS u hu⟩
  have hone : ν (x ⊗ₜ[S] y) = 1 := by
    apply hinjS
    rw [scalarWeightPairing_tmul, map_one]
    exact Units.mul_inv u
  have hν : Function.Surjective ν := by
    intro s
    exact ⟨s • (x ⊗ₜ[S] y), by rw [map_smul, hone, smul_eq_mul, mul_one]⟩
  let μ := scalarWeightPairing ρ ι ψ hinj hfixed
  have hμ : Function.Surjective μ := pairing_surjective_of_faithfully_flat S μ
    (scalarWeightPairing_lTensor_surjective_of_extended_pairing S ρ ι ψ hinj hfixed ν
      (scalarWeightPairing_tmul ρS ιS ψS hinjS hfixedS) hν)
  obtain ⟨v, hv⟩ := ufd_unit_of_pairing hinj _ _ μ hμ
    (scalarWeightPairing_tmul ρ ι ψ hinj hfixed)
  refine ⟨v, ?_⟩
  change ρ (v : S) = ((v : S) ⊗ₜ[B] (1 : J)) * ((1 : S) ⊗ₜ[B] (χ : J)) at hv
  simpa only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul] using hv

/-- Over a factorial domain, a grouplike character of an affine torsor is
represented by a unit, including when the torsor algebra has zero divisors. -/
theorem affineTorsor_exists_grouplike_unit_ufd [IsDomain B] [UniqueFactorizationMonoid B]
    (T : AffineHopfTorsor k B S H) (χ : Hˣ)
    (hχ : Coalgebra.comul (R := k) (χ : H) = (χ : H) ⊗ₜ[k] (χ : H)) :
    ∃ u : Sˣ, T.coaction (u : S) = (u : S) ⊗ₜ[k] (χ : H) := by
  letI := T.faithfullyFlat
  letI := baseChangeBialgebra (k := k) (H := H) B
  obtain ⟨u, hu⟩ := canonical_grouplike_unit (scalarTargetCoaction T.coaction)
    (scalarTargetCoaction_canonical_bijective T.coaction T.canonical_bijective)
    (scalarTargetCoaction_coassoc T.coaction T.coassociative)
    (extendedUnit (k := k) B χ) (baseChange_grouplike_unit B χ hχ)
  let e := Algebra.TensorProduct.cancelBaseChange k B B S H
  have h := congrArg e hu
  change e (e.symm (T.coaction (u : S))) = e ((u : S) ⊗ₜ[B] ((1 : B) ⊗ₜ[k] (χ : H))) at h
  rw [AlgEquiv.apply_symm_apply, Algebra.TensorProduct.cancelBaseChange_tmul, one_smul] at h
  exact ⟨u, h⟩

private theorem affineTorsor_exists_unit_power (T : AffineHopfTorsor k B S H) {m : ℕ}
    (χ : Hˣ) (hχ : χ ^ m = 1) (u : Sˣ)
    (hu : T.coaction (u : S) = (u : S) ⊗ₜ[k] (χ : H)) :
    ∃ a : Bˣ, (u : S) ^ m = algebraMap B S (a : B) := by
  have hi : T.coaction (↑u⁻¹ : S) = (↑u⁻¹ : S) ⊗ₜ[k] (↑χ⁻¹ : H) := by
    apply ((u.isUnit.map T.coaction).mul_right_inj).mp
    rw [← map_mul, Units.mul_inv, map_one, hu, Algebra.TensorProduct.tmul_mul_tmul,
      Units.mul_inv, Units.mul_inv, Algebra.TensorProduct.one_def]
  have hχInv : (χ⁻¹) ^ m = 1 := by rw [inv_pow, hχ, inv_one]
  have weightPower (v : Sˣ) (ψ : Hˣ) (hψ : ψ ^ m = 1)
      (hv : T.coaction (v : S) = (v : S) ⊗ₜ[k] (ψ : H)) :
      T.coaction ((v : S) ^ m) = ((v : S) ^ m) ⊗ₜ[k] (1 : H) := by
    have hψ' : (ψ : H) ^ m = 1 := congrArg Units.val hψ
    rw [map_pow, hv, Algebra.TensorProduct.tmul_pow, hψ']
  obtain ⟨a, ha⟩ := T.exists_baseScalar_of_invariant _ (weightPower u χ hχ hu)
  obtain ⟨b, hb⟩ := T.exists_baseScalar_of_invariant _ (weightPower u⁻¹ χ⁻¹ hχInv hi)
  have hab : a * b = 1 := by
    apply T.algebraMap_injective
    rw [map_mul, ha, hb, ← mul_pow, Units.mul_inv, one_pow, map_one]
  exact ⟨⟨a, b, hab, (mul_comm _ _).trans hab⟩, ha.symm⟩

end Torsor

open Polynomial

/-- The polynomial adjoining an m-th root of a base element. -/
def kummerPolynomial {B : Type*} [CommRing B] (m : ℕ) (a : B) : B[X] :=
  X ^ m - C a

@[simp] theorem kummerPolynomial_root_pow {B : Type*} [CommRing B] (m : ℕ) (a : B) :
    AdjoinRoot.root (kummerPolynomial m a) ^ m =
      algebraMap B (AdjoinRoot (kummerPolynomial m a)) a := by
  have h := AdjoinRoot.aeval_algHom_eq_zero (f := kummerPolynomial m a)
    (AlgHom.id B (AdjoinRoot (kummerPolynomial m a)))
  simpa only [kummerPolynomial, AlgHom.id_apply, map_sub, map_pow, aeval_X, aeval_C,
    sub_eq_zero] using h

private def kummerLift {R A : Type*} [CommRing R] [CommRing A] (f : R →+* A)
    {m : ℕ} {a : R} (b : A) (hb : b ^ m = f a) :
    AdjoinRoot (kummerPolynomial m a) →+* A :=
  AdjoinRoot.lift f b (by simp [kummerPolynomial, hb])

private theorem kummerLift_comp_of {R A : Type*} [CommRing R] [CommRing A] (f : R →+* A)
    {m : ℕ} {a : R} (b : A) (hb : b ^ m = f a) :
    (kummerLift f b hb).comp (algebraMap R (AdjoinRoot (kummerPolynomial m a))) = f :=
  AdjoinRoot.lift_comp_of _

section Cyclic

variable {k B S H : Type*} [CommRing k] [CommRing B] [CommRing S] [CommRing H]
  [Algebra k B] [Algebra k S] [Algebra B S] [IsScalarTower k B S] [HopfAlgebra k H]

private theorem algHom_ext_cyclic {A : Type*} [CommRing A] [Algebra k A] {m : ℕ}
    (e : AdjoinRoot (kummerPolynomial m (1 : k)) ≃ₐ[k] H) {f g : H →ₐ[k] A}
    (he : f (e (AdjoinRoot.root (kummerPolynomial m (1 : k)))) =
      g (e (AdjoinRoot.root (kummerPolynomial m (1 : k))))) : f = g := by
  have h : f.comp e.toAlgHom = g.comp e.toAlgHom := AdjoinRoot.algHom_ext he
  ext x
  obtain ⟨y, rfl⟩ := e.surjective x
  exact AlgHom.congr_fun h y

private theorem cyclic_equiv_adjoinRoot (T : AffineHopfTorsor k B S H) {m : ℕ}
    (χ : Hˣ) (eχ : AdjoinRoot (kummerPolynomial m (1 : k)) ≃ₐ[k] H)
    (hχ : eχ (AdjoinRoot.root (kummerPolynomial m (1 : k))) = (χ : H))
    (u : Sˣ) (hu : T.coaction (u : S) = (u : S) ⊗ₜ[k] (χ : H))
    {a : B} (ha : (u : S) ^ m = algebraMap B S a) :
    Nonempty (AdjoinRoot (kummerPolynomial m a) ≃ₐ[B] S) := by
  let P := kummerPolynomial m a
  let A := AdjoinRoot P
  let D := S ⊗[B] A
  let E := S ⊗[k] H
  have huRoot : aeval (u : S) P = 0 := by simp [P, kummerPolynomial, ha]
  let f : A →ₐ[B] S := AdjoinRoot.liftHom P (u : S) huRoot
  let fS : D →ₐ[S] S ⊗[B] S := Algebra.TensorProduct.map (AlgHom.id S S) f
  let F : D →ₐ[S] E := T.chart.symm.toAlgHom.comp fS
  let t : D := (1 : S) ⊗ₜ[B] AdjoinRoot.root P
  let v : Dˣ := Units.map (algebraMap S D).toMonoidHom u
  have ht : t ^ m = (v : D) ^ m := by
    change (Algebra.TensorProduct.includeRight (R := B) (A := S) (B := A) (AdjoinRoot.root P)) ^ m =
        (algebraMap S D (u : S)) ^ m
    rw [← map_pow, ← map_pow, ha]
    change Algebra.TensorProduct.includeRight (R := B) (A := S) (B := A)
        (AdjoinRoot.root (kummerPolynomial m a) ^ m) = algebraMap S D (algebraMap B S a)
    rw [kummerPolynomial_root_pow, AlgHom.commutes, IsScalarTower.algebraMap_apply B S D]
  have hNormalize : ((↑v⁻¹ : D) * t) ^ m = 1 := by
    rw [mul_pow, ht, ← mul_pow, Units.inv_mul, one_pow]
  have hvRoot : aeval ((↑v⁻¹ : D) * t) (kummerPolynomial m (1 : k)) = 0 := by
    simp [kummerPolynomial, hNormalize]
  let g : H →ₐ[k] D := (AdjoinRoot.liftHom (kummerPolynomial m (1 : k)) ((↑v⁻¹ : D) * t)
    hvRoot).comp eχ.symm.toAlgHom
  let G : E →ₐ[S] D := Algebra.TensorProduct.lift (Algebra.ofId S D) g (fun _ _ => Commute.all _ _)
  have hF : F t = (algebraMap S E (u : S)) * ((1 : S) ⊗ₜ[k] (χ : H)) := by
    change T.chart.symm (fS ((1 : S) ⊗ₜ[B] AdjoinRoot.root P)) = _
    rw [show fS ((1 : S) ⊗ₜ[B] AdjoinRoot.root P) = (1 : S) ⊗ₜ[B] (u : S) by
      dsimp only [fS]
      rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
      exact congrArg ((1 : S) ⊗ₜ[B] ·) (AdjoinRoot.liftHom_root P huRoot)]
    rw [T.chart_symm_apply, ← Algebra.TensorProduct.one_def, one_mul, hu]
    change (u : S) ⊗ₜ[k] (χ : H) =
      ((u : S) ⊗ₜ[k] (1 : H)) * ((1 : S) ⊗ₜ[k] (χ : H))
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have hG : G ((1 : S) ⊗ₜ[k] (χ : H)) = (↑v⁻¹ : D) * t := by
    dsimp only [G]
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul, ← hχ]
    change AdjoinRoot.liftHom _ _ hvRoot (eχ.symm (eχ (AdjoinRoot.root
      (kummerPolynomial m (1 : k))))) = _
    rw [AlgEquiv.symm_apply_apply, AdjoinRoot.liftHom_root]
  have hGF : G.comp F = AlgHom.id S D := by
    apply Algebra.TensorProduct.ext
    · exact AlgHom.ext fun s => ((G.comp F).commutes s).trans ((AlgHom.id S D).commutes s).symm
    · apply AdjoinRoot.algHom_ext
      change G (F t) = t
      rw [hF, map_mul, G.commutes, hG]
      change (v : D) * ((↑v⁻¹ : D) * t) = t
      rw [← mul_assoc, Units.mul_inv, one_mul]
  have hFG : F.comp G = AlgHom.id S E := by
    apply Algebra.TensorProduct.ext
    · exact AlgHom.ext fun s => ((F.comp G).commutes s).trans ((AlgHom.id S E).commutes s).symm
    · apply algHom_ext_cyclic eχ
      rw [hχ]
      change F (G ((1 : S) ⊗ₜ[k] (χ : H))) = (1 : S) ⊗ₜ[k] (χ : H)
      rw [hG, map_mul, hF]
      change F (algebraMap S D (↑u⁻¹ : S)) *
          (algebraMap S E (u : S) * ((1 : S) ⊗ₜ[k] (χ : H))) = _
      rw [F.commutes, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
  let e : D ≃ₐ[S] E := AlgEquiv.ofAlgHom F G hFG hGF
  have hBase : Function.Bijective (f.toLinearMap.lTensor S) := by
    change Function.Bijective fS
    constructor
    · intro x y hxy
      exact e.injective (congrArg T.chart.symm hxy)
    · intro y
      obtain ⟨x, hx⟩ := e.surjective (T.chart.symm y)
      exact ⟨x, T.chart.symm.injective hx⟩
  letI := T.faithfullyFlat
  exact ⟨AlgEquiv.ofBijective f
    ⟨(Module.FaithfullyFlat.lTensor_injective_iff_injective B S f.toLinearMap).mp hBase.1,
      (Module.FaithfullyFlat.lTensor_surjective_iff_surjective B S f.toLinearMap).mp hBase.2⟩⟩

/-- A cyclic affine torsor over a UFD is defined by adjoining a root of a
base unit. The group coordinate algebra is presented by its cyclic character. -/
theorem affineTorsor_exists_cyclic_unit_equation [IsDomain B] [UniqueFactorizationMonoid B]
    (T : AffineHopfTorsor k B S H) (m : ℕ) (χ : Hˣ)
    (hχ : Coalgebra.comul (R := k) (χ : H) = (χ : H) ⊗ₜ[k] (χ : H))
    (eχ : AdjoinRoot (kummerPolynomial m (1 : k)) ≃ₐ[k] H)
    (hGen : eχ (AdjoinRoot.root (kummerPolynomial m (1 : k))) = (χ : H)) :
    ∃ a : Bˣ, Nonempty (AdjoinRoot (kummerPolynomial m (a : B)) ≃ₐ[B] S) := by
  obtain ⟨u, hu⟩ := affineTorsor_exists_grouplike_unit_ufd T χ hχ
  have hOrder : χ ^ m = 1 := by
    apply Units.ext
    change (χ : H) ^ m = 1
    rw [← hGen, ← map_pow, kummerPolynomial_root_pow, map_one, map_one]
  obtain ⟨a, ha⟩ := affineTorsor_exists_unit_power T χ hOrder u hu
  exact ⟨a, cyclic_equiv_adjoinRoot T χ eχ hGen u hu ha⟩

/-- Taking m-th roots of base units after a ring map supplies a section of
the cyclic torsor over the target ring. -/
theorem affineTorsor_section_of_cyclic_root_map [IsDomain B] [UniqueFactorizationMonoid B]
    (T : AffineHopfTorsor k B S H) (m : ℕ) (χ : Hˣ)
    (hχ : Coalgebra.comul (R := k) (χ : H) = (χ : H) ⊗ₜ[k] (χ : H))
    (eχ : AdjoinRoot (kummerPolynomial m (1 : k)) ≃ₐ[k] H)
    (hGen : eχ (AdjoinRoot.root (kummerPolynomial m (1 : k))) = (χ : H))
    {A : Type*} [CommRing A] (f : B →+* A) (hRoot : ∀ a : Bˣ, ∃ b : A, b ^ m = f a) :
    ∃ s : S →+* A, s.comp (algebraMap B S) = f := by
  obtain ⟨a, ⟨e⟩⟩ := affineTorsor_exists_cyclic_unit_equation T m χ hχ eχ hGen
  obtain ⟨b, hb⟩ := hRoot a
  have he : e.symm.toAlgHom.toRingHom.comp (algebraMap B S) =
      algebraMap B (AdjoinRoot (kummerPolynomial m (a : B))) := RingHom.ext e.symm.commutes
  refine ⟨(kummerLift f b hb).comp e.symm.toAlgHom.toRingHom, ?_⟩
  rw [RingHom.comp_assoc, he, kummerLift_comp_of]

end Cyclic

namespace TateDisk

open NNReal

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsAlgClosed K] {r : ℝ≥0} [Fact (0 < r)] {m : ℕ} [Fact (0 < r ^ m)]
  {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] K]

/-- A cyclic tame torsor over the Tate–Laurent logarithmic ring acquires a
section under the power map from radius r to radius r ^ m. -/
theorem exists_cyclicTorsor_section_under_powerCover (L₀ L₁ : Type*) [CommRing L₀] [CommRing L₁]
    [Algebra (TateDisk K (r ^ m)) L₀] [Algebra (TateDisk K r) L₁]
    [IsLocalization.Away (coordinate (K := K) (r ^ m)) L₀]
    [IsLocalization.Away (coordinate (K := K) r) L₁]
    {S H : Type*} [CommRing S] [CommRing H] [Algebra K L₀[X]] [Algebra K S]
    [Algebra L₀[X] S] [IsScalarTower K L₀[X] S] [HopfAlgebra K H]
    (T : AffineHopfTorsor K L₀[X] S H) (hm : 0 < m) (htame : ¬ p ∣ m) {n : ℕ}
    (hn : n ∣ m)
    (χ : Hˣ) (hχ : Coalgebra.comul (R := K) (χ : H) = (χ : H) ⊗ₜ[K] (χ : H))
    (eχ : AdjoinRoot (kummerPolynomial n (1 : K)) ≃ₐ[K] H)
    (hGen : eχ (AdjoinRoot.root (kummerPolynomial n (1 : K))) = (χ : H)) :
    ∃ s : S →+* L₁[X], s.comp (algebraMap L₀[X] S) =
      Polynomial.mapRingHom (laurentExpand (K := K) r m L₀ L₁ hm) := by
  letI := isDomain_laurent (K := K) (r := r ^ m) L₀
  letI := uniqueFactorizationMonoid_laurentLog (K := K) (r := r ^ m) L₀
  apply affineTorsor_section_of_cyclic_root_map T n χ hχ eχ hGen
  intro a
  obtain ⟨b, _, hb⟩ :=
    exists_laurentLogUnit_root_under_powerCover (K := K) r m L₀ L₁ hm htame a
  obtain ⟨e, he⟩ := hn
  exact ⟨b ^ e, by rw [← pow_mul, mul_comm e n, ← he]; exact hb⟩

end TateDisk

end EValuesFactorization
