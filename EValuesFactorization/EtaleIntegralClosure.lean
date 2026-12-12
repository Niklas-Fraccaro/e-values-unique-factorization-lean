import EValuesFactorization.EtaleTraceDiscriminant
import EValuesFactorization.NoetherianSmoothFlat
import EValuesFactorization.GenericFiberNormalization
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Localization.LocalizationLocalization

/-! Integral closure in the generic fibers of finite étale algebras. -/

namespace EValuesFactorization

open scoped BigOperators TensorProduct nonZeroDivisors

attribute [local instance 4000] Algebra.toSMul Algebra.toModule

private theorem isIntegral_trace_of_etale_field
    {R K D : Type} [CommRing R] [Field K] [CommRing D]
    [Algebra R K] [Algebra K D] [Algebra R D] [IsScalarTower R K D]
    [Module.Finite K D] [Algebra.Etale K D] {x : D} (hx : IsIntegral R x) :
    IsIntegral R (Algebra.trace K D x) := by
  let Ω := AlgebraicClosure K
  letI : Algebra R Ω := ((algebraMap K Ω).comp (algebraMap R K)).toAlgebra
  letI : IsScalarTower R K Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨n, ⟨e⟩⟩ := finiteEtale_split_of_isAlgClosed (k := Ω) (C := Ω ⊗[K] D)
  let a : D →ₐ[K] Ω ⊗[K] D := Algebra.TensorProduct.includeRight
  let f (i : Fin n) : D →ₐ[K] Ω :=
    ((Pi.evalAlgHom Ω (fun _ : Fin n => Ω) i).restrictScalars K).comp
      ((e.restrictScalars K).toAlgHom.comp a)
  have h (i : Fin n) : IsIntegral R (f i x) := hx.map ((f i).restrictScalars R)
  apply (isIntegral_algebraMap_iff (R := R) (FaithfulSMul.algebraMap_injective K Ω)).mp
  rw [← algebraTrace_baseChange (R := K) (S := D) (A := Ω),
    ← Algebra.trace_eq_of_algEquiv e, algebraTrace_pi]
  exact IsIntegral.sum _ fun i _ => h i

set_option maxHeartbeats 950000 in
private theorem exists_preimage_of_integral_of_isUnit_discriminant
    {R K S ι : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Field K] [Algebra R K] [IsFractionRing R K] [CommRing S] [Algebra R S]
    [Fintype ι] [DecidableEq ι] [Algebra.Etale R S]
    (b : Basis ι R S) (hDiscr : IsUnit (Algebra.discr R b))
    {x : K ⊗[R] S} (hx : IsIntegral R x) : ∃ s : S, (1 : K) ⊗ₜ[R] s = x := by
  letI : Module.Free R S := Module.Free.of_basis b
  letI : Module.Finite R S := Module.Finite.of_basis b
  let T := K ⊗[R] S
  let bK := b.baseChange K
  let c (j : ι) : T := (1 : K) ⊗ₜ[R] traceDualFamily b j
  let jS : S →ₐ[R] T := Algebra.TensorProduct.includeRight
  have hPair (i j : ι) : Algebra.trace K T (bK i * c j) = if i = j then 1 else 0 := by
    change Algebra.trace K T ((b.baseChange K) i * ((1 : K) ⊗ₜ[R] traceDualFamily b j)) = _
    rw [Basis.baseChange_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      algebraTrace_baseChange, traceDualFamily_pair b hDiscr]
    split_ifs <;> simp
  have hCoord (j : ι) : Algebra.trace K T (x * c j) = bK.repr x j := by
    nth_rw 1 [← bK.sum_repr x]
    rw [Finset.sum_mul, map_sum]
    simp only [smul_mul_assoc, map_smul, hPair, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hInt (j : ι) : IsIntegral R (bK.repr x j) := by
    rw [← hCoord j]
    apply isIntegral_trace_of_etale_field (K := K)
    exact hx.mul ((Algebra.IsIntegral.isIntegral (R := R) (traceDualFamily b j)).map jS)
  choose r hr using fun j => IsIntegrallyClosed.algebraMap_eq_of_integral (hInt j)
  refine ⟨∑ j, r j • b j, ?_⟩
  calc
    (1 : K) ⊗ₜ[R] (∑ j, r j • b j) = ∑ j, algebraMap R K (r j) • bK j := by
      rw [TensorProduct.tmul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
      simp [bK, Basis.baseChange_apply, TensorProduct.smul_tmul', Algebra.smul_def]
    _ = x := by simp only [hr, bK.sum_repr]

set_option maxHeartbeats 950000 in
private theorem exists_preimage_of_integral_of_localRing
    {R K S : Type} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [IsLocalRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    [CommRing S] [Algebra R S] [Module.Finite R S] [Module.Flat R S] [Algebra.Etale R S]
    {x : K ⊗[R] S} (hx : IsIntegral R x) : ∃ s : S, (1 : K) ⊗ₜ[R] s = x := by
  classical
  letI : Module.Free R S := Module.free_of_flat_of_isLocalRing
  let b := Module.Free.chooseBasis R S
  letI := Fintype.ofFinite (Module.Free.ChooseBasisIndex R S)
  let κ := IsLocalRing.ResidueField R
  have hb : ⇑(b.baseChange κ) = fun i => (1 : κ) ⊗ₜ[R] b i :=
    funext (Basis.baseChange_apply κ b)
  have hκ : algebraMap R κ (Algebra.discr R b) ≠ 0 := by
    rw [← algebraDiscriminant_baseChange, ← hb]
    exact algebraDiscriminant_ne_zero_of_etale_field (b.baseChange κ)
  have hDiscr : IsUnit (Algebra.discr R b) := by
    by_contra hn
    apply hκ
    exact (IsLocalRing.residue_eq_zero_iff _).mpr (mem_nonunits_iff.mpr hn)
  exact exists_preimage_of_integral_of_isUnit_discriminant b hDiscr hx

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem exists_denominator_of_integral_atPrime
    {R S : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [CommRing S] [Algebra R S] [Module.Finite R S] [Module.Flat R S] [Algebra.Etale R S]
    (p : Ideal R) [p.IsPrime] {x : FractionRing R ⊗[R] S} (hx : IsIntegral R x) :
    ∃ (r : p.primeCompl) (s : S), r • x = (1 : FractionRing R) ⊗ₜ[R] s := by
  let A := Localization.AtPrime p
  let K := FractionRing R
  let B := A ⊗[R] S
  letI : Algebra A K := inferInstanceAs (Algebra (Localization.AtPrime p) (FractionRing R))
  letI : Algebra A B := Algebra.TensorProduct.leftAlgebra
  letI : Algebra S B := Algebra.TensorProduct.rightAlgebra
  let T' := K ⊗[A] B
  letI : CommRing T' := Algebra.TensorProduct.instCommRing
  letI : Algebra K T' := Algebra.TensorProduct.leftAlgebra
  letI : IsIntegrallyClosed A := isIntegrallyClosed_of_isLocalization A p.primeCompl
    p.primeCompl_le_nonZeroDivisors
  let jR : R →+* T' := (algebraMap K T').comp (algebraMap R K)
  letI : Algebra R T' := jR.toAlgebra
  letI : IsScalarTower R K (K ⊗[A] B) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower R A (K ⊗[A] B) := IsScalarTower.of_algebraMap_eq fun a => by
    change algebraMap K (K ⊗[A] B) (algebraMap R K a) =
      algebraMap K (K ⊗[A] B) (algebraMap A K (algebraMap R A a))
    rw [IsScalarTower.algebraMap_apply R A K]
  let e : K ⊗[A] B ≃ₐ[K] K ⊗[R] S := Algebra.TensorProduct.cancelBaseChange R A K K S
  have hxR : IsIntegral R (e.symm x) := hx.map e.symm.toAlgHom
  have hx' : IsIntegral A (e.symm x) := hxR.tower_top
  letI : Module.Flat A B := inferInstance
  obtain ⟨y, hy⟩ := exists_preimage_of_integral_of_localRing hx'
  let i : B →ₐ[A] K ⊗[A] B := Algebra.TensorProduct.includeRight
  letI : IsLocalization (Algebra.algebraMapSubmonoid S p.primeCompl) B := baseChange_isLocalization p.primeCompl
  obtain ⟨⟨s, t⟩, h⟩ := IsLocalization.surj (Algebra.algebraMapSubmonoid S p.primeCompl) y
  obtain ⟨r, hr, hrt⟩ := t.property
  have hS (z : S) : e (i (algebraMap S B z)) = (1 : K) ⊗ₜ[R] z := by
    change e ((1 : K) ⊗ₜ[A] ((1 : A) ⊗ₜ[R] z)) = _
    rw [Algebra.TensorProduct.cancelBaseChange_tmul, one_smul]
  have hR : e (i (algebraMap S B (t : S))) = algebraMap R (K ⊗[R] S) r := by
    rw [← hrt, hS]
    exact (Algebra.TensorProduct.algebraMap_apply' r).symm
  have h' := congrArg (fun z => e (i z)) h
  change e (i (y * algebraMap S B (t : S))) = e (i (algebraMap S B s)) at h'
  rw [map_mul, map_mul, show e (i y) = x from (congrArg e hy).trans (e.apply_symm_apply x),
    hR, hS, mul_comm, ← Algebra.smul_def] at h'
  exact ⟨⟨r, hr⟩, s, h'⟩

set_option maxHeartbeats 1050000 in
/-- A flat finite étale algebra over a normal domain is the integral
closure of the base in its generic fiber. The algebra may have several components. -/
theorem finiteEtale_isIntegralClosure_genericFiber_of_flat
    {R S : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [CommRing S] [Algebra R S] [Module.Finite R S] [Module.Flat R S] [Algebra.Etale R S] :
    letI : Algebra S (FractionRing R ⊗[R] S) := Algebra.TensorProduct.rightAlgebra
    IsIntegralClosure S R (FractionRing R ⊗[R] S) := by
  let K := FractionRing R
  let T := K ⊗[R] S
  letI : Algebra S T := Algebra.TensorProduct.rightAlgebra
  let j : S →ₐ[R] T := Algebra.TensorProduct.includeRight
  refine ⟨Algebra.TensorProduct.includeRight_injective (IsFractionRing.injective R K), ?_⟩
  intro x
  constructor
  · intro hx
    let I : Ideal R := j.toLinearMap.range.comap (LinearMap.toSpanSingleton R T x)
    have hTop : I = ⊤ := by
      by_contra hn
      obtain ⟨p, hp, hIp⟩ := I.exists_le_maximal hn
      obtain ⟨r, s, h⟩ := exists_denominator_of_integral_atPrime p hx
      have hr : (r : R) ∈ I := ⟨s, h.symm⟩
      exact r.property (hIp hr)
    have hOne : (1 : R) ∈ I := I.eq_top_iff_one.mp hTop
    obtain ⟨s, hs⟩ := hOne
    exact ⟨s, hs.trans (one_smul R x)⟩
  · rintro ⟨s, rfl⟩
    exact (Algebra.IsIntegral.isIntegral (R := R) s).map j

/-- A finite étale algebra over a normal noetherian domain is the integral
closure of the base in its generic fiber. -/
theorem finiteEtale_isIntegralClosure_genericFiber
    {R S : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]
    [CommRing S] [Algebra R S] [Module.Finite R S] [Algebra.Etale R S] :
    letI : Algebra S (FractionRing R ⊗[R] S) := Algebra.TensorProduct.rightAlgebra
    IsIntegralClosure S R (FractionRing R ⊗[R] S) := by
  letI : Module.Flat R S := etale_flat_of_isNoetherianRing
  exact finiteEtale_isIntegralClosure_genericFiber_of_flat

set_option maxHeartbeats 1100000 in
/-- The finite étale algebra also gives the integral closure in its base change
to any localization of the base domain at nonzero elements. -/
theorem finiteEtale_isIntegralClosure_of_localization
    {R S T : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]
    [CommRing S] [Algebra R S] [Module.Finite R S] [Algebra.Etale R S]
    [CommRing T] [Algebra R T] (M : Submonoid R) [IsLocalization M T] (hM : M ≤ R⁰) :
    letI : Algebra S (T ⊗[R] S) := Algebra.TensorProduct.rightAlgebra
    IsIntegralClosure S R (T ⊗[R] S) := by
  let K := FractionRing R
  letI : Algebra S (T ⊗[R] S) := Algebra.TensorProduct.rightAlgebra
  letI : Algebra S (K ⊗[R] S) := Algebra.TensorProduct.rightAlgebra
  letI : IsIntegralClosure S R (K ⊗[R] S) := finiteEtale_isIntegralClosure_genericFiber
  letI : IsLocalization (Algebra.algebraMapSubmonoid S M) (T ⊗[R] S) := baseChange_isLocalization M
  have hu (m : M) : IsUnit (algebraMap R K m) :=
    IsLocalization.map_units (M := R⁰) K ⟨(m : R), hM m.property⟩
  let g : T →ₐ[R] K := { IsLocalization.lift hu with commutes' := IsLocalization.lift_eq hu }
  let f : T ⊗[R] S →ₐ[R] K ⊗[R] S := Algebra.TensorProduct.map g (AlgHom.id R S)
  have hf (s : S) : f (algebraMap S (T ⊗[R] S) s) = algebraMap S (K ⊗[R] S) s := by
    change f ((1 : T) ⊗ₜ[R] s) = (1 : K) ⊗ₜ[R] s
    simp [f]
  have hK := IsIntegralClosure.algebraMap_injective S R (K ⊗[R] S)
  have hT : Function.Injective (algebraMap S (T ⊗[R] S)) := fun x y h =>
    hK (by simpa only [hf] using congrArg f h)
  have hinj : Function.Injective f := by
    apply (IsLocalization.injective_iff_map_algebraMap_eq (Algebra.algebraMapSubmonoid S M) f.toRingHom).mpr
    intro x y
    change algebraMap S (T ⊗[R] S) x = algebraMap S (T ⊗[R] S) y ↔
      f (algebraMap S (T ⊗[R] S) x) = f (algebraMap S (T ⊗[R] S) y)
    rw [hf, hf, hT.eq_iff, hK.eq_iff]
  refine ⟨hT, ?_⟩
  intro x
  constructor
  · intro hx
    obtain ⟨s, hs⟩ := (IsIntegralClosure.isIntegral_iff (A := S)).mp (hx.map f)
    exact ⟨s, hinj ((hf s).trans hs)⟩
  · rintro ⟨s, rfl⟩
    exact (Algebra.IsIntegral.isIntegral (R := R) s).map Algebra.TensorProduct.includeRight

set_option maxHeartbeats 1000000 in
/-- Finite étale algebras over a normal noetherian domain are integrally closed
in their total rings of fractions. -/
theorem finiteEtale_isIntegrallyClosed
    {R S : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]
    [CommRing S] [Algebra R S] [Module.Finite R S] [Algebra.Etale R S] : IsIntegrallyClosed S := by
  let K := FractionRing R
  let T := K ⊗[R] S
  letI : Algebra S T := Algebra.TensorProduct.rightAlgebra
  letI : IsScalarTower R S T := Algebra.TensorProduct.right_isScalarTower
  letI : IsIntegralClosure S R T := finiteEtale_isIntegralClosure_genericFiber
  let M := Algebra.algebraMapSubmonoid S R⁰
  letI : IsLocalization M T := baseChange_isLocalization R⁰
  have hj := IsIntegralClosure.algebraMap_injective S R T
  have hM : M ≤ S⁰ := by
    intro s hs
    rw [mem_nonZeroDivisors_iff]
    intro x h
    have h' := congrArg (algebraMap S T) h
    rw [map_mul, map_zero] at h'
    exact hj (by
      rw [map_zero]
      exact (IsLocalization.map_units T (⟨s, hs⟩ : M)).mem_nonZeroDivisors _ h')
  letI : IsArtinianRing T := IsArtinianRing.of_finite K T
  letI : IsFractionRing S T := by
    refine ⟨fun s => IsArtinianRing.isUnit_of_mem_nonZeroDivisors (mem_nonZeroDivisors_iff.mpr ?_), ?_, ?_⟩
    · intro y hy
      obtain ⟨⟨z, r⟩, hr⟩ := IsLocalization.surj M y
      have h := calc
        algebraMap S T (z * s) = (y * algebraMap S T (r : S)) * algebraMap S T s := by
          rw [map_mul, hr]
        _ = 0 := by rw [mul_right_comm, hy, zero_mul]
      have hz := s.property z (hj (h.trans (map_zero _).symm))
      rw [hz, map_zero] at hr
      exact (IsLocalization.map_units T r).mem_nonZeroDivisors _ hr
    · intro y
      obtain ⟨⟨z, r⟩, hr⟩ := IsLocalization.surj M y
      exact ⟨⟨z, ⟨r, hM r.property⟩⟩, hr⟩
    · intro x y h
      exact ⟨1, by rw [hj h]⟩
  exact (isIntegrallyClosed_iff_isIntegrallyClosedIn T).mpr (IsIntegrallyClosedIn.of_isIntegralClosure (R := R))

set_option maxHeartbeats 850000 in
/-- A flat finite étale algebra over a normal domain is split if its
generic fiber is split. The equivalence extends the given generic splitting. -/
noncomputable def splitFiniteEtaleOfGenericFiber_of_flat
    {R S : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [CommRing S] [Algebra R S] [Module.Finite R S] [Module.Flat R S] [Algebra.Etale R S]
    {q : ℕ} (e : FractionRing R ⊗[R] S ≃ₐ[FractionRing R] (Fin q → FractionRing R)) :
    S ≃ₐ[R] (Fin q → R) := by
  let K := FractionRing R
  let T := K ⊗[R] S
  letI : Algebra S T := Algebra.TensorProduct.rightAlgebra
  letI : IsScalarTower R S T := Algebra.TensorProduct.right_isScalarTower
  letI : IsIntegralClosure S R T := finiteEtale_isIntegralClosure_genericFiber_of_flat
  let j : (Fin q → R) →+* (Fin q → K) :=
    Pi.ringHom fun i => (algebraMap R K).comp (Pi.evalRingHom (fun _ : Fin q => R) i)
  letI : Algebra (Fin q → R) (Fin q → K) := j.toAlgebra
  letI : IsScalarTower R (Fin q → R) (Fin q → K) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsIntegralClosure (Fin q → R) R (Fin q → K) := by
    constructor
    · intro a b hab
      funext i
      exact IsFractionRing.injective R K (congrFun hab i)
    · intro a
      constructor
      · intro ha
        have h (i : Fin q) : IsIntegral R (a i) := ha.map (Pi.evalAlgHom R (fun _ => K) i)
        choose b hb using fun i => IsIntegrallyClosed.algebraMap_eq_of_integral (h i)
        exact ⟨b, funext hb⟩
      · rintro ⟨b, rfl⟩
        exact (Algebra.IsIntegral.isIntegral (R := R) b).map
          (IsScalarTower.toAlgHom R (Fin q → R) (Fin q → K))
  exact normalizationEquivOfGenericFiber (e.restrictScalars R)

/-- A finite étale algebra over a normal noetherian domain is split if its
generic fiber is split. -/
noncomputable def splitFiniteEtaleOfGenericFiber
    {R S : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]
    [CommRing S] [Algebra R S] [Module.Finite R S] [Algebra.Etale R S]
    {q : ℕ} (e : FractionRing R ⊗[R] S ≃ₐ[FractionRing R] (Fin q → FractionRing R)) :
    S ≃ₐ[R] (Fin q → R) := by
  letI : Module.Flat R S := etale_flat_of_isNoetherianRing
  exact splitFiniteEtaleOfGenericFiber_of_flat e

set_option maxHeartbeats 1300000 in
/-- A finite algebra maps into any finite étale model of its generic
fiber over a normal noetherian domain. Every element of the étale model
comes from the original algebra after multiplication by a nonzero scalar. -/
theorem exists_algHom_of_finiteEtale_genericModel
    {R B C : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]
    [CommRing B] [Algebra R B] [Module.Finite R B]
    [CommRing C] [Algebra R C] [Module.Finite R C] [Algebra.Etale R C]
    (e : FractionRing R ⊗[R] B ≃ₐ[FractionRing R] FractionRing R ⊗[R] C) :
    ∃ f : B →ₐ[R] C, ∀ c : C, ∃ t : R, t ≠ 0 ∧ ∃ b : B, t • c = f b := by
  let F := FractionRing R
  let T := F ⊗[R] C
  letI : Algebra C T := Algebra.TensorProduct.rightAlgebra
  let jB : B →ₐ[R] F ⊗[R] B := Algebra.TensorProduct.includeRight
  let jC : C →ₐ[R] T := Algebra.TensorProduct.includeRight
  letI : IsIntegralClosure C R T := finiteEtale_isIntegralClosure_genericFiber
  let j : B →ₐ[R] T := (e.toAlgHom.restrictScalars R).comp jB
  have hJ (b : B) : j b ∈ jC.range := by
    have h := (Algebra.IsIntegral.isIntegral (R := R) b).map j
    exact (IsIntegralClosure.isIntegral_iff (A := C)).mp h
  have hC : Function.Injective jC := IsIntegralClosure.algebraMap_injective C R T
  let u := AlgEquiv.ofInjective jC hC
  let f : B →ₐ[R] C := u.symm.toAlgHom.comp (j.codRestrict jC.range hJ)
  have hf (b : B) : jC (f b) = e (jB b) :=
    congrArg Subtype.val (u.apply_symm_apply ⟨j b, hJ b⟩)
  refine ⟨f, fun c => ?_⟩
  obtain ⟨⟨b, t⟩, ht⟩ := IsLocalizedModule.surj R⁰ (TensorProduct.mk R F B 1) (e.symm (jC c))
  refine ⟨t, mem_nonZeroDivisors_iff_ne_zero.mp t.property, b, hC ?_⟩
  change (t : R) • e.symm (jC c) = jB b at ht
  have h := congrArg (e.toAlgHom.restrictScalars R) ht
  change (e.toAlgHom.restrictScalars R) ((t : R) • e.symm (jC c)) = _ at h
  rw [map_smul] at h
  change (t : R) • e (e.symm (jC c)) = e (jB b) at h
  rw [e.apply_symm_apply] at h
  rw [map_smul, hf]
  exact h

end EValuesFactorization
