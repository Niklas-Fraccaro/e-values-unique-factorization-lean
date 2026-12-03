import EValuesFactorization.OrbitProductPrime
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Localization.AtPrime

/-! Generic translates of a root curve give a local map at the cell's prime. -/

namespace EValuesFactorization

noncomputable section

open Function WideE
open scoped Polynomial TensorProduct
universe u

variable {k H A C : Type u} [Field k] [IsAlgClosed k]
  [CommRing H] [HopfAlgebra k H] [IsDomain H]
  [CommRing A] [Algebra k A] [IsDomain A] [Algebra.FiniteType k A]
  [CommRing C] [Algebra k C] [IsDomain C] [Algebra.FiniteType k C]

local notation "T" => (A ⊗[k] C)

set_option maxHeartbeats 2600000 in
/-- Polynomial translates by two integral families have a generic
specialization. Its coefficient at zero cuts out the corresponding
closed-point orbit, and its coordinate map is injective when one
specialized orbit is dense. -/
theorem exists_injective_orbitCurve_coordinate
    (l : H →ₐ[k] A) (γ : H →ₐ[k] k[X]) (r : H →ₐ[k] C)
    (t₁ : k)
    (hDense : ∀ x : H, (∀ p : A →ₐ[k] k, ∀ q : C →ₐ[k] k,
      hopfPointMul (hopfPointMul (p.comp l) ((Polynomial.aeval t₁).comp γ)) (q.comp r) x = 0) → x = 0) :
    ∃ f : H →ₐ[k] T[X], Injective f ∧
      (∀ s : k, ∀ p : A →ₐ[k] k, ∀ q : C →ₐ[k] k, ∀ x : H,
        tensorPoint p q (Polynomial.aeval (algebraMap k T s) (f x)) =
          hopfPointMul (hopfPointMul (p.comp l) ((Polynomial.aeval s).comp γ)) (q.comp r) x) ∧
      ∀ x : H, (f x).coeff 0 = 0 ↔ ∀ p : A →ₐ[k] k, ∀ q : C →ₐ[k] k,
        hopfPointMul (hopfPointMul (p.comp l) ((Polynomial.aeval (0 : k)).comp γ)) (q.comp r) x = 0 := by
  letI : IsDomain T := tensorProduct_isDomain_of_isAlgClosed
  letI : Algebra.FiniteType A T := Algebra.FiniteType.baseChange (R := k) A
  letI : Algebra.FiniteType k T := Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  let L : H →ₐ[k] T := Algebra.TensorProduct.includeLeft.comp l
  let R : H →ₐ[k] T := Algebra.TensorProduct.includeRight.comp r
  let a := (Polynomial.CAlgHom : T →ₐ[k] T[X]).comp L
  let m := (Polynomial.mapAlgHom (Algebra.ofId k T)).comp γ
  let b := (Polynomial.CAlgHom : T →ₐ[k] T[X]).comp R
  let f := hopfPointMul (hopfPointMul a m) b
  have hEval (s : k) (p : A →ₐ[k] k) (q : C →ₐ[k] k) (x : H) :
      tensorPoint p q (Polynomial.aeval (algebraMap k T s) (f x)) =
        hopfPointMul (hopfPointMul (p.comp l) ((Polynomial.aeval s).comp γ)) (q.comp r) x := by
    let e : T[X] →ₐ[k] k :=
      (tensorPoint p q).comp ((Polynomial.aeval (algebraMap k T s)).restrictScalars k)
    have hL : e.comp a = p.comp l := by
      apply AlgHom.ext
      intro z
      change tensorPoint p q (Polynomial.aeval _ (Polynomial.C (l z ⊗ₜ[k] (1 : C)))) = _
      rw [Polynomial.aeval_C]
      change tensorPoint p q (l z ⊗ₜ[k] (1 : C)) = _
      rw [tensorPoint_tmul, map_one, mul_one]
      rfl
    have hR : e.comp b = q.comp r := by
      apply AlgHom.ext
      intro z
      change tensorPoint p q (Polynomial.aeval _ (Polynomial.C ((1 : A) ⊗ₜ[k] r z))) = _
      rw [Polynomial.aeval_C]
      change tensorPoint p q ((1 : A) ⊗ₜ[k] r z) = _
      rw [tensorPoint_tmul, map_one, one_mul]
      rfl
    have hM : e.comp m = (Polynomial.aeval s).comp γ := by
      apply AlgHom.ext
      intro z
      have hCompat : (algebraMap T T).comp (algebraMap k T) = (algebraMap k T).comp (algebraMap k k) :=
        RingHom.ext fun _ => rfl
      have hEvalMap := Polynomial.map_aeval_eq_aeval_map hCompat (γ z) s
      change tensorPoint p q (Polynomial.aeval (algebraMap k T s) ((γ z).map (algebraMap k T))) = _
      rw [← hEvalMap, AlgHom.commutes, AlgHom.comp_apply]
      rfl
    have hF : e.comp f = hopfPointMul (hopfPointMul (p.comp l) ((Polynomial.aeval s).comp γ)) (q.comp r) := by
      change e.comp (hopfPointMul (hopfPointMul a m) b) = _
      rw [hopfPointMul_postcompose, hopfPointMul_postcompose, hL, hM, hR]
    exact DFunLike.congr_fun hF x
  have hInjective : Injective f := by
    apply (RingHom.injective_iff_ker_eq_bot f.toRingHom).mpr
    apply bot_unique
    intro x hx
    apply Ideal.mem_bot.mpr
    apply hDense
    intro p q
    change f x = 0 at hx
    rw [← hEval, hx, map_zero, map_zero]
  refine ⟨f, hInjective, hEval, fun x => ?_⟩
  have h₀ (p : A →ₐ[k] k) (q : C →ₐ[k] k) := hEval 0 p q x
  have hAll (p : T →ₐ[k] k) :
      p = tensorPoint (p.comp Algebra.TensorProduct.includeLeft) (p.comp Algebra.TensorProduct.includeRight) := by
    apply Algebra.TensorProduct.ext'
    intro a b
    rw [tensorPoint_tmul]
    change p (a ⊗ₜ[k] b) = p (a ⊗ₜ[k] (1 : C)) * p ((1 : A) ⊗ₜ[k] b)
    rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  constructor
  · intro hx p q
    rw [← h₀, map_zero, ← Polynomial.coeff_zero_eq_aeval_zero, hx, map_zero]
  · intro hx
    apply IsNilpotent.eq_zero
    apply isNilpotent_of_eq_zero_at_points (k := k)
    intro p
    have he := h₀ (p.comp Algebra.TensorProduct.includeLeft) (p.comp Algebra.TensorProduct.includeRight)
    rw [← hAll p, map_zero, ← Polynomial.coeff_zero_eq_aeval_zero] at he
    exact he.trans (hx _ _)

variable {D : Type*} [CommRing D] [IsDomain D]

omit [IsAlgClosed k] [IsDomain A] [Algebra.FiniteType k A] [IsDomain C] [Algebra.FiniteType k C] [IsDomain D] in
/-- The polynomial parameter ideal is prime, with residue given by the
constant coefficient. -/
theorem polynomial_parametricPrime_iff (p : D[X]) :
    p ∈ Ideal.span ({Polynomial.X} : Set D[X]) ↔ p.coeff 0 = 0 :=
  Ideal.mem_span_singleton.trans Polynomial.X_dvd_iff

omit [IsAlgClosed k] [IsDomain A] [Algebra.FiniteType k A] [IsDomain C] [Algebra.FiniteType k C] in
/-- The local homomorphism attached to an injective orbit curve whose
constant term detects the designated prime ideal. -/
theorem exists_injective_localRingHom_of_polynomialParametricPrime
    (P : Ideal H) [P.IsPrime] (f : H →+* D[X]) (hf : Injective f)
    (hP : ∀ x : H, x ∈ P ↔ (f x).coeff 0 = 0) :
    let J := Ideal.span ({Polynomial.X} : Set D[X])
    letI : J.IsPrime := (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X
    ∃ g : Localization.AtPrime P →+* Localization.AtPrime J,
      Injective g ∧ IsLocalHom g ∧ ∀ x : H, g (algebraMap H _ x) = algebraMap D[X] _ (f x) := by
  let J := Ideal.span ({Polynomial.X} : Set D[X])
  letI : J.IsPrime := (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X
  have hJ : P = J.comap f := Ideal.ext fun x => (hP x).trans (polynomial_parametricPrime_iff (f x)).symm
  let g := Localization.localRingHom P J f hJ
  refine ⟨g, ?_, Localization.isLocalHom_localRingHom P J f hJ, Localization.localRingHom_to_map P J f hJ⟩
  apply (RingHom.injective_iff_ker_eq_bot g).mpr
  apply bot_unique
  intro x hx
  apply Ideal.mem_bot.mpr
  obtain ⟨a, s, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl x
  change g (IsLocalization.mk' _ a s) = 0 at hx
  rw [Localization.localRingHom_mk'] at hx
  have hA := (IsLocalization.mk'_eq_zero_iff (M := J.primeCompl) (S := Localization.AtPrime J)
    (f a) _).mp hx
  obtain ⟨t, ht⟩ := hA
  have ht₀ : (t : D[X]) ≠ 0 := fun h => t.prop (h.symm ▸ J.zero_mem)
  have ha : a = 0 := hf (((mul_eq_zero.mp ht).resolve_left ht₀).trans (map_zero f).symm)
  change IsLocalization.mk' (Localization.AtPrime P) a s = 0
  rw [ha, IsLocalization.mk'_zero]

end

end EValuesFactorization
