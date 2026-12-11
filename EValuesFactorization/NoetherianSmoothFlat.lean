import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.FiniteType

/-!
Flatness of smooth algebras over a noetherian base. The proof uses the
adic-completion retraction from Mathlib's `RingTheory.Smooth.Flat`, with
the completion and square-zero lifting APIs available on Lean 4.19.
-/

namespace EValuesFactorization

noncomputable section

universe u

variable {R A S : Type u} [CommRing R] [CommRing A] [CommRing S]
  [Algebra R A] [Algebra R S]

private def quotientFactor {I J : Ideal S} (h : I ≤ J) : S ⧸ I →ₐ[R] S ⧸ J :=
  { Ideal.Quotient.factor h with commutes' := fun _ => rfl }

private theorem quotientFactor_ker_nilpotent (I : Ideal S) (n : ℕ) :
    IsNilpotent (RingHom.ker (quotientFactor (R := R)
      (Ideal.pow_le_pow_right (I := I) (show n + 1 ≤ n + 2 from Nat.le_succ _))).toRingHom) := by
  let q : S ⧸ I ^ (n + 2) →ₐ[R] S ⧸ I ^ (n + 1) := quotientFactor (Ideal.pow_le_pow_right (Nat.le_succ _))
  let p := Ideal.Quotient.mk (I ^ (n + 2))
  have hker : RingHom.ker q.toRingHom = (I ^ (n + 1)).map p := by
    ext z
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective z
    change q (p s) = 0 ↔ p s ∈ (I ^ (n + 1)).map p
    rw [show q (p s) = Ideal.Quotient.mk (I ^ (n + 1)) s from rfl, Ideal.Quotient.eq_zero_iff_mem]
    exact ⟨fun hs => Ideal.mem_map_of_mem p hs, fun hs => by
      have h := (Ideal.mem_comap.mpr hs : s ∈ ((I ^ (n + 1)).map p).comap p)
      rwa [Ideal.comap_map_of_surjective p Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
        show RingHom.ker p = I ^ (n + 2) from Ideal.mk_ker,
        sup_eq_left.mpr (Ideal.pow_le_pow_right (Nat.le_succ _))] at h⟩
  refine ⟨2, ?_⟩
  change (RingHom.ker q.toRingHom) ^ 2 = ⊥
  rw [hker, ← Ideal.map_pow, ← pow_mul]
  apply eq_bot_mono (Ideal.map_mono (Ideal.pow_le_pow_right (I := I) (show n + 2 ≤ (n + 1) * 2 by omega)))
  exact Ideal.map_quotient_self _

private def liftSmoothPowers [Algebra.FormallySmooth R A] (I : Ideal S) (f : A →ₐ[R] S ⧸ I) :
    (n : ℕ) → A →ₐ[R] S ⧸ I ^ n
  | 0 => by
      letI : Subsingleton (S ⧸ I ^ 0) := Ideal.Quotient.subsingleton_iff.mpr (by simp)
      exact { toFun := fun _ => 0
              map_one' := Subsingleton.elim _ _
              map_mul' := fun _ _ => Subsingleton.elim _ _
              map_zero' := rfl
              map_add' := fun _ _ => Subsingleton.elim _ _
              commutes' := fun _ => Subsingleton.elim _ _ }
  | 1 => (Ideal.quotientEquivAlgOfEq R (pow_one I).symm).toAlgHom.comp f
  | n + 2 => by
      let h : I ^ (n + 2) ≤ I ^ (n + 1) := Ideal.pow_le_pow_right (Nat.le_succ _)
      exact Algebra.FormallySmooth.liftOfSurjective (liftSmoothPowers I f (n + 1))
        (quotientFactor (R := R) h)
        (Ideal.Quotient.factor_surjective h) (quotientFactor_ker_nilpotent (R := R) I n)

private theorem liftSmoothPowers_compatible [Algebra.FormallySmooth R A]
    (I : Ideal S) (f : A →ₐ[R] S ⧸ I) (a : A) {m n : ℕ} (hmn : m ≤ n) :
    Ideal.Quotient.factor (Ideal.pow_le_pow_right (I := I) hmn) (liftSmoothPowers I f n a) =
      liftSmoothPowers I f m a := by
  have step (i : ℕ) : Ideal.Quotient.factor (Ideal.pow_le_pow_right (I := I) (Nat.le_succ i))
      (liftSmoothPowers I f (i + 1) a) = liftSmoothPowers I f i a := by
    cases i with
    | zero =>
        letI : Subsingleton (S ⧸ I ^ 0) := Ideal.Quotient.subsingleton_iff.mpr (by simp)
        exact Subsingleton.elim _ _
    | succ i =>
        rw [liftSmoothPowers]
        let h : I ^ (i + 2) ≤ I ^ (i + 1) := Ideal.pow_le_pow_right (Nat.le_succ _)
        exact Algebra.FormallySmooth.liftOfSurjective_apply (R := R) (liftSmoothPowers I f (i + 1))
          (quotientFactor (R := R) h)
          (Ideal.Quotient.factor_surjective h) (quotientFactor_ker_nilpotent (R := R) I i) a
  induction n, hmn using Nat.le_induction with
  | base =>
      obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (liftSmoothPowers I f m a)
      rw [← hs]
      rfl
  | succ n hmn ih =>
      rw [← ih, ← step n]
      obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (liftSmoothPowers I f (n + 1) a)
      rw [← hs]
      rfl

/-- A formally smooth algebra lifts from the first quotient to the adic completion. -/
theorem exists_formallySmooth_adicLift [Algebra.FormallySmooth R A]
    (I : Ideal S) (f : A →ₐ[R] S ⧸ I) :
    ∃ g : A →ₐ[R] AdicCompletion I S,
      ((Ideal.quotientEquivAlgOfEq R (pow_one I)).toAlgHom.comp
        ((AdicCompletion.evalₐ I 1).restrictScalars R)).comp g = f := by
  let c (n : ℕ) : (S ⧸ I ^ n) ≃ₐ[R] (S ⧸ (I ^ n • ⊤ : Ideal S)) :=
    Ideal.quotientEquivAlgOfEq R (by simp)
  let g : A →ₐ[R] AdicCompletion I S :=
    { toFun := fun a => ⟨fun n => c n (liftSmoothPowers I f n a), fun {m n} hmn => by
        have h := liftSmoothPowers_compatible I f a hmn
        obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (liftSmoothPowers I f n a)
        rw [← hs] at h
        change AdicCompletion.transitionMap I S hmn (c n (liftSmoothPowers I f n a)) =
          c m (liftSmoothPowers I f m a)
        rw [← h, ← hs]
        rfl⟩
      map_one' := AdicCompletion.ext fun _ => by simp
      map_mul' := fun _ _ => AdicCompletion.ext fun _ => by simp
      map_zero' := AdicCompletion.ext fun _ => by simp
      map_add' := fun _ _ => AdicCompletion.ext fun _ => by simp
      commutes' := fun _ => AdicCompletion.ext fun _ => by simp; rfl }
  refine ⟨g, AlgHom.ext fun a => ?_⟩
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (f a)
  change (Ideal.quotientEquivAlgOfEq R (pow_one I))
    (AdicCompletion.evalₐ I 1 (g a)) = f a
  simp only [AdicCompletion.evalₐ, AlgHom.comp_apply, g, AlgHom.coe_mk, RingHom.coe_mk,
    MonoidHom.coe_mk, OneHom.coe_mk, AlgHom.ofLinearMap_apply, AdicCompletion.coe_eval,
    liftSmoothPowers]
  rw [← hs]
  rfl

set_option maxHeartbeats 600000 in
/-- A smooth algebra over a noetherian ring is flat over that ring. -/
theorem smooth_flat_of_isNoetherianRing [IsNoetherianRing R] [Algebra.Smooth R A] : Module.Flat R A := by
  obtain ⟨n, f, hf⟩ := (Algebra.FiniteType.iff_quotient_mvPolynomial'' (R := R) (S := A)).mp inferInstance
  let P := MvPolynomial (Fin n) R
  let I := RingHom.ker f.toRingHom
  let e : (P ⧸ I) ≃ₐ[R] A := Ideal.quotientKerAlgEquivOfSurjective hf
  let C := AdicCompletion I P
  letI : Module.Flat R C := Module.Flat.trans R P C
  obtain ⟨g, hg⟩ := exists_formallySmooth_adicLift I e.symm.toAlgHom
  let base := (Ideal.quotientEquivAlgOfEq R (pow_one I)).toAlgHom.comp
    ((AdicCompletion.evalₐ I 1).restrictScalars R)
  exact Module.Flat.of_retract g.toLinearMap (e.toAlgHom.comp base).toLinearMap
    (LinearMap.ext fun a => by
      change e (base (g a)) = a
      rw [show base (g a) = e.symm a from AlgHom.congr_fun hg a, e.apply_symm_apply])

/-- An étale algebra over a noetherian ring is flat. -/
theorem etale_flat_of_isNoetherianRing [IsNoetherianRing R] [Algebra.Etale R A] : Module.Flat R A :=
  letI : Algebra.Smooth R A := ⟨inferInstance, inferInstance⟩
  smooth_flat_of_isNoetherianRing

end

end EValuesFactorization
