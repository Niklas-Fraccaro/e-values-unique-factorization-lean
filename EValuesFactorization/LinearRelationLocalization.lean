import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! Solving one linear equation gives a principal open chart of a hypersurface. -/

namespace EValuesFactorization

noncomputable section

open Polynomial
open scoped Polynomial nonZeroDivisors

variable {R : Type*} [CommRing R] (a b : R)

private def linearRelationIdeal : Ideal R[X] := Ideal.span {C a * X - C b}

/-- The coordinate ring obtained by adjoining a solution of `a x = b`. -/
abbrev LinearRelationAlgebra := R[X] ⧸ linearRelationIdeal a b

/-- The coordinate that solves the equation. -/
abbrev linearRelationVariable : LinearRelationAlgebra a b := Ideal.Quotient.mk _ X

local notation "A" => LinearRelationAlgebra a b
local notation "x" => linearRelationVariable a b

theorem linearRelation_eq : algebraMap R A a * x = algebraMap R A b := by
  have h : Ideal.Quotient.mk (linearRelationIdeal a b) (C a * X - C b) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  rw [map_sub, map_mul, sub_eq_zero] at h
  exact h

variable {S : Type*} [CommRing S] (f : R →+* S) (y : S)

/-- To give a map from the linear hypersurface, give a solution in the target. -/
def linearRelationLift (h : f a * y = f b) : A →+* S :=
  Ideal.Quotient.lift (linearRelationIdeal a b) (Polynomial.eval₂RingHom f y) (by
    change Ideal.span ({C a * X - C b} : Set R[X]) ≤ RingHom.ker (Polynomial.eval₂RingHom f y)
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_sub, map_mul]
    change (C a).eval₂ f y * X.eval₂ f y - (C b).eval₂ f y = 0
    rw [Polynomial.eval₂_C, Polynomial.eval₂_X, Polynomial.eval₂_C, h, sub_self])

@[simp] theorem linearRelationLift_algebraMap (h : f a * y = f b) (z : R) :
    linearRelationLift a b f y h (algebraMap R A z) = f z :=
  Polynomial.eval₂_C f y

@[simp] theorem linearRelationLift_variable (h : f a * y = f b) :
    linearRelationLift a b f y h x = y :=
  Polynomial.eval₂_X f y

/-- The coefficient ring and the adjoined solution determine maps from the hypersurface. -/
theorem linearRelationHom_ext {g h : A →+* S}
    (hC : ∀ z, g (algebraMap R A z) = h (algebraMap R A z)) (hX : g x = h x) : g = h := by
  have he : g.comp (Ideal.Quotient.mk (linearRelationIdeal a b)) =
      h.comp (Ideal.Quotient.mk (linearRelationIdeal a b)) :=
    Polynomial.ringHom_ext hC hX
  apply RingHom.ext
  intro z
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  exact DFunLike.congr_fun he p

variable (L : Type*) [CommRing L] [Algebra (LinearRelationAlgebra a b) L]
  [IsLocalization.Away (algebraMap R (LinearRelationAlgebra a b) a) L]
  (T : Type*) [CommRing T] [Algebra R T] [IsLocalization.Away a T]

local notation "i" => (algebraMap R T)
local notation "j" => (algebraMap A L)

/-- On the open locus where the leading coefficient is invertible, the
adjoined solution equals `b/a`. -/
def linearRelationAwayEquiv : L ≃+* T := by
  let t : T := IsLocalization.Away.invSelf (S := T) a * i b
  have ht : i a * t = i b := by
    rw [show t = IsLocalization.Away.invSelf (S := T) a * i b from rfl, ← mul_assoc,
      IsLocalization.Away.mul_invSelf, one_mul]
  let p := linearRelationLift a b i t ht
  have hp : IsUnit (p (algebraMap R A a)) := by
    rw [show p (algebraMap R A a) = i a from linearRelationLift_algebraMap a b i t ht a]
    exact IsLocalization.Away.algebraMap_isUnit a
  let q := RingHom.comp j (algebraMap R A)
  have hq : IsUnit (q a) := IsLocalization.Away.algebraMap_isUnit (algebraMap R A a)
  let u : L →+* T := IsLocalization.Away.lift (algebraMap R A a) hp
  let v : T →+* L := IsLocalization.Away.lift a hq
  have hu (z : A) : u (j z) = p z := IsLocalization.Away.lift_eq _ hp z
  have hv (r : R) : v (i r) = q r := IsLocalization.Away.lift_eq _ hq r
  have hvp : v.comp p = j := by
    apply linearRelationHom_ext a b
    · intro r
      change v (p (algebraMap R A r)) = _
      rw [show p (algebraMap R A r) = i r from linearRelationLift_algebraMap a b i t ht r,
        hv]
      rfl
    · change v (p x) = j x
      rw [show p x = t from linearRelationLift_variable a b i t ht]
      apply hq.mul_right_inj.mp
      calc
        q a * v t = v (i a * t) := by rw [map_mul v (i a) t, hv a]
        _ = q b := by rw [ht, hv]
        _ = q a * j x := by
          change j (algebraMap R A b) = j (algebraMap R A a) * j x
          rw [← map_mul, linearRelation_eq]
  apply RingEquiv.ofRingHom u v
  · apply IsLocalization.ringHom_ext (Submonoid.powers a)
    apply RingHom.ext
    intro r
    change u (v (i r)) = i r
    rw [hv, show q r = j (algebraMap R A r) from rfl, hu]
    exact linearRelationLift_algebraMap a b i t ht r
  · apply IsLocalization.ringHom_ext (Submonoid.powers (algebraMap R A a))
    exact RingHom.ext fun z => by
      change v (u (j z)) = j z
      rw [hu]
      exact DFunLike.congr_fun hvp z

section Domain

variable [IsDomain R]

private theorem linearRelation_leadingCoefficient_mem_nonZeroDivisors
    (ha : Prime a) (hab : ¬ a ∣ b) : algebraMap R A a ∈ A⁰ := by
  let I := Ideal.span ({a} : Set R)
  letI : I.IsPrime := (Ideal.span_singleton_prime ha.ne_zero).mpr ha
  let π := Ideal.Quotient.mk I
  have hπa : π a = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hπb : π b ≠ 0 := fun h =>
    hab (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h))
  apply mem_nonZeroDivisors_iff.mpr
  intro z hz
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  change (Ideal.Quotient.mk (linearRelationIdeal a b)) p *
    (Ideal.Quotient.mk (linearRelationIdeal a b)) (C a) = 0 at hz
  rw [← map_mul] at hz
  obtain ⟨q, hq⟩ : (C a * X - C b) ∣ p * C a :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz)
  have hq₀ : q.map π = 0 := by
    have h := congrArg (Polynomial.mapRingHom π) hq
    change (p * C a).map π = ((C a * X - C b) * q).map π at h
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_C, hπa, map_zero,
      mul_zero, zero_mul, zero_sub] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (neg_ne_zero.mpr (C_ne_zero.mpr hπb))
  obtain ⟨q', rfl⟩ := (C_dvd_iff_dvd_coeff a q).mpr (fun n => by
    apply Ideal.mem_span_singleton.mp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change π (q.coeff n) = 0
    rw [← Polynomial.coeff_map, hq₀, Polynomial.coeff_zero])
  have hp : p = (C a * X - C b) * q' := by
    apply mul_right_cancel₀ (C_ne_zero.mpr ha.ne_zero)
    rw [hq]
    ac_rfl
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨q', hp⟩)

/-- If the leading coefficient is prime and fails to divide the right-hand
side, the linear hypersurface is integral. -/
theorem isDomain_linearRelationAlgebra_of_prime
    (ha : Prime a) (hab : ¬ a ∣ b) : IsDomain A := by
  let U := Localization.Away (algebraMap R A a)
  let V := Localization.Away a
  let e := linearRelationAwayEquiv a b U V
  have hA : Submonoid.powers (algebraMap R A a) ≤ A⁰ := by
    rintro _ ⟨n, rfl⟩
    exact pow_mem (linearRelation_leadingCoefficient_mem_nonZeroDivisors a b ha hab) n
  have hR : Submonoid.powers a ≤ R⁰ := by
    rintro _ ⟨n, rfl⟩
    exact pow_mem (mem_nonZeroDivisors_iff_ne_zero.mpr ha.ne_zero) n
  letI : IsDomain V := IsLocalization.isDomain_of_le_nonZeroDivisors R hR
  let f := e.toRingHom.comp (algebraMap A U)
  exact Function.Injective.isDomain f (e.injective.comp (IsLocalization.injective U hA))

end Domain

end

end EValuesFactorization
