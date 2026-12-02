import EValuesFactorization.TorusCharacterRestriction
import Mathlib.Algebra.Group.Torsion
import Mathlib.GroupTheory.OrderOfElement
import WideE.GaloisKernelReduction
import WideE.HopfConnectedDomain

/-! Characters trivial on the identity component factor through a finite group of components. -/

namespace EValuesFactorization

noncomputable section

open WideE
open scoped TensorProduct

universe u

private theorem finite_piAlgHom {k I : Type*} [Field k] [Fintype I] :
    Finite ((I → k) →ₐ[k] k) := by
  classical
  apply Finite.of_surjective (fun i : I => Pi.evalAlgHom k (fun _ : I => k) i)
  intro p
  let e (i : I) : I → k := Pi.single i (1 : k)
  have hSum : (∑ i, e i) = 1 := by
    funext j
    simp [e, Pi.single_apply, Finset.sum_ite_eq']
  obtain ⟨i, hi⟩ : ∃ i, p (e i) ≠ 0 := by
    by_contra! h
    have he := congrArg p hSum
    simp only [map_sum, map_one, h, Finset.sum_const_zero, zero_ne_one] at he
  have hIdem : IsIdempotentElem (e i) := by
    funext j
    by_cases h : j = i
    · subst j
      simp [e]
    · simp [e, Pi.single_eq_of_ne h]
  have hi1 := (IsIdempotentElem.iff_eq_zero_or_one.mp (hIdem.map p)).resolve_left hi
  refine ⟨i, AlgHom.ext fun x => ?_⟩
  change x i = p x
  have hmul : e i * x = algebraMap k (I → k) (x i) * e i := by
    funext j
    by_cases h : j = i
    · subst j
      simp [e]
    · simp [e, Pi.single_eq_of_ne h]
  have h := congrArg p hmul
  rwa [map_mul, map_mul, hi1, p.commutes, one_mul, mul_one, eq_comm] at h

section Components

variable {k A : Type u} [Field k] [IsAlgClosed k]
  [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]

local notation "Γ[" V "]" => normalizedGrouplikeUnits (k := k) (H := V)

/-- The coordinate quotient onto the identity component is a Hopf map. -/
def identityComponentCharacterProjection (P : ComponentHopfPresentation k A) :
    letI := P.identityHopf
    A →ₐc[k] P.IdentityComponent := by
  letI := P.identityHopf
  exact BialgHom.ofAlgHom P.identityQuotient (LinearMap.ext fun _ => rfl)
    (LinearMap.ext fun a => (P.identityComul_quotient a).symm)

private def componentInclusionBialgHom (P : ComponentHopfPresentation k A) :
    letI := P.hopf
    (P.Index → k) →ₐc[k] A := by
  letI := P.hopf
  exact BialgHom.ofAlgHom P.inclusion (LinearMap.ext P.counit) (LinearMap.ext P.comul)

private def characterOnRationalPoints (u : Γ[A]) :
    letI := hopfPointGroup (k := k) (H := A) (A := k)
    (A →ₐ[k] k) →* k := by
  letI := hopfPointGroup (k := k) (H := A) (A := k)
  refine
    { toFun := fun p => p (u.val : A)
      map_one' := ((mem_normalizedGrouplikeUnits (k := k) u.val).mp u.property).2
      map_mul' := fun p q => ?_ }
  have hΔ := ((mem_normalizedGrouplikeUnits (k := k) u.val).mp u.property).1
  change tensorPoint p q (Coalgebra.comul (R := k) (u.val : A)) =
    p (u.val : A) * q (u.val : A)
  rw [hΔ, tensorPoint_tmul]

/-- A fixed positive power kills every character whose restriction to the
identity component is trivial. -/
theorem exists_identityComponent_character_kernel_exponent [IsReduced A]
    (P : ComponentHopfPresentation k A) :
    letI := P.identityHopf
    ∃ n : ℕ, n ≠ 0 ∧ ∀ u : Γ[A],
      hopfCharacterRestriction (identityComponentCharacterProjection P) u = 1 → u ^ n = 1 := by
  classical
  letI := P.index_finite
  letI := P.hopf
  letI := P.identityHopf
  let C := P.Index → k
  letI := hopfPointGroup (k := k) (H := C) (A := k)
  letI := hopfPointGroup (k := k) (H := A) (A := k)
  letI : Finite (C →ₐ[k] k) := finite_piAlgHom
  let n := Nat.card (C →ₐ[k] k)
  let φ := hopfPointPrecompose (A := k) (componentInclusionBialgHom P)
  let π := identityComponentCharacterProjection P
  refine ⟨n, Nat.card_pos.ne', fun u hu => ?_⟩
  have hπ : π (u.val : A) = 1 :=
    congrArg (fun z : Γ[P.IdentityComponent] => (z.val : P.IdentityComponent)) hu
  apply Subtype.ext
  apply Units.ext
  change (u.val : A) ^ n = 1
  apply sub_eq_zero.mp
  apply IsNilpotent.eq_zero
  apply isNilpotent_of_eq_zero_at_points (k := k)
  intro p
  have hPower : φ (p ^ n) = 1 := by
    rw [map_pow]
    exact pow_card_eq_one'
  have hIdem : (p ^ n) (P.idempotent P.identityIndex) = 1 := by
    let w : P.Index → k := Pi.single P.identityIndex (1 : k)
    have h := DFunLike.congr_fun hPower w
    change (p ^ n) (P.inclusion w) = Bialgebra.counitAlgHom k C w at h
    rw [← P.counit w] at h
    have hw : P.inclusion w = P.idempotent P.identityIndex :=
      componentScalarInclusion_indicator P.idempotent P.complete P.identityIndex
    rwa [hw, P.identityIndex_counit] at h
  let J : Ideal A := Ideal.span {1 - P.idempotent P.identityIndex}
  have hKill : J ≤ RingHom.ker (p ^ n).toRingHom := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    change (p ^ n) (1 - P.idempotent P.identityIndex) = 0
    rw [map_sub, map_one, hIdem, sub_self]
  let q := Ideal.Quotient.liftₐ J (p ^ n) hKill
  have hAtPower : (p ^ n) (u.val : A) = 1 := by
    change q (π (u.val : A)) = 1
    rw [hπ, map_one]
  have hEval := map_pow (characterOnRationalPoints u) p n
  change (p ^ n) (u.val : A) = p (u.val : A) ^ n at hEval
  rw [map_sub, map_pow, map_one, ← hEval, hAtPower, sub_self]

end Components

end

end EValuesFactorization
