import EValuesFactorization.UnramifiedChartMapUniqueness
import EValuesFactorization.HopfDominantDifferential
import WideE.AdjointCentralizerTangent

/-! A chart unramified at the identity identifies the Lie algebras of a dominant cover. -/

noncomputable section

namespace EValuesFactorization

open Function WideE
open scoped DualNumber

universe u

variable {k A S : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing A] [HopfAlgebra k A] [IsDomain A] [Algebra.FiniteType k A]
  [CommRing S] [HopfAlgebra k S] [IsDomain S] [Algebra.FiniteType k S]

private theorem dualNumber_fst_ker_nilpotent :
    IsNilpotent (RingHom.ker (TrivSqZeroExt.fstHom k k (S := k)).toRingHom) := by
  let f : DualNumber k →ₐ[k] k := TrivSqZeroExt.fstHom k k k
  let I := RingHom.ker f.toRingHom
  have hKer : I = Ideal.span ({ε} : Set (DualNumber k)) := by
    ext a
    change a.fst = 0 ↔ a ∈ Ideal.span ({ε} : Set (DualNumber k))
    rw [Ideal.mem_span_singleton]
    constructor
    · intro ha
      refine ⟨TrivSqZeroExt.inl a.snd, ?_⟩
      symm
      apply TrivSqZeroExt.ext
      · rw [TrivSqZeroExt.fst_mul, DualNumber.fst_eps, zero_mul, ha]
      · rw [DualNumber.snd_mul, DualNumber.fst_eps, DualNumber.snd_eps,
          TrivSqZeroExt.fst_inl, zero_mul, one_mul, zero_add]
    · rintro ⟨b, rfl⟩
      rw [TrivSqZeroExt.fst_mul, DualNumber.fst_eps, zero_mul]
  refine ⟨2, ?_⟩
  change I ^ (2 : ℕ) = ⊥
  rw [hKer, Ideal.span_singleton_pow, pow_two, DualNumber.eps_mul_eps]
  simp

set_option maxHeartbeats 850000 in
/-- Local formal unramifiedness on a principal chart containing the identity
makes a dominant homomorphism a Lie algebra isomorphism at the identity. -/
theorem bijective_hopfLiePullback_of_unramifiedPrincipalChart
    (j : A →ₐc[k] S) (hj : Injective j) (d : A) (hd : Bialgebra.counitAlgHom k A d ≠ 0)
    {A' S' : Type*} [CommRing A'] [CommRing S'] [Algebra A A']
    [IsLocalization.Away d A'] [Algebra S S'] [IsLocalization.Away (j d) S']
    [Algebra A' S'] [Algebra A S'] [IsScalarTower A A' S']
    (hTower : letI : Algebra A S := (j : A →ₐ[k] S).toRingHom.toAlgebra; IsScalarTower A S S')
    [Algebra.FormallyUnramified A' S'] :
    Bijective (hopfLiePullback (A := k) (j : A →ₐ[k] S) (BialgHomClass.counitAlgHom_comp j)) := by
  refine ⟨?_, hopfLiePullback_surjective_of_injective j hj⟩
  letI : Algebra A S := (j : A →ₐ[k] S).toRingHom.toAlgebra
  letI : IsScalarTower A S S' := hTower
  letI : IsLocalization.Away (algebraMap A S d) S' := by
    change IsLocalization.Away (j d) S'
    infer_instance
  intro x y hxy
  let f := hopfLieInfinitesimalPoint x
  let g := hopfLieInfinitesimalPoint y
  let p := (TrivSqZeroExt.fstHom k k (S := k)).toRingHom
  have hBase : f.toRingHom.comp (algebraMap A S) = g.toRingHom.comp (algebraMap A S) := by
    let j₀ : A →ₐ[k] S := j
    let he := BialgHomClass.counitAlgHom_comp j
    have hf := hopfLieInfinitesimalPoint_pullback j₀ he x
    have hg := hopfLieInfinitesimalPoint_pullback j₀ he y
    have h := congrArg (fun z : HopfLieVector k A k => hopfLieInfinitesimalPoint z) hxy
    exact congrArg AlgHom.toRingHom (hf.symm.trans (h.trans hg))
  have hPoint : p.comp f.toRingHom = p.comp g.toRingHom := by
    apply RingHom.ext
    intro a
    change (f a).fst = (g a).fst
    rw [show (f a).fst = _ from hopfLieInfinitesimalPoint_fst x a,
      show (g a).fst = _ from hopfLieInfinitesimalPoint_fst y a]
  have hu : IsUnit (f (algebraMap A S d)) := by
    apply TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr
    apply isUnit_iff_ne_zero.mpr
    change (f (j d)).fst ≠ 0
    rw [show (f (j d)).fst = algebraMap k k (Bialgebra.counitAlgHom k S (j d)) from
      hopfLieInfinitesimalPoint_fst x (j d)]
    intro h
    apply hd
    have hε : Bialgebra.counitAlgHom k S (j d) = Bialgebra.counitAlgHom k A d :=
      AlgHom.congr_fun (BialgHomClass.counitAlgHom_comp j) d
    rw [← hε]
    exact (algebraMap k k).injective (h.trans (map_zero (algebraMap k k)).symm)
  have he := ringHom_eq_of_unramifiedPrincipalChart_of_infinitesimal_eval_eq
    (A' := A') (S' := S') d f.toRingHom g.toRingHom hBase p dualNumber_fst_ker_nilpotent hPoint hu
  apply (hopfInfinitesimalPointEquiv k S k).injective
  apply Subtype.ext
  exact AlgHom.coe_ringHom_injective he

end EValuesFactorization
