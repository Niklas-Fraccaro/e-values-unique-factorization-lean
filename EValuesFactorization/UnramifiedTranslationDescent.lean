import EValuesFactorization.GaloisTensorDescent
import EValuesFactorization.GeometricIntegrality
import EValuesFactorization.UnramifiedChartMapUniqueness
import WideE.HopfPointGroup

/-! A lifted operation descends from a Galois extension when its lower map and its value at the identity descend. -/

noncomputable section

open WideE
open scoped TensorProduct

namespace EValuesFactorization

variable {k K L A S A' S' : Type*} [Field k] [IsAlgClosed k] [Field K] [Field L]
  [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L] [IsGalois K L]
  [CommRing A] [CommRing S] [IsDomain S] [Algebra k A] [Algebra k S] [Algebra.FiniteType k S]
  [CommRing A'] [CommRing S'] [Algebra A S] [Algebra A A'] [Algebra S S']
  [Algebra A S'] [Algebra A' S'] [IsScalarTower k A S] [IsScalarTower A A' S']
  [IsScalarTower A S S'] [Algebra.FormallyUnramified A' S']

set_option maxHeartbeats 850000 in
/-- A lift across an unramified principal chart descends if its lower map
and its evaluation at a point in the chart are already defined over the smaller field. -/
theorem exists_unramifiedLift_over_coefficientField (d : A) [IsLocalization.Away d A']
    [IsLocalization.Away (algebraMap A S d) S']
    (f : S →ₐ[k] L ⊗[k] S) (f₀ : A →ₐ[k] K ⊗[k] S) (ε : S →ₐ[k] k) (p₀ : S →ₐ[k] K) :
    let j := IsScalarTower.toAlgHom k K L
    let t := Algebra.TensorProduct.map j (AlgHom.id k S)
    let p := tensorPoint (AlgHom.id k L) ((Algebra.ofId k L).comp ε)
    f.comp (IsScalarTower.toAlgHom k A S) = t.comp f₀ →
    p.comp f = j.comp p₀ → p₀ (algebraMap A S d) ≠ 0 →
    ∃ g : S →ₐ[k] K ⊗[k] S, t.comp g = f := by
  intro j t p hf hp hd
  letI : IsDomain (L ⊗[k] S) := tensorProduct_isDomain_of_isAlgClosed
  letI : Algebra.FiniteType L (L ⊗[k] S) := Algebra.FiniteType.baseChange (R := k) L
  letI : IsNoetherianRing (L ⊗[k] S) := Algebra.FiniteType.isNoetherianRing L _
  apply exists_algHom_tensorCoefficient_of_galoisFixed
  intro σ
  let e := (σ.restrictScalars k).toAlgHom
  let T := Algebra.TensorProduct.map e (AlgHom.id k S)
  have hσ : e.comp j = j := by
    apply AlgHom.ext
    intro x
    exact σ.commutes x
  have ht : T.comp t = t := by
    apply Algebra.TensorProduct.ext'
    intro x y
    simp only [T, t, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      show ∀ x : K, e (j x) = j x from AlgHom.congr_fun hσ]
  have he : p.comp T = e.comp p := by
    apply Algebra.TensorProduct.ext'
    intro a b
    simp only [p, T, AlgHom.comp_apply, tensorPoint_tmul, Algebra.TensorProduct.map_tmul,
      AlgHom.id_apply, Algebra.ofId_apply, map_mul, AlgHom.commutes]
  have hBase : (T.comp f).comp (IsScalarTower.toAlgHom k A S) = f.comp (IsScalarTower.toAlgHom k A S) := by
    rw [AlgHom.comp_assoc, hf, ← AlgHom.comp_assoc, ht]
  have hPoint : p.comp (T.comp f) = p.comp f := by
    rw [← AlgHom.comp_assoc, he, AlgHom.comp_assoc, hp, ← AlgHom.comp_assoc, hσ]
  have hu : IsUnit (p ((T.comp f) (algebraMap A S d))) := by
    change IsUnit ((p.comp (T.comp f)) (algebraMap A S d))
    rw [hPoint, hp]
    exact isUnit_iff_ne_zero.mpr ((map_ne_zero j).mpr hd)
  apply AlgHom.coe_ringHom_injective
  exact ringHom_eq_of_unramifiedPrincipalChart_of_eval_eq (A' := A') (S' := S') d
    (T.comp f).toRingHom f.toRingHom (congrArg AlgHom.toRingHom hBase) p.toRingHom
    (congrArg AlgHom.toRingHom hPoint) hu

end EValuesFactorization
