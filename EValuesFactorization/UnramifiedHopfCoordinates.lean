import EValuesFactorization.GeometricIntegrality
import EValuesFactorization.HopfCoordinateMaps
import EValuesFactorization.UnramifiedCoveredPoints

/-! Compatible regular operations obey the Hopf identities by uniqueness at the unramified identity chart. -/

noncomputable section

open WideE
open scoped TensorProduct

namespace EValuesFactorization

variable {k A S A' S' : Type*} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [CommRing S] [Algebra k S] [IsDomain S] [Algebra.FiniteType k S]
  [CommRing A'] [CommRing S'] [Algebra A S] [Algebra A A'] [Algebra S S'] [Algebra A S']
  [Algebra A' S'] [IsScalarTower A A' S'] [IsScalarTower A S S'] [IsScalarTower k A S]
  [Algebra.FormallyUnramified A' S']

local notation "ι₀" => (IsScalarTower.toAlgHom k A S)
local notation "ε₀" => (Bialgebra.counitAlgHom k A)

set_option maxHeartbeats 1500000 in
/-- The point identities at the universal affine points give the four
counit and antipode identities for the regular coordinate operations. -/
theorem counitAndAntipode_of_unramifiedOperations (d : A) [IsLocalization.Away d A']
    [IsLocalization.Away (algebraMap A S d) S'] (hd : ε₀ d ≠ 0)
    (e : S →ₐ[k] k) (D : S →ₐ[k] S ⊗[k] S) (s : S →ₐ[k] S)
    (he : e.comp ι₀ = ε₀)
    (hD : D.comp ι₀ = (Algebra.TensorProduct.map ι₀ ι₀).comp (Bialgebra.comulAlgHom k A))
    (hs : s.comp ι₀ = AlgHom.comp ι₀ (hopfAntipodeAlgHom k A))
    (heD : (tensorPoint e e).comp D = e) (hes : e.comp s = e) :
    (Algebra.TensorProduct.map e (AlgHom.id k S)).comp D = (Algebra.TensorProduct.lid k S).symm ∧
    (Algebra.TensorProduct.map (AlgHom.id k S) e).comp D = (Algebra.TensorProduct.rid k k S).symm ∧
    multiplyCoordinateMap.comp ((Algebra.TensorProduct.map s (AlgHom.id k S)).comp D) = (Algebra.ofId k S).comp e ∧
    multiplyCoordinateMap.comp ((Algebra.TensorProduct.map (AlgHom.id k S) s).comp D) = (Algebra.ofId k S).comp e := by
  letI : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing k S
  let P := {f : S →ₐ[k] S // e.comp f = e}
  letI : Group P := unramifiedCoveredPointGroup (A' := A') (S' := S') d hd e e D s he hD hs heD hes
  let X : P := ⟨AlgHom.id k S, AlgHom.comp_id e⟩
  have hl := congrArg Subtype.val (one_mul X)
  have hr := congrArg Subtype.val (mul_one X)
  have hil := congrArg Subtype.val (inv_mul_cancel X)
  have hir := congrArg Subtype.val (mul_inv_cancel X)
  let u := (Algebra.ofId k S).comp e
  change (tensorPoint u (AlgHom.id k S)).comp D = AlgHom.id k S at hl
  change (tensorPoint (AlgHom.id k S) u).comp D = AlgHom.id k S at hr
  change (tensorPoint ((AlgHom.id k S).comp s) (AlgHom.id k S)).comp D = u at hil
  change (tensorPoint (AlgHom.id k S) ((AlgHom.id k S).comp s)).comp D = u at hir
  rw [AlgHom.id_comp] at hil hir
  have hL : (Algebra.TensorProduct.lid k S).toAlgHom.comp
      (Algebra.TensorProduct.map e (AlgHom.id k S)) = tensorPoint u (AlgHom.id k S) := by
    apply Algebra.TensorProduct.ext'
    intro x y
    simp only [u, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      AlgEquiv.coe_algHom, Algebra.TensorProduct.lid_tmul, Algebra.smul_def, tensorPoint_tmul, Algebra.ofId_apply]
  have hR : (Algebra.TensorProduct.rid k k S).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id k S) e) = tensorPoint (AlgHom.id k S) u := by
    apply Algebra.TensorProduct.ext'
    intro x y
    simp only [u, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      AlgEquiv.coe_algHom, Algebra.TensorProduct.rid_tmul, Algebra.smul_def, tensorPoint_tmul,
      Algebra.ofId_apply, mul_comm]
  have hIL : (multiplyCoordinateMap (k := k)).comp (Algebra.TensorProduct.map s (AlgHom.id k S)) =
      tensorPoint s (AlgHom.id k S) := by
    apply Algebra.TensorProduct.ext'
    intro x y
    simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      multiplyCoordinateMap_tmul, tensorPoint_tmul]
  have hIR : (multiplyCoordinateMap (k := k)).comp (Algebra.TensorProduct.map (AlgHom.id k S) s) =
      tensorPoint (AlgHom.id k S) s := by
    apply Algebra.TensorProduct.ext'
    intro x y
    simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      multiplyCoordinateMap_tmul, tensorPoint_tmul]
  refine ⟨?_, ?_, by rw [← AlgHom.comp_assoc, hIL]; exact hil,
    by rw [← AlgHom.comp_assoc, hIR]; exact hir⟩
  · apply AlgHom.ext
    intro x
    apply (Algebra.TensorProduct.lid k S).injective
    exact (AlgHom.congr_fun hL (D x)).trans ((AlgHom.congr_fun hl x).trans
      ((Algebra.TensorProduct.lid k S).apply_symm_apply x).symm)
  · apply AlgHom.ext
    intro x
    apply (Algebra.TensorProduct.rid k k S).injective
    exact (AlgHom.congr_fun hR (D x)).trans ((AlgHom.congr_fun hr x).trans
      ((Algebra.TensorProduct.rid k k S).apply_symm_apply x).symm)

set_option maxHeartbeats 1700000 in
/-- Associativity at the three universal affine points gives the coproduct identity. -/
theorem coassociativity_of_unramifiedOperations (d : A) [IsLocalization.Away d A']
    [IsLocalization.Away (algebraMap A S d) S'] (hd : ε₀ d ≠ 0)
    (e : S →ₐ[k] k) (D : S →ₐ[k] S ⊗[k] S) (s : S →ₐ[k] S)
    (he : e.comp ι₀ = ε₀)
    (hD : D.comp ι₀ = (Algebra.TensorProduct.map ι₀ ι₀).comp (Bialgebra.comulAlgHom k A))
    (hs : s.comp ι₀ = AlgHom.comp ι₀ (hopfAntipodeAlgHom k A))
    (heD : (tensorPoint e e).comp D = e) (hes : e.comp s = e) :
    (Algebra.TensorProduct.assoc k S S S).toAlgHom.comp
      ((Algebra.TensorProduct.map D (AlgHom.id k S)).comp D) =
        (Algebra.TensorProduct.map (AlgHom.id k S) D).comp D := by
  let R := S ⊗[k] S
  let T := S ⊗[k] R
  letI : IsDomain R := tensorProduct_isDomain_of_isAlgClosed
  letI : IsDomain T := tensorProduct_isDomain_of_isAlgClosed
  letI : Algebra.FiniteType S R := Algebra.FiniteType.baseChange (R := k) S
  letI : Algebra.FiniteType k R := Algebra.FiniteType.trans (S := S) inferInstance inferInstance
  letI : Algebra.FiniteType S T := Algebra.FiniteType.baseChange (R := k) S
  letI : Algebra.FiniteType k T := Algebra.FiniteType.trans (S := S) inferInstance inferInstance
  letI : IsNoetherianRing T := Algebra.FiniteType.isNoetherianRing k T
  let p : T →ₐ[k] k := tensorPoint e (tensorPoint e e)
  have hp (a : S) (b : R) : p (a ⊗ₜ[k] b) = e a * tensorPoint e e b :=
    tensorPoint_tmul e (tensorPoint e e) a b
  let j : R →ₐ[k] T := Algebra.TensorProduct.includeRight
  let l : S →ₐ[k] T := Algebra.TensorProduct.includeLeft
  let m : S →ₐ[k] T := j.comp Algebra.TensorProduct.includeLeft
  let r : S →ₐ[k] T := j.comp Algebra.TensorProduct.includeRight
  let P := {f : S →ₐ[k] T // p.comp f = e}
  letI : Group P := unramifiedCoveredPointGroup (A' := A') (S' := S') d hd e p D s he hD hs heD hes
  let X : P := ⟨l, AlgHom.ext fun a => by
    change p (a ⊗ₜ[k] (1 : R)) = e a
    rw [hp, map_one, mul_one]⟩
  let Y : P := ⟨m, AlgHom.ext fun a => by
    change p ((1 : S) ⊗ₜ[k] (a ⊗ₜ[k] (1 : S))) = e a
    rw [hp, tensorPoint_tmul, map_one, mul_one, one_mul]⟩
  let Z : P := ⟨r, AlgHom.ext fun a => by
    change p ((1 : S) ⊗ₜ[k] ((1 : S) ⊗ₜ[k] a)) = e a
    simp only [hp, tensorPoint_tmul, map_one, one_mul]⟩
  have hMR : tensorPoint m r = j := by
    apply Algebra.TensorProduct.ext'
    intro a b
    rw [tensorPoint_tmul]
    change j (a ⊗ₜ[k] (1 : S)) * j ((1 : S) ⊗ₜ[k] b) = _
    rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have hLMR : tensorPoint l (tensorPoint m r) = AlgHom.id k T := by
    rw [hMR]
    apply Algebra.TensorProduct.ext'
    intro a b
    rw [tensorPoint_tmul]
    change (a ⊗ₜ[k] (1 : R)) * ((1 : S) ⊗ₜ[k] b) = a ⊗ₜ[k] b
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have hAssoc : tensorPoint (tensorPoint l m) r = (Algebra.TensorProduct.assoc k S S S).toAlgHom := by
    apply AlgHom.ext
    intro x
    rw [tensorPoint_assoc, hLMR]
    rfl
  have hLeft :
      (tensorPoint (tensorPoint l m) r).comp (Algebra.TensorProduct.map D (AlgHom.id k S)) =
        tensorPoint ((tensorPoint l m).comp D) r := by
    apply Algebra.TensorProduct.ext'
    intro a b
    simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, tensorPoint_tmul]
  have hRight :
      (tensorPoint l (tensorPoint m r)).comp (Algebra.TensorProduct.map (AlgHom.id k S) D) =
        tensorPoint l ((tensorPoint m r).comp D) := by
    apply Algebra.TensorProduct.ext'
    intro a b
    simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, tensorPoint_tmul]
  have h := congrArg Subtype.val (mul_assoc X Y Z)
  change (tensorPoint ((tensorPoint l m).comp D) r).comp D =
    (tensorPoint l ((tensorPoint m r).comp D)).comp D at h
  rwa [← hLeft, ← hRight, hAssoc, hLMR, AlgHom.comp_assoc, AlgHom.id_comp] at h

set_option maxHeartbeats 1300000 in
/-- Regular compatible operations, preserving the chosen identity, endow the cover with its Hopf structure. -/
def hopfAlgebraOfUnramifiedOperations (d : A) [IsLocalization.Away d A']
    [IsLocalization.Away (algebraMap A S d) S'] (hd : ε₀ d ≠ 0)
    (e : S →ₐ[k] k) (D : S →ₐ[k] S ⊗[k] S) (s : S →ₐ[k] S)
    (he : e.comp ι₀ = ε₀)
    (hD : D.comp ι₀ = (Algebra.TensorProduct.map ι₀ ι₀).comp (Bialgebra.comulAlgHom k A))
    (hs : s.comp ι₀ = AlgHom.comp ι₀ (hopfAntipodeAlgHom k A))
    (heD : (tensorPoint e e).comp D = e) (hes : e.comp s = e) : HopfAlgebra k S :=
  let h :=
    counitAndAntipode_of_unramifiedOperations (A' := A') (S' := S') d hd e D s he hD hs heD hes
  hopfAlgebraOfCoordinateMaps D e s
    (coassociativity_of_unramifiedOperations (A' := A') (S' := S') d hd e D s he hD hs heD hes)
    h.1 h.2.1 h.2.2.1 h.2.2.2

end EValuesFactorization
