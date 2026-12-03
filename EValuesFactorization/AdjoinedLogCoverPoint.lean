import EValuesFactorization.PVConstantBaseChange
import EValuesFactorization.PolynomialTensorRight
import EValuesFactorization.ProperCoverBaseChangeCoaction

/-! The selected logarithm adjoins to the same connected cover torsor. -/

open scoped TensorProduct Polynomial

namespace EValuesFactorization

open StrictEUnit WideE

noncomputable section

variable {k B A H F : Type*}
  [CommRing k] [CommRing B] [CommRing A] [CommRing H] [CommRing F]
  [Algebra k B] [Algebra k A] [Algebra k F] [Algebra B A] [Algebra B F]
  [IsScalarTower k B A] [IsScalarTower k B F] [HopfAlgebra k H]

local notation "Q" => Polynomial B
local notation "P" => Q ⊗[B] A

set_option maxHeartbeats 850000 in
/-- Evaluation at a transcendental logarithm embeds the scalar extension
of the same cover into the formal field. -/
theorem injective_tensorLogEvaluation (p : A →ₐ[B] F) (x : F)
    (hx : Function.Injective (Polynomial.eval₂RingHom p.toRingHom x)) :
    Function.Injective (Algebra.TensorProduct.lift (Polynomial.aeval x : Q →ₐ[B] F) p
      (fun _ _ => Commute.all _ _)) := by
  let u := Algebra.TensorProduct.comm B Q A
  let v : A ⊗[B] Q ≃ₐ[A] (A ⊗[B] B)[X] := polynomialTensorRightEquiv
  let w := Polynomial.mapAlgEquiv (Algebra.TensorProduct.rid B A A)
  let e := u.trans ((v.trans w).restrictScalars B)
  let E := Polynomial.eval₂AlgHom' p x (fun _ => Commute.all _ _)
  let t := Algebra.TensorProduct.lift (Polynomial.aeval x : Q →ₐ[B] F) p
    (fun _ _ => Commute.all _ _)
  have hC (a : A) (b : B) : e (Polynomial.C b ⊗ₜ[B] a) = Polynomial.C (algebraMap B A b * a) := by
    change w (v (u (Polynomial.C b ⊗ₜ[B] a))) = _
    rw [Algebra.TensorProduct.comm_tmul, polynomialTensorRightEquiv_tmul_C]
    change (Polynomial.C (a ⊗ₜ[B] b)).map (Algebra.TensorProduct.rid B A A).toRingHom = _
    rw [Polynomial.map_C]
    apply congrArg Polynomial.C
    change Algebra.TensorProduct.rid B A A (a ⊗ₜ[B] b) = algebraMap B A b * a
    rw [Algebra.TensorProduct.rid_tmul, Algebra.smul_def]
  have hX : e ((Polynomial.X : Q) ⊗ₜ[B] (1 : A)) = Polynomial.X := by
    change w (v (u ((Polynomial.X : Q) ⊗ₜ[B] (1 : A)))) = _
    rw [Algebra.TensorProduct.comm_tmul, polynomialTensorRightEquiv_one_tmul_X]
    exact Polynomial.map_X _
  have hEq : t = E.comp e.toAlgHom := by
    apply Algebra.TensorProduct.ext
    · apply AlgHom.coe_ringHom_injective
      apply Polynomial.ringHom_ext
      · intro b
        change t (Polynomial.C b ⊗ₜ[B] (1 : A)) = E (e (Polynomial.C b ⊗ₜ[B] (1 : A)))
        rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one, hC, mul_one]
        change (Polynomial.aeval x : Q →ₐ[B] F) (Polynomial.C b) =
          (Polynomial.C (algebraMap B A b)).eval₂ p.toRingHom x
        rw [Polynomial.aeval_C, Polynomial.eval₂_C]
        exact (p.commutes b).symm
      · change t ((Polynomial.X : Q) ⊗ₜ[B] (1 : A)) = E (e ((Polynomial.X : Q) ⊗ₜ[B] (1 : A)))
        rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one, hX]
        change (Polynomial.aeval x : Q →ₐ[B] F) Polynomial.X =
          (Polynomial.X : A[X]).eval₂ p.toRingHom x
        rw [Polynomial.aeval_X, Polynomial.eval₂_X]
    · apply AlgHom.ext
      intro a
      change t ((1 : Q) ⊗ₜ[B] a) = E (e ((1 : Q) ⊗ₜ[B] a))
      rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul, ← Polynomial.C_1, hC, map_one, one_mul]
      change p a = (Polynomial.C a).eval₂ p.toRingHom x
      rw [Polynomial.eval₂_C] <;> rfl
  change Function.Injective t
  rw [hEq]
  exact hx.comp e.injective

set_option maxHeartbeats 1300000 in
/-- The marked log and the original upper point extend to a single
differential point of the relative cover with its connected coaction. -/
theorem exists_adjoinedLogCoverPoint
    (X : AffineHopfTorsor k B A H) (dB : Derivation k B B)
    (D : Derivation k A A) (dQ : Derivation k Q Q) (dF : Derivation k F F)
    (hD : ∀ b, D (algebraMap B A b) = algebraMap B A (dB b))
    (hQ : ∀ b, dQ (algebraMap B Q b) = algebraMap B Q (dB b))
    (hX : ∀ a, tensorDerivation D (X.coaction a) = X.coaction (D a))
    (p : A →ₐ[B] F) (x : F)
    (hx : Function.Injective (Polynomial.eval₂RingHom p.toRingHom x))
    (hp : ∀ a, dF (p a) = p (D a))
    (hLog : ∀ b : Q, dF ((Polynomial.aeval x : Q →ₐ[B] F) b) =
      (Polynomial.aeval x : Q →ₐ[B] F) (dQ b)) :
    let Xrel := X.baseChange (A := Q)
    let Drel := pvBaseChangeDerivation dB D hD dQ hQ
    let aRel := (Algebra.TensorProduct.includeRight : A →ₐ[B] P).restrictScalars k
    ∃ pRel : P →ₐ[k] F, Function.Injective pRel ∧ pRel.comp aRel = p.restrictScalars k ∧
      (∀ b, pRel (algebraMap Q P b) = (Polynomial.aeval x : Q →ₐ[B] F) b) ∧
      (∀ a, dF (pRel a) = pRel (Drel a)) ∧
      (∀ a, tensorDerivation Drel (Xrel.coaction a) = Xrel.coaction (Drel a)) ∧
      ∀ a, Xrel.coaction (aRel a) =
        Algebra.TensorProduct.map aRel (AlgHom.id k H) (X.coaction a) := by
  intro Xrel Drel aRel
  let g : Q →ₐ[B] F := Polynomial.aeval x
  let f : P →ₐ[B] F := Algebra.TensorProduct.lift g p (fun _ _ => Commute.all _ _)
  let pRel := f.restrictScalars k
  refine ⟨pRel, injective_tensorLogEvaluation p x hx, ?_, ?_, ?_, ?_, ?_⟩
  · apply AlgHom.ext
    intro a
    change f ((1 : Q) ⊗ₜ[B] a) = p a
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
  · intro b
    change f (b ⊗ₜ[B] (1 : A)) = g b
    rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
  · exact mixedRelativeTensorDerivation_lift dB dQ D dF hQ hD g p hLog hp
  · exact affineTorsorBaseChange_coaction_differential X dB D hD hX dQ hQ
  · intro a
    have h := coactionBaseChange_map_includeRight X.coaction (AlgHom.id Q P) (AlgHom.id k H) a
    have hid : (AlgHom.id Q P).restrictScalars k = AlgHom.id k P := AlgHom.ext fun _ => rfl
    rw [hid, AlgHom.id_comp, Algebra.TensorProduct.map_id, AlgHom.id_apply] at h
    exact h

end

end EValuesFactorization
