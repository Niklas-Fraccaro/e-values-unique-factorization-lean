import EValuesFactorization.RefinedConnectedCoverPoint
import EValuesFactorization.AdjoinedLogCoverPoint
import EValuesFactorization.ConnectedProductTorsor
import EValuesFactorization.PolynomialLogAdjoining
import FormalMatrixLogRemoval

/-! The selected upper point on the common ramified logarithmic base. -/

noncomputable section

namespace EValuesFactorization

open StrictEUnit WideE LaurentPolynomial
open scoped LaurentSeries TensorProduct Polynomial

set_option synthInstance.maxHeartbeats 110000
attribute [local instance 2000] Algebra.toModule

variable {k H : Type} [Field k] [CharZero k] [CommRing H]
  [HopfAlgebra k H] [IsDomain H] [Algebra.FiniteType k H]

local notation "B" => LaurentPolynomial k
local notation "S" => B ⊗[k] H
local notation "F" => RatFunc (LaurentSeries k)
local notation "Q" => Polynomial B
local notation "P" => Q ⊗[B] S
local notation "L" => (Algebra.TensorProduct.includeLeft : B →ₐ[k] S)

local instance (priority := 4000) refinedCoverLaurentProductAlgebra : Algebra B S :=
  Algebra.TensorProduct.leftAlgebra
private abbrev refinedCoverLogProductRing : CommRing P :=
  Algebra.TensorProduct.instCommRing («R» := B) (A := Q) («B» := S)
attribute [local instance 4000] refinedCoverLogProductRing
local instance (priority := 4000) refinedCoverLogProductAlgebra : Algebra Q P :=
  Algebra.TensorProduct.leftAlgebra («R» := B) («S» := Q) (A := Q) («B» := S)
local instance (priority := 4000) refinedCoverLogProductGroundAlgebra : Algebra k P :=
  Algebra.TensorProduct.leftAlgebra («R» := B) («S» := k) (A := Q) («B» := S)
local instance (priority := 4000) refinedCoverLaurentSelfModule : Module S S := Semiring.toModule
local instance (priority := 4000) refinedCoverLogSelfModule : Module P P := Semiring.toModule

omit [CharZero k] in
private theorem formalCoverLogDerivation_C (N : ℕ) (b : B) :
    manuscriptBaseDerivation N (Polynomial.C b) =
      Polynomial.C (((N : k)⁻¹ • (WideE.laurentEulerDerivation (K := k)) : Derivation k B B) b) := by
  apply Polynomial.ext
  intro t
  apply Finsupp.ext
  intro n
  rw [manuscriptBaseDerivation_coeff]
  cases t with
  | zero =>
    simp only [Nat.zero_add, Polynomial.coeff_C_succ, Finsupp.zero_apply, zero_mul,
      zero_add, Polynomial.coeff_C_zero, Derivation.smul_apply]
    change ((N : k)⁻¹ * (n : k)) * b n = (N : k)⁻¹ * (WideE.laurentEulerDerivation b) n
    rw [WideE.laurentEulerDerivation_coeff, mul_assoc]
  | succ t =>
    simp only [Nat.add_one, Polynomial.coeff_C_succ, Finsupp.zero_apply, zero_mul, mul_zero, add_zero]

set_option maxHeartbeats 1700000 in
set_option synthInstance.maxHeartbeats 85000 in
/-- The marked upper point extends to the given Kummer refinement and the
literal logarithm, with its differential coaction and its old evaluation
preserved under that same extension. -/
theorem exists_refinedAdjoinedCoverPoint
    {N r : ℕ} (hN : 0 < N) (hr : 0 < r)
    (D : Derivation k S S) (p : S →ₐ[k] F) (hp : Function.Injective p)
    (hpD : ∀ a, formalAmbientDerivation N hN.ne' (p a) = p (D a))
    (hCo : ∀ a, tensorDerivation D (productConstantCoaction k B H a) =
      productConstantCoaction k B H (D a))
    (hMark : p (L (T 1)) = formalBaseEmbedding (Polynomial.C (kummerAlgHom k r (T 1))))
    (hTrans : Function.Injective (Polynomial.eval₂RingHom p.toRingHom (RatFunc.X : F))) :
    ∃ (X : AffineHopfTorsor k Q P H) (Drel : Derivation k P P)
      (aRel : S →ₐ[k] P) (pRel : P →ₐ[k] F),
      Function.Injective pRel ∧ pRel.comp aRel = p ∧
      (∀ a, pRel (algebraMap Q P a) = formalBaseEmbedding a) ∧
      (∀ a, formalAmbientDerivation N hN.ne' (pRel a) = pRel (Drel a)) ∧
      (∀ a, tensorDerivation Drel (X.coaction a) = X.coaction (Drel a)) ∧
      ∀ a, X.coaction (aRel a) =
        Algebra.TensorProduct.map aRel (AlgHom.id k H) (productConstantCoaction k B H a) := by
  let g : B →ₐ[k] F := formalBaseEmbedding.comp Polynomial.CAlgHom
  let d : Derivation k F F := formalAmbientDerivation N hN.ne'
  let f : S →ₐ[k] S := Algebra.TensorProduct.map (kummerAlgHom k r) (AlgHom.id k H)
  obtain ⟨D', p', hp', hP, hG, _, hPDer, hCo'⟩ :=
    exists_refinedConnectedCoverPoint hr D d p hp hpD hCo g hMark.symm
  let dB : Derivation k B B := (N : k)⁻¹ • (WideE.laurentEulerDerivation (K := k))
  have hg (b : B) : d (g b) = g (dB b) := by
    change d (formalBaseEmbedding (Polynomial.C b)) = formalBaseEmbedding (Polynomial.C (dB b))
    rw [formalBaseEmbedding_differential N hN.ne', formalCoverLogDerivation_C]
  have hD (b : B) : D' (algebraMap B S b) = algebraMap B S (dB b) := by
    have hG' (a : B) : p' (algebraMap B S a) = g a := AlgHom.congr_fun hG a
    apply hp'
    calc
      p' (D' (algebraMap B S b)) = d (p' (algebraMap B S b)) := (hPDer _).symm
      _ = d (g b) := congrArg d (hG' b)
      _ = g (dB b) := hg b
      _ = p' (algebraMap B S (dB b)) := (hG' _).symm
  letI : SMul k B := (inferInstance : Algebra k B).toSMul
  letI : SMul k S := (inferInstance : Algebra k S).toSMul
  letI : SMul B S := refinedCoverLaurentProductAlgebra.toSMul
  letI : IsScalarTower k B S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : SMul k F := (inferInstance : Algebra k F).toSMul
  letI : Algebra B F := g.toAlgebra
  letI : SMul B F := g.toAlgebra.toSMul
  letI : IsScalarTower k B F := IsScalarTower.of_algHom g
  let w : S →ₐ[B] F := {p'.toRingHom with commutes' := fun a => AlgHom.congr_fun hG a}
  have hW : w.restrictScalars k = p' := AlgHom.ext fun _ => rfl
  have hTrans' : Function.Injective (Polynomial.eval₂RingHom w.toRingHom (RatFunc.X : F)) := by
    let K := KummerExtension k r
    let Sr := K ⊗[k] H
    let w' : Sr →+* F := w.toRingHom
    letI : Module.Finite B K := KummerExtension.finite k r hr
    letI : Algebra.Etale B K := KummerExtension.etale k r hr
    letI : Algebra S Sr := f.toAlgebra
    letI : Module S Sr := Algebra.toModule
    letI : Module.Finite S Sr := (tensorLeft_finiteEtale (K := k) (A := B) («B» := K) (C := H)).1
    letI : IsDomain Sr := centralKummerProduct_isDomain H
    have hComp : w'.comp (algebraMap S Sr) = p.toRingHom := congrArg AlgHom.toRingHom hP
    exact polynomial_eval₂_injective_of_finite_coefficients (A := S) («B» := Sr) w' (RatFunc.X : F)
      (by rw [hComp]; exact hTrans)
  have hEval : ((Polynomial.aeval (RatFunc.X : F) : Q →ₐ[B] F).restrictScalars k) = formalBaseEmbedding := by
    apply AlgHom.coe_ringHom_injective
    apply Polynomial.ringHom_ext
    · intro a
      exact Polynomial.aeval_C _ _
    · exact (Polynomial.aeval_X _).trans formalBaseEmbedding_X.symm
  let dQ : Derivation k Q Q := manuscriptBaseDerivation N
  have hQ (b : B) : dQ (algebraMap B Q b) = algebraMap B Q (dB b) := formalCoverLogDerivation_C N b
  have hLog (b : Q) : d ((Polynomial.aeval (RatFunc.X : F) : Q →ₐ[B] F) b) =
      (Polynomial.aeval (RatFunc.X : F) : Q →ₐ[B] F) (dQ b) := by
    change d (((Polynomial.aeval (RatFunc.X : F) : Q →ₐ[B] F).restrictScalars k) b) =
      ((Polynomial.aeval (RatFunc.X : F) : Q →ₐ[B] F).restrictScalars k) (dQ b)
    rw [hEval]
    exact formalBaseEmbedding_differential N hN.ne' b
  obtain ⟨U, hU⟩ := exists_connectedProductTorsor (k := k) (H := H) («B» := B)
  have hU' (a : S) : tensorDerivation D' (U.coaction a) = U.coaction (D' a) := by
    change tensorDerivation D' ((U.coaction.restrictScalars k) a) = (U.coaction.restrictScalars k) (D' a)
    rw [hU]
    exact hCo' a
  obtain ⟨pRel, hInj, hOld, hBase, hDer, hX, hIncl⟩ :=
    exists_adjoinedLogCoverPoint U dB D' dQ d hD hQ hU' w (RatFunc.X : F) hTrans'
      (fun a => hPDer a) hLog
  let X := U.baseChange (A := Q)
  let i := (Algebra.TensorProduct.includeRight : S →ₐ[B] P).restrictScalars k
  refine ⟨X, _, i.comp f, pRel, hInj, ?_, ?_, hDer, hX, ?_⟩
  · rw [← AlgHom.comp_assoc, hOld, hW]
    exact hP
  · intro a
    exact (hBase a).trans (AlgHom.congr_fun hEval a)
  · intro a
    have h := hIncl (f a)
    change X.coaction (i (f a)) = Algebra.TensorProduct.map i (AlgHom.id k H)
      ((U.coaction.restrictScalars k) (f a)) at h
    rw [hU] at h
    have hNatural : productConstantCoaction k B H (f a) =
        Algebra.TensorProduct.map f (AlgHom.id k H) (productConstantCoaction k B H a) :=
      productConstantCoaction_natural (kummerAlgHom k r) (BialgHom.id k H) a
    rw [hNatural] at h
    change X.coaction (i (f a)) =
      ((Algebra.TensorProduct.map i (AlgHom.id k H)).comp
        (Algebra.TensorProduct.map f (AlgHom.id k H))) (productConstantCoaction k B H a) at h
    rwa [← Algebra.TensorProduct.map_comp, AlgHom.id_comp] at h

end EValuesFactorization
