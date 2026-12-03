import EValuesFactorization.AbsoluteRelativeTensorChart
import EValuesFactorization.KummerLogDeckChart

/-! The relative stage chart and the actual Kummer–logarithmic base chart
give the polynomial branches of the absolute tensor square. -/

noncomputable section

open WideE
open scoped TensorProduct Polynomial

namespace EValuesFactorization

variable {k S H : Type*} [Field k] {q : ℕ} [CommRing S] [CommRing H]
  [Algebra (LaurentPolynomial k) S] [Algebra k S] [IsScalarTower k (LaurentPolynomial k) S]
  [Algebra k H]

local notation "R" => LaurentPolynomial k
local notation "Q" => (KummerExtension k q)[X]
local notation "P" => S ⊗[R] Q

local instance absoluteStageRightAlgebra : Algebra Q P :=
  Algebra.TensorProduct.rightAlgebra

local instance absoluteStageRightTower : IsScalarTower R Q P :=
  Algebra.TensorProduct.right_isScalarTower

local notation "T" => P ⊗[Q] P
local notation "J" => P ⊗[k] H
local notation "D" => Q ⊗[R] Q

local instance absoluteStageScalarAlgebra : Algebra k P :=
  Algebra.TensorProduct.leftAlgebra

local instance absoluteStageTensorRing : CommRing T :=
  Algebra.TensorProduct.instCommRing

local instance absoluteStageGroupTensorRing : CommRing J :=
  Algebra.TensorProduct.instCommRing

local instance (priority := 2500) absoluteStageTensorStageAlgebra : Algebra P T :=
  Algebra.TensorProduct.leftAlgebra

local instance (priority := 2500) absoluteStageGroupTensorAlgebra : Algebra P J :=
  Algebra.TensorProduct.leftAlgebra

local instance (priority := 2500) absoluteStageFullTensorAlgebra : Algebra P (P ⊗[R] P) :=
  Algebra.TensorProduct.leftAlgebra

local instance absoluteStageTensorBaseAlgebra : Algebra Q T :=
  Algebra.TensorProduct.instAlgebra

local instance absoluteStageBaseTensorLeftAlgebra : Algebra Q D :=
  Algebra.TensorProduct.leftAlgebra

local instance absoluteStageTotalTensorRing : CommRing (T ⊗[Q] D) :=
  Algebra.TensorProduct.instCommRing

local instance absoluteStageTensorTower : IsScalarTower Q P T :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

section Polynomial

variable {A C : Type*} [CommRing A] [CommRing C] [Algebra A C]

private def polynomialBaseChangeFromRight : C ⊗[A] A[X] ≃ₐ[C] C[X] :=
  polynomialTensorRightEquiv.trans (Polynomial.mapAlgEquiv (Algebra.TensorProduct.rid A C C))

private theorem polynomialBaseChangeFromRight_tmul (c : C) (p : A[X]) :
    polynomialBaseChangeFromRight (c ⊗ₜ[A] p) =
      Polynomial.C c * p.map (algebraMap A C) := by
  let e : C ⊗[A] A[X] ≃ₐ[C] C[X] := polynomialBaseChangeFromRight
  let f : A[X] →ₐ[A] C[X] :=
    (e.toAlgHom.restrictScalars A).comp Algebra.TensorProduct.includeRight
  have hf : f.toRingHom = Polynomial.mapRingHom (algebraMap A C) := by
    apply Polynomial.ringHom_ext
    · intro a
      change (Polynomial.mapAlgEquiv (Algebra.TensorProduct.rid A C C))
        (polynomialTensorRightEquiv ((1 : C) ⊗ₜ[A] Polynomial.C a)) = _
      rw [polynomialTensorRightEquiv_tmul_C]
      change (Polynomial.C ((1 : C) ⊗ₜ[A] a)).map (Algebra.TensorProduct.rid A C C).toRingHom =
        (Polynomial.C a).map (algebraMap A C)
      rw [Polynomial.map_C, Polynomial.map_C]
      change Polynomial.C (a • (1 : C)) = Polynomial.C (algebraMap A C a)
      rw [Algebra.smul_def, mul_one]
    · change (Polynomial.mapAlgEquiv (Algebra.TensorProduct.rid A C C))
        (polynomialTensorRightEquiv ((1 : C) ⊗ₜ[A] (Polynomial.X : A[X]))) = _
      rw [polynomialTensorRightEquiv_one_tmul_X]
      simp
  have hTensor : c ⊗ₜ[A] p =
      (c ⊗ₜ[A] (1 : A[X])) * ((1 : C) ⊗ₜ[A] p) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  change e (c ⊗ₜ[A] p) = _
  rw [hTensor]
  change e ((algebraMap C (C ⊗[A] A[X]) c) * ((1 : C) ⊗ₜ[A] p)) = _
  rw [map_mul, e.commutes]
  exact congrArg (Polynomial.C c * ·) (RingHom.congr_fun hf p)

end Polynomial

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 125000 in
/-- The absolute chart uses the existing relative chart on its coefficients.
The branch parameter acts only on the second ramified base coordinate. -/
theorem exists_absoluteStageDeckChart
    (hq : 0 < q) (ζ : k) (hζ : IsPrimitiveRoot ζ q)
    (eRel : T ≃ₐ[P] J) :
    ∃ (eBase : (Q ⊗[R] Q) ≃ₐ[Q] (Fin q → Q[X]))
      (eAbs : (P ⊗[R] P) ≃ₐ[P] (Fin q → J[X])),
      (∀ (p : P) (s : S) (a : Q) (i : Fin q),
        eAbs (p ⊗ₜ[R] (s ⊗ₜ[R] a)) i =
          Polynomial.C (eRel (p ⊗ₜ[Q] (s ⊗ₜ[R] (1 : Q)))) *
            (eBase ((1 : Q) ⊗ₜ[R] a) i).map
              ((eRel : T →ₐ[P] J).toRingHom.comp (algebraMap Q T))) ∧
      ∀ (p b : P) (i : Fin q) (x : k),
        (eAbs (p ⊗ₜ[R] b) i).eval (algebraMap k J x) =
          eRel (p ⊗ₜ[Q] ramifiedRelativeDeck k (kummerLogDeckUnit hq ζ hζ i)
            (kummerLogDeckUnit_pow hq ζ hζ i) x b) := by
  obtain ⟨eBase, hBaseC, hBaseX⟩ := exists_kummerLogDeckChart hq ζ hζ
  let e₀ : (P ⊗[R] P) ≃ₐ[P] T ⊗[Q] (Q ⊗[R] Q) := absoluteRelativeTensorEquiv
  let e₁ : (T ⊗[Q] (Q ⊗[R] Q)) ≃ₐ[P] T ⊗[Q] (Fin q → Q[X]) :=
    Algebra.TensorProduct.congr (AlgEquiv.refl : T ≃ₐ[P] T) eBase
  let e₂ := Algebra.TensorProduct.piRight Q P T (fun _ : Fin q => Q[X])
  let e₃ := AlgEquiv.piCongrRight (fun _ : Fin q =>
    ((polynomialBaseChangeFromRight (A := Q) (C := T)).restrictScalars P).trans
      (Polynomial.mapAlgEquiv eRel))
  let eAbs := e₀.trans (e₁.trans (e₂.trans e₃))
  let m := eRel.toRingHom.comp (algebraMap Q T)
  have hTensor (p : P) (s : S) (a : Q) (i : Fin q) :
      eAbs (p ⊗ₜ[R] (s ⊗ₜ[R] a)) i =
        Polynomial.C (eRel (p ⊗ₜ[Q] (s ⊗ₜ[R] (1 : Q)))) * (eBase ((1 : Q) ⊗ₜ[R] a) i).map m := by
    let x := p ⊗ₜ[Q] (s ⊗ₜ[R] (1 : Q))
    let z := (1 : Q) ⊗ₜ[R] a
    change e₃ (e₂ (e₁ (e₀ (p ⊗ₜ[R] (s ⊗ₜ[R] a))))) i = _
    rw [show e₀ (p ⊗ₜ[R] (s ⊗ₜ[R] a)) = x ⊗ₜ[Q] z from absoluteRelativeTensorEquiv_tmul p s a]
    change e₃ (e₂ (x ⊗ₜ[Q] eBase z)) i = _
    rw [Algebra.TensorProduct.piRight_tmul]
    change Polynomial.mapAlgEquiv eRel
        (polynomialBaseChangeFromRight (x ⊗ₜ[Q] eBase z i)) = _
    rw [polynomialBaseChangeFromRight_tmul]
    change (Polynomial.C x * (eBase z i).map (algebraMap Q T)).map eRel.toRingHom = _
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_map]
    rfl
  have hm (a : Q) : m a = eRel ((1 : P) ⊗ₜ[Q] ((1 : S) ⊗ₜ[R] a)) := by
    change eRel (algebraMap Q T a) = _
    rw [Algebra.TensorProduct.algebraMap_apply']
    rfl
  have hm₀ (x : k) : m (algebraMap k Q x) = algebraMap k J x := by
    have hP : (1 : S) ⊗ₜ[R] algebraMap k Q x = algebraMap k P x := by
      rw [IsScalarTower.algebraMap_apply k R P, Algebra.TensorProduct.algebraMap_apply',
        ← IsScalarTower.algebraMap_apply k R Q]
    change eRel (((1 : S) ⊗ₜ[R] algebraMap k Q x) ⊗ₜ[Q] (1 : P)) = _
    rw [hP]
    exact eRel.commutes (algebraMap k P x)
  refine ⟨eBase, eAbs, hTensor, fun p b i x => ?_⟩
  let d := ramifiedLogDeck k (kummerLogDeckUnit hq ζ hζ i) (kummerLogDeckUnit_pow hq ζ hζ i) x
  induction b using TensorProduct.induction_on with
  | zero => simp only [map_zero, TensorProduct.tmul_zero, Pi.zero_apply, Polynomial.eval_zero]
  | add a b ha hb => simp only [map_add, TensorProduct.tmul_add, Pi.add_apply, Polynomial.eval_add, ha, hb]
  | tmul s a =>
    rw [hTensor, Polynomial.eval_mul, Polynomial.eval_C, ← hm₀, Polynomial.eval_map, Polynomial.eval₂_hom,
      kummerLogDeckChart_eval hq ζ hζ eBase hBaseC hBaseX, hm, ← map_mul, ramifiedRelativeDeck_tmul]
    change eRel ((p ⊗ₜ[Q] (s ⊗ₜ[R] (1 : Q))) * ((1 : P) ⊗ₜ[Q] ((1 : S) ⊗ₜ[R] d a))) =
      eRel (p ⊗ₜ[Q] (s ⊗ₜ[R] d a))
    simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

end EValuesFactorization
