import EValuesFactorization.TateLaurentTaylor
import EValuesFactorization.WideRamificationBaseChange

/-! The formal power cover extends the exact Taylor realization of the old stage. -/

noncomputable section

namespace EValuesFactorization

open StrictEUnit WideE HahnSeries
open scoped LaurentSeries TensorProduct Polynomial WideE

section Formal

variable {k : Type*} [Field k]

local notation "L" => LaurentSeries k

/-- Two formal power covers reduce to one substitution of the product degree. -/
theorem formalLaurentExpand_comp_apply {q m : ℕ} (hq : 0 < q) (hm : 0 < m) (f : L) :
    TateDisk.formalLaurentExpand k m hm (TateDisk.formalLaurentExpand k q hq f) =
      TateDisk.formalLaurentExpand k (q * m) (Nat.mul_pos hq hm) f := by
  have hMul (a : ℤ) : (m : ℤ) * ((q : ℤ) * a) = ((q * m : ℕ) : ℤ) * a := by
    rw [Nat.cast_mul]
    ac_rfl
  apply HahnSeries.ext
  funext n
  by_cases hn : n ∈ Set.range (fun j : ℤ => (m : ℤ) * j)
  · obtain ⟨i, rfl⟩ := hn
    rw [TateDisk.formalLaurentExpand_coeff_mul]
    by_cases hi : i ∈ Set.range (fun j : ℤ => (q : ℤ) * j)
    · obtain ⟨j, rfl⟩ := hi
      rw [TateDisk.formalLaurentExpand_coeff_mul]
      change f.coeff j =
        (TateDisk.formalLaurentExpand k (q * m) (Nat.mul_pos hq hm) f).coeff ((m : ℤ) * ((q : ℤ) * j))
      rw [hMul, TateDisk.formalLaurentExpand_coeff_mul]
    · have hnot : (m : ℤ) * i ∉ Set.range (fun j : ℤ => ((q * m : ℕ) : ℤ) * j) := by
        rintro ⟨j, hj⟩
        apply hi
        exact ⟨j, mul_left_cancel₀ (Int.natCast_ne_zero.mpr hm.ne') ((hMul j).trans hj)⟩
      rw [TateDisk.formalLaurentExpand_coeff_notin_range q hq f hi,
        TateDisk.formalLaurentExpand_coeff_notin_range (q * m) (Nat.mul_pos hq hm) f hnot]
  · have hnot : n ∉ Set.range (fun j : ℤ => ((q * m : ℕ) : ℤ) * j) := by
      rintro ⟨j, hj⟩
      exact hn ⟨(q : ℤ) * j, (hMul j).trans hj⟩
    rw [TateDisk.formalLaurentExpand_coeff_notin_range m hm _ hn,
      TateDisk.formalLaurentExpand_coeff_notin_range (q * m) (Nat.mul_pos hq hm) f hnot]

end Formal

section Actual

local notation "k₀" => WideE.AlgebraicComplex
local notation "R₀" => LaurentPolynomial k₀
local notation "Q" => RamifiedLogBase k₀
local notation "L₀" => RatFunc (LaurentSeries k₀)
local notation "P" => RamifiedRelativeStage k₀

attribute [local instance] Algebra.TensorProduct.rightAlgebra
  Algebra.TensorProduct.right_isScalarTower ramifiedRelativeGroundRightTower
attribute [local instance 3000] wideCommonPrefactorRing wideCommonPrefactorSemiring
  wideCommonPrefactorAddGroup wideCommonPrefactorAddMonoid wideCommonPrefactorAddZero
  wideCommonPrefactorSelfModule wideCommonPrefactorAlgebra wideCommonPrefactorModule
  wideCommonPrefactorScalars wideCommonPrefactorScalarModule wideCommonPrefactorScalarCommutes
attribute [local instance 3200] wideCommonPrefactorScalarAction wideCommonPrefactorLaurentAction
  wideCommonPrefactorTower
attribute [local instance 3500] wideCommonTensorRing wideCommonTensorScalars wideCommonTensorLaurentAlgebra
attribute [local instance 4000] wideCommonTensorNonAssocSemiring wideCommonTensorSemiring
  wideCommonTensorAddCommGroup wideCommonTensorRingStructure
attribute [local instance] StrictEUnit.formalAmbientBaseAlgebra StrictEUnit.formalAmbientBaseTower

set_option synthInstance.maxHeartbeats 85000

/-- Equalities on the two factor inclusions determine a tensor-ring map. -/
theorem tensorRingHom_eq_of_factors {R A B E : Type*}
    [CommRing R] [CommRing A] [CommRing B] [CommRing E] [Algebra R A] [Algebra R B]
    (f g : A ⊗[R] B →+* E)
    (hl : ∀ a : A, f (a ⊗ₜ[R] (1 : B)) = g (a ⊗ₜ[R] (1 : B)))
    (hr : ∀ b : B, f ((1 : A) ⊗ₜ[R] b) = g ((1 : A) ⊗ₜ[R] b))
    (x : A ⊗[R] B) : f x = g x := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul a b =>
    have hprod : a ⊗ₜ[R] b = (a ⊗ₜ[R] (1 : B)) * ((1 : A) ⊗ₜ[R] b) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [hprod, map_mul, map_mul, hl, hr]

set_option maxHeartbeats 650000 in
/-- The literal Taylor series of a prefactor is refined by multiplying its
original ramification degree by the degree of the cover. -/
theorem wideRamifiedTaylor_powerCover {q m : ℕ} (hq : 0 < q) (hm : 0 < m) (s : WidePunctured) :
    TateDisk.formalRatFuncExpand k₀ m hm (wideRamifiedTaylor q hq.ne' s) =
      wideRamifiedTaylor (q * m) (Nat.mul_pos hq hm).ne' s := by
  let l := wideLaurentTaylor s
  have hConst (a : LaurentSeries k₀) :
      TateDisk.formalRatFuncExpand k₀ m hm (RatFunc.C a) =
        RatFunc.C (TateDisk.formalLaurentExpand k₀ m hm a) := by
    rw [← RatFunc.algebraMap_C, TateDisk.formalRatFuncExpand_algebraMap, Polynomial.map_C, RatFunc.algebraMap_C]
  change TateDisk.formalRatFuncExpand k₀ m hm
      (RatFunc.C (TateDisk.formalLaurentExpand k₀ q hq l)) =
    RatFunc.C (TateDisk.formalLaurentExpand k₀ (q * m) (Nat.mul_pos hq hm) l)
  rw [hConst]
  exact congrArg (RatFunc.C : LaurentSeries k₀ →+* L₀) (formalLaurentExpand_comp_apply hq hm l)

set_option maxHeartbeats 1000000 in
/-- The power-cover identity on the original lower stage and the prescribed
refined base determine the exact lower Taylor realization. -/
theorem actualCoverLowerRealization_of_powerCover
    (S : Subalgebra R₀ WidePunctured) {q m : ℕ} (hq : 0 < q) (hm : 0 < m)
    {A : Type} [CommRing A] [Algebra k₀ A] [Algebra (Q (q * m)) A]
    [IsScalarTower k₀ (Q (q * m)) A]
    (j : P (q * m) S →ₐ[Q (q * m)] A) (p : A →ₐ[k₀] L₀)
    (hBase : ∀ b : Q (q * m), p (algebraMap (Q (q * m)) A b) =
      formalBaseEmbedding (b.map (KummerExtension.toLaurent k₀ (q * m)).toRingHom))
    (hNative : ∀ x : P q S, p (j (ramifiedRelativeStageRefinement k₀ (dvd_mul_right q m)
      (AlgHom.id R₀ S) x)) =
        TateDisk.formalRatFuncExpand k₀ m hm (wideCommonRamificationRealization S q hq x))
    (x : P (q * m) S) :
    p (j x) = wideCommonRamificationRealization S (q * m) (Nat.mul_pos hq hm) x := by
  let f := p.toRingHom.comp j.toRingHom
  let g := wideCommonRamificationRealization S (q * m) (Nat.mul_pos hq hm)
  have hl (s : S) : f (s ⊗ₜ[R₀] (1 : Q (q * m))) = g (s ⊗ₜ[R₀] (1 : Q (q * m))) := by
    have h := hNative (s ⊗ₜ[R₀] (1 : Q q))
    change p (j (s ⊗ₜ[R₀] ramifiedLogBaseRefinement k₀ (dvd_mul_right q m) (1 : Q q))) =
      TateDisk.formalRatFuncExpand k₀ m hm (wideCommonRamificationRealization S q hq (s ⊗ₜ[R₀] (1 : Q q))) at h
    rw [map_one, wideCommonRamificationRealization_left, wideRamifiedTaylor_powerCover hq hm] at h
    exact h.trans (wideCommonRamificationRealization_left S (q * m) (Nat.mul_pos hq hm) s).symm
  have hr (b : Q (q * m)) : f ((1 : S) ⊗ₜ[R₀] b) = g ((1 : S) ⊗ₜ[R₀] b) := by
    change p (j (algebraMap (Q (q * m)) (P (q * m) S) b)) = g ((1 : S) ⊗ₜ[R₀] b)
    rw [j.commutes]
    exact (hBase b).trans (wideCommonRamificationRealization_right S (q * m) (Nat.mul_pos hq hm) b).symm
  exact tensorRingHom_eq_of_factors f g.toRingHom hl hr x

end Actual

end EValuesFactorization
