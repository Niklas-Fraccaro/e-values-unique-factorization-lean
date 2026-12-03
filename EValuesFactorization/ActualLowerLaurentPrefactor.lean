import EValuesFactorization.WideRamificationBaseChange
import EValuesFactorization.StrictFrobeniusAlgebra
import EValuesFactorization.TateLaurentTaylor

/-! Recognizing the literal lower prefactor from an already realized stage. -/

noncomputable section

open NumberField StrictEUnit WideE
open scoped LaurentSeries Matrix TensorProduct WideE

namespace EValuesFactorization

local notation "κ" => WideE.AlgebraicComplex
local notation "R" => LaurentPolynomial κ
local notation "L" => RatFunc κ⸨X⸩

attribute [local instance] StrictEUnit.formalAmbientBaseAlgebra StrictEUnit.formalAmbientBaseTower
attribute [local instance] Algebra.TensorProduct.rightAlgebra
  Algebra.TensorProduct.right_isScalarTower ramifiedRelativeGroundRightTower
attribute [local instance 3000] wideCommonPrefactorRing wideCommonPrefactorSemiring
  wideCommonPrefactorAddGroup wideCommonPrefactorAddMonoid wideCommonPrefactorAddZero
  wideCommonPrefactorSelfModule wideCommonPrefactorAlgebra wideCommonPrefactorModule
  wideCommonPrefactorScalars wideCommonPrefactorScalarModule wideCommonPrefactorScalarCommutes
attribute [local instance 3200] wideCommonPrefactorScalarAction
  wideCommonPrefactorLaurentAction wideCommonPrefactorTower
attribute [local instance 3500] wideCommonTensorRing wideCommonTensorScalars wideCommonTensorLaurentAlgebra
attribute [local instance 4000] wideCommonTensorNonAssocSemiring wideCommonTensorSemiring
  wideCommonTensorAddCommGroup wideCommonTensorRingStructure
attribute [local instance] wideCommonPrefactorNontrivial

local instance lowerCoverTensorMul (S : Subalgebra R WidePunctured) (q : ℕ) :
    Mul (RamifiedRelativeStage κ q S) := (wideCommonTensorRing S q).toMul

set_option synthInstance.maxHeartbeats 90000

set_option maxHeartbeats 1300000 in
/-- Removing finite left and right Laurent-log factors from a realized lower
matrix gives a literal prefactor in the original coefficient chart. -/
theorem exists_wideLaurentTaylor_of_lowerAmbientFactorization
    (S : Subalgebra R WidePunctured) {q : ℕ} (hq : 0 < q)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Y : Matrix ι ι (RamifiedRelativeStage κ q S)) (F : Matrix ι ι κ⸨X⸩)
    (W V : (Matrix ι ι (LaurentLogBase κ))ˣ)
    (hY : Y.map (wideCommonRamificationRealization S q hq).toRingHom =
      W.val.map formalBaseEmbedding.toRingHom *
        F.map ((RatFunc.C : κ⸨X⸩ →+* L).comp (TateDisk.formalLaurentExpand κ q hq)) *
        V.val.map formalBaseEmbedding.toRingHom) :
    ∀ i j, ∃ s : S, wideLaurentTaylor s.val = F i j := by
  let e := KummerExtension.toLaurent κ q
  let φ := wideCommonRamificationRealization S q hq
  let ρ := (formalBaseEmbedding (k := κ)).toRingHom
  let p : LaurentLogBase κ →+* RamifiedRelativeStage κ q S :=
    (Algebra.TensorProduct.includeRight : RamifiedLogBase κ q →ₐ[R] RamifiedRelativeStage κ q S).toRingHom.comp
      (Polynomial.mapRingHom e.symm.toRingHom)
  have hp (x : LaurentLogBase κ) : φ (p x) = ρ x := by
    change φ ((1 : S) ⊗ₜ[R] x.map e.symm.toRingHom) = ρ x
    have hRound : (x.map e.symm.toRingHom).map e.toRingHom = x := by
      apply Polynomial.ext
      intro n
      rw [Polynomial.coeff_map, Polynomial.coeff_map]
      exact e.apply_symm_apply _
    rw [wideCommonRamificationRealization_right, hRound]
    rfl
  let A : Matrix ι ι (RamifiedRelativeStage κ q S) :=
    p.mapMatrix (m := ι) (W⁻¹).val * Y * p.mapMatrix (m := ι) (V⁻¹).val
  let f := (RatFunc.C : κ⸨X⸩ →+* L).comp (TateDisk.formalLaurentExpand κ q hq)
  have hLeft : φ.toRingHom.mapMatrix (p.mapMatrix (W⁻¹).val) = ρ.mapMatrix (W⁻¹).val :=
    Matrix.ext fun i j => hp ((W⁻¹).val i j)
  have hRight : φ.toRingHom.mapMatrix (p.mapMatrix (V⁻¹).val) = ρ.mapMatrix (V⁻¹).val :=
    Matrix.ext fun i j => hp ((V⁻¹).val i j)
  have hA : φ.toRingHom.mapMatrix A = f.mapMatrix F := by
    change (p.mapMatrix (W⁻¹).val * Y * p.mapMatrix (V⁻¹).val).map φ.toRingHom = _
    rw [Matrix.map_mul, Matrix.map_mul]
    change φ.toRingHom.mapMatrix (p.mapMatrix (W⁻¹).val) * φ.toRingHom.mapMatrix Y *
      φ.toRingHom.mapMatrix (p.mapMatrix (V⁻¹).val) = _
    rw [hLeft, hRight, show φ.toRingHom.mapMatrix Y = ρ.mapMatrix W.val * f.mapMatrix F * ρ.mapMatrix V.val from hY]
    calc
      _ = (ρ.mapMatrix (W⁻¹).val * ρ.mapMatrix W.val) * f.mapMatrix F *
          (ρ.mapMatrix V.val * ρ.mapMatrix (V⁻¹).val) := by simp only [mul_assoc]
      _ = _ := by rw [← map_mul ρ.mapMatrix, W.inv_mul, map_one, one_mul,
        ← map_mul ρ.mapMatrix, V.mul_inv, map_one, mul_one]
  let j := wideLaurentTaylor.toRingHom.comp S.toSubring.subtype
  have hz : j (algebraMap R S (LaurentPolynomial.T 1)) = HahnSeries.single 1 1 :=
    wideLaurentTaylor_coordinate
  intro i l
  have hi := congrArg (fun M : Matrix ι ι L => M i l) hA
  exact ramifiedRelativeSeriesMap_exists_scalar_of_eq κ q hq S j hz (A i l) (F i l) hi

set_option maxHeartbeats 850000 in
/-- A strict coefficient chart realizes the same entries as strict Laurent
E-functions. The broad realization also retains every original entry. -/
theorem lowerLaurentPrefactor_realization_of_lowerAmbientFactorization
    (S : Subalgebra R WidePunctured) {q : ℕ} (hq : 0 < q)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Y : Matrix ι ι (RamifiedRelativeStage κ q S)) (F : Matrix ι ι κ⸨X⸩)
    (W V : (Matrix ι ι (LaurentLogBase κ))ˣ)
    (hY : Y.map (wideCommonRamificationRealization S q hq).toRingHom =
      W.val.map formalBaseEmbedding.toRingHom *
        F.map ((RatFunc.C : κ⸨X⸩ →+* L).comp (TateDisk.formalLaurentExpand κ q hq)) *
        V.val.map formalBaseEmbedding.toRingHom) :
    (∀ i j, ∃ u : WidePunctured, wideLaurentTaylor u = F i j) ∧
      (S ≤ strictInWideLaurent → ∀ i j, ∃ u : strictInWideLaurent, wideLaurentTaylor u.val = F i j) := by
  have h := exists_wideLaurentTaylor_of_lowerAmbientFactorization S hq Y F W V hY
  constructor
  · intro i j
    obtain ⟨s, hs⟩ := h i j
    exact ⟨s.val, hs⟩
  · intro hS i j
    obtain ⟨s, hs⟩ := h i j
    exact ⟨⟨s.val, hS s.property⟩, hs⟩

end EValuesFactorization
