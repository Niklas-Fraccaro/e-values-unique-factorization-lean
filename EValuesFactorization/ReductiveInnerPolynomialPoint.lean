import EValuesFactorization.ReductiveLieAdjointDerivation
import EValuesFactorization.FiniteHopfMatrix
import WideE.HopfAdjointExponential
import WideE.HopfAdjointLieEquiv

/-! A nilpotent derivation of the reductive derived Lie algebra admits a
polynomial-valued point implementing its adjoint exponential. -/

noncomputable section

open LieAlgebra WideE StrictEUnit
open scoped Matrix Polynomial

namespace EValuesFactorization

universe u

variable {k H : Type u} {L ι : Type*} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing H] [HopfAlgebra k H] [LieRing L] [LieAlgebra k L] [Fintype ι] [DecidableEq ι]

omit [IsAlgClosed k] in
/-- Finite exponentials of an intertwined matrix commutator and Lie
derivation give the same action on the faithful Lie matrices. -/
theorem matrixNormalizer_conjugation_eq_derivation_exp
    (ρ : L →ₗ⁅k⁆ Matrix ι ι k) (N : Matrix ι ι k) (hN : IsNilpotent N)
    (D : LieDerivation k L L) (hD : IsNilpotent D.toLinearMap)
    (hAt : ∀ y : L, ρ (D y) = ⁅N, ρ y⁆) (t : k) (y : L) :
    letI : LieAlgebra ℚ L := inferInstanceAs (LieAlgebra ℚ (RestrictScalars ℚ k L))
    IsNilpotent.exp (t • N) * ρ y * IsNilpotent.exp (-(t • N)) =
      ρ (IsNilpotent.exp (t • D.toLinearMap) y) := by
  letI : LieAlgebra ℚ L := inferInstanceAs (LieAlgebra ℚ (RestrictScalars ℚ k L))
  let d := leftAdjointDerivation k (t • N)
  have hd := isNilpotent_leftAdjointDerivation_of_isNilpotent (k := k) (t • N) (hN.smul t)
  have hInter : d.toLinearMap.comp ρ.toLinearMap = ρ.toLinearMap.comp (t • D.toLinearMap) := by
    apply LinearMap.ext
    intro x
    change leftAdjointDerivation k (t • N) (ρ x) = ρ (t • D x)
    rw [leftAdjointDerivation_apply, smul_lie, LieHom.map_smul, hAt]
  have hExp := DFunLike.congr_fun (Module.End.commute_exp_left_of_commute (hD.smul t) hd hInter) y
  change IsNilpotent.exp d.toLinearMap (ρ y) = ρ (IsNilpotent.exp (t • D.toLinearMap) y) at hExp
  rw [← LieDerivation.exp_map_apply d hd] at hExp
  exact (leftAdjointExp_eq_exponential_conjugation (k := k) (t • N) (hN.smul t) (ρ y)).symm.trans hExp

local notation "𝔤" => hopfInvariantDerivations k H
local notation "𝔰" => derivedSeries k 𝔤 1

set_option maxHeartbeats 1500000 in
/-- The finite inner exponential is a regular polynomial-valued point of
the original reductive affine group. At all parameters its adjoint
action on the prescribed derived ideal is exactly the derivation
exponential. -/
theorem exists_hopfPolynomialInnerPoint_of_derivedDerivation
    [FiniteDimensional k 𝔰] [IsKilling k 𝔰]
    {η : Type*} [Fintype η] [DecidableEq η]
    (b : Basis η k (HopfCotangent k H)) (U : FiniteHopfMatrix k H ι) (hU : U.Generates)
    (D : LieDerivation k 𝔰 𝔰) (hD : IsNilpotent D.toLinearMap) :
    letI : LieAlgebra ℚ 𝔰 := inferInstanceAs (LieAlgebra ℚ (RestrictScalars ℚ k 𝔰))
    ∃ p : H →ₐ[k] k[X], (Polynomial.aeval (0 : k)).comp p = Bialgebra.counitAlgHom k H ∧
      (∀ (t : k) (y : 𝔰),
        hopfAdjointInvariantDerivationsLieEquiv b U.matrix U.comul U.counit hU
          ((Polynomial.aeval t).comp p) y.val =
          (IsNilpotent.exp (t • D.toLinearMap) y).val) ∧
      ∀ t u : k, hopfPointMul ((Polynomial.aeval t).comp p) ((Polynomial.aeval u).comp p) =
        (Polynomial.aeval (t + u)).comp p := by
  letI : LieAlgebra ℚ 𝔤 := inferInstanceAs (LieAlgebra ℚ (RestrictScalars ℚ k 𝔤))
  letI : LieAlgebra ℚ 𝔰 := inferInstanceAs (LieAlgebra ℚ (RestrictScalars ℚ k 𝔰))
  obtain ⟨x, hx⟩ := LieDerivation.IsKilling.exists_eq_ad D
  have hAd : LieAlgebra.ad k 𝔰 x = D.toLinearMap := by
    rw [← LieDerivation.coe_ad_apply_eq_ad_apply, hx]
  let M := hopfLieMatrixHom U.matrix.val U.comul
  let ρ := M.comp (derivedSeries k 𝔤 1).incl
  let N := ρ x
  have hN : IsNilpotent N :=
    isNilpotent_matrix_of_isNilpotent_ad ρ derivedSeries_eq_top_of_semisimple x (hAd.symm ▸ hD)
  have hOne : U.matrix.val.map (Bialgebra.counitAlgHom k H) = 1 :=
    Matrix.ext fun i j => (U.counit i j).trans Matrix.one_apply.symm
  have hConn : matrixDerivative x.val.val U.matrix.val = U.matrix.val * (algebraMap k H).mapMatrix N :=
    Matrix.ext fun i j => hopfInvariantDerivation_matrixCoefficient U.matrix.val U.comul x.val i j
  obtain ⟨p, hp, hp₀⟩ := exists_hopfPolynomialPoint_matrixExponential U.matrix.val hU hOne
    x.val.val N hN hConn
  have hEval (t : k) : (U.matrix.val.map p).map (Polynomial.aeval t) = IsNilpotent.exp (t • N) := by
    rw [hp, polynomialMatrixExponential_eval N hN]
  have hMul (t u : k) : hopfPointMul ((Polynomial.aeval t).comp p) ((Polynomial.aeval u).comp p) =
      (Polynomial.aeval (t + u)).comp p := by
    letI : Group (H →ₐ[k] k) := hopfPointGroup
    let Φ := hopfPointMatrix (A := k) U.matrix U.comul U.counit
    let a (x : k) := (Polynomial.aeval x).comp p
    have hVal (x : k) : (Φ (a x)).val = IsNilpotent.exp (x • N) := hEval x
    have hV : (Φ (a t * a u)).val = (Φ (a (t + u))).val := by
      rw [map_mul]
      change (Φ (a t)).val * (Φ (a u)).val = _
      rw [hVal, hVal, hVal, add_smul,
        IsNilpotent.exp_add_of_commute (((Commute.refl N).smul_left t).smul_right u) (hN.smul t) (hN.smul u)]
    apply AlgHom.ext_of_adjoin_eq_top hU
    rintro _ ⟨⟨i, j⟩, rfl⟩
    exact congrArg (fun X : Matrix ι ι k => X i j) hV
  refine ⟨p, hp₀, fun t y => ?_, hMul⟩
  let Z := t • x.val
  have htN : IsNilpotent (hopfLieMatrix U.matrix.val Z) := by
    change IsNilpotent (M (t • x.val))
    rw [LieHom.map_smul]
    exact hN.smul t
  obtain ⟨hZ, p', hp', hPoint⟩ :=
    exists_hopfPoint_lieAdjointExp_with_matrix U.matrix U.comul U.counit hU Z htN
  have hSame : (Polynomial.aeval t).comp p = p' := by
    apply AlgHom.ext_of_adjoin_eq_top hU
    rintro _ ⟨⟨i, j⟩, rfl⟩
    have h₁ : (hopfPointMatrix U.matrix U.comul U.counit p').val = IsNilpotent.exp (t • N) := by
      change (hopfPointMatrix U.matrix U.comul U.counit p').val = IsNilpotent.exp (M Z) at hp'
      rwa [show M Z = t • N from LieHom.map_smul M t x.val] at hp'
    exact congrArg (fun A : Matrix ι ι k => A i j) ((hEval t).trans h₁.symm)
  rw [hSame, hopfAdjointInvariantDerivationsLieEquiv_apply]
  let E := hopfLieVectorInvariantDerivations (k := k) (H := H)
  rw [hPoint (E.symm y.val), E.apply_symm_apply]
  let d := leftAdjointDerivation k Z
  let m := (derivedSeries k 𝔤 1).incl.toLinearMap
  have hInter : d.toLinearMap.comp m = m.comp (t • D.toLinearMap) := by
    apply LinearMap.ext
    intro z
    change leftAdjointDerivation k (t • x.val) z.val = t • (D z).val
    rw [leftAdjointDerivation_apply, smul_lie]
    exact congrArg (fun z : 𝔰 => t • z.val) (DFunLike.congr_fun hAd z)
  have h := DFunLike.congr_fun (Module.End.commute_exp_left_of_commute (hD.smul t) hZ hInter) y
  exact (LieDerivation.exp_map_apply d hZ y.val).trans h

end EValuesFactorization
