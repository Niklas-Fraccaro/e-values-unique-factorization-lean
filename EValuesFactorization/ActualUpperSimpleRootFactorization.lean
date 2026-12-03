import EValuesFactorization.ActualUpperBlockLogarithm
import EValuesFactorization.PrincipalSimpleRootCoordinate
import EValuesFactorization.UnitriangularRootRemoval

/-! Removing a negative simple root factor from an actual upper subgroup point. -/

namespace EValuesFactorization

noncomputable section

open Function LieAlgebra LieAlgebra.IsKilling LieModule WideE
open scoped Matrix Polynomial TensorProduct

universe u

variable {k H : Type u} {L ι : Type*} [Field k] [CharZero k]
  [CommRing H] [HopfAlgebra k H] [Fintype ι] [DecidableEq ι]
  [LieRing L] [LieAlgebra k L] [IsKilling k L] [FiniteDimensional k L]
  {C : LieSubalgebra k L} [C.IsCartanSubalgebra] [IsTriangularizable k C L]

local notation "Φ" => LieAlgebra.IsKilling.rootSystem C
local notation "g" => hopfInvariantDerivations k H
local notation "G" => (H →ₐ[k] k)

set_option maxHeartbeats 3200000 in
/-- An actual strict upper point factors into the selected negative simple
root family and the exponential of a logarithm supported on the other roots. -/
theorem exists_actualUpperSimpleRootFactorization
    (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
    (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => U.val ij.1 ij.2) = ⊤)
    (F : L →ₗ⁅k⁆ g) (hF : Injective F) (b : (Φ).Base) (w : ι → ℤ)
    (hDiag : hopfLieMatrix U.val (F (principalCartanElement b : L)) = Matrix.diagonal (fun i => (w i : k)))
    (hCompl : ∀ D : g, ∃ d z, z ∈ center k g ∧ D = F d + z)
    (r : C.root) (hr : (Φ).root r (principalCartanElement b) = -(2 : k))
    (hrNeg : -(Φ).root r ∈ AddSubmonoid.closure ((Φ).root '' b.support))
    (x : L) (hx : x ∈ rootVectorSpace r) (hx₀ : x ≠ 0)
    (y : k → G) (hy : ∀ t, U.val.map (y t) = IsNilpotent.exp (t • hopfLieMatrix U.val (F x)))
    (p : G) (hp : BlockUnitriangular w (U.val.map p)) :
    letI : Group G := hopfPointGroup
    ∃ (q : G) (t : k) (v : L),
      v ∈ (⨆ j : {j : C.root // j ≠ r ∧ -(Φ).root j ∈ AddSubmonoid.closure ((Φ).root '' b.support)},
        rootVectorSpace j.val) ∧
      IsNilpotent (hopfLieMatrix U.val (F v)) ∧
      U.val.map q = IsNilpotent.exp (hopfLieMatrix U.val (F v)) ∧ p = q * y t := by
  classical
  letI : Group G := hopfPointGroup
  let T := hopfLieMatrixHom U.val hΔ
  let ρ := T.comp F
  let h := principalCartanElement b
  let a := ρ (h : L)
  let B := kostantWeightFiltration (k := k) a 1
  let M (p : G) := U.val.map p
  let cone := AddSubmonoid.closure ((Φ).root '' b.support)
  let N := ⨆ j : {j : C.root // -(Φ).root j ∈ cone}, rootVectorSpace j.val
  have hLog (p : G) (hp : BlockUnitriangular w (M p)) :
      ∃ x ∈ N, IsNilpotent (ρ x) ∧ M p = IsNilpotent.exp (ρ x) := by
    let I := blockUnitriangularIdeal w U.val
    let p' := blockUnitriangularPointLift w U.val p hp
    obtain ⟨x, hx, hn, hEq⟩ :=
      exists_negativeRootLogarithm_of_actualUpper U hΔ hε hGen F b w hDiag hCompl p'
    have hPoint : p'.comp (Ideal.Quotient.mkₐ k I) = p := by
      apply AlgHom.ext
      intro f
      exact blockUnitriangularPointLift_mk w U.val p hp f
    rw [hPoint] at hEq
    exact ⟨x, hx, hn, hEq⟩
  have hFil (z : L) (hz : z ∈ N) : ρ z ∈ B := by
    rw [show N = kostantWeightFiltration (k := k) (h : L) 1 from
      iSup_negativeRootSpaces_eq_principalWeightFiltration b] at hz
    exact lieHom_mem_kostantWeightFiltration ρ (h : L) hz
  have hxN : x ∈ N :=
    le_iSup (fun j : {j : C.root // -(Φ).root j ∈ cone} => rootVectorSpace j.val) ⟨r, hrNeg⟩ hx
  have hxFil : ρ x ∈ B := hFil x hxN
  have hxNil : IsNilpotent (ρ x) := isNilpotent_of_mem_kostantWeightFiltration a (by decide : 0 < 1) hxFil
  have hLie : ⁅(h : L), x⁆ = (-(2 : k)) • x :=
    (lie_eq_smul_of_mem_rootSpace hx h).trans (congrArg (fun c : k => c • x) hr)
  have hWeight : ⁅Matrix.diagonal (fun i => (w i : k)), ρ x⁆ = ((-2 : ℤ) : k) • ρ x := by
    have hd : ρ (h : L) = Matrix.diagonal (fun i => (w i : k)) := hDiag
    rw [← hd, ← LieHom.map_lie, hLie, LieHom.map_smul, Int.cast_neg, Int.cast_ofNat]
  have hStrict (i j : ι) (hij : ¬w i < w j) : ρ x i j = 0 := by
    by_contra hn
    have hDiff := weightDifference_of_diagonalBracket_entry_ne_zero w (ρ x) (-2) hWeight i j hn
    omega
  have hY (t : k) : BlockUnitriangular w (M (y t)) := by
    have hY' : BlockUnitriangular w ((polynomialMatrixExponential (ρ x)).map (Polynomial.aeval t)) :=
      (polynomialMatrixExponential_blockUnitriangular w (ρ x) hStrict).map (Polynomial.aeval t).toRingHom
    rw [polynomialMatrixExponential_eval _ hxNil] at hY'
    change BlockUnitriangular w (U.val.map (y t))
    rwa [hy]
  obtain ⟨ℓ, hℓ, hDeep, hOther⟩ :=
    exists_negativeSimpleRootCoordinate ρ ((hopfLieMatrixHom_injective U.val hΔ hGen).comp hF) b r hr x hx hx₀
  let π := hopfPointMatrix (A := k) U hΔ hε
  have hMul (p q : G) : M (p * q) = M p * M q := congrArg Units.val (map_mul π p q)
  have hYFil (t : k) : M (y t) - 1 ∈ B := by
    change U.val.map (y t) - 1 ∈ B
    rw [hy]
    exact exp_sub_one_mem_kostantWeightFiltration a (by decide : 0 < 1) (B.smul_mem t hxFil)
  have hYCoord (t : k) : ℓ (M (y t) - 1) = t := by
    change ℓ (U.val.map (y t) - 1) = _
    rw [hy]
    change ℓ (IsNilpotent.exp (t • ρ x) - 1) = t
    rw [linear_exp_sub_one_of_weightFiltration a ℓ hDeep (B.smul_mem t hxFil), map_smul, hℓ, smul_eq_mul, mul_one]
  have hYInv (t : k) : y (-t) * y t = 1 := by
    have hEq : M (y (-t) * y t) = 1 := by
      rw [hMul]
      change U.val.map (y (-t)) * U.val.map (y t) = _
      rw [hy, hy, neg_smul]
      exact IsNilpotent.exp_neg_mul_exp_self (hxNil.smul t)
    apply AlgHom.ext_of_adjoin_eq_top hGen
    rintro _ ⟨⟨i, j⟩, rfl⟩
    change (y (-t) * y t) (U.val i j) = Coalgebra.counit (R := k) (U.val i j)
    rw [hε, ← Matrix.one_apply]
    exact congrArg (fun X : Matrix ι ι k => X i j) hEq
  obtain ⟨u, hu, _, huMat⟩ := hLog p hp
  have hpFil : M p - 1 ∈ B := by
    rw [huMat]
    exact exp_sub_one_mem_kostantWeightFiltration a (by decide : 0 < 1) (hFil u hu)
  let t := ℓ (M p - 1)
  let q := p * y (-t)
  have hq : BlockUnitriangular w (M q) := by
    change BlockUnitriangular w (M (p * y (-t)))
    rw [hMul]
    exact hp.mul (hY (-t))
  have hqZero : ℓ (M q - 1) = 0 := by
    change ℓ (M (p * y (-t)) - 1) = 0
    rw [hMul, linear_mul_sub_one_of_weightFiltration a ℓ hDeep hpFil (hYFil (-t)), hYCoord]
    exact add_neg_cancel t
  obtain ⟨v, hv, hNil, hvMat⟩ := hLog q hq
  have hvZero : ℓ (ρ v) = 0 := by
    have hEq := linear_exp_sub_one_of_weightFiltration a ℓ hDeep (hFil v hv)
    rw [← hvMat, hqZero] at hEq
    exact hEq.symm
  refine ⟨q, t, v, mem_negativeRootSpan_omitting_of_coordinate_zero ρ ℓ b r x hx hx₀ hℓ hOther v hv hvZero,
    hNil, hvMat, ?_⟩
  change p = (p * y (-t)) * y t
  rw [mul_assoc, hYInv, mul_one]

end

end EValuesFactorization
