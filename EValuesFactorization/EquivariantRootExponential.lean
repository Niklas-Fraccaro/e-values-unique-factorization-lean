import WideE.HopfAdjointExponential
import WideE.HopfAdjointLieEquiv
import WideE.AdjointWeightNilpotence
import Mathlib.Algebra.Ring.Action.ConjAct

/-! Weyl representatives transport the actual exponential root subgroups. -/

namespace EValuesFactorization

noncomputable section

open Function LieAlgebra WideE
open scoped Matrix Polynomial TensorProduct

variable {k H ι : Type*} [Field k] [CharZero k]
  [CommRing H] [HopfAlgebra k H] [Fintype ι] [DecidableEq ι]

local notation "g" => hopfInvariantDerivations k H
local notation "G" => (H →ₐ[k] k)

/-- Every invariant derivation with nilpotent matrix has an exponential polynomial family. -/
theorem exists_polynomialExponential_of_nilpotent
    (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
    (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => U.val ij.1 ij.2) = ⊤)
    (x : g) (hx : IsNilpotent (hopfLieMatrix U.val x)) :
    ∃ γ : H →ₐ[k] k[X], ∀ t : k, U.val.map ((Polynomial.aeval t).comp γ) =
      IsNilpotent.exp (t • hopfLieMatrix U.val x) := by
  have hOne : U.val.map (Bialgebra.counitAlgHom k H) = 1 :=
    Matrix.ext fun i j => (hε i j).trans Matrix.one_apply.symm
  obtain ⟨γ, hγ, _⟩ := exists_hopfPolynomialPoint_matrixExponential U.val hGen hOne x.val
    (hopfLieMatrix U.val x) hx
    (Matrix.ext fun i j => hopfInvariantDerivation_matrixCoefficient U.val hΔ x i j)
  refine ⟨γ, fun t => ?_⟩
  change (U.val.map γ).map (Polynomial.aeval t) = _
  rw [hγ, polynomialMatrixExponential_eval _ hx]

set_option maxHeartbeats 1300000 in
/-- Conjugation of the polynomial exponential is the polynomial exponential of
the transported tangent, with equality of actual affine group points. -/
theorem exists_equivariant_polynomialExponential {η : Type*} [Fintype η] [DecidableEq η]
    (b : Basis η k (HopfCotangent k H)) (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
    (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => U.val ij.1 ij.2) = ⊤)
    (p : G) (x : g) (hx : IsNilpotent (hopfLieMatrix U.val x)) :
    letI : Group G := hopfPointGroup
    let A := hopfAdjointInvariantDerivationsLieEquiv b U hΔ hε hGen p
    ∃ γ δ : H →ₐ[k] k[X],
      (∀ t : k, U.val.map ((Polynomial.aeval t).comp γ) = IsNilpotent.exp (t • hopfLieMatrix U.val x)) ∧
      (∀ t : k, U.val.map ((Polynomial.aeval t).comp δ) = IsNilpotent.exp (t • hopfLieMatrix U.val (A x))) ∧
      ∀ t : k, (Polynomial.aeval t).comp δ = p * (Polynomial.aeval t).comp γ * p⁻¹ := by
  letI : Group G := hopfPointGroup
  let A := hopfAdjointInvariantDerivationsLieEquiv b U hΔ hε hGen p
  let ρ := hopfPointMatrix (A := k) U hΔ hε
  let P := ρ p
  let N := hopfLieMatrix U.val x
  let N' := hopfLieMatrix U.val (A x)
  let J := hopfLieVectorInvariantDerivations (k := k) (H := H)
  have hN' : N' = P.val * N * P.inv := by
    change hopfLieMatrix U.val (A x) = _
    rw [show A x = J (hopfAdjoint p (J.symm x)) from hopfAdjointInvariantDerivationsLieEquiv_apply ..,
      hopfLieMatrix_invariantDerivations, hopfCotangentMatrix_adjoint,
      ← hopfLieMatrix_invariantDerivations, J.apply_symm_apply]
  let conj := MulSemiringAction.toRingHom (ConjAct (Matrix ι ι k)ˣ) (Matrix ι ι k) (ConjAct.toConjAct P)
  have hC (Z : Matrix ι ι k) : conj Z = P.val * Z * P.inv := rfl
  have hy : IsNilpotent N' := by
    rw [hN', ← hC]
    obtain ⟨n, hn⟩ := hx
    exact ⟨n, by rw [← map_pow, show N ^ n = 0 from hn, map_zero]⟩
  obtain ⟨γ, hγ⟩ := exists_polynomialExponential_of_nilpotent U hΔ hε hGen x hx
  obtain ⟨δ, hδ⟩ := exists_polynomialExponential_of_nilpotent U hΔ hε hGen (A x) hy
  refine ⟨γ, δ, hγ, hδ, fun t => ?_⟩
  have hEq : U.val.map ((Polynomial.aeval t).comp δ) =
      U.val.map (p * (Polynomial.aeval t).comp γ * p⁻¹) := by
    have hMul (a b : G) : U.val.map (a * b) = U.val.map a * U.val.map b :=
      congrArg Units.val (map_mul ρ a b)
    have hInv : U.val.map (p⁻¹ : G) = P.inv := congrArg Units.val (map_inv ρ p)
    rw [hδ, hMul, hMul, hγ, hInv]
    change IsNilpotent.exp (t • N') = P.val * IsNilpotent.exp (t • N) * P.inv
    rw [← hC, IsNilpotent.map_exp (hx.smul t), hC, hN', mul_smul_comm, smul_mul_assoc]
  apply AlgHom.ext_of_adjoin_eq_top hGen
  rintro _ ⟨⟨i, j⟩, rfl⟩
  exact congrArg (fun M : Matrix ι ι k => M i j) hEq

set_option maxHeartbeats 1300000 in
/-- A Cartan normalizer sends the root family of a weight to the root family
of the pullback weight under its inverse action on the Cartan. -/
theorem exists_polynomialRootFamily_of_cartanNormalizer {η L : Type*}
    [Fintype η] [DecidableEq η] [LieRing L] [LieAlgebra k L]
    (b : Basis η k (HopfCotangent k H)) (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
    (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => U.val ij.1 ij.2) = ⊤)
    (p : G) (j : L →ₗ⁅k⁆ g) (C : LieSubalgebra k L) (σ : C ≃ₗ[k] C)
    (hCartan : ∀ c : C, hopfAdjointInvariantDerivationsLieEquiv b U hΔ hε hGen p (j c) = j (σ c))
    (χ : C →ₗ[k] k) (x : L) (hχ : χ ≠ 0) (hx : ∀ c : C, ⁅(c : L), x⁆ = χ c • x) :
    letI : Group G := hopfPointGroup
    ∃ (y : g) (γ δ : H →ₐ[k] k[X]),
      (∀ c : C, ⁅j c, y⁆ = χ (σ.symm c) • y) ∧
      (∀ t : k, U.val.map ((Polynomial.aeval t).comp γ) = IsNilpotent.exp (t • hopfLieMatrix U.val (j x))) ∧
      (∀ t : k, U.val.map ((Polynomial.aeval t).comp δ) = IsNilpotent.exp (t • hopfLieMatrix U.val y)) ∧
      ∀ t : k, (Polynomial.aeval t).comp δ = p * (Polynomial.aeval t).comp γ * p⁻¹ := by
  let A := hopfAdjointInvariantDerivationsLieEquiv b U hΔ hε hGen p
  let ρ := (hopfLieMatrixHom U.val hΔ).comp j
  have hNZ : ∃ c : C, χ c ≠ 0 := by
    by_contra hn
    apply hχ
    push_neg at hn
    exact LinearMap.ext hn
  obtain ⟨c, hc⟩ := hNZ
  have hNil : IsNilpotent (hopfLieMatrix U.val (j x)) := by
    change IsNilpotent (ρ x)
    apply isNilpotent_of_lie_eq_smul_ne_zero (ρ (c : L)) (ρ x) (χ c) hc
    rw [← LieHom.map_lie, hx, LieHom.map_smul]
  obtain ⟨γ, δ, hγ, hδ, hConj⟩ := exists_equivariant_polynomialExponential b U hΔ hε hGen p (j x) hNil
  refine ⟨A (j x), γ, δ, fun d => ?_, hγ, hδ, hConj⟩
  have hd : A (j (σ.symm d)) = j d := (hCartan (σ.symm d)).trans (by rw [σ.apply_symm_apply])
  rw [← hd, ← A.map_lie, ← LieHom.map_lie, hx, LieHom.map_smul]
  exact A.toLinearEquiv.map_smul _ _

end

end EValuesFactorization
