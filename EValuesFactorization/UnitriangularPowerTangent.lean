import EValuesFactorization.PolynomialPowerTangent
import WideE.UnitriangularConnected
import WideE.HopfPolynomialTangent

/-! Polynomial power curves and their nilpotent Lie tangents on unitriangular groups. -/

namespace EValuesFactorization

noncomputable section

open Function WideE StrictEUnit
open scoped Polynomial Matrix TensorProduct BigOperators

universe u

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  {n : ℕ} (U : (Matrix (Fin n) (Fin n) H)ˣ)
  (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
  (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
  (hUpper : U.val.BlockTriangular id) (hDiag : ∀ i, U.val i i = 1)
  (hGen : Algebra.adjoin k (Set.range fun ij : Fin n × Fin n => U.val ij.1 ij.2) = ⊤)

include hΔ hε hUpper hDiag hGen in
/-- On a group with generating unitriangular coordinates, the polynomial
power curve of each point exists and is unique. -/
theorem existsUnique_unitriangularHopfPolynomialPower (p : H →ₐ[k] k) :
    ∃! q : H →ₐ[k] k[X], IsHopfPolynomialPower p q := by
  obtain ⟨q, hq⟩ := exists_unitriangularPolynomialPower U.val hΔ hε hUpper hDiag hGen p
  exact ⟨q, hq, fun _ ht => ht.unique hq⟩

private theorem exp_natCast_smul_of_nilpotent {N : Matrix (Fin n) (Fin n) k}
    (hN : IsNilpotent N) (m : ℕ) :
    IsNilpotent.exp ((m : k) • N) = IsNilpotent.exp N ^ m := by
  induction m with
  | zero => rw [Nat.cast_zero, zero_smul, IsNilpotent.exp_zero, pow_zero]
  | succ m hm =>
    rw [Nat.cast_succ, add_smul, one_smul,
      IsNilpotent.exp_add_of_commute ((Commute.refl N).smul_left (m : k)) (hN.smul _) hN,
      hm, pow_succ]

include hΔ hε hUpper hDiag hGen in
/-- Every invariant Lie tangent of a unitriangular group is the logarithm of
a polynomial power curve, obtained by specializing the finite exponential. -/
theorem exists_unitriangularPolynomialPower_with_counitTangent (D : hopfInvariantDerivations k H) :
    ∃ (p : H →ₐ[k] k) (q : H →ₐ[k] k[X]), IsHopfPolynomialPower p q ∧
      ∀ a, (q a).coeff 1 = Bialgebra.counitAlgHom k H (D.val a) := by
  let N := hopfLieMatrix U.val D
  have hN : IsNilpotent N := by
    apply isNilpotent_of_strictBlockTriangular id
    intro i j hij
    change (Bialgebra.counitAlgHom k H) (D.val (U.val i j)) = 0
    rcases (le_of_not_gt hij).lt_or_eq with h | h
    · rw [hUpper h, map_zero, map_zero]
    · change j = i at h
      subst j
      rw [hDiag, D.val.map_one_eq_zero, map_zero]
  have hD : matrixDerivative D.val U.val = U.val * (algebraMap k H).mapMatrix N := by
    ext i j
    exact hopfInvariantDerivation_matrixCoefficient U.val hΔ D i j
  have hOne : U.val.map (Bialgebra.counitAlgHom k H) = 1 := by
    ext i j
    exact (hε i j).trans Matrix.one_apply.symm
  obtain ⟨q, hq, hq₀⟩ := exists_hopfPolynomialPoint_matrixExponential U.val hGen hOne D.val N hN hD
  let p := (Polynomial.aeval (1 : k)).comp q
  letI : Group (H →ₐ[k] k) := hopfPointGroup
  let F := hopfPointMatrix U hΔ hε (A := k)
  have hF : Injective F := by
    intro a b hab
    apply AlgHom.ext_of_adjoin_eq_top hGen
    rintro _ ⟨⟨i, j⟩, rfl⟩
    exact congrArg (fun z : (Matrix (Fin n) (Fin n) k)ˣ => z.val i j) hab
  have hEval (a : k) : (F ((Polynomial.aeval a).comp q)).val = IsNilpotent.exp (a • N) := by
    change (U.val.map q).map (Polynomial.aeval a) = _
    rw [hq]
    exact polynomialMatrixExponential_eval N hN a
  refine ⟨p, q, ?_, fun a => ?_⟩
  · intro m
    apply hF
    apply Units.ext
    rw [map_pow, Units.val_pow_eq_pow_val, hEval]
    have hp : (F p).val = IsNilpotent.exp N := by
      change (F ((Polynomial.aeval (1 : k)).comp q)).val = _
      rw [hEval, one_smul]
    rw [hp, exp_natCast_smul_of_nilpotent hN]
  · have hc : Polynomial.aeval (0 : k) (Polynomial.derivative (q a)) = (q a).coeff 1 := by
      rw [← Polynomial.coeff_zero_eq_aeval_zero, Polynomial.coeff_derivative]
      simp
    rw [← hc, polynomialExponential_intertwines_derivation U.val hGen D.val N hN hD q hq]
    exact DFunLike.congr_fun hq₀ (D.val a)

end

end EValuesFactorization
