import EValuesFactorization.MarkedKummerLiftNormalization
import EValuesFactorization.ActualCoverEvaluatedFrame
import EValuesFactorization.ActualCoverFormalRefinement

/-! Normalize the original chosen polynomial point by the kernel's
Kummer rotation before adjoining the common logarithm. -/

namespace EValuesFactorization

noncomputable section

open Function WideE StrictEUnit LaurentPolynomial
open scoped LaurentSeries TensorProduct Polynomial

variable {k A H : Type*} [Field k] [CommRing A] [Algebra k A]
  [CommRing H] [Algebra k H]

local notation "R" => LaurentPolynomial k
local notation "S" => R ⊗[k] H
local notation "B" => (LaurentSeries k)[X]
local notation "V" => RatFunc (LaurentSeries k)
local notation "β" => ((T 1 : R) ⊗ₜ[k] (1 : H))

attribute [local instance 4000] Algebra.toModule

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- The power cover realizes the chosen upper Kummer generator by the
literal power of the common parameter, while retaining the whole lower
polynomial evaluation and the same upper derivation. -/
theorem exists_normalizedMarkedCoverOrigin
    (F : A →ₐ[k] S) (p : S →ₐ[k] B) (hp : Injective p)
    {q e r : ℕ} (hq : 0 < q) (he : 0 < e)
    (ξ : k) (hξ : IsPrimitiveRoot ξ (q * e))
    (E : S ≃ₐ[k] S) (hE : E β = (LaurentPolynomial.C ξ * T 1) ⊗ₜ[k] (1 : H))
    (hFix : ∀ a, (E ^ q) (F a) = F a)
    (hPow : stage38_logAmbient (p β) ^ e =
      formalBaseEmbedding (Polynomial.C (T ((e * r : ℕ) : ℤ))))
    (D : Derivation k S S) (d : Derivation k B B)
    (hP : ∀ a, d (p a) = p (D a)) (hD : ∀ a, D (E a) = E (D a)) :
    ∃ p' : S →ₐ[k] B, Injective p' ∧
      stage38_logAmbient (p' β) = formalBaseEmbedding (Polynomial.C (kummerAlgHom k r (T 1))) ∧
      p'.comp F = p.comp F ∧ ∀ a, d (p' a) = p' (D a) := by
  let z : V := formalBaseEmbedding (Polynomial.C (kummerAlgHom k r (T 1)))
  have hz : z ≠ 0 := by
    rw [show z = formalBaseEmbedding (Polynomial.C (T (r : ℤ))) by
      simp only [z, kummerAlgHom_apply, kummer_T, mul_one]]
    intro h
    have hT : IsUnit (T (r : ℤ) : LaurentPolynomial k) := LaurentPolynomial.isUnit_T _
    apply hT.ne_zero
    apply Polynomial.C_injective
    apply formalBaseEmbedding_injective
    simpa only [map_zero, Polynomial.C_0] using h
  have hζ : IsPrimitiveRoot (ξ ^ q) e := IsPrimitiveRoot.pow (Nat.mul_pos hq he) hξ rfl
  have hScale : E β = ξ • β := by
    rw [hE, TensorProduct.smul_tmul']
    exact congrArg (fun x : R => x ⊗ₜ[k] (1 : H)) (Algebra.smul_def ξ (T 1 : R)).symm
  have hEN (n : ℕ) : (E ^ n) β = ξ ^ n • β := by
    induction n with
    | zero => simp
    | succ n hn =>
      rw [pow_succ]
      change (E ^ n) (E β) = ξ ^ (n + 1) • β
      rw [hScale, map_smul, hn, smul_smul, pow_succ, mul_comm ξ]
  have hDN (n : ℕ) (a : S) : D ((E ^ n) a) = (E ^ n) (D a) := by
    induction n generalizing a with
    | zero => rfl
    | succ n hn =>
      rw [pow_succ]
      change D ((E ^ n) (E a)) = (E ^ n) (E (D a))
      rw [hn, hD]
  have hzPow : z ^ e = formalBaseEmbedding (Polynomial.C (T ((e * r : ℕ) : ℤ))) := by
    rw [show z = formalBaseEmbedding (Polynomial.C (T (r : ℤ))) by
      simp only [z, kummerAlgHom_apply, kummer_T, mul_one], ← map_pow, ← map_pow,
      LaurentPolynomial.T_pow, Nat.cast_mul]
  exact exists_normalized_markedKummerLift_with_polynomial_point stage38_logAmbient F p hp β z hz he
    (ξ ^ q) hζ (E ^ q) (hEN q) hFix (hPow.trans hzPow.symm) D d hP (hDN q)

end

end EValuesFactorization
