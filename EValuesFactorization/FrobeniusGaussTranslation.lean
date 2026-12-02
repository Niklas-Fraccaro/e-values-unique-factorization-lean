import EValuesFactorization.FrobeniusLocalCoordinate
import EValuesFactorization.GaussDiskTranslation
import EValuesFactorization.TatePolynomialTaylorSubstitution

/-! Translation at a Gauss point carries the power cover to its centered form. -/

noncomputable section

open Polynomial UniformSpace.Completion
open scoped NNReal PowerSeries

namespace EValuesFactorization

variable {K E : Type*} [NontriviallyNormedField K] [NontriviallyNormedField E]
  [Algebra K E] {r : ℝ≥0} {t : E}

/-- The norm of the coordinate at a Gauss point is its radius. -/
theorem IsGaussPoint.nnnorm_eq (ht : IsGaussPoint (K := K) r t) : ‖t‖₊ = r := by
  have h := ht Polynomial.X
  simpa [gaussNNNorm, Polynomial.support_X, Polynomial.coeff_X] using h

variable [IsUltrametricDist K]

omit [IsUltrametricDist K] in
/-- The power of a Gauss point is a Gauss point for the powered radius. -/
theorem IsGaussPoint.pow (ht : IsGaussPoint (K := K) r t) {p : ℕ} (hp : 0 < p) :
    IsGaussPoint (K := K) (r ^ p) (t ^ p) := by
  intro Q
  have he : (Polynomial.expand K p Q).eval₂ (algebraMap K E) t =
      Q.eval₂ (algebraMap K E) (t ^ p) :=
    Polynomial.expand_aeval p Q t
  rw [← he, ht, gaussNNNorm_expand r hp]

omit [IsUltrametricDist K] in
/-- Polynomial Taylor expansion of a power pullback is formal substitution
in the centered Frobenius coordinate. -/
theorem polynomialTaylorAt_expand (p : ℕ) (Q : K[X]) :
    polynomialTaylorAt t (Polynomial.expand K p Q) =
      formalPolynomialSubstitution (frobeniusLocalCoordinate p t)
        (coeff_zero_frobeniusLocalCoordinate p t) (polynomialTaylorAt (t ^ p) Q) := by
  let φ : K →+* E := algebraMap K E
  let P := frobeniusLocalCoordinate p t
  have hP : (X + C (t ^ p)).comp P = (X + C t) ^ p := by
    change (X + C (t ^ p)).comp (frobeniusLocalCoordinate p t) = _
    rw [add_comp, X_comp, C_comp, frobeniusLocalCoordinate, sub_add_cancel]
  change (↑(Polynomial.taylor t ((Polynomial.expand K p Q).map φ)) : E⟦X⟧) =
    formalPolynomialSubstitution P (coeff_zero_frobeniusLocalCoordinate p t)
      (↑(Polynomial.taylor (t ^ p) (Q.map φ)) : E⟦X⟧)
  rw [Polynomial.map_expand, Polynomial.taylor_apply, Polynomial.taylor_apply,
    formalPolynomialSubstitution_coe]
  apply congrArg ((↑) : E[X] → E⟦X⟧)
  rw [Polynomial.expand_eq_comp_X_pow, comp_assoc, pow_comp, X_comp, comp_assoc, hP]

namespace TateDisk

variable [IsUltrametricDist E] [CompleteSpace E] [Fact (0 < r)]
  {p : ℕ} [Fact p.Prime] [Fact (0 < r ^ p)]

set_option maxHeartbeats 1300000 in
/-- The global power map and the centered local power map commute with
analytic Gauss translation. -/
theorem translateToGaussPoint_expand_eq_localSubstitution
    (ht : IsGaussPoint (K := K) r t)
    (hDominates : ‖(p : E)‖₊ * ‖t‖₊ ^ (p - 1) < r ^ (p - 1))
    (a : TateDisk K (r ^ p)) :
    translateToGaussPoint ht (expand K r p (Fact.out : p.Prime).pos a) =
      frobeniusLocalSubstitution t ht.nnnorm_eq.ge hDominates
        (translateToGaussPoint (ht.pow (Fact.out : p.Prime).pos) a) := by
  have hp : p.Prime := Fact.out
  let e := expand K r p hp.pos
  let φ := translateToGaussPoint ht
  let φ' := translateToGaussPoint (ht.pow hp.pos)
  let ψ := frobeniusLocalSubstitution t ht.nnnorm_eq.ge hDominates
  have hIso : Isometry ψ := isometry_frobeniusLocalSubstitution t ht.nnnorm_eq.ge hDominates
  change φ (e a) = ψ (φ' a)
  induction a using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_eq ((isometry_translateToGaussPoint ht).continuous.comp
      (expand_isometry K r p (Fact.out : p.Prime).pos).continuous)
      (hIso.continuous.comp (isometry_translateToGaussPoint (ht.pow (Fact.out : p.Prime).pos)).continuous)
  | ih Q =>
    have hQ : e (Q : TateDisk K (r ^ p)) =
        (↑(show GaussPolynomial K r from Polynomial.expand K p (Q : K[X])) : TateDisk K r) :=
      UniformSpace.Completion.map_coe
        (polynomialExpand_isometry K r p hp.pos).uniformContinuous Q
    have hψ (b : TateDisk E (r ^ p)) :
        taylor r (ψ b) = formalPolynomialSubstitution (frobeniusLocalCoordinate p t)
          (coeff_zero_frobeniusLocalCoordinate p t) (taylor (r ^ p) b) :=
      taylor_nearPowerSubstitution _ hp.pos
        (gaussNNNorm_frobeniusLocalCoordinate p t Fact.out ht.nnnorm_eq.ge hDominates)
        (gaussNNNorm_frobeniusLocalCoordinate_sub_X_pow_lt p t Fact.out ht.nnnorm_eq.ge hDominates)
        (coeff_zero_frobeniusLocalCoordinate p t) b
    apply taylor_injective r
    rw [hQ, hψ]
    change taylor r (translateToGaussPoint ht
      (↑(show GaussPolynomial K r from Polynomial.expand K p (Q : K[X])) : TateDisk K r)) =
      formalPolynomialSubstitution (frobeniusLocalCoordinate p t)
        (coeff_zero_frobeniusLocalCoordinate p t)
        (taylor (r ^ p) (translateToGaussPoint (ht.pow hp.pos) (Q : TateDisk K (r ^ p))))
    rw [taylor_translateToGaussPoint_coe, taylor_translateToGaussPoint_coe]
    exact polynomialTaylorAt_expand p (Q : K[X])

end TateDisk
end EValuesFactorization
