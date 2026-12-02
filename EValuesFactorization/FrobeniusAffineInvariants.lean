import EValuesFactorization.FrobeniusAffineRotation

/-! Analytic invariants of the local affine root action descend to the power disk. -/

noncomputable section

open Polynomial UniformSpace.Completion
open scoped NNReal

namespace EValuesFactorization.TateDisk

variable {K : Type*} [NontriviallyNormedField K] [CharZero K]

private def averageAffineRootPolynomial (p : ℕ) (ζ t : K) (Q : K[X]) : K[X] :=
  C ((p : K)⁻¹) * ∑ j ∈ Finset.range p, Q.comp (affineRootCoordinate (ζ ^ j) t)

omit [CharZero K] in
private theorem averageAffineRootPolynomial_fixed {p : ℕ} {ζ : K}
    (hζ : IsPrimitiveRoot ζ p) (t : K) (Q : K[X]) :
    (averageAffineRootPolynomial p ζ t Q).comp (affineRootCoordinate ζ t) =
      averageAffineRootPolynomial p ζ t Q := by
  let g (j : ℕ) := Q.comp (affineRootCoordinate (ζ ^ j) t)
  let φ : K[X] →+* K[X] := Polynomial.eval₂RingHom C (affineRootCoordinate ζ t)
  have hg (j : ℕ) : φ (g j) = g (j + 1) := by
    change (Q.comp (affineRootCoordinate (ζ ^ j) t)).comp (affineRootCoordinate ζ t) = _
    rw [comp_assoc, affineRootCoordinate_comp, ← pow_succ]
  have hPeriod : g p = g 0 := by
    change Q.comp (affineRootCoordinate (ζ ^ p) t) = Q.comp (affineRootCoordinate (ζ ^ 0) t)
    rw [hζ.pow_eq_one, pow_zero]
  have hSum : (∑ j ∈ Finset.range p, g (j + 1)) = ∑ j ∈ Finset.range p, g j := by
    apply add_right_cancel (b := g 0)
    rw [← Finset.sum_range_succ', Finset.sum_range_succ, hPeriod]
  change (C ((p : K)⁻¹) * ∑ j ∈ Finset.range p, g j).comp (affineRootCoordinate ζ t) = _
  rw [mul_comp, C_comp]
  change C ((p : K)⁻¹) * φ (∑ j ∈ Finset.range p, g j) =
    C ((p : K)⁻¹) * ∑ j ∈ Finset.range p, g j
  rw [map_sum]
  simp_rw [hg]
  rw [hSum]

variable [IsUltrametricDist K] {p : ℕ} [Fact p.Prime] {s : ℝ≥0}
  [Fact (0 < s)] [Fact (0 < s ^ p)] {ζ : K}

set_option maxHeartbeats 1300000 in
/-- The local power pullback identifies the smaller disk algebra with the
analytic invariants of the affine root action on the larger disk. -/
theorem mem_range_frobeniusLocalSubstitution_iff_affineRootFixed
    (hζ : IsPrimitiveRoot ζ p) (hu : ‖ζ‖₊ = 1) {t : K} (hc : ‖(ζ - 1) * t‖₊ ≤ s)
    (hst : s ≤ ‖t‖₊) (hDominates : ‖(p : K)‖₊ * ‖t‖₊ ^ (p - 1) < s ^ (p - 1))
    (x : TateDisk K s) :
    x ∈ Set.range (frobeniusLocalSubstitution t hst hDominates) ↔ affineRootRotation hu hc x = x := by
  let ρ := affineRootRotation hu hc
  let ψ := frobeniusLocalSubstitution t hst hDominates
  have hp : p.Prime := Fact.out
  have hρCont : Continuous ρ := continuous_affineRootRotation hu hc
  have hIso : Isometry ψ := isometry_frobeniusLocalSubstitution t hst hDominates
  constructor
  · rintro ⟨y, rfl⟩
    change ρ (ψ y) = ψ y
    induction y using UniformSpace.Completion.induction_on with
    | hp => exact isClosed_eq (hρCont.comp hIso.continuous) hIso.continuous
    | ih Q =>
      change affineRootRotation hu hc
          (frobeniusLocalSubstitution t hst hDominates (Q : TateDisk K (s ^ p))) = _
      rw [frobeniusLocalSubstitution_coe, affineRootRotation_coe]
      congr 1
      change ((Q : K[X]).comp (frobeniusLocalCoordinate p t)).comp
        (affineRootCoordinate ζ t) = (Q : K[X]).comp (frobeniusLocalCoordinate p t)
      rw [comp_assoc, frobeniusLocalCoordinate_comp_affineRootCoordinate hζ]
  · intro hx
    change ρ x = x at hx
    let c : K →+* TateDisk K s := algebraMap K (TateDisk K s)
    let avg (a : TateDisk K s) :=
      c ((p : K)⁻¹) * ∑ j ∈ Finset.range p, (ρ^[j]) a
    have hAvgCont : Continuous avg :=
      continuous_const.mul (continuous_finset_sum _ (fun j _ => hρCont.iterate j))
    have hClosed : IsClosed (Set.range ψ) :=
      hIso.antilipschitz.isClosed_range hIso.uniformContinuous
    have hRange (a : TateDisk K s) : avg a ∈ Set.range ψ := by
      induction a using UniformSpace.Completion.induction_on with
      | hp => exact hClosed.preimage hAvgCont
      | ih Q =>
        let A : GaussPolynomial K s := averageAffineRootPolynomial p ζ t (Q : K[X])
        let i : GaussPolynomial K s →+* TateDisk K s := UniformSpace.Completion.coeRingHom
        have hAvg : avg (Q : TateDisk K s) = i A := by
          change i (show GaussPolynomial K s from C ((p : K)⁻¹)) *
            (∑ j ∈ Finset.range p, (ρ^[j]) (Q : TateDisk K s)) = i A
          simp only [ρ, iterate_affineRootRotation_coe]
          change i (show GaussPolynomial K s from C ((p : K)⁻¹)) *
            (∑ j ∈ Finset.range p, i (show GaussPolynomial K s from
              (Q : K[X]).comp (affineRootCoordinate (ζ ^ j) t))) = i A
          rw [← map_sum i, ← map_mul]
          rfl
        obtain ⟨P, hP⟩ := exists_polynomial_comp_frobeniusLocalCoordinate_of_affineRootFixed
          hζ hp.pos t A (averageAffineRootPolynomial_fixed hζ t (Q : K[X]))
        refine ⟨↑(show GaussPolynomial K (s ^ p) from P), ?_⟩
        change frobeniusLocalSubstitution t hst hDominates
          (↑(show GaussPolynomial K (s ^ p) from P) : TateDisk K (s ^ p)) = _
        rw [frobeniusLocalSubstitution_coe, hAvg]
        exact congrArg i hP
    have hIter (j : ℕ) : (ρ^[j]) x = x := by
      induction j with
      | zero => rfl
      | succ j ih => rw [Function.iterate_succ_apply', ih, hx]
    have hAvg : avg x = x := by
      simp only [avg, hIter, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [← map_natCast c, ← mul_assoc, ← map_mul, inv_mul_cancel₀
        (Nat.cast_ne_zero.mpr hp.ne_zero), map_one, one_mul]
    rw [← hAvg]
    exact hRange x

end EValuesFactorization.TateDisk
