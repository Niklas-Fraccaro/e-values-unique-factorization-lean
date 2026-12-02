import EValuesFactorization.FrobeniusAffineInvariants
import EValuesFactorization.TatePolynomialTaylorSubstitution
import EValuesFactorization.PowerSeriesGaugeRadius
import EValuesFactorization.TateDiskFromRadius
import EValuesFactorization.ChristolRootAverages

/-! An affine-invariant analytic pullback gives a radius bound on the smaller disk. -/

noncomputable section

open scoped NNReal ENNReal PowerSeries

namespace EValuesFactorization.TateDisk

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [CharZero K] {p : ℕ} [Fact p.Prime] {s : ℝ≥0} [Fact (0 < s)] [Fact (0 < s ^ p)] {ζ : K}

/-- Analytic realizations on the smaller disk are equivalent to invariant
analytic realizations of the formal pullback. -/
theorem exists_taylor_eq_iff_exists_frobeniusAffineInvariant_pullback
    (hζ : IsPrimitiveRoot ζ p) (hu : ‖ζ‖₊ = 1) {t : K} (hc : ‖(ζ - 1) * t‖₊ ≤ s)
    (hst : s ≤ ‖t‖₊) (hDominates : ‖(p : K)‖₊ * ‖t‖₊ ^ (p - 1) < s ^ (p - 1))
    (F : K⟦X⟧) :
    (∃ B : TateDisk K (s ^ p), taylor (s ^ p) B = F) ↔
      ∃ A : TateDisk K s, affineRootRotation hu hc A = A ∧
        taylor s A = formalPolynomialSubstitution (frobeniusLocalCoordinate p t)
          (coeff_zero_frobeniusLocalCoordinate p t) F := by
  let P := frobeniusLocalCoordinate p t
  have hp : p.Prime := Fact.out
  have hNonzero : P ≠ 0 := (frobeniusLocalCoordinate_monic_natDegree p hp.pos t).1.ne_zero
  have hCompat (B : TateDisk K (s ^ p)) :
      taylor s (frobeniusLocalSubstitution t hst hDominates B) =
        formalPolynomialSubstitution P (coeff_zero_frobeniusLocalCoordinate p t) (taylor (s ^ p) B) :=
    taylor_nearPowerSubstitution P hp.pos
      (gaussNNNorm_frobeniusLocalCoordinate p t Fact.out hst hDominates)
      (gaussNNNorm_frobeniusLocalCoordinate_sub_X_pow_lt p t Fact.out hst hDominates)
      (coeff_zero_frobeniusLocalCoordinate p t) B
  have hRange (A : TateDisk K s) :=
    mem_range_frobeniusLocalSubstitution_iff_affineRootFixed hζ hu hc hst hDominates A
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨frobeniusLocalSubstitution t hst hDominates B, (hRange _).mp ⟨B, rfl⟩, ?_⟩
    rw [hCompat, hB]
  · rintro ⟨A, hInvariant, hA⟩
    obtain ⟨B, hB⟩ := (hRange A).mpr hInvariant
    have ht := hCompat B
    rw [hB, hA] at ht
    exact ⟨B, (formalPolynomialSubstitution_injective P
      (coeff_zero_frobeniusLocalCoordinate p t) hNonzero ht).symm⟩

/-- A formal series whose local Frobenius pullback is analytic and fixed by
the affine root action converges up to the power of the larger disk radius. -/
theorem le_powerSeriesRadius_of_affineRootFixed_substitution
    (hζ : IsPrimitiveRoot ζ p) (hu : ‖ζ‖₊ = 1) {t : K} (hc : ‖(ζ - 1) * t‖₊ ≤ s)
    (hst : s ≤ ‖t‖₊) (hDominates : ‖(p : K)‖₊ * ‖t‖₊ ^ (p - 1) < s ^ (p - 1))
    (A : TateDisk K s) (hInvariant : affineRootRotation hu hc A = A)
    (F : K⟦X⟧) (hA : taylor s A = formalPolynomialSubstitution (frobeniusLocalCoordinate p t)
      (coeff_zero_frobeniusLocalCoordinate p t) F) :
    ((s ^ p : ℝ≥0) : ℝ≥0∞) ≤ powerSeriesRadius F := by
  obtain ⟨B, hB⟩ := (exists_taylor_eq_iff_exists_frobeniusAffineInvariant_pullback
    hζ hu hc hst hDominates F).mpr ⟨A, hInvariant, hA⟩
  rw [← hB]
  let Z := FormalMultilinearSeries.ofScalars K
    (fun n => PowerSeries.coeff K n (taylor (s ^ p) B))
  apply Z.le_radius_of_bound ‖B‖
  intro n
  rw [show ‖Z n‖ = ‖PowerSeries.coeff K n (taylor (s ^ p) B)‖ from
    FormalMultilinearSeries.ofScalars_norm _ _ _]
  exact weighted_taylor_coeff_le (s ^ p) B n

/-- A solution converging on a larger disk than the image disk pulls back to
an analytic affine-invariant solution on the source disk. -/
theorem exists_affineRootFixed_substitution_of_lt_radius
    (hζ : IsPrimitiveRoot ζ p) (hu : ‖ζ‖₊ = 1) {t : K} (hc : ‖(ζ - 1) * t‖₊ ≤ s)
    (hst : s ≤ ‖t‖₊) (hDominates : ‖(p : K)‖₊ * ‖t‖₊ ^ (p - 1) < s ^ (p - 1))
    (F : K⟦X⟧) (hRadius : ((s ^ p : ℝ≥0) : ℝ≥0∞) < powerSeriesRadius F) :
    ∃ A : TateDisk K s, affineRootRotation hu hc A = A ∧
      taylor s A = formalPolynomialSubstitution (frobeniusLocalCoordinate p t)
        (coeff_zero_frobeniusLocalCoordinate p t) F :=
  (exists_taylor_eq_iff_exists_frobeniusAffineInvariant_pullback hζ hu hc hst hDominates F).mp
    (exists_taylor_eq_of_lt_powerSeriesRadius F hRadius)

omit [CompleteSpace K] [CharZero K] [Fact (0 < s)] [Fact (0 < s ^ p)] in
/-- Once the disk contains the neighboring primitive-root center in its
interior, the local Frobenius polynomial satisfies the leading-term bound. -/
theorem frobeniusLocalCoordinate_dominance_of_root_distance [NormedAlgebra ℚ_[p] K]
    (hζ : IsPrimitiveRoot ζ p) (t : K) (hDist : ‖(ζ - 1) * t‖₊ < s) :
    ‖(p : K)‖₊ * ‖t‖₊ ^ (p - 1) < s ^ (p - 1) := by
  have hp : p.Prime := Fact.out
  have hζp : ‖ζ - 1‖₊ ^ (p - 1) = ‖(p : K)‖₊ := by
    apply NNReal.eq
    rw [NNReal.coe_pow, coe_nnnorm, coe_nnnorm, norm_primitiveRoot_sub_one_pow hζ,
      ← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap', padicNormE.norm_p]
  have hpow := pow_lt_pow_left₀ hDist (zero_le _) (Nat.sub_pos_of_lt hp.one_lt).ne'
  rwa [nnnorm_mul, mul_pow, hζp] at hpow

end EValuesFactorization.TateDisk
