import EValuesFactorization.FormalLogFrameCoefficients
import EValuesFactorization.RationalFourierOrdinaryCoordinate
import EValuesFactorization.RationalFourierRamifiedSolution

/-! Recover the Laurent prefactor and its rational Euler equation from the Fourier quotient. -/

noncomputable section

open HahnSeries StrictEUnit
open scoped LaurentSeries Matrix Polynomial

namespace EValuesFactorization

variable {K ι : Type*} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]

local notation "F" => RatFunc K
local notation "S" => LaurentSeries K
local notation "P" => S[X]
local notation "E" => RatFunc S

/-- The Fourier connection in the normalized Euler derivation for the
reciprocal coordinate on the chosen power cover. -/
def rationalFourierEulerMatrix (n : ℕ) (hn : n ≠ 0) (A : Matrix ι ι F) : Matrix ι ι F :=
  A.map (fun q => -((RatFunc.X : F) ^ n)⁻¹ * rationalFourierReciprocal n hn q)

theorem ramifiedFourierScalar_ordinaryExpansion (n : ℕ) (hn : n ≠ 0) (f : F) :
    ramifiedFourierScalar n hn f =
      stage38_logAmbient (Polynomial.C (ordinaryLaurentExpansion (rationalFourierReciprocal n hn f))) := by
  change stage38_logAmbient (stage38_logRamification n hn (Polynomial.C (rationalFourierExpansion f))) = _
  rw [ordinaryLaurentExpansion_rationalFourierReciprocal]
  exact congrArg stage38_logAmbient (Polynomial.map_C _)

private theorem fourierEuler_ordinaryExpansion (n : ℕ) (hn : n ≠ 0) (A : Matrix ι ι F) (i j : ι) :
    ordinaryLaurentExpansion (rationalFourierEulerMatrix n hn A i j) =
      -(single (n : ℤ) (1 : K))⁻¹ * ordinaryLaurentExpansion (rationalFourierReciprocal n hn (A i j)) := by
  change ordinaryLaurentExpansion (-((RatFunc.X : F) ^ n)⁻¹ * rationalFourierReciprocal n hn (A i j)) = _
  rw [map_mul, map_neg, map_inv₀, ordinaryLaurentExpansion_X_pow]

private theorem ordinaryEuler_of_ramifiedFourierFrame (n : ℕ) (hn : n ≠ 0)
    (A : Matrix ι ι F) (Y : Matrix ι ι P)
    (hD : (Y.map stage38_logAmbient).map (ramifiedFourierDerivation n hn) =
      A.map (ramifiedFourierScalar n hn) * (Y.map stage38_logAmbient)) :
    matrixDerivative (formalLaurentLogDerivation n) Y =
      ((rationalFourierEulerMatrix n hn A).map ordinaryLaurentExpansion).map Polynomial.C * Y := by
  let e : P →ₐ[K] E := stage38_logAmbient
  let x : S := single (n : ℤ) 1
  let c : E := -e (Polynomial.C x)
  let ci : E := e (Polynomial.C (-x⁻¹))
  have hx : x ≠ 0 := fun h => one_ne_zero (by
    simpa only [x, coeff_single_same, HahnSeries.coeff_zero] using
      congrArg (fun f : S => f.coeff (n : ℤ)) h)
  have hci : ci * c = 1 := by
    change e (Polynomial.C (-x⁻¹)) * -e (Polynomial.C x) = 1
    rw [← map_neg e, ← map_mul e, ← Polynomial.C_neg, ← Polynomial.C_mul,
      neg_mul_neg, inv_mul_cancel₀ hx, map_one, map_one]
  have hLift (p : P) : ramifiedFourierDerivation n hn (e p) =
      c * e (formalLaurentLogDerivation n p) := by
    change -e (Polynomial.C x) * formalAmbientDerivation n hn (algebraMap P E p) = _
    rw [formalLaurentLogDerivation_to_field]
    rfl
  apply Matrix.ext
  intro i j
  apply stage38_logAmbient_injective
  have h := congrArg (fun Z : Matrix ι ι E => Z i j) hD
  change ramifiedFourierDerivation n hn (e (Y i j)) =
    ∑ k, ramifiedFourierScalar n hn (A i k) * e (Y k j) at h
  rw [hLift] at h
  change e (formalLaurentLogDerivation n (Y i j)) =
    e (∑ k, Polynomial.C (ordinaryLaurentExpansion (rationalFourierEulerMatrix n hn A i k)) * Y k j)
  calc
    _ = ci * (c * e (formalLaurentLogDerivation n (Y i j))) := by rw [← mul_assoc, hci, one_mul]
    _ = _ := by
      rw [h, Finset.mul_sum, map_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [fourierEuler_ordinaryExpansion, ramifiedFourierScalar_ordinaryExpansion, Polynomial.C_mul,
        map_mul e, map_mul e, ← mul_assoc]

/-- The Fourier quotient's invertible ramified fundamental matrix supplies
an invertible Laurent prefactor and a nilpotent exponent in the rational Euler system. -/
theorem exists_ramifiedFourier_laurentEulerFrame (n : ℕ) (hn : n ≠ 0)
    (A : Matrix ι ι F) (Y : (Matrix ι ι E)ˣ)
    (hD : Y.val.map (ramifiedFourierDerivation n hn) = A.map (ramifiedFourierScalar n hn) * Y.val)
    (hY : ∀ i j, ∃ f : P, Y.val i j = stage38_logAmbient f) :
    ∃ (V : (Matrix ι ι S)ˣ) (M : Matrix ι ι K), IsNilpotent M ∧
      (V.val.map laurentEuler + V.val * M.map (algebraMap K S) =
        (((n : K) • rationalFourierEulerMatrix n hn A).map ordinaryLaurentExpansion) * V.val) ∧
      (∀ i j (p : P), Y.val i j = stage38_logAmbient p → V.val i j = p.coeff 0) ∧
      ∃ (B : ℕ → Matrix ι ι K) (d : ℕ), (∀ t, d ≤ t → B t = 0) ∧
        ∀ i j (p : P) (t : ℕ), Y.val i j = stage38_logAmbient p →
          (V.val * (B t).map (algebraMap K S)) i j = p.coeff t := by
  choose f hf using hY
  let Z : Matrix ι ι P := Matrix.of f
  let e : P →ₐ[K] E := stage38_logAmbient
  have hZ : Y.val = e.toRingHom.mapMatrix Z := Matrix.ext hf
  have hDet : Z.det ≠ 0 := by
    intro h
    have hYDet := (Matrix.isUnit_iff_isUnit_det Y.val).mp Y.isUnit
    rw [hZ, ← RingHom.map_det, h, map_zero] at hYDet
    exact not_isUnit_zero hYDet
  have hDE := hD
  rw [hZ] at hDE
  have hDP := ordinaryEuler_of_ramifiedFourierFrame n hn A Z hDE
  obtain ⟨V, M, hM, hCoeff, hV⟩ :=
    exists_laurentEuler_of_formalLogFrame n hn ((rationalFourierEulerMatrix n hn A).map ordinaryLaurentExpansion)
      Z hDet hDP
  have hMap : (((n : K) • rationalFourierEulerMatrix n hn A).map ordinaryLaurentExpansion) =
      algebraMap K S (n : K) • (rationalFourierEulerMatrix n hn A).map ordinaryLaurentExpansion := by
    apply Matrix.ext
    intro i j
    let c : F := rationalFourierEulerMatrix n hn A i j
    change ordinaryLaurentExpansion ((n : K) • c) =
      algebraMap K S (n : K) * ordinaryLaurentExpansion c
    rw [Algebra.smul_def (n : K) c, map_mul, ordinaryLaurentExpansion.commutes]
  have hEntry (i j : ι) (p : P) (hp : Y.val i j = stage38_logAmbient p) : f i j = p :=
    stage38_logAmbient_injective ((hf i j).symm.trans hp)
  obtain ⟨B, d, hFinite, hMode⟩ :=
    exists_finite_formalLogCoefficient_factors n hn
      ((rationalFourierEulerMatrix n hn A).map ordinaryLaurentExpansion) Z hDet hDP
  refine ⟨V, M, hM, hV.trans (by rw [hMap]), ?_, B, d, hFinite, ?_⟩
  · intro i j p hp
    have h := congrArg (fun A : Matrix ι ι S => A i j) hCoeff
    exact h.trans (congrArg (fun f : P => f.coeff 0) (hEntry i j p hp))
  · intro i j p t hp
    rw [hCoeff, ← hMode t]
    exact congrArg (fun p : P => p.coeff t) (hEntry i j p hp)

end EValuesFactorization
