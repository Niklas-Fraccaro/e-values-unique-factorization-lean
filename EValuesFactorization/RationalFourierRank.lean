import EValuesFactorization.FilteredLinearCokernel
import EValuesFactorization.FourierLocalOrders
import EValuesFactorization.LaurentGaugeFiltrationRank
import EValuesFactorization.RationalFourierConnection

/-! The two local normal forms compute the rank of the rational Fourier connection. -/

noncomputable section

open HahnSeries StrictEUnit
open scoped LaurentSeries Matrix

namespace EValuesFactorization

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

local notation "F" => RatFunc K
local notation "P" => LaurentPolynomial F
local notation "V" => ι → P
local notation "S" => F⸨X⸩

/-- The origin normal form drops the order by one. The infinity normal form
preserves order. Thus the exact preimages of the codomain truncations have
codimension equal to the original rank. -/
theorem rationalFourier_finiteDimensional_and_finrank
    (A : Matrix ι ι (LaurentPolynomial K)) (H₀ Hinf : (Matrix ι ι S)ˣ)
    (M₀ Minf : Matrix ι ι F) (Rinf : Matrix ι ι S)
    (hM₀ : ∀ n : ℤ, Function.Injective fun v : ι → F => (fun i => (n : F) * v i) + M₀ *ᵥ v)
    (hMinf : Function.Injective (Minf.mulVec : (ι → F) → (ι → F)))
    (hRinf : ∀ i j n, n ≤ 0 → (Rinf i j).coeff n = 0)
    (hOrigin : ∀ v : V,
      let f := laurentGaugeAction H₀.val laurentPolynomialToSeries v
      let g := laurentGaugeAction H₀.val laurentPolynomialToSeries (rationalFourierRelation A v)
      ∀ i, g i = single (-1 : ℤ) (1 : F) *
        (laurentEuler (f i) + (((HahnSeries.C : F →+* S).mapMatrix M₀) *ᵥ f) i) +
          (RatFunc.X : F) • f i)
    (hInfinity : ∀ v : V,
      let f := laurentGaugeAction Hinf.val laurentPolynomialToSeriesAtInfinity v
      let g := laurentGaugeAction Hinf.val laurentPolynomialToSeriesAtInfinity
        (rationalFourierRelation A v)
      ∀ i, g i = -(single (1 : ℤ) (1 : F) * laurentEuler (f i)) +
        (((HahnSeries.C : F →+* S).mapMatrix Minf) *ᵥ f) i + (Rinf *ᵥ f) i) :
    FiniteDimensional F (RationalFourierSpace A) ∧
      Module.finrank F (RationalFourierSpace A) = Fintype.card ι := by
  let D := rationalFourierRelation A
  let L₀ := laurentGaugeAction H₀.val laurentPolynomialToSeries
  let Linf := laurentGaugeAction Hinf.val laurentPolynomialToSeriesAtInfinity
  have hOrd₀ (v : V) (b : ℤ) :
      (∀ i, LaurentCoeffVanishBelow (b - 1) (L₀ (D v) i)) ↔
        ∀ i, LaurentCoeffVanishBelow b (L₀ v i) := by
    have h := fourierOrigin_coeff_vanish_iff M₀ (RatFunc.X : F) (L₀ v) (L₀ (D v)) b hM₀ (hOrigin v)
    exact ⟨fun hG i n hn => h.mp (fun j hj k => hG k j hj) n hn i,
      fun hF i n hn => h.mpr (fun j hj k => hF k j hj) n hn i⟩
  have hOrdInf (v : V) (b : ℤ) :
      (∀ i, LaurentCoeffVanishBelow b (Linf (D v) i)) ↔
        ∀ i, LaurentCoeffVanishBelow b (Linf v i) := by
    have h := fourierInfinity_coeff_vanish_iff Minf Rinf (Linf v) (Linf (D v)) b
      hMinf hRinf (hInfinity v)
    exact ⟨fun hG i n hn => h.mp (fun j hj k => hG k j hj) n hn i,
      fun hF i n hn => h.mpr (fun j hj k => hF k j hj) n hn i⟩
  have hInjective : Function.Injective D := by
    apply (LinearMap.ker_eq_bot).mp
    apply bot_unique
    intro v hv
    have hDv : D v = 0 := LinearMap.mem_ker.mp hv
    have hLv : L₀ v = 0 := by
      funext i
      ext n
      have h := (hOrd₀ v (n + 1)).mp (by
        rw [hDv, map_zero]
        exact fun _ _ _ => coeff_zero)
      simpa only [Pi.zero_apply, coeff_zero] using h i n (by omega)
    have hExpanded : (fun i => (laurentPolynomialToSeries (k := F)) (v i)) = 0 := by
      have h := congrArg (fun w : ι → S => H₀.inv *ᵥ w) hLv
      change H₀.inv *ᵥ (H₀.val *ᵥ fun i => laurentPolynomialToSeries (v i)) = H₀.inv *ᵥ 0 at h
      have hInv : H₀.inv * H₀.val = 1 := H₀.inv_mul
      rwa [Matrix.mulVec_mulVec, hInv, Matrix.one_mulVec, Matrix.mulVec_zero] at h
    rw [Submodule.mem_bot]
    funext i
    exact laurentPolynomialToSeries_injective (by
      simpa only [Pi.zero_apply, map_zero] using congrFun hExpanded i)
  let B := laurentGaugeDomain H₀.val Hinf.val
  let C := laurentGaugeCodomain H₀.val Hinf.val
  obtain ⟨N, hDim⟩ := exists_finrank_laurentGaugeCodomain_eq H₀ Hinf
  refine finiteDimensional_quotient_range_and_finrank_of_filtered D hInjective B C
    (monotone_laurentGaugeCodomain _ _) (iSup_laurentGaugeCodomain _ _) N (Fintype.card ι)
    (fun n _ => finiteDimensional_laurentGaugeFiltration H₀ Hinf _ _) ?_ ?_
  · intro n _
    ext v
    exact and_congr (hOrd₀ v (-(n : ℤ))) (hOrdInf v (-(n : ℤ)))
  · intro n hn
    change Module.finrank F (laurentGaugeCodomain H₀.val Hinf.val n) -
      Module.finrank F (laurentGaugeDomain H₀.val Hinf.val n) = Fintype.card ι
    rw [hDim n hn, Nat.add_sub_cancel_left]

end EValuesFactorization
