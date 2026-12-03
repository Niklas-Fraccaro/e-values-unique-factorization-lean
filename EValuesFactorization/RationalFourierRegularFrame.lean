import EValuesFactorization.RationalFourierFrameAssembly
import EValuesFactorization.RationalFourierCoefficientExtraction
import EValuesFactorization.RationalFourierRegularClearing

/-! The Fourier transform of the original source frame gives the Laurent unit used in arithmetic. -/

noncomputable section

open HahnSeries StrictEUnit
open scoped LaurentSeries Matrix Polynomial PowerSeries

namespace EValuesFactorization

variable {K b : Type*} [Field K] [CharZero K] [Fintype b] {d : ℕ}

local notation "ι" => Fin d
local notation "F" => RatFunc K
local notation "P" => (K⸨X⸩)[X]

/-- In the basis of the actual Fourier quotient chosen from its
fundamental matrix, the transformed source frame has a Laurent prefactor
with nilpotent Euler residue and a normalized rational clearing. -/
theorem exists_regularEulerFrame_of_fourierLogFrame
    (A : Matrix ι ι (LaurentPolynomial K))
    (hRank : FiniteDimensional F (RationalFourierSpace A) ∧
      Module.finrank F (RationalFourierSpace A) = Fintype.card ι)
    (n : ℕ) (hn : n ≠ 0) (classOf : ι → b) (m : b → ℤ)
    (hm : Function.Injective fun k => m k % (n : ℤ))
    (a : b → K) (ha : ∀ k, (m k : K) / (n : K) = a k)
    (noninteger : ∀ k : b, ∀ j : ℤ, a k ≠ (j : K))
    (p : Matrix ι ι P) (hp : IsUnit (p.map fun f => f.coeff 0))
    (hSource : ∀ j i, generalizedLogOrdinaryDerivative (a (classOf j))
        (logPolynomialToCoefficientSeries (p i j)) =
      ((fun l => logPolynomialToCoefficientSeries (p l j)) ᵥ* A.map logLaurentPolynomialEmbedding) i) :
    ∃ (basis : Basis ι F (RationalFourierSpace A))
      (V : (Matrix ι ι K⸨X⸩)ˣ) (M : Matrix ι ι K)
      (L : (Matrix ι ι (LaurentPolynomial K))ˣ) (Z : (Matrix ι ι K⟦X⟧)ˣ)
      (T : K[X]) (U : Matrix ι ι K[X]),
      (∀ i, ∃ v : ι → LaurentPolynomial K,
        basis i = (LinearMap.range (rationalFourierRelation A)).mkQ (rationalLaurentVectorMap v)) ∧
      IsNilpotent M ∧
      (V.val.map laurentEuler + V.val * M.map (algebraMap K K⸨X⸩) =
        (((n : K) • rationalFourierEulerMatrix n hn
          (Matrix.of fun i j => basis.repr (rationalFourierDifferentiation A (basis i)) j)).map
          ordinaryLaurentExpansion) * V.val) ∧
      T.coeff 0 ≠ 0 ∧ (PowerSeries.constantCoeff K).mapMatrix Z.val = 1 ∧
      V.val = laurentPolynomialToSeries.toRingHom.mapMatrix L.val * (ofPowerSeries ℤ K).mapMatrix Z.val ∧
      ((T : K⟦X⟧) • (Z.val.map powerSeriesEuler + Z.val * (PowerSeries.C K).mapMatrix M) =
        Polynomial.coeToPowerSeries.ringHom.mapMatrix U * Z.val) ∧
      (∀ i j (v : ι → LaurentPolynomial K) (f : P),
        basis i = (LinearMap.range (rationalFourierRelation A)).mkQ (rationalLaurentVectorMap v) →
        logPolynomialToCoefficientSeries f =
          fourierLogBlockEquiv (a (classOf j)) (noninteger (classOf j))
            (logLaurentRowFunctional (fun l => logPolynomialToCoefficientSeries (p l j)) v) →
        V.val i j = single (m (classOf j)) (1 : K) * stage38_laurentRamification n hn (f.coeff 0)) ∧
      (∃ (S₀ : K[X]) (U₀ W₀ : Matrix ι ι K[X]), S₀ ≠ 0 ∧
        (∀ i j, algebraMap K[X] F (U₀ i j) = algebraMap K[X] F S₀ *
          ((n : K) • rationalFourierEulerMatrix n hn
            (Matrix.of fun i j => basis.repr (rationalFourierDifferentiation A (basis i)) j)) i j) ∧
        S₀ = Polynomial.X ^ S₀.natTrailingDegree * T ∧
        W₀ = (Polynomial.X : K[X]) ^ S₀.natTrailingDegree • U ∧
        Polynomial.toLaurent S₀ • L.val.map finiteLaurentEuler + L.val * Polynomial.toLaurent.mapMatrix W₀ =
          Polynomial.toLaurent.mapMatrix U₀ * L.val) ∧
      ∃ (B : ℕ → Matrix ι ι K) (dLog : ℕ), (∀ t, dLog ≤ t → B t = 0) ∧
      ∀ j (v : ι → LaurentPolynomial K) (f : P) (k : ℤ) (t : ℕ),
        logPolynomialToCoefficientSeries f =
          fourierLogBlockEquiv (a (classOf j)) (noninteger (classOf j))
            (logLaurentRowFunctional (fun i => logPolynomialToCoefficientSeries (p i j)) v) →
        (∑ i, ordinaryLaurentExpansion (rationalFourierReciprocal n hn
          (basis.repr ((LinearMap.range (rationalFourierRelation A)).mkQ (rationalLaurentVectorMap v)) i)) *
          (V.val * (B t).map (algebraMap K K⸨X⸩)) i j).coeff ((n : ℤ) * k + m (classOf j)) =
          (f.coeff t).coeff k := by
  letI : Algebra F (RatFunc (LaurentSeries K)) := ramifiedFourierAlgebra n hn
  obtain ⟨Q, basis, Y, hLaurent, hReal, hQ, hY, hD⟩ :=
    exists_ramifiedFourier_fundamentalMatrix_of_logFrame A hRank n hn classOf m hm a ha noninteger p hp hSource
  let B : Matrix ι ι F := Matrix.of fun i j => basis.repr (rationalFourierDifferentiation A (basis i)) j
  have hDE : Y.val.map (ramifiedFourierDerivation n hn) = B.map (ramifiedFourierScalar n hn) * Y.val := hD
  have hLift (i j : ι) : ∃ f : P, Y.val i j = stage38_logAmbient f := by
    obtain ⟨f, hf⟩ := hQ j (basis i)
    exact ⟨Polynomial.C (single (m (classOf j)) (1 : K)) * stage38_logRamification n hn f,
      (hY i j).trans hf⟩
  obtain ⟨V, M, hM, hEq, hLogZero, modes, dLog, hFinite, hMode⟩ :=
    exists_ramifiedFourier_laurentEulerFrame n hn B Y hDE hLift
  have hC : (HahnSeries.C : K →+* K⸨X⸩) = algebraMap K K⸨X⸩ := by
    apply RingHom.ext
    intro c
    exact (LaurentSeries.algebraMap_apply K c).symm
  obtain ⟨L, Z, T, U, hT, hZ, hFactor, hNormalized, hGauge⟩ :=
    exists_regularClearedEuler_of_rationalLaurentFrame ((n : K) • rationalFourierEulerMatrix n hn B) V M
      (by rw [hC]; exact hEq)
  refine ⟨basis, V, M, L, Z, T, U, hLaurent, hM, hEq, hT, hZ, hFactor, hNormalized, ?_, hGauge,
    modes, dLog, hFinite, ?_⟩
  · intro i j v f hv hf
    let g := Polynomial.C (single (m (classOf j)) (1 : K)) * stage38_logRamification n hn f
    have hg : Y.val i j = stage38_logAmbient g := by
      rw [hY i j, hv]
      exact hReal j v f hf
    exact (hLogZero i j g hg).trans (by
      rw [show g = _ from rfl, Polynomial.coeff_C_mul, stage38_logRamification_coeff])
  · intro j v f k t hf
    choose g hg using fun i => hLift i j
    have hEntry (i : ι) : (V.val * (modes t).map (algebraMap K K⸨X⸩)) i j = (g i).coeff t :=
      hMode i j (g i) t (hg i)
    let loc := (LinearMap.range (rationalFourierRelation A)).mkQ (rationalLaurentVectorMap v)
    simpa only [hEntry, loc] using logCoeff_rationalFourierBasis_ramifiedLogBlock n hn basis loc
      (m (classOf j)) k f g t (Q j) (fun i => (hY i j).symm.trans (hg i)) (hReal j v f hf)

end EValuesFactorization
