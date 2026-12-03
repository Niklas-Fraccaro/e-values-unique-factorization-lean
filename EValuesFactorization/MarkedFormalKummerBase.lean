import EValuesFactorization.ActualCoverFormalRefinement

/-! The marked formal Kummer coefficient and logarithm are the
coefficients of the actual native Laurent–logarithm base. -/

namespace EValuesFactorization

noncomputable section

open Function WideE StrictEUnit HahnSeries
open scoped LaurentSeries Polynomial TensorProduct

variable (k : Type*) [Field k]

local notation "L" => LaurentSeries k
local notation "V" => RatFunc L
local notation "Q" => RamifiedLogBase k
local notation "B" => KummerExtension k

/-- The Kummer coefficient is inserted through its finite Laurent series. -/
def formalKummerCoefficient (n : ℕ) : B n →+* V :=
  (RatFunc.C : L →+* V).comp
    (laurentPolynomialToSeries.toRingHom.comp (KummerExtension.toLaurent k n).toRingHom)

/-- Extending the coefficient map at the formal logarithm is the original
Laurent–logarithm embedding. -/
theorem formalKummerCoefficient_eval₂ (n : ℕ) :
    Polynomial.eval₂RingHom (formalKummerCoefficient k n) (RatFunc.X : V) =
      formalBaseEmbedding.toRingHom.comp
        (Polynomial.mapRingHom (KummerExtension.toLaurent k n).toRingHom) := by
  apply Polynomial.ringHom_ext
  · intro a
    change (Polynomial.C a).eval₂ (formalKummerCoefficient k n) RatFunc.X =
      formalBaseEmbedding ((Polynomial.C a).map (KummerExtension.toLaurent k n).toRingHom)
    rw [Polynomial.eval₂_C, Polynomial.map_C]
    change RatFunc.C (laurentPolynomialToSeries (KummerExtension.toLaurent k n a)) =
      algebraMap L[X] V ((Polynomial.C (KummerExtension.toLaurent k n a)).map
        (laurentPolynomialToSeries (k := k)).toRingHom)
    rw [Polynomial.map_C, RatFunc.algebraMap_C]
    rfl
  · change (Polynomial.X : Q n).eval₂ (formalKummerCoefficient k n) RatFunc.X =
      formalBaseEmbedding (Polynomial.X.map (KummerExtension.toLaurent k n).toRingHom)
    rw [Polynomial.eval₂_X, Polynomial.map_X]
    change RatFunc.X = algebraMap L[X] V (Polynomial.X.map (laurentPolynomialToSeries (k := k)).toRingHom)
    rw [Polynomial.map_X, RatFunc.algebraMap_X]

private theorem formalLaurentExpand_kummer (m : ℕ) (hm : 0 < m) (a : LaurentPolynomial k) :
    TateDisk.formalLaurentExpand k m hm (laurentPolynomialToSeries a) =
      laurentPolynomialToSeries (kummer k m a) := by
  apply HahnSeries.ext
  funext n
  by_cases hn : n ∈ Set.range (fun j : ℤ => (m : ℤ) * j)
  · obtain ⟨j, rfl⟩ := hn
    rw [TateDisk.formalLaurentExpand_coeff_mul, laurentPolynomialToSeries_coeff,
      laurentPolynomialToSeries_coeff]
    change a j = Finsupp.mapDomain (fun i : ℤ => (m : ℤ) * i) a ((m : ℤ) * j)
    rw [Finsupp.mapDomain_apply (f := fun i : ℤ => (m : ℤ) * i)
      (fun _ _ h => mul_left_cancel₀ (Int.natCast_ne_zero.mpr hm.ne') h)]
  · rw [TateDisk.formalLaurentExpand_coeff_notin_range m hm _ hn, laurentPolynomialToSeries_coeff]
    change 0 = Finsupp.mapDomain (fun i : ℤ => (m : ℤ) * i) a n
    exact (Finsupp.mapDomain_notin_range _ _ hn).symm

/-- At the refined native degree the coefficient is the original one
followed by the actual formal power substitution. -/
theorem formalKummerCoefficient_refinement {q m : ℕ} (hq : 0 < q) (hm : 0 < m)
    (a : B q) :
    formalKummerCoefficient k (q * m) (ramifiedKummerRefinement k (dvd_mul_right q m) a) =
      TateDisk.formalRatFuncExpand k m hm (formalKummerCoefficient k q a) := by
  have hdiv : q * m / q = m := Nat.mul_div_cancel_left m hq
  have hC (a₀ : L) : TateDisk.formalRatFuncExpand k m hm (RatFunc.C a₀) =
      RatFunc.C (TateDisk.formalLaurentExpand k m hm a₀) := by
    rw [← RatFunc.algebraMap_C, TateDisk.formalRatFuncExpand_algebraMap, Polynomial.map_C,
      RatFunc.algebraMap_C]
  change RatFunc.C (laurentPolynomialToSeries (kummer k (q * m / q) (KummerExtension.toLaurent k q a))) =
    TateDisk.formalRatFuncExpand k m hm
      (RatFunc.C (laurentPolynomialToSeries (KummerExtension.toLaurent k q a)))
  rw [hdiv, hC, formalLaurentExpand_kummer]

/-- Formal power substitution commutes with the native logarithmic-base
refinement and returns the same logarithm. -/
theorem formalKummerLog_refinement {q m : ℕ} (hq : 0 < q) (hm : 0 < m) (a : Q q) :
    formalBaseEmbedding ((ramifiedLogBaseRefinement k (dvd_mul_right q m) a).map
      (KummerExtension.toLaurent k (q * m)).toRingHom) =
      TateDisk.formalRatFuncExpand k m hm
        (formalBaseEmbedding (a.map (KummerExtension.toLaurent k q).toRingHom)) := by
  let e := TateDisk.formalRatFuncExpand k m hm
  let r := ramifiedLogBaseRefinement k (dvd_mul_right q m)
  let v (n : ℕ) := Polynomial.eval₂RingHom (formalKummerCoefficient k n) (RatFunc.X : V)
  have h : (v (q * m)).comp r.toRingHom = e.comp (v q) := by
    apply Polynomial.ringHom_ext
    · intro b
      change (v (q * m)) (r (Polynomial.C b)) = e (v q (Polynomial.C b))
      change (Polynomial.map (ramifiedKummerRefinement k (dvd_mul_right q m)).toRingHom
        (Polynomial.C b)).eval₂ (formalKummerCoefficient k (q * m)) RatFunc.X =
        e ((Polynomial.C b).eval₂ (formalKummerCoefficient k q) RatFunc.X)
      rw [Polynomial.map_C, Polynomial.eval₂_C, Polynomial.eval₂_C]
      exact formalKummerCoefficient_refinement k hq hm b
    · change v (q * m) (r Polynomial.X) = e (v q Polynomial.X)
      rw [ramifiedLogBaseRefinement_log]
      change Polynomial.X.eval₂ (formalKummerCoefficient k (q * m)) RatFunc.X =
        e (Polynomial.X.eval₂ (formalKummerCoefficient k q) RatFunc.X)
      rw [Polynomial.eval₂_X, Polynomial.eval₂_X]
      exact (TateDisk.formalRatFuncExpand_X m hm).symm
  dsimp only [v] at h
  rw [formalKummerCoefficient_eval₂, formalKummerCoefficient_eval₂] at h
  exact RingHom.congr_fun h a

/-- Refining the marked coordinate by a formal power cover produces the
literal power of the new parameter. -/
theorem formalKummerLog_refinement_on_coordinate {q m : ℕ} (hq : 0 < q) (hm : 0 < m) :
    TateDisk.formalRatFuncExpand k m hm
      (formalBaseEmbedding (Polynomial.C (LaurentPolynomial.T 1))) =
      formalBaseEmbedding (Polynomial.C (LaurentPolynomial.T (m : ℤ))) := by
  have h := formalKummerLog_refinement k hq hm (Polynomial.C (KummerExtension.power k q 1))
  have h₁ : (KummerExtension.toLaurent k q).toRingHom (KummerExtension.power k q 1) =
      LaurentPolynomial.T 1 := KummerExtension.toLaurent_power k q 1
  rw [Polynomial.map_C, h₁] at h
  rw [← h, ramifiedLogBaseRefinement_coordinate, Nat.mul_div_cancel_left m hq]
  congr 1
  change (Polynomial.mapRingHom (KummerExtension.toLaurent k (q * m)).toRingHom)
    ((Polynomial.C (KummerExtension.power k (q * m) 1)) ^ m) = _
  have h₂ : (KummerExtension.toLaurent k (q * m)).toRingHom (KummerExtension.power k (q * m) 1) =
      LaurentPolynomial.T 1 := KummerExtension.toLaurent_power k (q * m) 1
  rw [map_pow, Polynomial.coe_mapRingHom, Polynomial.map_C, h₂, ← map_pow, LaurentPolynomial.T_pow, mul_one]

end

end EValuesFactorization
