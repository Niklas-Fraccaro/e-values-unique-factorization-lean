import EValuesFactorization.ArithmeticLaurentNumerator
import EValuesFactorization.StrictFrobeniusAlgebra

/-! Actual Laurent prefactor entries give arithmetic of every source log mode. -/

noncomputable section

open HahnSeries StrictEUnit WideE
open scoped LaurentSeries Matrix Polynomial WideE

namespace EValuesFactorization

local notation "κ" => WideE.AlgebraicComplex

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

set_option synthInstance.maxHeartbeats 85000 in
private theorem exists_realized_logMode_of_prefactor
    (V : Subalgebra (LaurentPolynomial κ) WidePunctured)
    (e : K →+* κ) (Y : Matrix ι ι K⸨X⸩) (p : Matrix ι ι (K⸨X⸩)[X])
    (M : ℕ → Matrix ι ι K)
    (hModes : ∀ k, p.map (fun x => x.coeff k) = Y *
      (HahnSeries.C : K →+* K⸨X⸩).mapMatrix (M k))
    (hReal : ∀ i j, ∃ u : V, wideLaurentTaylor u.val = laurentSeriesMap e (Y i j))
    (i j : ι) (k : ℕ) :
    ∃ u : V, wideLaurentTaylor u.val = laurentSeriesMap e ((p i j).coeff k) := by
  let Z : Matrix ι ι V := fun i j => Classical.choose (hReal i j)
  let t := wideLaurentTaylor.toRingHom.comp V.val.toRingHom
  let c (a : K) := algebraMap (LaurentPolynomial κ) V (LaurentPolynomial.C (e a))
  have hConst (a : K) : t (c a) = (HahnSeries.C : κ →+* κ⸨X⸩) (e a) := by
    change wideLaurentTaylor (V.val (algebraMap (LaurentPolynomial κ) V (LaurentPolynomial.C (e a)))) = _
    rw [AlgHom.commutes]
    exact wideLaurentTaylor_C (e a)
  have hZ : Z.map t = Y.map (laurentSeriesMap e) :=
    Matrix.ext fun i j => Classical.choose_spec (hReal i j)
  have hM : ((M k).map c).map t =
      (((HahnSeries.C : K →+* K⸨X⸩).mapMatrix (M k)).map (laurentSeriesMap e)) :=
    Matrix.ext fun i j => (hConst (M k i j)).trans (laurentSeriesMap_C e (M k i j)).symm
  let U : Matrix ι ι V := Z * (M k).map c
  have hU : U.map t = (p.map fun f => f.coeff k).map (laurentSeriesMap e) := by
    change (Z * (M k).map c).map t = _
    rw [Matrix.map_mul, hZ, hM, ← Matrix.map_mul, ← hModes k]
  exact ⟨U i j, congrArg (fun A : Matrix ι ι κ⸨X⸩ => A i j) hU⟩

/-- Every source log mode has shifted arithmetic when the Laurent
prefactor entries belong to the actual strict or broad Laurent ring. -/
theorem rationalFourierSource_shiftedModeArithmetic_of_actualPrefactor
    (e : K →+* κ) (Y : Matrix ι ι K⸨X⸩) (p : Matrix ι ι (K⸨X⸩)[X])
    (M : ℕ → Matrix ι ι K)
    (hModes : ∀ k, p.map (fun x => x.coeff k) = Y *
      (HahnSeries.C : K →+* K⸨X⸩).mapMatrix (M k)) :
    ((∀ i j, ∃ u : strictInWideLaurent, wideLaurentTaylor u.val = laurentSeriesMap e (Y i j)) →
      ∀ i j k, ∃ m, HasStrictEArithmetic (shiftedLaurentFactorialCoefficients e m ((p i j).coeff k))) ∧
    ((∀ i j, ∃ u : WidePunctured, wideLaurentTaylor u = laurentSeriesMap e (Y i j)) →
      ∀ i j k, ∃ m, HasWideEArithmetic (shiftedLaurentFactorialCoefficients e m ((p i j).coeff k))) := by
  constructor
  · intro hReal i j k
    obtain ⟨u, hu⟩ := exists_realized_logMode_of_prefactor strictInWideLaurent e Y p M hModes hReal i j k
    exact exists_shiftedLaurentFactorialArithmetic_of_strictNumerator e _ u.val u.property hu
  · intro hReal i j k
    let V : Subalgebra (LaurentPolynomial κ) WidePunctured := ⊤
    have hV (i j : ι) : ∃ u : V, wideLaurentTaylor u.val = laurentSeriesMap e (Y i j) := by
      obtain ⟨u, hu⟩ := hReal i j
      exact ⟨⟨u, by simp [V]⟩, hu⟩
    obtain ⟨u, hu⟩ := exists_realized_logMode_of_prefactor V e Y p M hModes hV i j k
    exact exists_shiftedLaurentFactorialArithmetic_of_wideNumerator e _ u.val hu

end EValuesFactorization
