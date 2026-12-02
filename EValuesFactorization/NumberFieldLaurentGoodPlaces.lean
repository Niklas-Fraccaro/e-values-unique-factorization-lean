import EValuesFactorization.FinitePlacePadicIntegers
import EValuesFactorization.LaurentCoefficientMap
import EValuesFactorization.NumberFieldBombieriGalochkin

/-! Good finite places for the clearing denominator and rational residue. -/

noncomputable section

open NumberField Polynomial
open scoped NNReal

namespace EValuesFactorization

variable {K : Type*} [Field K] [NumberField K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- At a place where the original residue roots are integral, they remain
split rational p-integral roots in the completed field. -/
theorem finitePlace_split_rational_integral_residue (v : FinitePlace K) (M : Matrix ι ι K)
    (hSplit : M.charpoly.Splits (RingHom.id K))
    (hRat : ∀ a ∈ M.charpoly.roots, ∃ q : ℚ, (q : K) = a)
    (hInt : ∀ a ∈ M.charpoly.roots, v a ≤ 1) :
    let Mᵥ := (finitePlacePadicEmbedding v).mapMatrix M
    Mᵥ.charpoly.Splits (RingHom.id (FinitePlacePadicCompletion v)) ∧
      (∀ b ∈ Mᵥ.charpoly.roots, ∃ q : ℚ, (q : FinitePlacePadicCompletion v) = b) ∧
      (∀ b ∈ Mᵥ.charpoly.roots, ∃ z : ℤ_[finitePlaceRationalPrime v],
        algebraMap ℤ_[finitePlaceRationalPrime v] (FinitePlacePadicCompletion v) z = b) := by
  dsimp only
  refine ⟨charpoly_map_splits _ _ hSplit, ?_, ?_⟩
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := exists_charpoly_root_of_mem_map _ _ hSplit hb
    obtain ⟨q, rfl⟩ := hRat a ha
    exact ⟨q, (map_ratCast (finitePlacePadicEmbedding v) q).symm⟩
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := exists_charpoly_root_of_mem_map _ _ hSplit hb
    obtain ⟨q, hq⟩ := hRat a ha
    exact exists_padicInt_eq_finitePlacePadicEmbedding v (hInt a ha) hq

/-- A fixed denominator with nonzero constant coefficient, and a fixed
finite residue spectrum, give good reduction outside finitely many places. -/
theorem exists_finitePlace_good_laurent_clearing (T : K[X]) (hT₀ : T.coeff 0 ≠ 0)
    (M : Matrix ι ι K) :
    ∃ exceptional : Finset (FinitePlace K), ∀ v ∉ exceptional,
      ‖(finitePlacePolynomial v T).coeff 0‖₊ = 1 ∧
      (∀ n, ‖(finitePlacePolynomial v T).coeff n‖₊ ≤ 1) ∧
      (∀ a ∈ M.charpoly.roots, v a ≤ 1) := by
  classical
  obtain ⟨badT, hT⟩ := exists_finitePlace_unitGaussNorm (Finset.univ : Finset Unit) (fun _ => T)
  obtain ⟨badM, hM⟩ := exists_finitePlace_exceptional_for_coefficients M.charpoly.roots.toFinset id
  have hFinite := FinitePlace.mulSupport_finite hT₀
  refine ⟨(badT ∪ badM) ∪ hFinite.toFinset, fun v hv => ⟨?_, ?_, ?_⟩⟩
  · have hOne : v (T.coeff 0) = 1 := by
      by_contra h
      exact hv (Finset.mem_union_right _ (hFinite.mem_toFinset.mpr h))
    have hNorm : ‖finitePlacePadicEmbedding v (T.coeff 0)‖ = 1 := by
      rw [norm_finitePlacePadicEmbedding]
      change (v (T.coeff 0)) ^ finitePlaceNormExponent v = 1
      rw [hOne, Real.one_rpow]
    rw [finitePlacePolynomial, Polynomial.coeff_map]
    exact NNReal.eq hNorm
  · have hvT : v ∉ badT := fun h =>
      hv (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    have hGauss := hT v hvT () (Finset.mem_univ _)
    intro n
    simpa only [one_pow, mul_one] using
      (gaussNNNorm_coeff_le 1 (finitePlacePolynomial v T) n).trans hGauss
  · have hvM : v ∉ badM := fun h =>
      hv (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    intro a ha
    exact hM v hvM a (Multiset.mem_toFinset.mpr ha)

end EValuesFactorization
