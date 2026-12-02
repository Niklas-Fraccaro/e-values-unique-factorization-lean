import EValuesFactorization.FourierRadiusDefectBudget
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Nat.PrimeFin
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! The Fourier radius comparison for a finite direct sum of rational exponent blocks. -/

noncomputable section

open Filter HahnSeries Polynomial StrictEUnit
open scoped LaurentSeries PowerSeries ENNReal NNReal Asymptotics

namespace EValuesFactorization

section Blocks

variable {K ι b : Type*} [Field K] [Fintype ι] [DecidableEq ι] [Fintype b] [DecidableEq b]
  {s : b → ℕ}

private def blockDiagonalAlgHom (s : b → ℕ) :
    (∀ i, Matrix (Fin (s i)) (Fin (s i)) K) →ₐ[K]
      Matrix (Σ i, Fin (s i)) (Σ i, Fin (s i)) K where
  toRingHom := Matrix.blockDiagonal'RingHom (fun i => Fin (s i)) K
  commutes' c := by
    change Matrix.blockDiagonal' (algebraMap K (∀ i, Matrix (Fin (s i)) (Fin (s i)) K) c) = _
    simp only [Algebra.algebraMap_eq_smul_one, Matrix.blockDiagonal'_smul, Matrix.blockDiagonal'_one]

/-- In the chosen indexing, an exponent matrix is a direct sum of scalars plus
their corresponding nilpotent matrices. -/
def fourierBlockExponent (e : ι ≃ Σ i, Fin (s i)) (a : b → ℚ)
    (N : ∀ i, Matrix (Fin (s i)) (Fin (s i)) K) : Matrix ι ι K :=
  Matrix.reindexAlgEquiv K K e.symm
    (Matrix.blockDiagonal' fun i => (a i : K) • 1 + N i)

private theorem aeval_fourierBlockExponent_add_one (e : ι ≃ Σ i, Fin (s i)) (a : b → ℚ)
    (N : ∀ i, Matrix (Fin (s i)) (Fin (s i)) K) (P : K[X]) :
    aeval (fourierBlockExponent e a N + 1) P =
      Matrix.reindexAlgEquiv K K e.symm
        (Matrix.blockDiagonal' fun i => aeval (N i + ((a i : K) + 1) • 1) P) := by
  let F := (Matrix.reindexAlgEquiv K K e.symm).toAlgHom.comp (blockDiagonalAlgHom (K := K) s)
  have hShift : fourierBlockExponent e a N + 1 =
      F (fun i => N i + ((a i : K) + 1) • 1) := by
    change F (fun i => (a i : K) • 1 + N i) + 1 = _
    rw [← map_one F, ← map_add]
    congr 1
    funext i
    change (a i : K) • 1 + N i + 1 = N i + ((a i : K) + 1) • 1
    rw [add_smul, one_smul]
    ac_rfl
  rw [hShift, aeval_algHom_apply, aeval_pi]
  rfl

/-- Shifting the whole exponent matrix by one shifts each rational block by one. -/
theorem fourierBlockExponent_add_one (e : ι ≃ Σ i, Fin (s i)) (a : b → ℚ)
    (N : ∀ i, Matrix (Fin (s i)) (Fin (s i)) K) :
    fourierBlockExponent e a N + 1 =
      Matrix.reindexAlgEquiv K K e.symm
        (Matrix.blockDiagonal' fun i => N i + ((a i : K) + 1) • 1) := by
  simpa only [aeval_X] using aeval_fourierBlockExponent_add_one e a N (X : K[X])

private theorem mul_reindexBlockDiagonal_apply (e : ι ≃ Σ i, Fin (s i))
    (A : Matrix ι ι K) (P : ∀ i, Matrix (Fin (s i)) (Fin (s i)) K)
    (i : ι) (c : b) (j : Fin (s c)) :
    (A * Matrix.reindexAlgEquiv K K e.symm (Matrix.blockDiagonal' P)) i (e.symm ⟨c, j⟩) =
      ∑ k : Fin (s c), A i (e.symm ⟨c, k⟩) * P c k j := by
  rw [Matrix.mul_apply, ← Equiv.sum_comp e.symm, Fintype.sum_sigma]
  simp only [Function.comp_apply, Matrix.reindexAlgEquiv_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
  rw [Fintype.sum_eq_single c]
  · simp only [Matrix.blockDiagonal'_apply_eq]
  · intro c' hc'
    exact Finset.sum_eq_zero fun k _ => by
      rw [Matrix.blockDiagonal'_apply_ne P (k := c') (k' := c) k j hc', mul_zero]

/-- A column of the full Fourier polynomial action uses only the corresponding block. -/
theorem mul_aeval_fourierBlockExponent_apply (e : ι ≃ Σ i, Fin (s i)) (a : b → ℚ)
    (N : ∀ i, Matrix (Fin (s i)) (Fin (s i)) K) (P : K[X])
    (A : Matrix ι ι K) (i : ι) (c : b) (j : Fin (s c)) :
    (A * aeval (fourierBlockExponent e a N + 1) P) i (e.symm ⟨c, j⟩) =
      ∑ k : Fin (s c), A i (e.symm ⟨c, k⟩) *
        (aeval (N c + ((a c : K) + 1) • 1) P) k j := by
  rw [aeval_fourierBlockExponent_add_one, mul_reindexBlockDiagonal_apply]

end Blocks

section Radius

variable {K ι b : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  [Fintype ι] [DecidableEq ι] [Fintype b] [DecidableEq b] {s : b → ℕ}

/-- The whole Fourier prefactor has the ordinary radius bound. Each target
column only uses source columns from the same rational exponent block. -/
theorem matrixLaurentRadius_le_fourierBlocks (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (e : ι ≃ Σ i, Fin (s i)) (a : b → ℚ)
    (hNoninteger : ∀ i, ∀ z : ℤ, a i ≠ (z : ℚ)) (hDen : ∀ i, ¬ p ∣ (a i).den)
    (N : ∀ i, Matrix (Fin (s i)) (Fin (s i)) K) (h : b → ℕ) (hN : ∀ i, N i ^ h i = 0)
    (Y V : Matrix ι ι K⸨X⸩)
    (hV : ∀ n : ℕ, V.map (fun f => f.coeff (n : ℤ)) =
      Y.map (fun f => f.coeff (n : ℤ)) * aeval (fourierBlockExponent e a N + 1) (ascPochhammer K n)) :
    matrixLaurentRadius Y / (padicFactorialRadius p : ℝ≥0∞) ≤ matrixLaurentRadius V := by
  unfold matrixLaurentRadius matrixPowerSeriesRadius
  refine le_iInf fun i => le_iInf fun j => ?_
  obtain ⟨c, k, rfl⟩ : ∃ c, ∃ k : Fin (s c), e.symm ⟨c, k⟩ = j := by
    exact ⟨(e j).1, (e j).2, e.symm_apply_apply j⟩
  let E (l : Fin (s c)) (t : ℕ) : K⟦X⟧ := PowerSeries.mk (fun n =>
    (Y i (e.symm ⟨c, l⟩)).coeff (n : ℤ) *
      ((shiftedRisingPochhammer (a c : K) n).coeff t * (N c ^ t) l k))
  have hEntry : laurentPowerTail (V i (e.symm ⟨c,k⟩)) 0 =
      ∑ l : Fin (s c), ∑ t ∈ Finset.range (h c), E l t := by
    apply PowerSeries.ext
    intro n
    have he := congrArg (fun A : Matrix ι ι K => A i (e.symm ⟨c,k⟩)) (hV n)
    change (V i (e.symm ⟨c,k⟩)).coeff (n : ℤ) =
      ((Y.map (fun f => f.coeff (n : ℤ))) * aeval (fourierBlockExponent e a N + 1)
        (ascPochhammer K n)) i (e.symm ⟨c,k⟩) at he
    have hEval : aeval (N c + ((a c : K) + 1) • 1) (ascPochhammer K n) =
        aeval (N c) (shiftedRisingPochhammer (a c : K) n) := by
      simp only [shiftedRisingPochhammer, aeval_comp, map_add, aeval_X, aeval_C,
        Algebra.algebraMap_eq_smul_one, add_smul]
    simp only [laurentPowerTail, PowerSeries.coeff_mk, zero_add, map_sum, E]
    rw [he, mul_aeval_fourierBlockExponent_apply, hEval,
      aeval_matrix_eq_sum_of_pow_eq_zero (N c) _ (h c) (hN c)]
    simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  change ((⨅ i, ⨅ j, powerSeriesRadius (laurentPowerTail (Y i j) 0)) /
    (padicFactorialRadius p : ℝ≥0∞)) ≤ powerSeriesRadius (laurentPowerTail (V i (e.symm ⟨c,k⟩)) 0)
  rw [hEntry]
  apply le_powerSeriesRadius_sum
  intro l _
  apply le_powerSeriesRadius_sum
  intro t _
  have hTerm := radius_mul_shiftedRisingPochhammer_coeff_padic p (a c) (hNoninteger c) (hDen c)
    (fun n => (Y i (e.symm ⟨c,l⟩)).coeff (n : ℤ)) t ((N c ^ t) l k)
  have hTerm' : powerSeriesRadius (laurentPowerTail (Y i (e.symm ⟨c,l⟩)) 0) /
      (padicFactorialRadius p : ℝ≥0∞) ≤ powerSeriesRadius (E l t) := by
    change (FormalMultilinearSeries.ofScalars K
      (fun n => PowerSeries.coeff K n (laurentPowerTail (Y i (e.symm ⟨c,l⟩)) 0))).radius /
        (padicFactorialRadius p : ℝ≥0∞) ≤
      (FormalMultilinearSeries.ofScalars K (fun n => PowerSeries.coeff K n (E l t))).radius
    simpa only [laurentPowerTail, E, PowerSeries.coeff_mk, zero_add] using hTerm
  exact (ENNReal.div_le_div_right ((iInf_le _ i).trans (iInf_le _ (e.symm ⟨c,l⟩))) _).trans hTerm'

end Radius

section GenericComparison

variable {K b : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [CharZero K] [Fintype b] [DecidableEq b] {s : b → ℕ} {d : ℕ}

/-- The unit-Gauss upper defect estimate applies to a whole Laurent Fourier
prefactor with finitely many rational exponent and logarithm blocks. -/
theorem log_fourier_generic_radius_defect_le_of_laurent_blocks
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K] [Algebra ℤ_[p] K] [IsBoundedSMul ℤ_[p] K]
    (T : K[X]) (hT : T ≠ 0) (U : Matrix (Fin d) (Fin d) K[X])
    (D : ℕ) (hTDegree : T.natDegree ≤ D) (hUDegree : ∀ i j, (U i j).natDegree ≤ D)
    (M : Matrix (Fin d) (Fin d) K) (hSplit : M.charpoly.Splits (RingHom.id K))
    (hRoots : ∀ x ∈ M.charpoly.roots, ∃ a : ℤ_[p], algebraMap ℤ_[p] K a = x)
    (e : Fin d ≃ Σ i, Fin (s i)) (a : b → ℚ)
    (hNoninteger : ∀ i, ∀ z : ℤ, a i ≠ (z : ℚ)) (hDen : ∀ i, ¬ p ∣ (a i).den)
    (N : ∀ i, Matrix (Fin (s i)) (Fin (s i)) K) (h : b → ℕ) (hN : ∀ i, N i ^ h i = 0)
    (Y V : Matrix (Fin d) (Fin d) K⸨X⸩) (hDet : V.det ≠ 0)
    (hFourier : ∀ n : ℕ, V.map (fun f => f.coeff (n : ℤ)) =
      Y.map (fun f => f.coeff (n : ℤ)) * aeval (fourierBlockExponent e a N + 1) (ascPochhammer K n))
    (hV : algebraMap K[X] K⸨X⸩ T • V.map laurentEuler =
      single (1 : ℤ) (1 : K) • ((algebraMap K[X] K⸨X⸩).mapMatrix U * V) -
        algebraMap K[X] K⸨X⸩ T • (V * (algebraMap K K⸨X⸩).mapMatrix M))
    {r : ℝ≥0∞} (hr : 0 < r) (hR : r ≤ matrixLaurentRadius Y) :
    let Rgen := (gaussPointMatrixCappedRadius T U 0).toReal
    0 < Rgen ∧ Real.log (1 / Rgen) ≤ (1 + (D : ℝ)) *
      fourierOrdinaryRadiusDefect (padicFactorialRadius p) r := by
  apply log_fourier_generic_radius_defect_le_of_laurent_radius p T hT U D hTDegree hUDegree
    M hSplit hRoots V hDet hV hr
  exact (ENNReal.div_le_div_right hR _).trans
    (matrixLaurentRadius_le_fourierBlocks p e a hNoninteger hDen N h hN Y V hFourier)

end GenericComparison

section ExceptionalPrimes

variable {b : Type*} [Fintype b]

/-- The primes excluded by all rational exponents of the Fourier prefactor. -/
def fourierExponentBadPrimes (a : b → ℚ) : Finset ℕ :=
  (∏ i, (a i).den).primeFactors

theorem not_dvd_fourierExponent_den_of_good_prime (a : b → ℚ) {p : ℕ} (hp : p.Prime)
    (hGood : p ∉ fourierExponentBadPrimes a) (i : b) : ¬ p ∣ (a i).den := by
  classical
  intro h
  apply hGood
  rw [fourierExponentBadPrimes, Nat.mem_primeFactors]
  exact ⟨hp, h.trans (Finset.dvd_prod_of_mem (fun j => (a j).den) (Finset.mem_univ i)),
    Finset.prod_ne_zero_iff.mpr fun j _ => (a j).den_nz⟩

/-- At places with finite fibers over rational primes, one finite exceptional
set excludes every exponent denominator as well as the preexisting bad places. -/
theorem exists_fourierDenominator_place_exceptions {ι : Type*} [DecidableEq ι]
    (primeOf : ι → ℕ) (hPrime : ∀ v, (primeOf v).Prime)
    (hFiber : ∀ q : ℕ, (primeOf ⁻¹' ({q} : Set ℕ)).Finite)
    (a : b → ℚ) (exceptional : Finset ι) :
    ∃ excluded : Finset ι, exceptional ⊆ excluded ∧
      ∀ v ∉ excluded, ∀ i, ¬ primeOf v ∣ (a i).den := by
  classical
  have hFinite := (fourierExponentBadPrimes a).finite_toSet.preimage' (f := primeOf)
    (fun q _ => hFiber q)
  refine ⟨exceptional ∪ hFinite.toFinset, Finset.subset_union_left, ?_⟩
  intro v hv i
  apply not_dvd_fourierExponent_den_of_good_prime a (hPrime v) _ i
  intro hBad
  apply hv
  exact Finset.mem_union.mpr (Or.inr (hFinite.mem_toFinset.mpr hBad))

/-- A uniform comparison at the primes allowed by all Fourier blocks suffices
for both summed Bombieri bounds. -/
theorem bombieriBudgets_of_fourierBlocks_good_primes {ι : Type*} [DecidableEq ι]
    (primeOf : ι → ℕ) (hPrime : ∀ v, (primeOf v).Prime)
    (hFiber : ∀ q : ℕ, (primeOf ⁻¹' ({q} : Set ℕ)).Finite)
    (a : b → ℚ) (exceptional : Finset ι) (places : ℕ → Finset ι)
    (π : ι → ℝ≥0) (r : ι → ℝ≥0∞) (Rgen : ι → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hr : ∀ v, 0 < r v)
    (hComp : ∀ v ∉ exceptional, (∀ i, ¬ primeOf v ∣ (a i).den) →
      Real.log (1 / Rgen v) ≤ C * fourierOrdinaryRadiusDefect (π v) (r v)) :
    ((∃ A : ℝ, ∀ n, (∑ v ∈ places n, fourierOrdinaryRadiusDefect (π v) (r v)) ≤ A) →
      ∃ B : ℝ, ∀ n, (∑ v ∈ places n, radiusDefect 1 (Rgen v)) ≤ B) ∧
    (((fun n => ∑ v ∈ places n, fourierOrdinaryRadiusDefect (π v) (r v)) =o[atTop]
      fun n => Real.log (n : ℝ)) →
      (fun n => ∑ v ∈ places n, radiusDefect 1 (Rgen v)) =o[atTop] fun n => Real.log (n : ℝ)) := by
  obtain ⟨excluded, hSub, hGood⟩ :=
    exists_fourierDenominator_place_exceptions primeOf hPrime hFiber a exceptional
  have hPoint (v : ι) (hv : v ∉ excluded) :
      Real.log (1 / Rgen v) ≤ C * fourierOrdinaryRadiusDefect (π v) (r v) :=
    hComp v (fun h => hv (hSub h)) (hGood v hv)
  exact ⟨bounded_bombieriBudget_of_fourier excluded places π r Rgen C hC hr hPoint,
    littleO_bombieriBudget_of_fourier excluded places π r Rgen C hC hr hPoint⟩

end ExceptionalPrimes

end EValuesFactorization
