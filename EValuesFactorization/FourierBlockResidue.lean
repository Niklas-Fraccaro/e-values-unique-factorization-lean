import EValuesFactorization.FourierBlockRadius
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.Group.Pi.Units

/-! The split and p-integral residue of the Fourier exponent blocks. -/

noncomputable section

open HahnSeries Polynomial StrictEUnit
open scoped LaurentSeries ENNReal NNReal

namespace EValuesFactorization

section Roots

variable {K ι b : Type*} [Field K] [Fintype ι] [DecidableEq ι] [Fintype b] [DecidableEq b]
  {s : b → ℕ}

private theorem eval_charpoly_eq_det_scalar_sub (M : Matrix ι ι K) (x : K) :
    M.charpoly.eval x = (x • (1 : Matrix ι ι K) - M).det := by
  rw [Matrix.charpoly]
  change evalRingHom x M.charmatrix.det = (x • (1 : Matrix ι ι K) - M).det
  rw [RingHom.map_det]
  congr 1
  apply Matrix.ext
  intro i j
  change (M.charmatrix i j).eval x = (x • (1 : Matrix ι ι K) - M) i j
  by_cases hij : i = j
  · subst j
    simp only [Matrix.charmatrix_apply_eq, eval_sub, eval_X, eval_C, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one]
  · simp only [Matrix.charmatrix_apply_ne _ i j hij, eval_neg, eval_C, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply_ne hij, smul_eq_mul, mul_zero, zero_sub]

private theorem isUnit_scalar_sub_nilpotent {j : Type*} [Fintype j] [DecidableEq j]
    (u : K) (hu : u ≠ 0) (N : Matrix j j K) (hN : IsNilpotent N) :
    IsUnit (u • (1 : Matrix j j K) - N) := by
  have hU : IsUnit (algebraMap K (Matrix j j K) u) :=
    (isUnit_iff_ne_zero.mpr hu).map (algebraMap K (Matrix j j K))
  have h := hU.mul (hN.smul u⁻¹).isUnit_one_sub
  rw [← Algebra.smul_def, smul_sub, smul_smul, mul_inv_cancel₀ hu, one_smul] at h
  exact h

/-- Every characteristic root of the Fourier exponent matrix is a shifted
rational exponent of one of its blocks. -/
theorem fourierBlockExponent_root (e : ι ≃ Σ i, Fin (s i)) (a : b → ℚ)
    (N : ∀ i, Matrix (Fin (s i)) (Fin (s i)) K) (h : b → ℕ) (hN : ∀ i, N i ^ h i = 0)
    (x : K) (hx : x ∈ (fourierBlockExponent e a N + 1).charpoly.roots) :
    ∃ i, x = (a i : K) + 1 := by
  classical
  let M := fourierBlockExponent e a N + 1
  change x ∈ M.charpoly.roots at hx
  have hxzero := (Polynomial.mem_roots (Matrix.charpoly_monic M).ne_zero).mp hx
  change M.charpoly.eval x = 0 at hxzero
  by_contra! hne
  let B : ∀ i, Matrix (Fin (s i)) (Fin (s i)) K := fun i => N i + ((a i : K) + 1) • 1
  have hEach : ∀ i, IsUnit (((x : K) • 1 - B i)) := by
    intro i
    have he : x • (1 : Matrix (Fin (s i)) (Fin (s i)) K) - B i =
        (x - ((a i : K) + 1)) • 1 - N i := by
      dsimp only [B]
      rw [sub_smul]
      abel
    rw [he]
    exact isUnit_scalar_sub_nilpotent _ (sub_ne_zero.mpr (hne i)) _ ⟨h i, hN i⟩
  have hPi : IsUnit ((x : K) • (1 : ∀ i, Matrix (Fin (s i)) (Fin (s i)) K) - B) :=
    Pi.isUnit_iff.mpr hEach
  have hBlock := hPi.map (Matrix.blockDiagonal'RingHom (fun i => Fin (s i)) K)
  change IsUnit (Matrix.blockDiagonal' ((x : K) • 1 - B)) at hBlock
  rw [Matrix.blockDiagonal'_sub, Matrix.blockDiagonal'_smul, Matrix.blockDiagonal'_one] at hBlock
  let F := Matrix.reindexAlgEquiv K K e.symm
  have hFull := hBlock.map F
  rw [map_sub, map_smul, map_one] at hFull
  have hM : F (Matrix.blockDiagonal' B) = M := (fourierBlockExponent_add_one e a N).symm
  rw [hM] at hFull
  rw [eval_charpoly_eq_det_scalar_sub] at hxzero
  exact (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hFull)) hxzero

private theorem map_fourierBlockExponent [CharZero K] {L : Type*} [Field L] [CharZero L]
    (φ : K →+* L) (e : ι ≃ Σ i, Fin (s i)) (a : b → ℚ)
    (N : ∀ i, Matrix (Fin (s i)) (Fin (s i)) K) :
    (fourierBlockExponent e a N).map φ = fourierBlockExponent e a (fun i => (N i).map φ) := by
  apply Matrix.ext
  intro i j
  simp only [fourierBlockExponent, Matrix.reindexAlgEquiv_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, Matrix.map_apply, Equiv.symm_symm, Matrix.blockDiagonal'_apply]
  split_ifs with hij
  · simp only [Matrix.add_apply, map_add, Matrix.smul_apply, smul_eq_mul, map_mul, map_ratCast,
      Matrix.one_apply]
    split_ifs <;> simp
  · exact map_zero φ

/-- The Fourier exponent matrix has split characteristic polynomial over
the original characteristic-zero coefficient field. -/
theorem fourierBlockExponent_add_one_splits [CharZero K]
    (e : ι ≃ Σ i, Fin (s i)) (a : b → ℚ)
    (N : ∀ i, Matrix (Fin (s i)) (Fin (s i)) K) (h : b → ℕ) (hN : ∀ i, N i ^ h i = 0) :
    (fourierBlockExponent e a N + 1).charpoly.Splits (RingHom.id K) := by
  let L := AlgebraicClosure K
  let φ : K →+* L := algebraMap K L
  let M := fourierBlockExponent e a N + 1
  let N' (i : b) := φ.mapMatrix (N i)
  have hN' (i : b) : N' i ^ h i = 0 := by
    dsimp only [N']
    rw [← map_pow, hN i, map_zero]
  apply Polynomial.splits_id_of_splits φ (IsAlgClosed.splits_codomain M.charpoly)
  intro x hx
  have hM : M.map φ = fourierBlockExponent e a N' + 1 := by
    change φ.mapMatrix (fourierBlockExponent e a N + 1) = _
    rw [map_add, map_one]
    congr 1
    exact map_fourierBlockExponent φ e a N
  rw [← Matrix.charpoly_map, hM] at hx
  obtain ⟨i, hi⟩ := fourierBlockExponent_root e a N' h hN' x hx
  refine ⟨(a i : K) + 1, ?_⟩
  rw [map_add, map_ratCast, map_one, hi]

end Roots

section PadicIntegral

variable (p : ℕ) [Fact p.Prime]

/-- A rational number whose denominator is prime to `p` has a p-adic integer lift. -/
theorem exists_padicInt_eq_ratCast_of_no_prime_dvd_den (a : ℚ) (hDen : ¬ p ∣ a.den) :
    ∃ z : ℤ_[p], (z : ℚ_[p]) = (a : ℚ_[p]) := by
  have hD : ‖(a.den : ℚ_[p])‖ = 1 := by
    rw [Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr a.den_nz), Padic.valuation_natCast,
      padicValNat.eq_zero_of_not_dvd hDen, Nat.cast_zero, neg_zero, zpow_zero]
  have ha : (a : ℚ_[p]) = (a.num : ℚ_[p]) / (a.den : ℚ_[p]) := by exact_mod_cast a.num_div_den.symm
  refine ⟨⟨(a : ℚ_[p]), ?_⟩, rfl⟩
  rw [ha, norm_div, hD, div_one]
  exact padicNormE.norm_int_le_one a.num

variable {K ι b : Type*} [Field K] [CharZero K] [Algebra ℚ_[p] K] [Algebra ℤ_[p] K]
  [IsScalarTower ℤ_[p] ℚ_[p] K] [Fintype ι] [DecidableEq ι] [Fintype b] [DecidableEq b] {s : b → ℕ}

omit [CharZero K] in
/-- At the primes allowed by all the exponent denominators, the shifted
Fourier exponent matrix has p-integral roots in the chosen local field. -/
theorem fourierBlockExponent_add_one_roots_pIntegral
    (e : ι ≃ Σ i, Fin (s i)) (a : b → ℚ) (hDen : ∀ i, ¬ p ∣ (a i).den)
    (N : ∀ i, Matrix (Fin (s i)) (Fin (s i)) K) (h : b → ℕ) (hN : ∀ i, N i ^ h i = 0) :
    ∀ x ∈ (fourierBlockExponent e a N + 1).charpoly.roots,
      ∃ z : ℤ_[p], algebraMap ℤ_[p] K z = x := by
  intro x hx
  obtain ⟨i, rfl⟩ := fourierBlockExponent_root e a N h hN x hx
  obtain ⟨z, hz⟩ := exists_padicInt_eq_ratCast_of_no_prime_dvd_den p (a i) (hDen i)
  refine ⟨z + 1, ?_⟩
  rw [map_add, map_one, IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] K, PadicInt.algebraMap_apply,
    hz, map_ratCast]

end PadicIntegral

section UpperComparison

variable {K b : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [CharZero K] [Fintype b] [DecidableEq b] {s : b → ℕ} {d : ℕ}

/-- For the actual residue `Λ + 1`, the Fourier block data imply the split and
p-integral conditions used in the Laurent upper comparison. -/
theorem log_fourier_generic_radius_defect_le_of_laurent_blocks_residue
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K] [Algebra ℤ_[p] K] [IsBoundedSMul ℤ_[p] K]
    [IsScalarTower ℤ_[p] ℚ_[p] K]
    (T : K[X]) (hT : T ≠ 0) (U : Matrix (Fin d) (Fin d) K[X])
    (D : ℕ) (hTDegree : T.natDegree ≤ D) (hUDegree : ∀ i j, (U i j).natDegree ≤ D)
    (e : Fin d ≃ Σ i, Fin (s i)) (a : b → ℚ)
    (hNoninteger : ∀ i, ∀ z : ℤ, a i ≠ (z : ℚ)) (hDen : ∀ i, ¬ p ∣ (a i).den)
    (N : ∀ i, Matrix (Fin (s i)) (Fin (s i)) K) (h : b → ℕ) (hN : ∀ i, N i ^ h i = 0)
    (Y V : Matrix (Fin d) (Fin d) K⸨X⸩) (hDet : V.det ≠ 0)
    (hFourier : ∀ n : ℕ, V.map (fun f => f.coeff (n : ℤ)) =
      Y.map (fun f => f.coeff (n : ℤ)) * aeval (fourierBlockExponent e a N + 1) (ascPochhammer K n))
    (hV : algebraMap K[X] K⸨X⸩ T • V.map laurentEuler =
      single (1 : ℤ) (1 : K) • ((algebraMap K[X] K⸨X⸩).mapMatrix U * V) -
        algebraMap K[X] K⸨X⸩ T •
          (V * (algebraMap K K⸨X⸩).mapMatrix (fourierBlockExponent e a N + 1)))
    {r : ℝ≥0∞} (hr : 0 < r) (hR : r ≤ matrixLaurentRadius Y) :
    let Rgen := (gaussPointMatrixCappedRadius T U 0).toReal
    0 < Rgen ∧ Real.log (1 / Rgen) ≤ (1 + (D : ℝ)) *
      fourierOrdinaryRadiusDefect (padicFactorialRadius p) r :=
  log_fourier_generic_radius_defect_le_of_laurent_blocks p T hT U D hTDegree hUDegree
    (fourierBlockExponent e a N + 1) (fourierBlockExponent_add_one_splits e a N h hN)
    (fourierBlockExponent_add_one_roots_pIntegral p e a hDen N h hN)
    e a hNoninteger hDen N h hN Y V hDet hFourier hV hr hR

end UpperComparison

end EValuesFactorization
