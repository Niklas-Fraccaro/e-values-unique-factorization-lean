import EValuesFactorization.PadicFourierPochhammer
import EValuesFactorization.RegularSingularGenericRadius
import LaurentOrdinaryDerivation

/-! Finite Laurent principal parts in the regular-singular upper radius bound. -/

noncomputable section

open HahnSeries Polynomial StrictEUnit
open scoped LaurentSeries PowerSeries ENNReal NNReal

namespace EValuesFactorization

section LaurentRadius

variable {K : Type*} [NontriviallyNormedField K]

/-- The power series beginning at the specified exponent of a Laurent expansion. -/
def laurentPowerTail {K : Type*} [Field K] (Y : K⸨X⸩) (s : ℤ) : K⟦X⟧ :=
  PowerSeries.mk fun n => Y.coeff (s + (n : ℤ))

private theorem scalarRadius_succ (f : ℕ → K) :
    (FormalMultilinearSeries.ofScalars K (fun n => f (n + 1))).radius =
      (FormalMultilinearSeries.ofScalars K f).radius := by
  rw [← (FormalMultilinearSeries.ofScalars K f).radius_shift]
  simp only [FormalMultilinearSeries.radius, FormalMultilinearSeries.shift,
    ContinuousMultilinearMap.curryRight_norm, FormalMultilinearSeries.ofScalars_norm]

/-- A finite shift of the starting coefficient preserves the ordinary radius. -/
theorem powerSeriesRadius_laurentPowerTail (Y : K⸨X⸩) (s t : ℤ) :
    powerSeriesRadius (laurentPowerTail Y s) = powerSeriesRadius (laurentPowerTail Y t) := by
  have hStep (u : ℤ) : powerSeriesRadius (laurentPowerTail Y (u + 1)) =
      powerSeriesRadius (laurentPowerTail Y u) := by
    change (FormalMultilinearSeries.ofScalars K
      (fun n => PowerSeries.coeff K n (laurentPowerTail Y (u + 1)))).radius =
      (FormalMultilinearSeries.ofScalars K
        (fun n => PowerSeries.coeff K n (laurentPowerTail Y u))).radius
    simp only [laurentPowerTail, PowerSeries.coeff_mk]
    have hIndex (n : ℕ) : u + 1 + (n : ℤ) = u + ((n + 1 : ℕ) : ℤ) := by
      push_cast
      omega
    simp only [hIndex]
    exact scalarRadius_succ (fun n => Y.coeff (u + (n : ℤ)))
  have hAdd (u : ℤ) (n : ℕ) : powerSeriesRadius (laurentPowerTail Y (u + n)) =
      powerSeriesRadius (laurentPowerTail Y u) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc, hStep, ih]
  rcases le_total s t with h | h
  · have he : s + ((t - s).toNat : ℤ) = t := by omega
    exact (hAdd s (t - s).toNat).symm.trans (congrArg (fun u => powerSeriesRadius
      (laurentPowerTail Y u)) he)
  · have he : t + ((s - t).toNat : ℤ) = s := by omega
    simpa only [he] using hAdd t (s - t).toNat

/-- The ordinary radius common to the Laurent entries. -/
def matrixLaurentRadius {ι : Type*} (Y : Matrix ι ι K⸨X⸩) : ℝ≥0∞ :=
  matrixPowerSeriesRadius (Y.map fun f => laurentPowerTail f 0)

private theorem embed_laurentPowerTail {K : Type*} [Field K]
    (f : K⸨X⸩) (m : ℕ) (hm : ∀ i < -(m : ℤ), f.coeff i = 0) :
    ofPowerSeries ℤ K (laurentPowerTail f (-(m : ℤ))) = single (m : ℤ) 1 * f := by
  ext i
  change (ofPowerSeries ℤ K (laurentPowerTail f (-(m : ℤ)))).coeff i =
    (single (m : ℤ) 1 * f).coeff i
  have hCoeff : (single (m : ℤ) 1 * f).coeff i = f.coeff (i - (m : ℤ)) := by
    rw [show i = (i - (m : ℤ)) + (m : ℤ) by omega, coeff_single_mul_add, one_mul]
    congr 1
    omega
  rw [hCoeff]
  by_cases hi : 0 ≤ i
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    rw [ofPowerSeries_apply_coeff, laurentPowerTail, PowerSeries.coeff_mk]
    congr 1
    omega
  · rw [powerSeries_laurent_coeff_neg _ _ (lt_of_not_ge hi), hm _ (by omega)]

/-- A single power clears the principal parts of a finite Laurent matrix. -/
theorem exists_map_laurentPowerTail_eq_shift {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (Y : Matrix ι ι K⸨X⸩) :
    ∃ m : ℕ, (ofPowerSeries ℤ K).mapMatrix (Y.map fun f => laurentPowerTail f (-(m : ℤ))) =
      single (m : ℤ) (1 : K) • Y := by
  let m := (Finset.univ : Finset (ι × ι)).sup fun ij => (Y ij.1 ij.2).order.natAbs
  refine ⟨m, Matrix.ext fun i j => ?_⟩
  change ofPowerSeries ℤ K (laurentPowerTail (Y i j) (-(m : ℤ))) = single (m : ℤ) 1 * Y i j
  apply embed_laurentPowerTail
  intro l hl
  have hm : (Y i j).order.natAbs ≤ m := Finset.le_sup (f := fun ij => (Y ij.1 ij.2).order.natAbs)
    (Finset.mem_univ (i, j))
  apply coeff_eq_zero_of_lt_order
  omega

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A single power clears the principal parts of a finite Laurent matrix and
the resulting power-series matrix has the same ordinary radius. -/
theorem exists_matrixPowerSeries_of_laurent_shift (Y : Matrix ι ι K⸨X⸩) :
    ∃ (m : ℕ) (Z : Matrix ι ι K⟦X⟧),
      (ofPowerSeries ℤ K).mapMatrix Z = single (m : ℤ) (1 : K) • Y ∧
      matrixPowerSeriesRadius Z = matrixLaurentRadius Y := by
  obtain ⟨m, hClear⟩ := exists_map_laurentPowerTail_eq_shift Y
  let Z := Y.map fun f => laurentPowerTail f (-(m : ℤ))
  refine ⟨m, Z, hClear, ?_⟩
  simp only [matrixPowerSeriesRadius, matrixLaurentRadius, Z, Matrix.map_apply]
  congr 1
  funext i
  congr 1
  funext j
  exact powerSeriesRadius_laurentPowerTail (Y i j) (-(m : ℤ)) 0

end LaurentRadius

section LaurentFourierRadius

variable {K ι : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  [Fintype ι] [DecidableEq ι]

/-- The Fourier coefficient formula at nonnegative indices suffices for the
ordinary radius bound on the Laurent prefactors. -/
theorem matrixLaurentRadius_le_fourierPochhammer (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (a : ℚ) (ha : ∀ z : ℤ, a ≠ (z : ℚ)) (hDen : ¬ p ∣ a.den)
    (N : Matrix ι ι K) (h : ℕ) (hN : N ^ h = 0) (Y V : Matrix ι ι K⸨X⸩)
    (hV : ∀ n : ℕ, V.map (fun f => f.coeff (n : ℤ)) =
      Y.map (fun f => f.coeff (n : ℤ)) *
        aeval (N + ((a : K) + 1) • 1) (ascPochhammer K n)) :
    matrixLaurentRadius Y / (padicFactorialRadius p : ℝ≥0∞) ≤ matrixLaurentRadius V := by
  let Z := Y.map fun f => laurentPowerTail f 0
  have hTail : V.map (fun f => laurentPowerTail f 0) = matrixFourierPochhammer (a : K) N Z := by
    apply Matrix.ext
    intro i j
    apply PowerSeries.ext
    intro n
    rw [matrixFourierPochhammer_coeff]
    simpa only [Z, Matrix.map_map, Function.comp_def, Matrix.map_apply, laurentPowerTail,
      PowerSeries.coeff_mk, zero_add] using
      congrArg (fun A : Matrix ι ι K => A i j) (hV n)
  unfold matrixLaurentRadius
  rw [hTail]
  exact matrixFourierPochhammer_radius_padic p a ha hDen N h hN Z

end LaurentFourierRadius

section ResidueShift

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

private theorem charpoly_sub_scalar (M : Matrix ι ι K) (c : K) :
    (M - c • 1).charpoly = M.charpoly.comp (X + Polynomial.C c) := by
  let F := Polynomial.compRingHom (X + Polynomial.C c)
  change (M - c • 1).charmatrix.det = F M.charmatrix.det
  rw [RingHom.map_det]
  congr 1
  apply Matrix.ext
  intro i j
  change (M - c • 1).charmatrix i j = (M.charmatrix i j).comp (X + Polynomial.C c)
  by_cases hij : i = j
  · subst j
    simp only [Matrix.charmatrix_apply_eq, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one, sub_comp, X_comp, C_comp, map_sub]
    ring
  · simp only [Matrix.charmatrix_apply_ne _ i j hij, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply_ne hij, smul_eq_mul, mul_zero, sub_zero, neg_comp, C_comp]

variable (p : ℕ) [Fact p.Prime] [Algebra ℤ_[p] K]

private theorem split_integral_residue_sub_nat (M : Matrix ι ι K) (m : ℕ)
    (hSplit : M.charpoly.Splits (RingHom.id K))
    (hRoots : ∀ x ∈ M.charpoly.roots, ∃ a : ℤ_[p], algebraMap ℤ_[p] K a = x) :
    let M' := M - (m : K) • 1
    M'.charpoly.Splits (RingHom.id K) ∧
      ∀ x ∈ M'.charpoly.roots, ∃ a : ℤ_[p], algebraMap ℤ_[p] K a = x := by
  dsimp only
  rw [charpoly_sub_scalar]
  constructor
  · apply hSplit.comp_of_degree_le_one
    exact le_of_eq (degree_X_add_C _)
  · intro x hx
    have hne : (M.charpoly.comp (X + Polynomial.C (m : K))) ≠ 0 := by
      rw [← charpoly_sub_scalar]
      exact (Matrix.charpoly_monic _).ne_zero
    rw [Polynomial.mem_roots hne, IsRoot, eval_comp, eval_add, eval_X, eval_C] at hx
    obtain ⟨a, ha⟩ := hRoots (x + (m : K))
      (Polynomial.mem_roots (Matrix.charpoly_monic M).ne_zero |>.mpr hx)
    refine ⟨a - (m : ℤ_[p]), ?_⟩
    rw [map_sub, map_natCast, ha, add_sub_cancel_right]

end ResidueShift

section ShiftedEquation

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

private theorem euler_laurent_single_nat (m : ℕ) :
    laurentEuler (single (m : ℤ) (1 : K)) = (m : K⸨X⸩) * single (m : ℤ) 1 := by
  ext i
  rw [← map_natCast (algebraMap K K⸨X⸩), LaurentSeries.algebraMap_apply, HahnSeries.C_apply,
    coeff_single_zero_mul, laurentEuler_coeff, coeff_single]
  by_cases h : i = (m : ℤ)
  · simp [h]
  · simp [h]

private theorem euler_laurent_ofPowerSeries (f : K⟦X⟧) :
    laurentEuler (ofPowerSeries ℤ K f) =
      ofPowerSeries ℤ K ((PowerSeries.X : K⟦X⟧) * PowerSeries.derivative K f) := by
  rw [map_mul, ← laurentOrdinaryDerivation_ofPowerSeries, ofPowerSeries_X]
  change laurentEuler (ofPowerSeries ℤ K f) = single (1 : ℤ) (1 : K) *
    (single (-1 : ℤ) 1 * laurentEuler (ofPowerSeries ℤ K f))
  rw [← mul_assoc, single_mul_single]
  norm_num

/-- Multiplying the Laurent prefactor by `X^m` replaces the constant exponent
matrix by `M - mI`, leaving the cleared rational differential system intact. -/
theorem regularSingular_equation_of_laurent_shift
    (T : K[X]) (U : Matrix ι ι K[X]) (M : Matrix ι ι K)
    (Y : Matrix ι ι K⸨X⸩) (Z : Matrix ι ι K⟦X⟧) (m : ℕ)
    (hClear : (ofPowerSeries ℤ K).mapMatrix Z = single (m : ℤ) (1 : K) • Y)
    (hY : algebraMap K[X] K⸨X⸩ T • Y.map laurentEuler =
      single (1 : ℤ) (1 : K) • ((algebraMap K[X] K⸨X⸩).mapMatrix U * Y) -
        algebraMap K[X] K⸨X⸩ T • (Y * (algebraMap K K⸨X⸩).mapMatrix M)) :
    (Polynomial.coeToPowerSeries.ringHom (X * T)) • formalMatrixDerivative Z =
      (PowerSeries.X : K⟦X⟧) • (Polynomial.coeToPowerSeries.ringHom.mapMatrix U * Z) -
        Polynomial.coeToPowerSeries.ringHom T •
          (Z * (PowerSeries.C K).mapMatrix (M - (m : K) • 1)) := by
  let φ : K⟦X⟧ →+* K⸨X⸩ := ofPowerSeries ℤ K
  let s : K⸨X⸩ := single (m : ℤ) 1
  have hEmb_smul (a : K⟦X⟧) (A : Matrix ι ι K⟦X⟧) :
      φ.mapMatrix (a • A) = φ a • φ.mapMatrix A := Matrix.map_smul' φ a A φ.map_mul
  have hDeriv : φ.mapMatrix ((PowerSeries.X : K⟦X⟧) • formalMatrixDerivative Z) =
      (φ.mapMatrix Z).map laurentEuler := by
    apply Matrix.ext
    intro i j
    change φ ((PowerSeries.X : K⟦X⟧) * PowerSeries.derivative K (Z i j)) =
      laurentEuler (φ (Z i j))
    exact (euler_laurent_ofPowerSeries _).symm
  have hConst : φ.comp (PowerSeries.C K) = algebraMap K K⸨X⸩ := by
    apply RingHom.ext
    intro a
    rw [RingHom.comp_apply, LaurentSeries.algebraMap_apply]
    exact ofPowerSeries_C (Γ := ℤ) (R := K) a
  have hPoly (P : K[X]) : φ (Polynomial.coeToPowerSeries.ringHom P) =
      algebraMap K[X] K⸨X⸩ P := rfl
  have hMatPoly : φ.mapMatrix (Polynomial.coeToPowerSeries.ringHom.mapMatrix U) =
      (algebraMap K[X] K⸨X⸩).mapMatrix U := rfl
  have hMatConst (A : Matrix ι ι K) : φ.mapMatrix ((PowerSeries.C K).mapMatrix A) =
      (algebraMap K K⸨X⸩).mapMatrix A := by
    change (φ.comp (PowerSeries.C K)).mapMatrix A = _
    rw [hConst]
  have hMatShift : φ.mapMatrix ((PowerSeries.C K).mapMatrix (M - (m : K) • 1)) =
      (algebraMap K K⸨X⸩).mapMatrix M - (m : K⸨X⸩) • 1 := by
    rw [hMatConst, map_sub]
    congr 1
    let f := algebraMap K K⸨X⸩
    have hs : f.mapMatrix ((m : K) • (1 : Matrix ι ι K)) =
        f (m : K) • f.mapMatrix (1 : Matrix ι ι K) := Matrix.map_smul' f _ _ f.map_mul
    rw [hs, map_natCast, map_one]
  have hShift : (φ.mapMatrix Z).map laurentEuler =
      s • Y.map laurentEuler + ((m : K⸨X⸩) * s) • Y := by
    rw [hClear]
    apply Matrix.ext
    intro i j
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      laurentEuler_mul, euler_laurent_single_nat, s]
    ring
  have hEmb_injective : Function.Injective (φ.mapMatrix : Matrix ι ι K⟦X⟧ →+*
      Matrix ι ι K⸨X⸩) := by
    intro A B h
    apply Matrix.ext
    intro i j
    exact ofPowerSeries_injective (congrArg (fun Q : Matrix ι ι K⸨X⸩ => Q i j) h)
  have hX : Polynomial.coeToPowerSeries.ringHom (X : K[X]) = PowerSeries.X := Polynomial.coe_X
  rw [map_mul, hX]
  rw [mul_comm (PowerSeries.X : K⟦X⟧), ← smul_smul]
  apply hEmb_injective
  rw [hEmb_smul _ _, hDeriv, map_sub φ.mapMatrix]
  simp only [hEmb_smul, map_mul, hPoly, hMatPoly, hMatShift]
  rw [hShift, hClear, show φ (PowerSeries.X : K⟦X⟧) = single (1 : ℤ) (1 : K) from ofPowerSeries_X]
  change algebraMap K[X] K⸨X⸩ T •
      (s • Y.map laurentEuler + ((m : K⸨X⸩) * s) • Y) =
    single (1 : ℤ) (1 : K) • ((algebraMap K[X] K⸨X⸩).mapMatrix U * (s • Y)) -
      algebraMap K[X] K⸨X⸩ T • ((s • Y) *
        ((algebraMap K K⸨X⸩).mapMatrix M - (m : K⸨X⸩) • 1))
  have hScalars : algebraMap K[X] K⸨X⸩ T • (s • Y.map laurentEuler) =
      s • (algebraMap K[X] K⸨X⸩ T • Y.map laurentEuler) := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.smul_apply, smul_eq_mul, mul_left_comm]
  rw [smul_add, hScalars, hY]
  simp only [mul_sub, Matrix.mul_smul, Matrix.smul_mul, mul_one]
  apply Matrix.ext
  intro i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]
  ring

end ShiftedEquation

section GenericRadius

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [CharZero K] {d : ℕ}

/-- The upper side of the regular-singular radius comparison applies to a
Laurent prefactor. One common integral shift clears every principal part. -/
theorem log_ordinary_generic_matrix_radius_defect_le_of_regularSingular_laurent
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K] [Algebra ℤ_[p] K] [IsBoundedSMul ℤ_[p] K]
    (T : K[X]) (hT : T ≠ 0) (U : Matrix (Fin d) (Fin d) K[X])
    (D : ℕ) (hTDegree : T.natDegree ≤ D) (hUDegree : ∀ i j, (U i j).natDegree ≤ D)
    (M : Matrix (Fin d) (Fin d) K) (hSplit : M.charpoly.Splits (RingHom.id K))
    (hRoots : ∀ x ∈ M.charpoly.roots, ∃ a : ℤ_[p], algebraMap ℤ_[p] K a = x)
    (Y : Matrix (Fin d) (Fin d) K⸨X⸩) (hDet : Y.det ≠ 0)
    (hY : algebraMap K[X] K⸨X⸩ T • Y.map laurentEuler =
      single (1 : ℤ) (1 : K) • ((algebraMap K[X] K⸨X⸩).mapMatrix U * Y) -
        algebraMap K[X] K⸨X⸩ T • (Y * (algebraMap K K⸨X⸩).mapMatrix M))
    {Rord y : ℝ} (hOrd : 0 < Rord) (hOrdLe : Real.log Rord ≤ y)
    (hRadius : ENNReal.ofReal Rord ≤ matrixLaurentRadius Y) :
    let Rgen := (gaussPointMatrixCappedRadius T U y).toReal
    0 < Rgen ∧ Real.log (Real.exp y / Rgen) ≤ (1 + (D : ℝ)) * Real.log (Real.exp y / Rord) := by
  obtain ⟨m, Z, hClear, hZRadius⟩ := exists_matrixPowerSeries_of_laurent_shift Y
  have hZdet : Z.det ≠ 0 := by
    have hSingle : single (m : ℤ) (1 : K) ≠ 0 := by simp
    have hD : ((single (m : ℤ) (1 : K)) • Y).det ≠ 0 := by
      rw [Matrix.det_smul]
      exact mul_ne_zero (pow_ne_zero _ hSingle) hDet
    intro hZ
    apply hD
    rw [← hClear, ← RingHom.map_det, hZ, map_zero]
  obtain ⟨hSplit', hRoots'⟩ := split_integral_residue_sub_nat p M m hSplit hRoots
  exact log_ordinary_generic_matrix_radius_defect_le_of_regularSingular p T hT U D hTDegree
    hUDegree (M - (m : K) • 1) hSplit' hRoots' Z hZdet
    (regularSingular_equation_of_laurent_shift T U M Y Z m hClear hY) hOrd hOrdLe
    (hZRadius.symm ▸ hRadius)

end GenericRadius

end EValuesFactorization
