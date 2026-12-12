import LaurentEulerDerivation
import LaurentLogSeriesEmbedding
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Tactic.NoncommRing

/-! Transition matrices between Laurent Frobenius normalizations. -/

noncomputable section

open HahnSeries Polynomial StrictEUnit
open scoped LaurentSeries

namespace EValuesFactorization

variable {K ι : Type*} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]

omit [CharZero K] in
private theorem coeff_constant_mul (c : K) (f : K⸨X⸩) (n : ℤ) :
    (algebraMap K K⸨X⸩ c * f).coeff n = c * f.coeff n := by
  rw [LaurentSeries.algebraMap_apply, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul]

omit [CharZero K] in
private theorem coeff_mul_constant (f : K⸨X⸩) (c : K) (n : ℤ) :
    (f * algebraMap K K⸨X⸩ c).coeff n = f.coeff n * c := by
  rw [mul_comm f, coeff_constant_mul, mul_comm c]

omit [CharZero K] [DecidableEq ι] in
private theorem euler_laurentMatrix_mul (Y Z : Matrix ι ι K⸨X⸩) :
    (Y * Z).map laurentEuler = Y.map laurentEuler * Z + Y * Z.map laurentEuler := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply]
  change laurentEulerLinear (k := K) (∑ l, Y i l * Z l j) = _
  simp only [map_sum, laurentEulerLinear_apply, laurentEuler_mul, Finset.sum_add_distrib]

/-- A Laurent matrix intertwining two constant Euler systems has Laurent
polynomial entries. Only integral eigenvalues of the Sylvester endomorphism
can occur as exponents. -/
theorem exists_laurentPolynomial_matrix_of_euler_intertwiner
    (L R : Matrix ι ι K) (H : Matrix ι ι K⸨X⸩)
    (hH : H.map laurentEuler =
      (algebraMap K K⸨X⸩).mapMatrix L * H - H * (algebraMap K K⸨X⸩).mapMatrix R) :
    ∃ B : Matrix ι ι (LaurentPolynomial K),
      (laurentPolynomialToSeries (k := K)).toRingHom.mapMatrix B = H := by
  classical
  let T : Module.End K (Matrix ι ι K) := LinearMap.mulLeft K L - LinearMap.mulRight K R
  let P := minpoly K T
  have hP : P ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral (R := K) T)
  have hFinite : ((fun n : ℤ => (n : K)) ⁻¹' (P.roots.toFinset : Set K)).Finite :=
    P.roots.toFinset.finite_toSet.preimage Int.cast_injective.injOn
  let S := hFinite.toFinset
  have hEigen (n : ℤ) : T (H.map (fun f => f.coeff n)) = (n : K) • H.map (fun f => f.coeff n) := by
    apply Matrix.ext
    intro i j
    have he := congrArg (fun Q : Matrix ι ι K⸨X⸩ => (Q i j).coeff n) hH
    change (H.map laurentEuler i j).coeff n =
      (((algebraMap K K⸨X⸩).mapMatrix L * H - H * (algebraMap K K⸨X⸩).mapMatrix R) i j).coeff n at he
    simpa only [T, LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
      laurentEuler_coeff, Matrix.sub_apply,
      HahnSeries.coeff_sub, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
      RingHom.mapMatrix_apply, HahnSeries.coeff_sum, coeff_constant_mul, coeff_mul_constant] using he.symm
  have hSupport (i j : ι) (n : ℤ) (hn : (H i j).coeff n ≠ 0) : n ∈ S := by
    let X := H.map (fun f => f.coeff n)
    have hX : X ≠ 0 := fun h => hn (congrArg (fun Q : Matrix ι ι K => Q i j) h)
    have hEig : T.HasEigenvector (n : K) X := ⟨Module.End.mem_eigenspace_iff.mpr (hEigen n), hX⟩
    have hValue : T.HasEigenvalue (n : K) := (Submodule.ne_bot_iff _).mpr ⟨X, hEig⟩
    have hRoot : P.IsRoot (n : K) := Module.End.isRoot_of_hasEigenvalue hValue
    exact hFinite.mem_toFinset.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr hRoot))
  let B (i j : ι) : LaurentPolynomial K := Finsupp.onFinset S (H i j).coeff (hSupport i j)
  refine ⟨B, ?_⟩
  apply Matrix.ext
  intro i j
  ext n
  change (laurentPolynomialToSeries (B i j)).coeff n = (H i j).coeff n
  rw [laurentPolynomialToSeries_coeff]
  exact Finsupp.onFinset_apply

omit [CharZero K] in
private theorem frobenius_transition_euler (A : Matrix ι ι K⸨X⸩) (L R : Matrix ι ι K)
    (Y : (Matrix ι ι K⸨X⸩)ˣ) (Z : Matrix ι ι K⸨X⸩)
    (hY : (Y : Matrix ι ι K⸨X⸩).map laurentEuler =
      A * (Y : Matrix ι ι K⸨X⸩) - (Y : Matrix ι ι K⸨X⸩) * (algebraMap K K⸨X⸩).mapMatrix L)
    (hZ : Z.map laurentEuler = A * Z - Z * (algebraMap K K⸨X⸩).mapMatrix R) :
    ((Y⁻¹).val * Z).map laurentEuler =
      (algebraMap K K⸨X⸩).mapMatrix L * ((Y⁻¹).val * Z) -
        ((Y⁻¹).val * Z) * (algebraMap K K⸨X⸩).mapMatrix R := by
  let H : Matrix ι ι K⸨X⸩ := (Y⁻¹).val * Z
  have hProd : (Y : Matrix ι ι K⸨X⸩) * H = Z := by
    exact Y.mul_inv_cancel_left Z
  have hd := euler_laurentMatrix_mul (Y : Matrix ι ι K⸨X⸩) H
  rw [hProd, hY, hZ] at hd
  change H.map laurentEuler = (algebraMap K K⸨X⸩).mapMatrix L * H - H * (algebraMap K K⸨X⸩).mapMatrix R
  apply Y.isUnit.mul_left_cancel
  calc
    (Y : Matrix ι ι K⸨X⸩) * H.map laurentEuler =
        A * (Z : Matrix ι ι K⸨X⸩) - (Z : Matrix ι ι K⸨X⸩) * (algebraMap K K⸨X⸩).mapMatrix R -
          (A * (Y : Matrix ι ι K⸨X⸩) - (Y : Matrix ι ι K⸨X⸩) * (algebraMap K K⸨X⸩).mapMatrix L) * H :=
      eq_sub_of_add_eq' hd.symm
    _ = _ := by rw [← hProd]; noncomm_ring

/-- A solution matrix relative to a constant Euler residue has finite
Laurent coordinates in an invertible Frobenius frame of the same system. -/
theorem exists_laurentPolynomial_frobeniusCoordinates
    (A : Matrix ι ι K⸨X⸩) (L R : Matrix ι ι K)
    (Y : (Matrix ι ι K⸨X⸩)ˣ) (Z : Matrix ι ι K⸨X⸩)
    (hY : Y.val.map laurentEuler = A * Y.val - Y.val * (algebraMap K K⸨X⸩).mapMatrix L)
    (hZ : Z.map laurentEuler = A * Z - Z * (algebraMap K K⸨X⸩).mapMatrix R) :
    ∃ P : Matrix ι ι (LaurentPolynomial K), Z =
      Y.val * (laurentPolynomialToSeries (k := K)).toRingHom.mapMatrix P := by
  obtain ⟨P, hP⟩ := exists_laurentPolynomial_matrix_of_euler_intertwiner L R _
    (frobenius_transition_euler A L R Y Z hY hZ)
  exact ⟨P, by rw [hP]; exact (Y.mul_inv_cancel_left Z).symm⟩

/-- Two invertible Laurent Frobenius prefactors for the same differential
system differ by an invertible Laurent polynomial matrix over their coefficient field. -/
theorem exists_laurentPolynomial_frobeniusTransition
    (A : Matrix ι ι K⸨X⸩) (L R : Matrix ι ι K)
    (Y Z : (Matrix ι ι K⸨X⸩)ˣ)
    (hY : (Y : Matrix ι ι K⸨X⸩).map laurentEuler =
      A * (Y : Matrix ι ι K⸨X⸩) - (Y : Matrix ι ι K⸨X⸩) * (algebraMap K K⸨X⸩).mapMatrix L)
    (hZ : (Z : Matrix ι ι K⸨X⸩).map laurentEuler =
      A * (Z : Matrix ι ι K⸨X⸩) - (Z : Matrix ι ι K⸨X⸩) * (algebraMap K K⸨X⸩).mapMatrix R) :
    ∃ P : (Matrix ι ι (LaurentPolynomial K))ˣ,
      Units.map (laurentPolynomialToSeries (k := K)).toRingHom.mapMatrix.toMonoidHom P = Y⁻¹ * Z := by
  obtain ⟨P, hP⟩ := exists_laurentPolynomial_matrix_of_euler_intertwiner L R _
    (frobenius_transition_euler A L R Y Z hY hZ)
  obtain ⟨Q, hQ⟩ := exists_laurentPolynomial_matrix_of_euler_intertwiner R L _
    (frobenius_transition_euler A R L Z Y hZ hY)
  let F : Matrix ι ι (LaurentPolynomial K) →+* Matrix ι ι K⸨X⸩ :=
    (laurentPolynomialToSeries (k := K)).toRingHom.mapMatrix
  have hF : Function.Injective F := fun _ _ h => Matrix.ext fun i j =>
    laurentPolynomialToSeries_injective (congrArg (fun B : Matrix ι ι K⸨X⸩ => B i j) h)
  have hCancel (U V : (Matrix ι ι K⸨X⸩)ˣ) :
      (↑(U⁻¹ * V) : Matrix ι ι K⸨X⸩) * (↑(V⁻¹ * U) : Matrix ι ι K⸨X⸩) = 1 := by
    change (↑((U⁻¹ * V) * (V⁻¹ * U)) : Matrix ι ι K⸨X⸩) = ↑(1 : (Matrix ι ι K⸨X⸩)ˣ)
    congr 1
    rw [mul_assoc, ← mul_assoc V, mul_inv_cancel, one_mul, inv_mul_cancel]
  have hPQ : P * Q = 1 := hF (by rw [map_mul, map_one, hP, hQ]; exact hCancel Y Z)
  have hQP : Q * P = 1 := hF (by rw [map_mul, map_one, hQ, hP]; exact hCancel Z Y)
  exact ⟨⟨P, Q, hPQ, hQP⟩, Units.ext hP⟩

end EValuesFactorization
