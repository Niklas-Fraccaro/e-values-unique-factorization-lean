import EValuesFactorization.AnalyticEulerReductionNormalization
import EValuesFactorization.NumberFieldTameCoverPrefactorArithmetic
import EValuesFactorization.RationalFourierDualRank
import EValuesFactorization.RationalFourierSourceEuler

/-! The dual source frame retains the inverse transpose of the original Laurent prefactor. -/

noncomputable section

open HahnSeries StrictEUnit
open scoped LaurentSeries Matrix Polynomial

namespace EValuesFactorization

private theorem finiteLogMatrixUnit_inverseTranspose
    {K ι : Type*} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]
    (N : Matrix ι ι K) (hN : IsNilpotent N) (hDual : IsNilpotent (-N)ᵀ) :
    ((finiteLogMatrixUnit N hN)⁻¹).valᵀ = finiteLogMatrixExponential (-N)ᵀ := by
  let E := finiteLogMatrixUnit N hN
  have hGenerator : finiteLogMatrixGenerator (-N) = -finiteLogMatrixGenerator N := by
    simp only [finiteLogMatrixGenerator, map_neg, smul_neg]
  have hInv : (E⁻¹).val = finiteLogMatrixExponential (-N) := by
    apply E.isUnit.mul_left_cancel
    change E.val * (E⁻¹).val = E.val * _
    rw [E.mul_inv]
    simpa only [E, finiteLogMatrixUnit_val, finiteLogMatrixExponential, hGenerator] using
      (IsNilpotent.exp_mul_exp_neg_self (finiteLogMatrixGenerator_nilpotent N hN)).symm
  change (E⁻¹).valᵀ = _
  rw [hInv]
  apply Matrix.ext
  intro i j
  apply Polynomial.ext
  intro n
  change (finiteLogMatrixExponential (-N) j i).coeff n =
    (finiteLogMatrixExponential (-N)ᵀ i j).coeff n
  rw [finiteLogMatrixExponential_coeff _ hN.neg, finiteLogMatrixExponential_coeff _ hDual,
    ← Matrix.transpose_pow]
  rfl

variable {K b : Type*} [Field K] [CharZero K] {d : ℕ}

local notation "I" => Fin (d + 1)
local notation "L" => LaurentSeries K
local notation "B" => L[X]
local notation "C" => (HahnSeries.C : K →+* L)

local instance rankedDualPrefactorCharZero : CharZero L :=
  charZero_of_injective_algebraMap (algebraMap K L).injective
local instance (priority := 2500) rankedDualPrefactorSelfModule : Module B B := Semiring.toModule
local instance (priority := 2500) rankedDualPrefactorGroundModule : Module K B := Algebra.toModule

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 85000 in
/-- The inverse transpose of the same Laurent--log matrix is a Fourier
source for the dual connection. Its Laurent prefactor is literally the
inverse transpose before taking any analytic realization. -/
theorem exists_rankedFourierLaurentLogFrame_inverseTranspose
    (frame : RankedFourierLaurentLogFrame K b d)
    (hRank : FiniteDimensional (RatFunc K) (RationalFourierSpace (-frame.connectionᵀ)) ∧
      Module.finrank (RatFunc K) (RationalFourierSpace (-frame.connectionᵀ)) = Fintype.card I) :
    ∃ dual : RankedFourierLaurentLogFrame K b d,
      dual.connection = -frame.connectionᵀ ∧ dual.classOf = frame.classOf ∧
      dual.exponent = (fun j => -frame.exponent j) ∧ dual.prefactor.val = (frame.prefactor⁻¹).valᵀ := by
  let θ := (Polynomial.C : L →+* B).mapMatrix (m := I)
  let M : Matrix I I L := C.mapMatrix frame.logGenerator
  let Ndual : Matrix I I K := (-frame.logGenerator)ᵀ
  have hNil : IsNilpotent M := frame.nilpotentGenerator.map C.mapMatrix
  have hNilDual : IsNilpotent Ndual := by
    obtain ⟨n, hn⟩ := frame.nilpotentGenerator.neg
    exact ⟨n, by rw [← Matrix.transpose_pow, hn, Matrix.transpose_zero]⟩
  have hMapDual : (-M)ᵀ = C.mapMatrix Ndual :=
    Matrix.ext fun i j => (map_neg C (frame.logGenerator j i)).symm
  let E := finiteLogMatrixUnit M hNil
  let U := Units.map θ.toMonoidHom frame.prefactor * E
  have hU : U.val = frame.logFrame := by
    change θ frame.prefactor.val * E.val = frame.logFrame
    rw [show E.val = finiteLogMatrixExponential M from finiteLogMatrixUnit_val M hNil]
    exact frame.logFactorization.symm
  let Q : Matrix I I B := (U⁻¹).val
  let V := transposeMatrixUnit frame.prefactor⁻¹
  have hLogFactorization : Qᵀ = V.val.map Polynomial.C * finiteLogMatrixExponential (C.mapMatrix Ndual) := by
    have hInv : U⁻¹ = E⁻¹ * Units.map θ.toMonoidHom frame.prefactor⁻¹ := by
      change (Units.map θ.toMonoidHom frame.prefactor * E)⁻¹ = _
      rw [mul_inv_rev, map_inv]
    change (U⁻¹).valᵀ = _
    rw [hInv, Units.val_mul, Matrix.transpose_mul]
    change ((frame.prefactor⁻¹).val.map Polynomial.C)ᵀ * (E⁻¹).valᵀ = _
    have hM : IsNilpotent (-M)ᵀ := hMapDual.symm ▸ (hNilDual.map C.mapMatrix)
    rw [finiteLogMatrixUnit_inverseTranspose M hNil hM, hMapDual]
    rfl
  let a (j : I) := (frame.exponent (frame.classOf j) : K)
  let D : Matrix I I B := Matrix.diagonal fun j => Polynomial.C (C (a j))
  let x : L := single (1 : ℤ) 1
  let A₀ : Matrix I I B := Matrix.of fun i j =>
    Polynomial.C (x * laurentPolynomialToSeries (frame.connection j i))
  let δ : Derivation K B B := formalLaurentLogDerivation 1
  have hδ (f : B) : δ f = logPolynomialEuler 1 f := by
    change algebraMap K B (((1 : ℕ) : K)⁻¹) * logPolynomialEuler (((1 : ℕ) : K)) f = _
    simp only [Nat.cast_one, inv_one, map_one, one_mul]
  have hEquation : matrixDerivative δ U.val + U.val * D = A₀ * U.val := by
    rw [hU]
    apply Matrix.ext
    intro i j
    change δ (frame.logFrame i j) + (frame.logFrame * D) i j =
      (A₀ * frame.logFrame) i j
    rw [hδ, Matrix.mul_diagonal, mul_comm (frame.logFrame i j), Matrix.mul_apply]
    exact (rationalFourierSourceEntry_iff_logEuler frame.connection a frame.logFrame i j).mp
      (frame.sourceEquation j i)
  have hInv := matrixDerivative_inv_transport δ U D A₀ hEquation
  have hTranspose := congrArg Matrix.transpose hInv
  change (matrixDerivative δ Q + Q * A₀)ᵀ = (D * Q)ᵀ at hTranspose
  rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul] at hTranspose
  have hDeriv : (matrixDerivative δ Q)ᵀ = matrixDerivative δ Qᵀ := Matrix.ext fun _ _ => rfl
  rw [hDeriv] at hTranspose
  have hDualEquation : matrixDerivative δ Qᵀ + Qᵀ * (-Dᵀ) = (-A₀ᵀ) * Qᵀ := by
    rw [Matrix.mul_neg, Matrix.neg_mul]
    calc
      _ = (matrixDerivative δ Qᵀ + A₀ᵀ * Qᵀ) - Qᵀ * Dᵀ - A₀ᵀ * Qᵀ := by abel
      _ = _ := by rw [hTranspose, sub_self, zero_sub]
  have hDualDiagonal : -Dᵀ = Matrix.diagonal (fun j => Polynomial.C (C (-a j))) := by
    rw [show Dᵀ = D from Matrix.diagonal_transpose _]
    apply Matrix.ext
    intro i j
    by_cases h : i = j
    · subst j
      change -(Matrix.diagonal (fun j => Polynomial.C (C (a j))) i i) =
        Matrix.diagonal (fun j => Polynomial.C (C (-a j))) i i
      rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, map_neg C, map_neg Polynomial.C]
    · simp [D, Matrix.diagonal_apply, h]
  have hDualConnection (i j : I) :
      (-A₀ᵀ) i j = Polynomial.C (x * laurentPolynomialToSeries ((-frame.connectionᵀ) j i)) := by
    change -Polynomial.C (x * laurentPolynomialToSeries (frame.connection i j)) =
      Polynomial.C (x * laurentPolynomialToSeries (-frame.connection i j))
    rw [map_neg, mul_neg, map_neg]
  have hDualSource (j i : I) :
      generalizedLogOrdinaryDerivative (-a j) (logPolynomialToCoefficientSeries (Qᵀ i j)) =
      ((fun l => logPolynomialToCoefficientSeries (Qᵀ l j)) ᵥ*
        (-frame.connectionᵀ).map logLaurentPolynomialEmbedding) i := by
    apply (rationalFourierSourceEntry_iff_logEuler (-frame.connectionᵀ) (fun j => -a j) Qᵀ i j).mpr
    rw [hDualDiagonal] at hDualEquation
    have h := congrArg (fun A : Matrix I I B => A i j) hDualEquation
    change δ (Qᵀ i j) +
      (Qᵀ * Matrix.diagonal (fun j => Polynomial.C (C (-a j)))) i j = ((-A₀ᵀ) * Qᵀ) i j at h
    rw [hδ, Matrix.mul_diagonal, mul_comm (Qᵀ i j), Matrix.mul_apply] at h
    simpa only [hDualConnection] using h
  let dual : RankedFourierLaurentLogFrame K b d := {
    connection := -frame.connectionᵀ
    rank := hRank
    classOf := frame.classOf
    exponent := fun j => -frame.exponent j
    distinctExponents := by
      intro i j hij r h
      apply frame.distinctExponents hij (-r)
      rw [Int.cast_neg, ← h]
      ring
    nonintegerExponents := fun k r h => by
      apply frame.nonintegerExponents k (-r)
      rw [Int.cast_neg, ← h, neg_neg]
    logFrame := Qᵀ
    prefactor := V
    logGenerator := Ndual
    nilpotentGenerator := hNilDual
    logFactorization := hLogFactorization
    sourceEquation := fun j i => by simpa only [Rat.cast_neg] using hDualSource j i }
  exact ⟨dual, rfl, rfl, rfl, rfl⟩

end EValuesFactorization
