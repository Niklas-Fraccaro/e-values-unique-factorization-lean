import EValuesFactorization.FormalCoverDeckPrefactor
import ActualRamifiedBlockRow

/-! A formal cover frame has an ordinary Laurent prefactor and one finite Laurent–log unit. -/

noncomputable section

namespace EValuesFactorization

open StrictEUnit HahnSeries
open scoped LaurentSeries Polynomial Matrix

variable {k : Type*} [Field k] [CharZero k]

local notation "B" => (k⸨X⸩)[X]

local instance : CharZero k⸨X⸩ :=
  charZero_of_injective_algebraMap (algebraMap k k⸨X⸩).injective
local instance (priority := 2500) ordinaryCoverSelfModule : Module B B := Semiring.toModule
local instance (priority := 2500) ordinaryCoverGroundModule : Module k B := Algebra.toModule

set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 85000

private theorem formalCoverLog_map_field
    {L I : Type*} [Field L] [CharZero L] [Fintype I] [DecidableEq I]
    (g : k →+* L) (N : Matrix I I k) (hN : IsNilpotent N) :
    (Polynomial.mapRingHom g).mapMatrix (finiteLogMatrixExponential N) =
      finiteLogMatrixExponential (g.mapMatrix N) := by
  let M := g.mapMatrix N
  have hM : IsNilpotent M := hN.map g.mapMatrix
  apply Matrix.ext
  intro i j
  apply Polynomial.ext
  intro n
  change ((finiteLogMatrixExponential N i j).map g).coeff n = (finiteLogMatrixExponential M i j).coeff n
  rw [Polynomial.coeff_map, finiteLogMatrixExponential_coeff N hN, finiteLogMatrixExponential_coeff M hM,
    map_mul, map_inv₀, map_natCast]
  change (n.factorial : L)⁻¹ * (g.mapMatrix (N ^ n)) i j = (n.factorial : L)⁻¹ * (M ^ n) i j
  rw [map_pow]

/-- The finite Laurent-log unit combines the deck monomials with the
nilpotent logarithmic exponential. -/
theorem formalCoverLog_baseFactor
    {I : Type*} [Fintype I] [DecidableEq I] (N : Matrix I I k) (hN : IsNilpotent N)
    (w : I → ℤ) :
    (ramifiedBaseMatrix w N hN).val.map laurentLogToSeriesPolynomial =
      (Matrix.diagonal (fun j => single (w j) (1 : k))).map Polynomial.C *
        finiteLogMatrixExponential (N.map (algebraMap k k⸨X⸩)) := by
  let e := Polynomial.mapRingHom (algebraMap k k⸨X⸩)
  have hExp : e.mapMatrix (finiteLogMatrixExponential N) =
      finiteLogMatrixExponential ((algebraMap k k⸨X⸩).mapMatrix N) :=
    formalCoverLog_map_field (algebraMap k k⸨X⸩) N hN
  have hL : (ramifiedLogUnit N hN).val.map laurentLogToSeriesPolynomial =
      e.mapMatrix (finiteLogMatrixExponential N) := by
    rw [← finiteLogMatrixExponential_map_base N hN]
    apply Matrix.ext
    intro i j
    exact finiteLogMatrixExponential_map_series N i j
  have hD : (ramifiedWeightUnit (k := k) w).val.map laurentLogToSeriesPolynomial =
      (Matrix.diagonal (fun j => single (w j) (1 : k))).map Polynomial.C := by
    change (Matrix.diagonal (fun j => Polynomial.C (LaurentPolynomial.T (w j)))).map
      laurentLogToSeriesPolynomial = _
    rw [Matrix.diagonal_map (map_zero _), Matrix.diagonal_map (map_zero _)]
    apply congrArg Matrix.diagonal
    funext j
    change Polynomial.map laurentPolynomialToSeries.toRingHom (Polynomial.C (LaurentPolynomial.T (w j))) = _
    rw [Polynomial.map_C]
    exact congrArg Polynomial.C (laurentPolynomialToSeries_single (w j) (1 : k))
  change ((ramifiedWeightUnit w).val * (ramifiedLogUnit N hN).val).map
    laurentLogToSeriesPolynomial = _
  rw [Matrix.map_mul, hD, hL, hExp, RingHom.mapMatrix_apply]

/-- A horizontal frame for the pullback of a connection in the original
Laurent coordinate splits into an ordinary Laurent matrix unit and a finite
Laurent–log factor on the common branch. -/
theorem exists_formalCoverOrdinaryPrefactor [IsAlgClosed k]
    {I : Type*} [Fintype I] [DecidableEq I] {q : ℕ} (hq : 0 < q)
    (ζ : kˣ) (hζ : IsPrimitiveRoot (ζ : k) q)
    (A : Matrix I I (LaurentSeries k)) (Y : (Matrix I I B)ˣ)
    (hY : matrixDerivative (formalLaurentLogDerivation q) Y.val =
      (A.map (TateDisk.formalLaurentExpand k q hq)).map Polynomial.C * Y.val) :
    ∃ (F : (Matrix I I k⸨X⸩)ˣ) (W : (Matrix I I (LaurentLogBase k))ˣ),
      Y.val = F.val.map (fun x => Polynomial.C (TateDisk.formalLaurentExpand k q hq x)) *
        W.val.map laurentLogToSeriesPolynomial := by
  obtain ⟨G, P, j, hDeck, hP⟩ := exists_formalCoverDeckWeights_of_frame hq ζ hζ A Y hY
  let r := algebraMap k B
  let E := TateDisk.formalLaurentExpand k q hq
  let J := A.map E
  let w : I → ℤ := fun i => (j i).val
  let d : I → k := fun i => (ζ : k) ^ w i
  let V := Units.map r.mapMatrix.toMonoidHom P
  let Z := Y * V
  have hDiag : P.inv * G * P.val = Matrix.diagonal d := by
    simpa only [d, w, zpow_natCast] using hP
  have hGP : G * P.val = P.val * Matrix.diagonal d := by
    rw [← hDiag, ← mul_assoc, ← mul_assoc, show P.val * P.inv = 1 from P.mul_inv, one_mul]
  have hGp : G.map r * P.val.map r = P.val.map r * Matrix.diagonal (fun i => r (d i)) := by
    simpa only [map_mul, RingHom.mapMatrix_apply, Matrix.diagonal_map (map_zero _)] using
      congrArg r.mapMatrix hGP
  have hV : V.val.map (formalLogRescale ζ) = V.val :=
    Matrix.ext fun i j => formalLogRescale_algebraMap ζ (P.val i j)
  have hDeckZ : Z.val.map (formalLogRescale ζ) =
      Z.val * Matrix.diagonal (fun i => r (d i)) := by
    change (Y.val * V.val).map (formalLogRescale ζ) = (Y.val * V.val) * _
    rw [Matrix.map_mul, hV, hDeck, mul_assoc]
    change Y.val * (G.map r * P.val.map r) = _
    rw [hGp, ← mul_assoc]
    rfl
  have hDV : matrixDerivative (formalLaurentLogDerivation q) V.val = 0 := by
    apply Matrix.ext
    intro i j
    change (formalLaurentLogDerivation q) (algebraMap k B (P.val i j)) = 0
    exact (formalLaurentLogDerivation q).map_algebraMap (P.val i j)
  have hZ : matrixDerivative (formalLaurentLogDerivation q) Z.val = J.map Polynomial.C * Z.val := by
    change matrixDerivative (formalLaurentLogDerivation q) (Y.val * V.val) =
      J.map Polynomial.C * (Y.val * V.val)
    rw [matrixDerivative_mul, hDV, Matrix.mul_zero, add_zero, hY, Matrix.mul_assoc]
  obtain ⟨N, C₀, hN, hLog⟩ := exists_formalCoverLogPrefactor q hq.ne' J Z hZ
  obtain ⟨F, hF⟩ := exists_formalLaurentPrefactor_of_diagonalCoverFrame hq ζ hζ w Z hDeckZ
  let c := Polynomial.constantCoeff (R := k⸨X⸩)
  have hExp0 : c.mapMatrix (finiteLogMatrixExponential (N.map (algebraMap k k⸨X⸩))) = 1 := by
    let M := (algebraMap k k⸨X⸩).mapMatrix N
    have hM : IsNilpotent M := hN.map _
    apply Matrix.ext
    intro i j
    change (finiteLogMatrixExponential M i j).coeff 0 = _
    simpa only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_mul] using
      finiteLogMatrixExponential_coeff M hM i j 0
  have hC₀ : c.mapMatrix Z.val = C₀.val := by
    rw [hLog, map_mul, hExp0, mul_one]
    exact Matrix.ext fun i j => Polynomial.coeff_C_zero
  have hCF : C₀.val = F.val.map E * Matrix.diagonal (fun j => single (w j) 1) := hC₀.symm.trans hF
  have hZ' : Z.val = F.val.map (fun x => Polynomial.C (E x)) *
      (ramifiedBaseMatrix w N hN).val.map laurentLogToSeriesPolynomial := by
    rw [hLog, hCF, Matrix.map_mul, formalCoverLog_baseFactor, Matrix.mul_assoc]
    rfl
  let s := algebraMap k (LaurentLogBase k)
  let W := ramifiedBaseMatrix w N hN * Units.map s.mapMatrix.toMonoidHom P⁻¹
  have hI : ((P⁻¹).val.map s).map laurentLogToSeriesPolynomial = (V⁻¹).val :=
    Matrix.ext fun i j => by
      let a := (P⁻¹).val i j
      change (Polynomial.C (algebraMap k (LaurentPolynomial k) a)).map
        laurentPolynomialToSeries.toRingHom = Polynomial.C (algebraMap k k⸨X⸩ a)
      rw [Polynomial.map_C]
      exact congrArg Polynomial.C (laurentPolynomialToSeries.commutes a)
  refine ⟨F, W, ?_⟩
  change Y.val = F.val.map (fun x => Polynomial.C (E x)) *
    (((ramifiedBaseMatrix w N hN).val * (P⁻¹).val.map s).map laurentLogToSeriesPolynomial)
  rw [Matrix.map_mul, hI, ← Matrix.mul_assoc, ← hZ']
  change Y.val = (Y.val * V.val) * (V⁻¹).val
  rw [mul_assoc, V.mul_inv, mul_one]

end EValuesFactorization
