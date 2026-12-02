import EValuesFactorization.DerivationTaylorSeries
import EValuesFactorization.DifferentialCompanionGauge
import EValuesFactorization.VisibleTateCompanionRadius
import OrdinaryPointFundamentalCoefficients
import FundamentalMatrixConstants

/-! Identification of the visible companion recurrence radius with the
normalized formal fundamental matrix of the expanded Tate fractions. -/

noncomputable section

open StrictEUnit EValuesFactorization.TateDisk
open scoped NNReal ENNReal PowerSeries

namespace EValuesFactorization

private theorem iterate_intertwine {A B : Type*} (d : A → A) (D : B → B) (f : A → B)
    (h : ∀ a, D (f a) = f (d a)) (n : ℕ) (a : A) : D^[n] (f a) = f (d^[n] a) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, h]

section FormalCompanion

variable {k F : Type*} [Field k] [NontriviallyNormedField F] [Algebra k F] [CharZero F] {d : ℕ}

omit [CharZero F] in
private theorem sum_differentialCompanionMatrix (c v : Fin (d + 1) → F) (j : Fin (d + 1)) :
    (∑ i, v i * differentialCompanionMatrix c i j) = companionShift v j + v (Fin.last d) * c j := by
  rw [Fin.sum_univ_castSucc]
  simp only [differentialCompanionMatrix, Fin.lastCases_last, Fin.lastCases_castSucc]
  congr 1
  simp only [mul_ite, mul_one, mul_zero]
  cases j using Fin.cases with
  | zero => simp [companionShift]
  | succ j => simp [companionShift]

omit [CharZero F] in
private theorem companionCoeff_eq_matrixConnectionSequence (D : Derivation k F F) (c : Fin (d + 1) → F)
    (n : ℕ) (i j : Fin (d + 1)) :
    differentialCompanionCoefficient D c n j i = matrixConnectionSequence D (differentialCompanionMatrix c) n i j := by
  induction n generalizing j with
  | zero => simp [differentialCompanionCoefficient, matrixConnectionSequence, Matrix.one_apply, eq_comm]
  | succ n ih =>
    let v := fun j => matrixConnectionSequence D (differentialCompanionMatrix c) n i j
    have hv : (differentialCompanion D c)^[n] (fun k => if k = i then 1 else 0) = v := funext ih
    simp only [differentialCompanionCoefficient, Function.iterate_succ_apply', differentialCompanion,
      matrixConnectionSequence, Matrix.add_apply, Matrix.map_apply, Matrix.mul_apply]
    rw [hv, add_assoc, ← sum_differentialCompanionMatrix c v j]

private theorem coeff_formalFundamentalMatrix_derivationTaylorSeries (D : Derivation k F F)
    (A : Matrix (Fin (d + 1)) (Fin (d + 1)) F) (n : ℕ) (i j : Fin (d + 1)) :
    PowerSeries.coeff F n (formalFundamentalMatrix ((derivationTaylorSeries D).mapMatrix A) i j) =
      matrixConnectionSequence D A n i j / (n.factorial : F) := by
  let T := derivationTaylorSeries D
  let W := formalFundamentalMatrix (T.mapMatrix A)
  let D₀ := PowerSeries.derivative F
  let Dm : Matrix (Fin (d + 1)) (Fin (d + 1)) F⟦X⟧ →ₗ[F] _ := matrixDerivative D₀
  have hW : Dm W = T.mapMatrix A * W := formalFundamentalMatrix_derivative _
  have hShift (B : Matrix (Fin (d + 1)) (Fin (d + 1)) F) :
      Dm (T.mapMatrix B) = T.mapMatrix (B.map D) := by
    apply Matrix.ext
    intro a b
    exact derivative_derivationTaylorSeries D (B a b)
  have hIter (m : ℕ) : W.map ((D₀ : F⟦X⟧ → F⟦X⟧)^[m]) =
      T.mapMatrix (matrixConnectionSequence D A m) * W := by
    induction m with
    | zero =>
      simp only [Function.iterate_zero, Matrix.map_id, matrixConnectionSequence, map_one, one_mul]
    | succ m ih =>
      have hStep : W.map ((D₀ : F⟦X⟧ → F⟦X⟧)^[m + 1]) =
          Dm (W.map ((D₀ : F⟦X⟧ → F⟦X⟧)^[m])) := by
        apply Matrix.ext
        intro a b
        exact Function.iterate_succ_apply' (f := (D₀ : F⟦X⟧ → F⟦X⟧)) m (W a b)
      rw [hStep, ih]
      let B := matrixConnectionSequence D A m
      have hRule := matrixDerivative_mul D₀ (T.mapMatrix B) W
      change Dm (T.mapMatrix B * W) = Dm (T.mapMatrix B) * W + T.mapMatrix B * Dm W at hRule
      rw [hRule, hShift, hW, ← mul_assoc, ← add_mul, ← map_mul, ← map_add]
      rfl
  let C := PowerSeries.constantCoeff F
  let Cm : Matrix (Fin (d + 1)) (Fin (d + 1)) F⟦X⟧ →+* Matrix (Fin (d + 1)) (Fin (d + 1)) F := C.mapMatrix
  have hConst : Cm W = 1 := formalFundamentalMatrix_constantCoeff _
  have hCompose (B : Matrix (Fin (d + 1)) (Fin (d + 1)) F) : Cm (T.mapMatrix B) = B := by
    apply Matrix.ext
    intro a b
    exact constantCoeff_derivationTaylorSeries D (B a b)
  have hAt := congrArg (fun M : Matrix (Fin (d + 1)) (Fin (d + 1)) F⟦X⟧ =>
    (Cm M) i j) (hIter n)
  change (Cm (W.map ((D₀ : F⟦X⟧ → F⟦X⟧)^[n]))) i j =
    (Cm (T.mapMatrix (matrixConnectionSequence D A n) * W)) i j at hAt
  rw [map_mul, hConst, hCompose, mul_one] at hAt
  change PowerSeries.constantCoeff F ((PowerSeries.derivative F)^[n] (W i j)) = _ at hAt
  rw [ordinaryPoint_iterate_derivative_constantCoeff] at hAt
  exact (eq_div_iff (Nat.cast_ne_zero.mpr n.factorial_ne_zero)).mpr hAt

private theorem matrixPowerSeriesRadius_formalFundamentalMatrix_companion (D : Derivation k F F)
    (c : Fin (d + 1) → F) :
    matrixPowerSeriesRadius (formalFundamentalMatrix
      ((derivationTaylorSeries D).mapMatrix (differentialCompanionMatrix c))) =
        differentialCompanionTaylorRadius D c := by
  unfold matrixPowerSeriesRadius differentialCompanionTaylorRadius
  rw [iInf_comm]
  refine congrArg iInf (funext fun j => congrArg iInf (funext fun i => ?_))
  change (FormalMultilinearSeries.ofScalars F (fun n =>
    PowerSeries.coeff F n (formalFundamentalMatrix
      ((derivationTaylorSeries D).mapMatrix (differentialCompanionMatrix c)) i j))).radius = _
  have hCoeff : ∀ n : ℕ, PowerSeries.coeff F n (formalFundamentalMatrix
      ((derivationTaylorSeries D).mapMatrix (differentialCompanionMatrix c)) i j) =
      differentialCompanionCoefficient D c n j i / (n.factorial : F) := by
    intro n
    rw [coeff_formalFundamentalMatrix_derivationTaylorSeries, companionCoeff_eq_matrixConnectionSequence]
  simp only [hCoeff]

end FormalCompanion

section TateExpansion

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CharZero K]
  [Fact (0 < (1 : ℝ≥0))] {d : ℕ}

/-- Restriction followed by formal Taylor expansion at the canonical Gauss point. -/
def unitDiskTaylorAtGauss (x : ℝ) :
    TateDisk K 1 →+* (CompletedGaussField K (unitDiskGaussRadius_pos x))⟦X⟧ :=
  let r := unitDiskGaussRadius x
  let hr : 0 < r := unitDiskGaussRadius_pos x
  letI : Fact (0 < r) := ⟨hr⟩
  ((taylor r).comp (translateToGaussPoint (CompletedGaussField.isGaussPoint hr))).comp
    (restrict (unitDiskGaussRadius_le_one x))

omit [Fact (0 < (1 : ℝ≥0))] in
private theorem derivationTaylorSeries_evalGaussPoint {r : ℝ≥0} [Fact (0 < r)] (f : TateDisk K r) :
    let hr : 0 < r := Fact.out
    let E := CompletedGaussField K hr
    letI : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
    let ht := CompletedGaussField.isGaussPoint (K := K) hr
    derivationTaylorSeries (completedGaussDerivation hr) (evalGaussPoint ht f) =
      taylor r (translateToGaussPoint ht f) := by
  let hr : 0 < r := Fact.out
  let E := CompletedGaussField K hr
  letI : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  let ht := CompletedGaussField.isGaussPoint (K := K) hr
  let D := completedGaussDerivation (K := K) hr
  let ev : TateDisk K r →+* E := evalGaussPoint ht
  let τ : TateDisk K r →+* E⟦X⟧ := (taylor r).comp (translateToGaussPoint ht)
  have hτ (g : TateDisk K r) : PowerSeries.derivative E (τ g) = τ (TateDisk.derivative g) := by
    change PowerSeries.derivative E (taylor r (translateToGaussPoint ht g)) =
      taylor r (translateToGaussPoint ht (TateDisk.derivative g))
    rw [← taylor_derivative, ← translateToGaussPoint_derivative]
  have hE (g : TateDisk K r) : D (ev g) = ev (TateDisk.derivative g) :=
    completedGaussDerivative_evalGaussPoint (K := K) (r := r) g
  change derivationTaylorSeries D (ev f) = τ f
  apply PowerSeries.ext
  intro n
  have hF : (n.factorial : E) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [coeff_derivationTaylorSeries]
  apply (div_eq_iff hF).mpr
  rw [iterate_intertwine (TateDisk.derivative (r := r)) (D : E → E) ev hE n f,
    ← ordinaryPoint_iterate_derivative_constantCoeff,
    iterate_intertwine (TateDisk.derivative (r := r)) (PowerSeries.derivative E) τ hτ n f]
  rfl

private theorem derivationTaylorSeries_unitDiskEvalAtGauss (x : ℝ) (f : TateDisk K 1) :
    let E := CompletedGaussField K (unitDiskGaussRadius_pos x)
    letI : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
    derivationTaylorSeries (completedGaussDerivation (unitDiskGaussRadius_pos x)) (unitDiskEvalAtGauss x f) =
      unitDiskTaylorAtGauss x f := by
  let r := unitDiskGaussRadius x
  let hr : 0 < r := unitDiskGaussRadius_pos x
  letI : Fact (0 < r) := ⟨hr⟩
  let E := CompletedGaussField K hr
  letI : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  let g : TateDisk K r := restrict (unitDiskGaussRadius_le_one x) f
  let ht := CompletedGaussField.isGaussPoint (K := K) hr
  change derivationTaylorSeries (completedGaussDerivation hr) (evalGaussPoint ht g) =
    taylor r (translateToGaussPoint ht g)
  exact derivationTaylorSeries_evalGaussPoint (K := K) (r := r) g

variable [CompleteSpace K]

private theorem derivationTaylorSeries_unitDiskGaussFraction (x : ℝ) (P Q : TateDisk K 1) (hQ : Q ≠ 0) :
    let E := CompletedGaussField K (unitDiskGaussRadius_pos x)
    letI : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
    derivationTaylorSeries (completedGaussDerivation (unitDiskGaussRadius_pos x)) (unitDiskGaussFraction x P Q) =
      unitDiskTaylorAtGauss x P * (unitDiskTaylorAtGauss x Q)⁻¹ := by
  let hr := unitDiskGaussRadius_pos x
  let E := CompletedGaussField K hr
  letI : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  let T := derivationTaylorSeries (completedGaussDerivation (K := K) hr)
  let ev : TateDisk K 1 →+* E := unitDiskEvalAtGauss x
  let τ : TateDisk K 1 →+* E⟦X⟧ := unitDiskTaylorAtGauss x
  have hEv : ev Q ≠ 0 := by
    apply norm_pos_iff.mp
    rw [norm_unitDiskEvalAtGauss]
    exact unitDiskGaussNorm_pos Q hQ x
  have hτ : PowerSeries.constantCoeff E (τ Q) ≠ 0 := hEv
  change T (ev P / ev Q) = τ P * (τ Q)⁻¹
  have hT (f : TateDisk K 1) : T (ev f) = τ f := derivationTaylorSeries_unitDiskEvalAtGauss x f
  have h₁ : T (ev P / ev Q) * τ Q = τ P := by
    rw [← hT, ← map_mul, div_mul_cancel₀ _ hEv, hT]
  have h₂ : (τ P * (τ Q)⁻¹) * τ Q = τ P := by
    rw [mul_assoc, PowerSeries.inv_mul_cancel _ hτ, mul_one]
  exact (PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hτ)).mul_right_cancel (h₁.trans h₂.symm)

/-- The companion system of the meromorphic fractions expanded at the Gauss point. -/
def unitDiskTateCompanionFormalMatrix (P Q : Fin (d + 1) → TateDisk K 1) (x : ℝ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) (CompletedGaussField K (unitDiskGaussRadius_pos x))⟦X⟧ :=
  differentialCompanionMatrix (fun i => unitDiskTaylorAtGauss x (P i) * (unitDiskTaylorAtGauss x (Q i))⁻¹)

/-- The companion recurrence computes the capped radius of the normalized
formal fundamental matrix for the meromorphic Tate system. -/
theorem unitDiskTateCompanionCappedRadius_eq_formalFundamentalMatrix
    (P Q : Fin (d + 1) → TateDisk K 1) (hQ : ∀ i, Q i ≠ 0) (x : ℝ) :
    unitDiskTateCompanionCappedRadius P Q x = min (unitDiskGaussRadius x : ℝ≥0∞)
      (matrixPowerSeriesRadius (formalFundamentalMatrix (unitDiskTateCompanionFormalMatrix P Q x))) := by
  let hr := unitDiskGaussRadius_pos x
  let E := CompletedGaussField K hr
  letI : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  let D := completedGaussDerivation (K := K) hr
  let T := derivationTaylorSeries D
  let c (i : Fin (d + 1)) : E := unitDiskGaussFraction x (P i) (Q i)
  have hM : T.mapMatrix (differentialCompanionMatrix c) = unitDiskTateCompanionFormalMatrix P Q x := by
    rw [mapMatrix_differentialCompanionMatrix]
    unfold unitDiskTateCompanionFormalMatrix
    apply congrArg differentialCompanionMatrix
    funext i
    exact derivationTaylorSeries_unitDiskGaussFraction x (P i) (Q i) (hQ i)
  unfold unitDiskTateCompanionCappedRadius
  rw [← hM, matrixPowerSeriesRadius_formalFundamentalMatrix_companion]
  rfl

end TateExpansion

end EValuesFactorization
