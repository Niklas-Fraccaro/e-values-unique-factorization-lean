import EValuesFactorization.ArithmeticInfinityFrame
import EValuesFactorization.CommonFormalPhaseWeight
import EValuesFactorization.InfinityLaurentFramePower

/-! Arithmetic systems with infinity frames are closed under finite block sums. -/

noncomputable section

open StrictEUnit Polynomial
open scoped LaurentSeries Matrix

namespace EValuesFactorization

local notation "κ" => WideE.AlgebraicComplex
local notation "B" => Polynomial (LaurentSeries κ)
local notation "P" α:max => LaurentLattice α B

variable {ι ι' α β : Type*} [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι']

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 85000 in
private theorem formalInfinityFrame_powerDomainMap {q m : ℕ} (hq : 0 < q) (hm : 0 < m)
    (w : (α →₀ ℤ) →+ κ) (wt : (β →₀ ℤ) →+ κ) (g : (α →₀ ℤ) →+ (β →₀ ℤ))
    (hg : wt.comp g = ((m : κ)⁻¹ • w))
    (A : Matrix ι ι (LaurentPolynomial κ)) (Y : (Matrix ι ι (P α))ˣ)
    (hY : matrixDerivative (phaseDerivation (formalInfinityLaurentLogDerivation q) w) Y.val =
      (AddMonoidAlgebra.singleZeroRingHom : B →+* P α).mapMatrix
        ((A.map (infinityLaurentEvaluation q hq)).map Polynomial.C) * Y.val) :
    ∃ Z : (Matrix ι ι (P β))ˣ,
      matrixDerivative (phaseDerivation (formalInfinityLaurentLogDerivation (q * m)) wt) Z.val =
        (AddMonoidAlgebra.singleZeroRingHom : B →+* P β).mapMatrix
          ((A.map (infinityLaurentEvaluation (q * m) (Nat.mul_pos hq hm))).map Polynomial.C) * Z.val := by
  let gMap : P α →+* P β := AddMonoidAlgebra.mapDomainRingHom B g
  let bMap : P α →+* P α := formalPhasePowerCover m hm
  let Z₀ := Units.map bMap.mapMatrix.toMonoidHom Y
  let Z := Units.map gMap.mapMatrix.toMonoidHom Z₀
  let D := formalInfinityLaurentLogDerivation (k := κ) (q * m)
  let δ₀ := phaseDerivation D ((m : κ)⁻¹ • w)
  let δ₁ := phaseDerivation D wt
  have hD (x : P α) : δ₁ (gMap x) = gMap (δ₀ x) :=
    formalPhaseMapDomain_differential D ((m : κ)⁻¹ • w) wt g hg x
  have hCoeff (x : B) : gMap (AddMonoidAlgebra.single 0 x) = AddMonoidAlgebra.single 0 x := by
    change (AddMonoidAlgebra.mapDomainRingHom B g) (AddMonoidAlgebra.single 0 x) = _
    have hSingle : (AddMonoidAlgebra.mapDomainRingHom B g) (AddMonoidAlgebra.single 0 x) =
        AddMonoidAlgebra.single (g 0) x := Finsupp.mapDomain_single
    rw [hSingle, map_zero]
  have hZ₀ := formalInfinityFrame_powerCover hq hm w A Y.val hY
  refine ⟨Z, ?_⟩
  change matrixDerivative δ₁ (gMap.mapMatrix Z₀.val) = _
  have hMap : matrixDerivative δ₁ (gMap.mapMatrix Z₀.val) =
      gMap.mapMatrix (matrixDerivative δ₀ Z₀.val) :=
    Matrix.ext fun i j => hD (Z₀.val i j)
  rw [hMap]
  change gMap.mapMatrix (matrixDerivative δ₀ (bMap.mapMatrix Y.val)) = _
  rw [hZ₀, map_mul]
  congr 1
  exact Matrix.ext fun i j => hCoeff (Polynomial.C (infinityLaurentEvaluation (q * m) (Nat.mul_pos hq hm) (A i j)))

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 85000 in
/-- The two original block systems are transported to the same chart and
the same injective phase lattice before taking their block diagonal. -/
theorem HasArithmeticInfinityFrame.fromBlocks
    (A : Matrix ι ι (LaurentPolynomial κ)) (C : Matrix ι' ι' (LaurentPolynomial κ))
    (hA : HasArithmeticInfinityFrame A) (hC : HasArithmeticInfinityFrame C) :
    HasArithmeticInfinityFrame (Matrix.fromBlocks A 0 0 C) := by
  obtain ⟨q, hq, m₀, w₀, Y₀, _, h₀⟩ := hA
  obtain ⟨r, hr, m₁, w₁, Y₁, _, h₁⟩ := hC
  obtain ⟨m, wt, g₀, g₁, hwt, hg₀, hg₁⟩ := exists_commonFormalPhaseWeight ((r : κ)⁻¹ • w₀) ((q : κ)⁻¹ • w₁)
  obtain ⟨Z₀, hZ₀⟩ := formalInfinityFrame_powerDomainMap hq hr w₀ wt g₀ hg₀
    ((LaurentPolynomial.T (-1) : LaurentPolynomial κ) • A) Y₀ h₀
  obtain ⟨Z₁, hZ₁⟩ := formalInfinityFrame_powerDomainMap hr hq w₁ wt g₁ hg₁
    ((LaurentPolynomial.T (-1) : LaurentPolynomial κ) • C) Y₁ h₁
  simp only [Nat.mul_comm r q] at hZ₁
  let Z : (Matrix (ι ⊕ ι') (ι ⊕ ι') (P (Fin m)))ˣ :=
    ⟨Matrix.fromBlocks Z₀.val 0 0 Z₁.val, Matrix.fromBlocks Z₀.inv 0 0 Z₁.inv,
      by rw [Matrix.fromBlocks_multiply]; simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero,
        zero_add, Z₀.val_inv, Z₁.val_inv, Matrix.fromBlocks_one],
      by rw [Matrix.fromBlocks_multiply]; simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero,
        zero_add, Z₀.inv_val, Z₁.inv_val, Matrix.fromBlocks_one]⟩
  refine ⟨q * r, Nat.mul_pos hq hr, m, wt, Z, hwt, ?_⟩
  let D := phaseDerivation (formalInfinityLaurentLogDerivation (q * r)) wt
  let e : LaurentPolynomial κ →+* P (Fin m) :=
    (AddMonoidAlgebra.singleZeroRingHom : B →+* P (Fin m)).comp
      (Polynomial.C.comp (infinityLaurentEvaluation (q * r) (Nat.mul_pos hq hr)))
  let t : LaurentPolynomial κ := LaurentPolynomial.T (-1)
  change matrixDerivative D (Matrix.fromBlocks Z₀.val 0 0 Z₁.val) =
    (t • Matrix.fromBlocks A 0 0 C).map e *
      Matrix.fromBlocks Z₀.val 0 0 Z₁.val
  have hMap : (t • Matrix.fromBlocks A 0 0 C).map e =
      Matrix.fromBlocks ((t • A).map e) 0 0 ((t • C).map e) := by
    apply Matrix.ext
    intro i j
    cases i <;> cases j <;> simp [Matrix.map_apply, Matrix.smul_apply]
  have hDerivative : matrixDerivative D (Matrix.fromBlocks Z₀.val 0 0 Z₁.val) =
      Matrix.fromBlocks (matrixDerivative D Z₀.val) 0 0 (matrixDerivative D Z₁.val) := by
    apply Matrix.ext
    intro i j
    cases i <;> cases j <;> simp [matrixDerivative]
  rw [hDerivative, hMap, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  exact congrArg₂ (fun W₀ W₁ => Matrix.fromBlocks W₀ 0 0 W₁) hZ₀ hZ₁

omit [Fintype ι] [DecidableEq ι] in
theorem HasArithmeticInfinityFrame.reindex
    [Fintype α] [DecidableEq α] (e : α ≃ ι')
    (A : Matrix α α (LaurentPolynomial κ)) (hA : HasArithmeticInfinityFrame A) :
    HasArithmeticInfinityFrame (Matrix.reindex e e A) := by
  obtain ⟨q, hq, m, wt, Y, hwt, hY⟩ := hA
  let r := Matrix.reindexAlgEquiv (P (Fin m)) (P (Fin m)) e
  let Z := Units.map r.toRingEquiv.toMonoidHom Y
  refine ⟨q, hq, m, wt, Z, hwt, ?_⟩
  let t : LaurentPolynomial κ := LaurentPolynomial.T (-1)
  let mapCoeff : LaurentPolynomial κ →+* P (Fin m) :=
    (AddMonoidAlgebra.singleZeroRingHom : B →+* P (Fin m)).comp
      (Polynomial.C.comp (infinityLaurentEvaluation q hq))
  change _ = (t • Matrix.reindex e e A).map mapCoeff * r Y.val
  have hMap : (t • Matrix.reindex e e A).map mapCoeff = r ((t • A).map mapCoeff) :=
    Matrix.ext fun _ _ => rfl
  have hY' : matrixDerivative (phaseDerivation (formalInfinityLaurentLogDerivation q) wt) Y.val =
      (t • A).map mapCoeff * Y.val := hY
  rw [hMap]
  rw [← map_mul, ← hY']
  exact Matrix.ext fun _ _ => rfl

end EValuesFactorization
