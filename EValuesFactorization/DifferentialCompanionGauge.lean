import EValuesFactorization.DifferentialCyclicVector
import FundamentalMatrixConstants

/-! A cyclic row presents the original system as a companion system. -/

noncomputable section

open Matrix StrictEUnit

namespace EValuesFactorization

/-- The first-order system of a monic scalar ordinary differential equation. -/
def differentialCompanionMatrix {F : Type*} [Zero F] [One F] {d : ℕ}
    (c : Fin (d + 1) → F) : Matrix (Fin (d + 1)) (Fin (d + 1)) F :=
  fun i j => Fin.lastCases (c j) (fun k : Fin d => if k.succ = j then 1 else 0) i

@[simp] theorem mapMatrix_differentialCompanionMatrix {R S : Type*} [Semiring R] [Semiring S] {d : ℕ}
    (φ : R →+* S) (c : Fin (d + 1) → R) :
    φ.mapMatrix (differentialCompanionMatrix c) = differentialCompanionMatrix (φ ∘ c) := by
  apply Matrix.ext
  intro i j
  cases i using Fin.lastCases with
  | last => simp [differentialCompanionMatrix, RingHom.mapMatrix_apply, Matrix.map_apply]
  | cast i => by_cases h : i.succ = j <;>
      simp [differentialCompanionMatrix, RingHom.mapMatrix_apply, Matrix.map_apply, h]

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {d : ℕ}

/-- The cyclic row matrix changes the connection to companion form. -/
theorem exists_differentialCompanionGauge_of_isUnit (D : Derivation k F F)
    (A : Matrix (Fin (d + 1)) (Fin (d + 1)) F) (v : Fin (d + 1) → F)
    (hV : IsUnit (differentialCyclicGaugeMatrix D A v)) :
    ∃ (c : Fin (d + 1) → F) (P : (Matrix (Fin (d + 1)) (Fin (d + 1)) F)ˣ),
      (↑P : Matrix (Fin (d + 1)) (Fin (d + 1)) F) = differentialCyclicGaugeMatrix D A v ∧
      matrixDerivative D (↑P) + (↑P : Matrix (Fin (d + 1)) (Fin (d + 1)) F) * A =
        differentialCompanionMatrix c * (↑P : Matrix (Fin (d + 1)) (Fin (d + 1)) F) := by
  obtain ⟨P, hP⟩ := hV
  let w := (differentialConnectionRow D A)^[d + 1] v
  let P₀ : Matrix (Fin (d + 1)) (Fin (d + 1)) F := ↑P
  let Q : Matrix (Fin (d + 1)) (Fin (d + 1)) F := ↑P⁻¹
  let c := w ᵥ* Q
  change P₀ = differentialCyclicGaugeMatrix D A v at hP
  have hQP : Q * P₀ = 1 := P.inv_mul
  have hw : c ᵥ* P₀ = w := by
    change (w ᵥ* Q) ᵥ* P₀ = w
    rw [vecMul_vecMul, hQP, vecMul_one]
  have hRow (i j : Fin (d + 1)) :
      (matrixDerivative D P₀ + P₀ * A) i j = (differentialConnectionRow D A)^[(i : ℕ) + 1] v j := by
    rw [hP, Function.iterate_succ_apply']
    rfl
  refine ⟨c, P, hP, Matrix.ext fun i j => ?_⟩
  change (matrixDerivative D P₀ + P₀ * A) i j = (differentialCompanionMatrix c * P₀) i j
  rw [hRow]
  cases i using Fin.lastCases with
  | last =>
    rw [Fin.val_last, Matrix.mul_apply]
    simp only [differentialCompanionMatrix, Fin.lastCases_last]
    exact (congrFun hw j).symm
  | cast j' =>
    rw [Matrix.mul_apply]
    simp only [differentialCompanionMatrix, Fin.lastCases_castSucc, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, hP]
    rfl

/-- An ordinary differential connection of positive rank admits a companion
presentation over its differential field. -/
theorem exists_differentialCompanionGauge [CharZero F] [Infinite k] (D : Derivation k F F)
    (t : F) (ht : D t = 1) (A : Matrix (Fin (d + 1)) (Fin (d + 1)) F) :
    ∃ (c : Fin (d + 1) → F) (P : (Matrix (Fin (d + 1)) (Fin (d + 1)) F)ˣ),
      matrixDerivative D (↑P) + (↑P : Matrix (Fin (d + 1)) (Fin (d + 1)) F) * A =
        differentialCompanionMatrix c * (↑P : Matrix (Fin (d + 1)) (Fin (d + 1)) F) := by
  obtain ⟨v, hV⟩ := exists_isUnit_differentialCyclicGaugeMatrix D t ht A
  obtain ⟨c, P, -, hP⟩ := exists_differentialCompanionGauge_of_isUnit D A v hV
  exact ⟨c, P, hP⟩

end EValuesFactorization
