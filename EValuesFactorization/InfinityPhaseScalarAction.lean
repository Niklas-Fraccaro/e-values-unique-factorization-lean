import EValuesFactorization.FourierPhaseWeylAction
import EValuesFactorization.InverseFourierPhaseRamification

/-! The exact scalar differential equation in the actual ramified phase ring. -/

noncomputable section

open HahnSeries Polynomial StrictEUnit
open scoped LaurentSeries BigOperators

namespace EValuesFactorization

variable {K ν : Type*} [Field K] [CharZero K]

local notation "B" => Polynomial (LaurentSeries K)
local notation "P" => LaurentLattice ν B
local notation "wPower" n:max => Polynomial.C (HahnSeries.single (n : ℤ) (1 : K))

attribute [local instance 2500] inverseFourierPhaseGroundModule inverseFourierPhaseSelfModule
  AddMonoidAlgebra.module Finsupp.module

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 85000

/-- The actual scalar polynomial tuple acting at infinity with `z=t⁻ᑫ`. -/
def formalInfinityScalarAction (q : ℕ) (wt : (ν →₀ ℤ) →+ K) (r : ℕ)
    (p : Fin (r + 1) → K[X]) (f : P) : P :=
  let Z : P := AddMonoidAlgebra.single 0 (wPower (-(q : ℤ)))
  let δ := phaseDerivation (formalInfinityLaurentLogDerivation q) wt
  ∑ j : Fin (r + 1), Polynomial.aeval Z (p j) * δ^[j.val] f

/-- Insert one homogeneous Laurent-log amplitude in the actual phase ring. -/
def phaseRamifiedAmplitudeEmbedding (q : ℕ) (hq : 0 < q) (s : ℤ) (a : ν →₀ ℤ) : B →ₗ[K] P where
  toFun f := AddMonoidAlgebra.single a (phaseRamifiedAmplitude q hq s f)
  map_add' f g := by rw [phaseRamifiedAmplitude_add, AddMonoidAlgebra.single_add]
  map_smul' c f := by
    rw [RingHom.id_apply, phaseRamifiedAmplitude_smul]
    change AddMonoidAlgebra.single a (c • (phaseRamifiedAmplitude q hq s f : B)) =
      c • (AddMonoidAlgebra.single a (phaseRamifiedAmplitude q hq s f) : P)
    rw [Algebra.smul_def, Algebra.smul_def]
    let e : B →ₐ[K] P := AddMonoidAlgebra.singleZeroAlgHom
    rw [← e.commutes c]
    change _ = (AddMonoidAlgebra.single 0 (algebraMap K B c) : P) * _
    rw [AddMonoidAlgebra.single_mul_single, zero_add]

omit [CharZero K] in
private theorem formalInfinityCoordinate_pow (q l : ℕ) :
    (AddMonoidAlgebra.single (0 : ν →₀ ℤ) (wPower (-(q : ℤ))) : P) ^ l =
      AddMonoidAlgebra.single 0 (wPower ((q : ℤ) * -(l : ℤ))) := by
  let e : B →+* P := AddMonoidAlgebra.singleZeroRingHom
  change (e (wPower (-(q : ℤ)))) ^ l = e (wPower ((q : ℤ) * -(l : ℤ)))
  rw [← map_pow, ← Polynomial.C_pow, HahnSeries.single_pow, one_pow]
  congr 2
  rw [nsmul_eq_mul, mul_neg, mul_comm (l : ℤ) (q : ℤ), mul_neg]

/-- The polynomial differential equation of the selected phase is exactly
the corresponding shifted Weyl equation after embedding into the phase ring. -/
theorem formalInfinityScalarAction_phaseRamifiedAmplitude (q : ℕ) (hq : 0 < q) (s : ℤ)
    (wt : (ν →₀ ℤ) →+ K) (a : ν →₀ ℤ) (r : ℕ) (p : Fin (r + 1) → K[X]) (f : B) :
    let e := phaseRamifiedAmplitudeEmbedding (K := K) q hq s a
    formalInfinityScalarAction q wt r p (e f) =
      e (phaseWeylAction ((s : K) / (q : K))
        (WeylAlgebra.shiftDerivative K (wt a) (WeylAlgebra.scalarTuple r p)) f) := by
  let E := phaseRamifiedAmplitudeEmbedding (K := K) q hq s a
  let ρ := (s : K) / (q : K)
  let δ := phaseDerivation (formalInfinityLaurentLogDerivation q) wt
  change formalInfinityScalarAction q wt r p (E f) = E _
  rw [phaseWeylAction_shifted_scalarTuple]
  simp only [formalInfinityScalarAction, map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro j _
  let Z : P := AddMonoidAlgebra.single 0 (wPower (-(q : ℤ)))
  change Polynomial.aeval Z (p j) * δ^[j.val] (E f) = _
  rw [aeval_support (K := K) (A := P) Z (p j), Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro l _
  let G := (fun g => inverseFourierPhaseLogDerivative ρ g + wt a • g)^[j.val] f
  change (algebraMap K P ((p j).coeff l) *
    (AddMonoidAlgebra.single 0 (wPower (-(q : ℤ))) : P) ^ l) * δ^[j.val] (E f) =
      (p j).coeff l • E (wPower (-(l : ℤ)) * G)
  rw [formalInfinityCoordinate_pow]
  have hIter : δ^[j.val] (E f) = AddMonoidAlgebra.single a (phaseRamifiedAmplitude q hq s G) :=
    phaseRamifiedAmplitude_single_iterate q hq s wt a f j.val
  rw [hIter]
  change (algebraMap K P ((p j).coeff l) * AddMonoidAlgebra.single 0 (wPower ((q : ℤ) * -(l : ℤ)))) *
    AddMonoidAlgebra.single a (phaseRamifiedAmplitude q hq s G) =
      (p j).coeff l • AddMonoidAlgebra.single a (phaseRamifiedAmplitude q hq s (wPower (-(l : ℤ)) * G))
  rw [mul_assoc, AddMonoidAlgebra.single_mul_single, zero_add, phaseRamifiedAmplitude_wPower, Algebra.smul_def]

end EValuesFactorization
