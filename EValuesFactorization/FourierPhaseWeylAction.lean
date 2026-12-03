import EValuesFactorization.InverseFourierPhaseFrobenius
import EValuesFactorization.BorelReciprocalPhaseIndicial
import EValuesFactorization.WeylTranslationPhase

/-! The exact sign convention and Weyl action for the actual reciprocal phases. -/

noncomputable section

open Polynomial StrictEUnit
open scoped LaurentSeries BigOperators

namespace EValuesFactorization

variable {K : Type*} [Field K]

namespace WeylAlgebra

/-- Normal-ordered Weyl operator of an exact scalar differential tuple. -/
def scalarTuple (r : ℕ) (p : Fin (r + 1) → K[X]) : WeylAlgebra K :=
  ∑ j : Fin (r + 1), Polynomial.aeval (z K) (p j) * differentiation K ^ j.val

theorem scalarTuple_translate (r : ℕ) (p : Fin (r + 1) → K[X]) (a : K) :
    scalarTuple r (fun j => (p j).comp (X + C a)) = translateCoordinate K a (scalarTuple r p) := by
  simp only [scalarTuple, aeval_comp, map_add, aeval_X, aeval_C, map_sum, map_mul, map_pow,
    translateCoordinate_derivative]
  apply Finset.sum_congr rfl
  intro j _
  rw [← AlgHom.comp_apply, ← aeval_algHom, translateCoordinate_z]

private def reflectSigns : WeylAlgebra K →ₐ[K] WeylAlgebra K :=
  (fourier K).toAlgHom.comp (fourier K).toAlgHom

@[simp] private theorem reflectSigns_z : reflectSigns (z K) = -z K := by simp [reflectSigns]
@[simp] private theorem reflectSigns_derivative : reflectSigns (differentiation K) = -differentiation K := by
  simp [reflectSigns]

private theorem scalarTuple_reflect (r : ℕ) (p : Fin (r + 1) → K[X]) :
    scalarTuple r (ordinaryReflectionTuple r p) = reflectSigns (scalarTuple r p) := by
  simp only [scalarTuple, ordinaryReflectionTuple, map_sum, map_mul, map_pow, reflectSigns_derivative,
    AlgHom.commutes, aeval_comp, map_neg, aeval_X, aeval_C]
  apply Finset.sum_congr rfl
  intro j _
  have hNeg : -differentiation K = (-1 : WeylAlgebra K) * differentiation K :=
    (neg_one_mul (differentiation K)).symm
  rw [← AlgHom.comp_apply, ← aeval_algHom, reflectSigns_z, map_one,
    hNeg,
    (Commute.one_left (differentiation K)).neg_left.mul_pow, mul_assoc]

private theorem fourier_comp_translateCoordinate (a : K) :
    (fourier K).toAlgHom.comp (translateCoordinate K a) =
      (shiftDerivative K (-a)).comp (fourier K).toAlgHom := by
  apply hom_ext K
  · simp only [AlgHom.comp_apply, translateCoordinate_z, AlgEquiv.coe_algHom, map_add, fourier_z,
      AlgEquiv.commutes, map_neg, shiftDerivative_derivative]
    abel
  · simp

/-- In the actual Fourier convention, a center `a` gives slope `-a`.
Reflecting the local tuple lets us reuse the inverse-Fourier amplitudes. -/
theorem scalarTuple_fourierPhase (r : ℕ) (p : Fin (r + 1) → K[X]) (a : K) :
    shiftDerivative K (-a) (fourier K (scalarTuple r p)) =
      (fourier K).symm (scalarTuple r (ordinaryReflectionTuple r (fun j => (p j).comp (X + C a)))) := by
  have h := DFunLike.congr_fun (fourier_comp_translateCoordinate (K := K) a) (scalarTuple r p)
  rw [scalarTuple_reflect, scalarTuple_translate]
  simpa only [AlgHom.comp_apply, reflectSigns, AlgEquiv.coe_algHom, AlgEquiv.symm_apply_apply] using h.symm

end WeylAlgebra

open WeylAlgebra

local notation "B" => Polynomial (LaurentSeries K)
local notation "wPower" n:max => Polynomial.C (HahnSeries.single (n : ℤ) (1 : K))

attribute [local instance 2500] inverseFourierPhaseSelfModule inverseFourierPhaseGroundModule

set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 85000

private instance (priority := 2500) phaseEndAlgebra : Algebra K (Module.End K B) where
  smul c E := phaseScalarEndHom c * E
  algebraMap := phaseScalarEndHom
  commutes' c E := LinearMap.ext fun f => by
    change (phaseScalarEndHom c) (E f) = E ((phaseScalarEndHom c) f)
    rw [phaseScalarEndHom_apply, phaseScalarEndHom_apply, map_smul]
  smul_def' _ _ := rfl

@[simp] private theorem phaseEnd_algebraMap_apply (c : K) (f : B) :
    algebraMap K (Module.End K B) c f = c • f := phaseScalarEndHom_apply c f

private def phaseCoordinateEnd : Module.End K B where
  toFun f := wPower (-1) * f
  map_add' _ _ := mul_add _ _ _
  map_smul' c f := by simp only [RingHom.id_apply, Algebra.smul_def]; ring

private def phaseDerivativeEnd (ρ : K) : Module.End K B where
  toFun := inverseFourierPhaseLogDerivative ρ
  map_add' f g := by simp only [inverseFourierPhaseLogDerivative, map_add, mul_add, neg_add]
  map_smul' c f := by
    change -(wPower 1 * inverseFourierPhaseEuler ρ (c • f)) = c • -(wPower 1 * inverseFourierPhaseEuler ρ f)
    rw [map_smul]
    simp only [Algebra.smul_def]
    ring

private theorem phaseEnd_commutation (ρ : K) :
    phaseDerivativeEnd ρ * phaseCoordinateEnd = phaseCoordinateEnd * phaseDerivativeEnd ρ + 1 := by
  apply LinearMap.ext
  intro f
  change inverseFourierPhaseLogDerivative ρ (wPower (-1) * f) =
    wPower (-1) * inverseFourierPhaseLogDerivative ρ f + f
  rw [inverseFourierPhaseLogDerivative_wPower, inverseFourierPhaseLogDerivative]
  have h (z w v : B) : z * -(w * v) = -(z * w) * v := by ring
  rw [h, ← Polynomial.C_mul, HahnSeries.single_mul_single, one_mul]
  norm_num [HahnSeries.single_zero_one, sub_eq_add_neg, add_comm, Algebra.smul_def]
  exact (neg_one_mul (inverseFourierPhaseEuler ρ f)).symm

/-- Weyl action on a finite-log Laurent amplitude after removing `w^ρ`. -/
def phaseWeylAction (ρ : K) : WeylAlgebra K →ₐ[K] Module.End K B :=
  WeylAlgebra.lift K phaseCoordinateEnd (phaseDerivativeEnd ρ) (phaseEnd_commutation ρ)

private theorem phaseCoordinateEnd_pow (n : ℕ) (f : B) :
    (phaseCoordinateEnd ^ n) f = wPower (-(n : ℤ)) * f := by
  induction n with
  | zero => simp [HahnSeries.single_zero_one, Algebra.smul_def]
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih]
    change wPower (-1) * (wPower (-(n : ℤ)) * f) = wPower (-(n.succ : ℤ)) * f
    rw [← mul_assoc, ← Polynomial.C_mul, HahnSeries.single_mul_single, one_mul,
      show (-1 : ℤ) + -(n : ℤ) = -(n.succ : ℤ) by omega]

private theorem phaseCoordinateEnd_neg_pow (n : ℕ) (f : B) :
    ((-phaseCoordinateEnd) ^ n) f = (-1 : K) ^ n • (wPower (-(n : ℤ)) * f) := by
  induction n with
  | zero => simp [HahnSeries.single_zero_one, Algebra.smul_def]
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, LinearMap.neg_apply, ih]
    change -(wPower (-1) * ((-1 : K) ^ n • (wPower (-(n : ℤ)) * f))) = _
    have hMon : wPower (-1) * wPower (-(n : ℤ)) = (wPower (-(n.succ : ℤ)) : B) := by
      rw [← Polynomial.C_mul, HahnSeries.single_mul_single, one_mul,
        show (-1 : ℤ) + -(n : ℤ) = -(n.succ : ℤ) by omega]
    rw [Algebra.smul_def, Algebra.smul_def, pow_succ (-1 : K), mul_neg_one, map_neg, ← hMon]
    ring

theorem aeval_support {A : Type*} [Ring A] [Algebra K A] (T : A) (p : K[X]) :
    Polynomial.aeval T p = ∑ l ∈ p.support, algebraMap K A (p.coeff l) * T ^ l := by
  conv_lhs => rw [← p.sum_C_mul_X_pow_eq]
  simp only [Polynomial.sum, map_sum, map_mul, map_pow, aeval_C, aeval_X]

/-- The literal Weyl action of inverse Fourier on a translated tuple agrees
with the finite log-Laurent action used by the Frobenius recurrence. -/
theorem phaseWeylAction_inverseFourier_scalarTuple (r : ℕ) (p : Fin (r + 1) → K[X]) (ρ : K) (f : B) :
    phaseWeylAction ρ ((fourier K).symm (WeylAlgebra.scalarTuple r p)) f =
      inverseFourierPhaseLogAction r p ρ f := by
  simp only [WeylAlgebra.scalarTuple, aeval_support, map_sum, map_mul, map_pow, AlgEquiv.commutes,
    fourier_symm_z, fourier_symm_derivative, map_neg, AlgHom.commutes, phaseWeylAction, lift_z, lift_partial,
    LinearMap.sum_apply, inverseFourierPhaseLogAction, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro l _
  simp only [Module.End.mul_apply, phaseEnd_algebraMap_apply]
  rw [phaseCoordinateEnd_neg_pow, Module.End.pow_apply]
  change (p j).coeff l • (inverseFourierPhaseLogDerivative ρ)^[l]
    ((-1 : K) ^ j.val • (wPower (-(j.val : ℤ)) * f)) = _
  have hLinear (c : K) (g : B) : (inverseFourierPhaseLogDerivative ρ)^[l] (c • g) =
      c • (inverseFourierPhaseLogDerivative ρ)^[l] g := by
    simpa only [Module.End.pow_apply] using (map_smul (phaseDerivativeEnd ρ ^ l) c g)
  have hComm (c : K) (g : B) : wPower (-(j.val : ℤ)) * (c • g) = c • (wPower (-(j.val : ℤ)) * g) := by
    simp only [Algebra.smul_def]
    ring
  rw [hLinear, hComm, hLinear]
  simp only [Algebra.smul_def, map_mul]
  ring

/-- Normal-ordered scalar action on a Laurent-log amplitude after factoring
out both its reciprocal power and its exponential slope. -/
theorem phaseWeylAction_shifted_scalarTuple (r : ℕ) (p : Fin (r + 1) → K[X])
    (ρ slope : K) (f : B) :
    phaseWeylAction ρ (shiftDerivative K slope (WeylAlgebra.scalarTuple r p)) f =
      ∑ j : Fin (r + 1), ∑ l ∈ (p j).support, (p j).coeff l • (wPower (-(l : ℤ)) *
        (fun g => inverseFourierPhaseLogDerivative ρ g + slope • g)^[j.val] f) := by
  simp only [WeylAlgebra.scalarTuple, aeval_support, map_sum, map_mul, map_pow, AlgHom.commutes,
    shiftDerivative_z, shiftDerivative_derivative, map_add, phaseWeylAction, lift_z, lift_partial,
    LinearMap.sum_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro l _
  simp only [Module.End.mul_apply, phaseEnd_algebraMap_apply, phaseCoordinateEnd_pow]
  rw [Module.End.pow_apply]
  have hD : ((phaseDerivativeEnd ρ + algebraMap K (Module.End K B) slope : Module.End K B) : B → B) =
      fun g => inverseFourierPhaseLogDerivative ρ g + slope • g := by
    funext g
    rw [LinearMap.add_apply, phaseEnd_algebraMap_apply]
    rfl
  rw [hD]

end EValuesFactorization
