import EValuesFactorization.DifferentialDeckBranches
import EValuesFactorization.PolynomialTensorRight
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.FiniteStability

/-! Polynomial deck branches give the differential chart of the absolute torsor. -/

noncomputable section

open StrictEUnit WideE
open scoped TensorProduct Polynomial

namespace EValuesFactorization

variable {k S H ι : Type*} [Field k] [CommRing S] [CommRing H]
  [Algebra k S] [Algebra k H] [Fintype ι] [DecidableEq ι]

local notation "J" => S ⊗[k] H
local notation "M" => ι → H[X]

/-- Base change of the constant deck coordinate algebra, retaining the
polynomial variable on every branch. -/
def polynomialDeckScalarExtension : (S ⊗[k] M) ≃ₐ[S] (ι → J[X]) :=
  (Algebra.TensorProduct.piRight k S S (fun _ : ι => H[X])).trans
    (AlgEquiv.piCongrRight fun _ : ι => polynomialTensorRightEquiv)

/-- Scalar extension commutes with specialization of the logarithmic
difference at a constant. -/
theorem polynomialDeckScalarExtension_eval (z : S ⊗[k] M) (i : ι) (x : k) :
    (polynomialDeckScalarExtension z i).eval (algebraMap k J x) =
      Algebra.TensorProduct.map (AlgHom.id k S)
        (((Polynomial.aeval (algebraMap k H x) : H[X] →ₐ[H] H).restrictScalars k).comp
          (Pi.evalAlgHom k (fun _ : ι => H[X]) i)) z := by
  let ev : M →ₐ[k] H := ((Polynomial.aeval (algebraMap k H x) : H[X] →ₐ[H] H).restrictScalars k).comp
    (Pi.evalAlgHom k (fun _ : ι => H[X]) i)
  let E : (S ⊗[k] M) ≃ₐ[S] (ι → J[X]) := polynomialDeckScalarExtension
  let e : (S ⊗[k] M) →ₐ[k] J :=
    ((Polynomial.aeval (algebraMap k J x) : J[X] →ₐ[J] J).restrictScalars k).comp
      ((Pi.evalAlgHom k (fun _ : ι => J[X]) i).comp (E.restrictScalars k).toAlgHom)
  change e z = Algebra.TensorProduct.map (AlgHom.id k S) ev z
  suffices hh : e = Algebra.TensorProduct.map (AlgHom.id k S) ev by
    exact AlgHom.congr_fun hh z
  apply Algebra.TensorProduct.ext'
  intro a b
  change (E (a ⊗ₜ[k] b) i).eval (algebraMap k J x) = a ⊗ₜ[k] ev b
  change (polynomialTensorRightEquiv (a ⊗ₜ[k] b i)).eval (algebraMap k J x) = _
  let j : H →ₐ[k] J := Algebra.TensorProduct.includeRight
  rw [polynomialTensorRightEquiv_tmul, Polynomial.eval_mul, Polynomial.eval_C]
  have h : ((b i).map j.toRingHom).eval (algebraMap k J x) = j (ev b) := by
    change ((b i).map j.toRingHom).eval (algebraMap k J x) =
      j.toRingHom ((b i).eval (algebraMap k H x))
    rw [← show j.toRingHom (algebraMap k H x) = algebraMap k J x from j.commutes x,
      Polynomial.eval_map, Polynomial.eval₂_hom]
  rw [show (Algebra.TensorProduct.includeRight : H →ₐ[k] J) = j from rfl, h]
  change (a ⊗ₜ[k] (1 : H)) * ((1 : S) ⊗ₜ[k] ev b) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 110000 in
/-- The differential branch evaluations give an absolute PV torsor whose
constant coordinates are the actual polynomial deck chart. -/
theorem exists_absolutePolynomialDeckTorsor
    {B : Type*} [CommRing B] [Nontrivial S]
    [Algebra k B] [Algebra B S] [IsScalarTower k B S] [Module.FaithfullyFlat B S]
    [Infinite k] [IsDomain J] [Algebra.FiniteType k H]
    (dB : Derivation k B B) (D : Derivation k S S)
    (hD : ∀ a, D (algebraMap B S a) = algebraMap B S (dB a))
    (hC : ∀ a, D a = 0 → ∃ c : k, algebraMap k S c = a)
    (g : ι → k → S →ₐ[k] S) (hg : ∀ i x a, D (g i x a) = g i x (D a))
    (ρ : S →ₐ[k] J) (hρ : ∀ a, tensorDerivation D (ρ a) = ρ (D a))
    (E : (S ⊗[B] S) ≃ₐ[S] (ι → J[X]))
    (hE : ∀ (a b : S) (i : ι) (x : k),
      (E (a ⊗ₜ[B] b) i).eval (algebraMap k J x) = (a ⊗ₜ[k] (1 : H)) * ρ (g i x b)) :
    ∃ m : Function.Bijective (pvConstantMultiplication dB D hD),
      letI := pvConstantHopfAlgebra dB D hD m hC
      ∃ (T : AffineHopfTorsor k B S (pvConstantAlgebra dB D hD))
        (j : M ≃ₐ[k] pvConstantAlgebra dB D hD),
        (∀ s, tensorDerivation D (T.coaction s) = T.coaction (D s)) ∧
        ∀ h : M, E (T.chart ((1 : S) ⊗ₜ[k] j h)) = polynomialDeckScalarExtension ((1 : S) ⊗ₜ[k] h) := by
  letI : Algebra.FiniteType k H[X] := Algebra.FiniteType.trans (S := H) inferInstance inferInstance
  letI : Algebra.FiniteType k M := finiteType_deckCoordinateProduct
  let P : (S ⊗[k] M) ≃ₐ[S] (ι → J[X]) := polynomialDeckScalarExtension
  let e := P.trans E.symm
  have hRel (u : S ⊗[B] S) (i : ι) (x : k) :
      (E (relativeTensorDerivation dB D hD u) i).eval (algebraMap k J x) =
        tensorDerivation D ((E u i).eval (algebraMap k J x)) := by
    induction u using TensorProduct.induction_on with
    | zero => simp only [map_zero, Pi.zero_apply, Polynomial.eval_zero]
    | add a b ha hb => simp only [map_add, Pi.add_apply, Polynomial.eval_add, ha, hb]
    | tmul a b =>
      rw [relativeTensorDerivation_tmul, map_add, Pi.add_apply, Polynomial.eval_add, hE, hE, hE,
        Derivation.leibniz, tensorDerivation_tmul, hρ, hg, smul_eq_mul, smul_eq_mul]
      ring
  have hP (z : S ⊗[k] M) (i : ι) (x : k) :
      (P (tensorDerivation D z) i).eval (algebraMap k J x) =
        tensorDerivation D ((P z i).eval (algebraMap k J x)) := by
    change (polynomialDeckScalarExtension (tensorDerivation D z) i).eval (algebraMap k J x) =
      tensorDerivation D ((polynomialDeckScalarExtension z i).eval (algebraMap k J x))
    rw [polynomialDeckScalarExtension_eval, polynomialDeckScalarExtension_eval]
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a b => simp only [tensorDerivation_tmul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  have hEP (z : S ⊗[k] M) : E (e z) = P z := E.apply_symm_apply _
  have he (z : S ⊗[k] M) : relativeTensorDerivation dB D hD (e z) = e (tensorDerivation D z) := by
    apply E.injective
    funext i
    rw [hEP]
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective (algebraMap k J).injective).mono ?_
    rintro _ ⟨x, rfl⟩
    exact (hRel (e z) i x).trans (by rw [hEP, hP])
  obtain ⟨m, T, hT, hChart⟩ := exists_affineHopfTorsor_of_differentialChart dB D hD e he hC
  refine ⟨m, T, pvConstantChartEquiv dB D hD e he hC, hT, fun h => ?_⟩
  rw [hChart, hEP]

end EValuesFactorization
