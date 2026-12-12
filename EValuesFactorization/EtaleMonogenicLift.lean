import EValuesFactorization.EtaleAdjoinRoot
import Mathlib.FieldTheory.Separable
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.RingTheory.Ideal.GoingUp

/-! Lifting finite étale monogenic algebras from a local quotient. -/

namespace EValuesFactorization

noncomputable section

open Polynomial

universe u

/-- For a monic polynomial over a local ring, invertibility of its
derivative in the reduced root algebra implies invertibility upstairs. -/
theorem isUnit_adjoinRoot_derivative_of_quotient
    {R : Type u} [CommRing R] [IsLocalRing R] (I : Ideal R) (hI : I ≤ IsLocalRing.maximalIdeal R)
    (P : R[X]) (hMonic : P.Monic)
    (hDerivative : let g := P.map (Ideal.Quotient.mk I); IsUnit (aeval (AdjoinRoot.root g) g.derivative)) :
    IsUnit (aeval (AdjoinRoot.root P) P.derivative) := by
  classical
  let C := AdjoinRoot P
  let J := I.map (AdjoinRoot.of P)
  let d := AdjoinRoot.mk P P.derivative
  letI : Module.Finite R C := hMonic.finite_quotient
  letI : Algebra.IsIntegral R C := Algebra.IsIntegral.of_finite R C
  let e := AdjoinRoot.quotEquivQuotMap P I
  have hMap : e (Ideal.Quotient.mk J d) = AdjoinRoot.mk (P.map (Ideal.Quotient.mk I)) (P.map (Ideal.Quotient.mk I)).derivative := by
    rw [show d = _ from rfl, AdjoinRoot.quotEquivQuotMap_apply_mk, Polynomial.derivative_map]
    rfl
  have hUnit : IsUnit (Ideal.Quotient.mk J d) := by
    have h : IsUnit (e (Ideal.Quotient.mk J d)) := by
      rw [hMap, ← AdjoinRoot.aeval_eq]
      exact hDerivative
    have h' := h.map e.symm.toMonoidHom
    change IsUnit (e.symm (e (Ideal.Quotient.mk J d))) at h'
    rwa [e.symm_apply_apply] at h'
  rw [AdjoinRoot.aeval_eq]
  change IsUnit d
  by_contra hn
  obtain ⟨m, hm, hdm⟩ := Ideal.exists_le_maximal (Ideal.span {d}) (fun h => hn (Ideal.span_singleton_eq_top.mp h))
  letI : m.IsMaximal := hm
  have hmBase : m.comap (algebraMap R C) = IsLocalRing.maximalIdeal R :=
    IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal m)
  have hJ : J ≤ m := Ideal.map_le_iff_le_comap.mpr (hmBase.symm ▸ hI)
  have hz : Ideal.Quotient.factor hJ (Ideal.Quotient.mk J d) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (hdm (Ideal.mem_span_singleton_self d))
  have h := hUnit.map (Ideal.Quotient.factor hJ)
  rw [hz] at h
  exact not_isUnit_zero h

/-- A Bézout identity for a separable polynomial makes its derivative
invertible in the root algebra. -/
theorem isUnit_adjoinRoot_derivative_of_separable
    {k : Type u} [Field k] (p : k[X]) (hp : p.Separable) :
    IsUnit (aeval (AdjoinRoot.root p) p.derivative) := by
  obtain ⟨f, g, h⟩ := hp
  have h' := congrArg (aeval (AdjoinRoot.root p)) h
  simp only [map_add, map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, mul_zero, zero_add, map_one] at h'
  have hUnit : IsUnit (AdjoinRoot.mk p g * AdjoinRoot.mk p p.derivative) := h'.symm ▸ isUnit_one
  rw [AdjoinRoot.aeval_eq]
  exact isUnit_of_mul_isUnit_right hUnit

/-- A monic polynomial over a local quotient whose derivative is invertible
in its root algebra lifts to a monic polynomial with finite étale root algebra. -/
theorem exists_etale_adjoinRoot_lift_of_unit_derivative
    {R : Type u} [CommRing R] [IsLocalRing R] (I : Ideal R) (hI : I ≤ IsLocalRing.maximalIdeal R)
    (g : (R ⧸ I)[X]) (hg : g.Monic) (hDerivative : IsUnit (aeval (AdjoinRoot.root g) g.derivative)) :
    ∃ P : R[X], P.Monic ∧ P.map (Ideal.Quotient.mk I) = g ∧ Algebra.Etale R (AdjoinRoot P) := by
  have hLifts : g ∈ Polynomial.lifts (Ideal.Quotient.mk I) :=
    (Polynomial.lifts_iff_coeff_lifts g).mpr fun n => Ideal.Quotient.mk_surjective (g.coeff n)
  obtain ⟨P, hP, _, hMonic⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hLifts hg
  refine ⟨P, hMonic, hP, etale_adjoinRoot_of_unit_derivative P
    (isUnit_adjoinRoot_derivative_of_quotient I hI P hMonic ?_)⟩
  exact hP.symm ▸ hDerivative

end

end EValuesFactorization
