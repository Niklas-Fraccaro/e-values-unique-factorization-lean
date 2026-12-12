import EValuesFactorization.EtaleMonogenicLift
import EValuesFactorization.EtalePrimitiveElement
import EValuesFactorization.NoetherianSmoothFlat
import Mathlib.RingTheory.LocalRing.Module

/-! Finite étale algebras and their lifts over local rings with infinite residue field. -/

namespace EValuesFactorization

noncomputable section

open Polynomial
open scoped TensorProduct

set_option maxHeartbeats 1300000 in
/-- Lifting a power basis from the residue field gives a monogenic model
of a finite étale algebra over a local ring. -/
theorem finiteEtale_exists_monic_adjoinRoot_local
    {R C : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [Infinite (IsLocalRing.ResidueField R)] [CommRing C] [Algebra R C]
    [Module.Finite R C] [Algebra.Etale R C] :
    ∃ P : R[X], P.Monic ∧ IsUnit (aeval (AdjoinRoot.root P) P.derivative) ∧
      Nonempty (AdjoinRoot P ≃ₐ[R] C) := by
  classical
  let k := IsLocalRing.ResidueField R
  let C₀ := k ⊗[R] C
  letI : Algebra.Etale k C₀ := inferInstance
  obtain ⟨p, hp, hSep, ⟨e⟩⟩ := finiteEtale_exists_separable_adjoinRoot (k := k) (D := C₀)
  letI : Module.Flat R C := etale_flat_of_isNoetherianRing
  let s : C →ₐ[R] C₀ := Algebra.TensorProduct.includeRight
  obtain ⟨v, hv⟩ := TensorProduct.mk_surjective R C k Ideal.Quotient.mk_surjective (e (AdjoinRoot.root p))
  have hv' : s v = e (AdjoinRoot.root p) := hv
  let base := AdjoinRoot.powerBasis' hp
  let b₀ : Basis (Fin p.natDegree) k C₀ := base.basis.map e.toLinearEquiv
  have hPower (i : Fin p.natDegree) : (1 : k) ⊗ₜ[R] (v ^ i.val) = b₀ i := by
    change s (v ^ i.val) = e (base.basis i)
    rw [map_pow, hv', base.basis_eq_pow]
    exact (map_pow e.toAlgHom (AdjoinRoot.root p) i.val).symm
  let b : Basis (Fin p.natDegree) R C := Basis.mk
    (Module.IsLocalRing.linearIndependent_of_flat (fun i : Fin p.natDegree => v ^ i.val) (by
      convert b₀.linearIndependent using 1
      funext i
      exact hPower i))
    (IsLocalRing.span_eq_top_of_tmul_eq_basis (fun i : Fin p.natDegree => v ^ i.val) b₀ hPower).ge
  let pb : PowerBasis R C := ⟨v, p.natDegree, b, fun i => Basis.mk_apply _ _ i⟩
  let P := pb.minpolyGen
  have hP : P.Monic := pb.minpolyGen_monic
  have hRoot : aeval v P = 0 := pb.aeval_minpolyGen
  have hP₀ : aeval (e (AdjoinRoot.root p)) (P.map (algebraMap R k)) = 0 := by
    rw [aeval_map_algebraMap, ← hv', aeval_algHom_apply, hRoot, map_zero]
  have hDiv : p ∣ P.map (algebraMap R k) := by
    apply AdjoinRoot.mk_eq_zero.mp
    rw [← AdjoinRoot.aeval_eq]
    apply e.injective
    rw [← aeval_algHom_apply, map_zero]
    exact hP₀
  have hMap : P.map (algebraMap R k) = p := by
    apply eq_of_monic_of_dvd_of_natDegree_le hp (hP.map _) hDiv
    rw [hP.natDegree_map, pb.natDegree_minpolyGen]
  have hDerivative : IsUnit (aeval (AdjoinRoot.root P) P.derivative) := by
    apply isUnit_adjoinRoot_derivative_of_quotient (IsLocalRing.maximalIdeal R) le_rfl P hP
    change IsUnit (aeval (AdjoinRoot.root (P.map (algebraMap R k))) (P.map (algebraMap R k)).derivative)
    exact hMap.symm ▸ isUnit_adjoinRoot_derivative_of_separable p hSep
  have hRoot' : aeval (AdjoinRoot.root P) (minpoly R pb.gen) = 0 := by
    rw [← pb.minpolyGen_eq, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  exact ⟨P, hP, hDerivative, ⟨AdjoinRoot.equiv' P pb hRoot' pb.aeval_minpolyGen⟩⟩

/-- A finite étale algebra over a local quotient with infinite residue
field lifts to a finite étale algebra over the base local ring. -/
theorem exists_finiteEtale_lift_over_local_quotient
    {R C₀ : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (I : Ideal R) (hI : I ≤ IsLocalRing.maximalIdeal R) [IsLocalRing (R ⧸ I)]
    [Infinite (IsLocalRing.ResidueField (R ⧸ I))]
    [CommRing C₀] [Algebra R C₀] [Algebra (R ⧸ I) C₀] [IsScalarTower R (R ⧸ I) C₀]
    [Module.Finite (R ⧸ I) C₀] [Algebra.Etale (R ⧸ I) C₀] :
    ∃ (C : Type) (_ : CommRing C) (_ : Algebra R C), Module.Finite R C ∧ Algebra.Etale R C ∧
      Nonempty ((C ⧸ I.map (algebraMap R C)) ≃ₐ[R] C₀) := by
  obtain ⟨g, hg, hDerivative, ⟨e⟩⟩ := finiteEtale_exists_monic_adjoinRoot_local (R := R ⧸ I) (C := C₀)
  obtain ⟨P, hP, hMap, hEtale⟩ := exists_etale_adjoinRoot_lift_of_unit_derivative I hI g hg hDerivative
  let C := AdjoinRoot P
  have hEquiv : Nonempty ((C ⧸ I.map (algebraMap R C)) ≃ₐ[R] AdjoinRoot (P.map (Ideal.Quotient.mk I))) :=
    ⟨AdjoinRoot.quotEquivQuotMap P I⟩
  rw [hMap] at hEquiv
  obtain ⟨e₀⟩ := hEquiv
  exact ⟨C, inferInstance, inferInstance, hP.finite_quotient, hEtale, ⟨e₀.trans (e.restrictScalars R)⟩⟩

end

end EValuesFactorization
