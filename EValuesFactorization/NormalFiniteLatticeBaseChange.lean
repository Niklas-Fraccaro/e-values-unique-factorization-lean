import EValuesFactorization.FiniteLatticeAlgebraExtension
import EValuesFactorization.NormalTraceBasis
import EValuesFactorization.Localization
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.RingHom.Finite

/-! Normality over a finite power enlargement of a lattice. -/

namespace EValuesFactorization

noncomputable section

open scoped TensorProduct nonZeroDivisors BigOperators

set_option maxHeartbeats 2300000 in
set_option synthInstance.maxHeartbeats 160000 in
/-- A domain obtained by tensoring a normal algebra with a finite enlargement of a
lattice algebra is normal. The inverse coset monomials divided by the index form the trace-dual basis. -/
theorem isIntegrallyClosed_finite_lattice_baseChange
    {k G B : Type} [Field k] [CharZero k] [AddCommGroup G] (H : AddSubgroup G) [Finite (G ⧸ H)]
    [CommRing B] [IsDomain B] [IsIntegrallyClosed B] [Algebra k B]
    [Algebra (AddMonoidAlgebra k H) B] [IsScalarTower k (AddMonoidAlgebra k H) B] :
    letI : Algebra (AddMonoidAlgebra k H) (AddMonoidAlgebra k G) :=
      (AddMonoidAlgebra.mapDomainAlgHom k k H.subtype).toRingHom.toAlgebra
    ∀ [IsDomain (B ⊗[AddMonoidAlgebra k H] AddMonoidAlgebra k G)],
      IsIntegrallyClosed (B ⊗[AddMonoidAlgebra k H] AddMonoidAlgebra k G) := by
  classical
  let R := AddMonoidAlgebra k H
  let U := AddMonoidAlgebra k G
  letI : Algebra R U := (AddMonoidAlgebra.mapDomainAlgHom k k H.subtype).toRingHom.toAlgebra
  let X := B ⊗[R] U
  intro _
  let Q := G ⧸ H
  letI : Fintype Q := Fintype.ofFinite Q
  let b₀ : Basis Q R U := addMonoidAlgebraCosetBasis (k := k) H
  let bX : Basis Q B X := b₀.baseChange B
  letI : Module.Free B X := Module.Free.of_basis bX
  letI : Module.Finite B X := Module.Finite.of_basis bX
  letI : Algebra.IsIntegral B X := Algebra.IsIntegral.of_finite B X
  let K := FractionRing B
  let M := scalarDenominators (algebraMap B X)
  let Y := Localization M
  letI : Algebra K Y := (scalarFieldMap (algebraMap B X)).toAlgebra
  letI : IsScalarTower B K Y := IsScalarTower.of_algebraMap_eq fun a =>
    (scalarFieldMap_algebraMap (algebraMap B X) a).symm
  letI : IsLocalization (Algebra.algebraMapSubmonoid X B⁰) Y := inferInstanceAs (IsLocalization M Y)
  have hM : M ≤ X⁰ := by
    rintro _ ⟨a, ha, rfl⟩
    exact mem_nonZeroDivisors_iff_ne_zero.mpr
      ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective B X)).mpr (nonZeroDivisors.ne_zero ha))
  letI : IsDomain Y := IsLocalization.isDomain_of_le_nonZeroDivisors X hM
  letI : Module.Finite K Y := Module.Finite_of_isLocalization B X K Y B⁰
  letI : Algebra.IsIntegral K Y := Algebra.IsIntegral.of_finite K Y
  letI : Field Y := (isField_of_isIntegral_of_isField' (R := K) (S := Y) (Field.toIsField K)).toField
  letI : IsFractionRing X Y := IsLocalization.of_le M X⁰ hM fun x hx =>
    isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsLocalization.injective Y hM)).mpr (nonZeroDivisors.ne_zero hx))
  let b : Basis Q K Y := bX.localizationLocalization K B⁰ Y
  let ρ : U →ₐ[R] X := Algebra.TensorProduct.includeRight
  let monomial (g : G) : U := AddMonoidAlgebra.single g 1
  let f : U →+* Y := (algebraMap X Y).comp ρ.toRingHom
  let m (g : G) : Y := f (monomial g)
  have m_add (g l : G) : m (g + l) = m g * m l := by
    change f (AddMonoidAlgebra.single (g + l) 1) = f (AddMonoidAlgebra.single g 1) * f (AddMonoidAlgebra.single l 1)
    rw [← map_mul, AddMonoidAlgebra.single_mul_single, mul_one]
  have m_zero : m 0 = 1 := map_one f
  have hb (q : Q) : b q = m q.out := by
    rw [show b q = algebraMap X Y (bX q) from Basis.localizationLocalization_apply K B⁰ Y bX q]
    rw [show bX q = 1 ⊗ₜ[R] b₀ q from Basis.baseChange_apply B b₀ q]
    rw [show b₀ q = monomial q.out from addMonoidAlgebraCosetBasis_apply H q]
    rfl
  have m_subgroup (a : H) : m a = algebraMap K Y (algebraMap B K (algebraMap R B (AddMonoidAlgebra.single a 1))) := by
    have ha : algebraMap R U (AddMonoidAlgebra.single a 1) = monomial a := by
      change Finsupp.mapDomain H.subtype (Finsupp.single a 1) = Finsupp.single (a : G) 1
      rw [Finsupp.mapDomain_single]
      rfl
    change algebraMap X Y (ρ (monomial a)) = _
    rw [← ha, ρ.commutes, ← IsScalarTower.algebraMap_apply B K Y, IsScalarTower.algebraMap_apply B X Y,
      ← IsScalarTower.algebraMap_apply R B X]
  let π := QuotientAddGroup.mk' H
  have hrepr (g : G) (l : Q) (hne : π g ≠ l) : b.repr (m g) l = 0 := by
    let q := π g
    have hq : π q.out = q := Quotient.out_eq q
    have hmem : g - q.out ∈ H := (QuotientAddGroup.eq_zero_iff _).mp (by
      change π (g - q.out) = 0
      rw [map_sub, hq, sub_self])
    let a : H := ⟨g - q.out, hmem⟩
    have hg : m g = m a * m q.out := by
      rw [← m_add]
      exact congrArg m (sub_add_cancel _ _).symm
    rw [hg, ← hb, m_subgroup, ← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul, Basis.repr_self_apply,
      if_neg hne, mul_zero]
  have hcard : IsUnit (Fintype.card Q : B) := by
    have h : IsUnit (Fintype.card Q : k) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    simpa only [map_natCast] using h.map (algebraMap k B)
  let r : B := ((hcard.unit)⁻¹ : Bˣ)
  let v (q : Q) : X := ρ (monomial q.out)
  let w (q : Q) : X := algebraMap B X r * ρ (monomial (-q.out))
  refine isIntegrallyClosed_of_integral_traceDual (R := B) b v w hb fun i j => ?_
  have hw : algebraMap X Y (w i) * b j = algebraMap K Y (algebraMap B K r) * m (-i.out + j.out) := by
    change algebraMap X Y (algebraMap B X r * ρ (monomial (-i.out))) * b j = _
    rw [map_mul, ← IsScalarTower.algebraMap_apply B X Y, IsScalarTower.algebraMap_apply B K Y, hb,
      mul_assoc, m_add]
    rfl
  rw [hw, ← Algebra.smul_def, map_smul]
  by_cases hij : i = j
  · subst j
    rw [neg_add_cancel, m_zero, if_pos rfl, ← map_one (algebraMap K Y), Algebra.trace_algebraMap_of_basis b,
      nsmul_eq_mul, mul_one, smul_eq_mul, ← map_natCast (algebraMap B K), ← map_mul]
    have hr : r * (Fintype.card Q : B) = 1 := by
      exact (congrArg (fun a : B => r * a) hcard.unit_spec).symm.trans hcard.unit.inv_val
    exact (congrArg (algebraMap B K) hr).trans (map_one _)
  · rw [if_neg hij, Algebra.trace_eq_matrix_trace b, Matrix.trace, Finset.sum_eq_zero, smul_zero]
    intro l _
    rw [Matrix.diag_apply, Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
    change b.repr (m (-i.out + j.out) * b l) l = 0
    rw [hb, ← m_add]
    apply hrepr
    intro h
    have h' : -i + j + l = l := by
      rw [map_add, map_add, map_neg, show π i.out = i from Quotient.out_eq i,
        show π j.out = j from Quotient.out_eq j, show π l.out = l from Quotient.out_eq l] at h
      exact h
    have hz : -i + j = 0 := add_right_cancel (h'.trans (zero_add l).symm)
    exact hij (add_left_cancel ((neg_add_cancel i).trans hz.symm))

end

end EValuesFactorization
