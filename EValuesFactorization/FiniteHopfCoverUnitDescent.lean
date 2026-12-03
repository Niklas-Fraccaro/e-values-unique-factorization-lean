import DomainUnitCharacters
import EValuesFactorization.CharacterHopfAlgebra
import EValuesFactorization.FiniteCoverKernelCentral
import EValuesFactorization.FiniteHopfCoverInputs
import Mathlib.GroupTheory.OrderOfElement
import WideE.AffineGroupQuotient
import WideE.HopfKernelTorsor

/-! The finite kernel kills a positive power of each unit character. -/

namespace EValuesFactorization

noncomputable section

open Function StrictEUnit WideE
open scoped TensorProduct

universe u

variable {k A B : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]
  [CommRing B] [HopfAlgebra k B] [IsDomain B]

set_option maxHeartbeats 1000000 in
/-- If the lower group has only scalar units, every connected finite
dominant Hopf cover has only scalar units. A positive power of a normalized
unit is invariant under the finite identity fiber and descends as a unit. -/
theorem constantUnits_of_finiteHopfCover
    (j : A →ₐc[k] B) (hj : Injective j) (hFin : (j : A →ₐ[k] B).toRingHom.Finite)
    (hUnits : ∀ u : Aˣ, ∃ a : k, algebraMap k A a = (u : A)) :
    ∀ u : Bˣ, ∃ a : k, algebraMap k B a = (u : B) := by
  intro u
  let V := B ⧸ hopfKernelIdeal j
  letI : HopfAlgebra k V := (hopfKernelIdeal_isHopf j).quotientHopf
  let π := (hopfKernelIdeal_isHopf j).quotientBialgHom
  letI : Module.Finite k V := coverKernel_finite_of_finite j hFin
  let G := normalizedGrouplikeUnits (k := k) (H := V)
  have hLinear : LinearIndependent k (fun v : G => ((v.val : Vˣ) : V)) :=
    linearIndependent_of_distinct_grouplikes _
      (fun _ _ h => Subtype.ext (Units.ext h))
      (fun v => ((mem_normalizedGrouplikeUnits v.val).mp v.property).1)
      (fun v => ((mem_normalizedGrouplikeUnits v.val).mp v.property).2)
  letI : Finite G := hLinear.finite_of_isNoetherian
  letI : Fintype G := Fintype.ofFinite G
  let m := Fintype.card G
  have hm : 0 < m := Fintype.card_pos
  let w := normalizedRegularUnit (k := k) u
  have hΔ : Coalgebra.comul (R := k) (w : B) = (w : B) ⊗ₜ[k] (w : B) :=
    normalized_unit_grouplike_of_domain u
  have hε : Coalgebra.counit (R := k) (w : B) = 1 :=
    congrArg Units.val (normalizedRegularUnit_counit (k := k) u)
  let v : Vˣ := Units.map (π : B →ₐ[k] V).toMonoidHom w
  have hv : v ∈ G := by
    apply (mem_normalizedGrouplikeUnits (k := k) v).mpr
    change Coalgebra.comul (R := k) (π (w : B)) = π (w : B) ⊗ₜ[k] π (w : B) ∧
      Coalgebra.counit (R := k) (π (w : B)) = 1
    refine ⟨?_, (CoalgHomClass.counit_comp_apply π _).trans hε⟩
    simpa only [hΔ, TensorProduct.map_tmul] using
      (CoalgHomClass.map_comp_comul_apply (R := k) π (w : B)).symm
  have hvPow : (π (w : B)) ^ m = 1 := by
    have h : (⟨v, hv⟩ : G) ^ m = 1 := pow_card_eq_one
    exact congrArg (fun y : G => (y.val : V)) h
  letI : Algebra A B := (j : A →ₐ[k] B).toRingHom.toAlgebra
  letI : IsScalarTower k A B := IsScalarTower.of_algHom (j : A →ₐ[k] B)
  have hCover := finiteHopfCover_finiteType_and_faithfullyFlat j hj hFin
  letI : Algebra.FiniteType k B := hCover.1
  let T := regularKernelTorsor j hCover.2
  have hW : T.coaction (w : B) = (w : B) ⊗ₜ[k] π (w : B) := by
    change (Algebra.TensorProduct.map (AlgHom.id k B) (π : B →ₐ[k] V))
      (Coalgebra.comul (R := k) (w : B)) = _
    rw [hΔ, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    rfl
  let p : Bˣ := w ^ m
  let L : B →ₐ[k] B ⊗[k] V := Algebra.TensorProduct.includeLeft
  have hFix : T.coaction (p : B) = L (p : B) := by
    change T.coaction ((w : B) ^ m) = ((w : B) ^ m) ⊗ₜ[k] (1 : V)
    rw [map_pow, hW, Algebra.TensorProduct.tmul_pow (R := k) (w : B) (π (w : B)) m, hvPow]
  have hFix' : T.coaction (↑p⁻¹ : B) = L (↑p⁻¹ : B) := by
    have h : Units.map T.coaction.toMonoidHom p = Units.map L.toMonoidHom p := Units.ext hFix
    exact congrArg (fun z : (B ⊗[k] V)ˣ => (↑z⁻¹ : B ⊗[k] V)) h
  obtain ⟨x, hx⟩ := T.exists_baseScalar_of_invariant (p : B) hFix
  obtain ⟨y, hy⟩ := T.exists_baseScalar_of_invariant (↑p⁻¹ : B) hFix'
  have hxy : x * y = 1 := by
    apply hj
    change algebraMap A B (x * y) = algebraMap A B 1
    rw [map_mul, hx, hy, Units.mul_inv, map_one]
  let xUnit : Aˣ := ⟨x, y, hxy, (mul_comm y x).trans hxy⟩
  obtain ⟨a, ha⟩ := hUnits xUnit
  have ha' : algebraMap k B a = (w : B) ^ m := by
    rw [IsScalarTower.algebraMap_apply k A B, ha]
    exact hx
  have hInt : IsIntegral k (w : B) := IsIntegral.of_pow hm (ha' ▸ isIntegral_algebraMap)
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one k (w : B)
    (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hInt))
  have hU : scalarUnit (counitUnit (k := k) u) * w = u := by
    let s := Units.map (algebraMap k B).toMonoidHom
    let a := counitUnit (k := k) u
    change s a * (s a⁻¹ * u) = u
    rw [← mul_assoc, ← s.map_mul, mul_inv_cancel, s.map_one, one_mul]
  exact ⟨(counitUnit (k := k) u : k) * c, by
    rw [map_mul, hc]
    exact congrArg Units.val hU⟩

end

end EValuesFactorization
