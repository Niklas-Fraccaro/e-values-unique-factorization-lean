import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.GroupTheory.Index

/-! The residue extension and the order of inertia in a finite Galois extension. -/

namespace EValuesFactorization

open Polynomial
open scoped Pointwise

noncomputable section

set_option maxHeartbeats 850000 in
/-- In the finite invariant-ring situation the extension of prime quotients
is normal whenever both quotients are fields. -/
theorem normal_primeQuotient_of_finiteInvariant
    {A B G : Type} [CommRing A] [CommRing B] [Algebra A B]
    [Group G] [Finite G] [MulSemiringAction G B] [SMulCommClass G A B] [Algebra.IsInvariant A B G]
    (p : Ideal A) (q : Ideal B) [q.LiesOver p] [p.IsMaximal] [q.IsMaximal] :
    letI : Field (A ⧸ p) := Ideal.Quotient.field p
    letI : Field (B ⧸ q) := Ideal.Quotient.field q
    Normal (A ⧸ p) (B ⧸ q) := by
  classical
  letI : Field (A ⧸ p) := Ideal.Quotient.field p
  letI : Field (B ⧸ q) := Ideal.Quotient.field q
  letI : Fintype G := Fintype.ofFinite G
  apply normal_iff.mpr
  intro x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨f, hf, _, hMonic⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    (Algebra.IsInvariant.charpoly_mem_lifts A B G b) (MulSemiringAction.monic_charpoly G b)
  let f₀ := f.map (Ideal.Quotient.mk p)
  have hC : (algebraMap (A ⧸ p) (B ⧸ q)).comp (Ideal.Quotient.mk p) =
      (Ideal.Quotient.mk q).comp (algebraMap A B) := rfl
  have hf₀ : f₀.map (algebraMap (A ⧸ p) (B ⧸ q)) =
      (MulSemiringAction.charpoly G b).map (Ideal.Quotient.mk q) := by
    unfold f₀
    rw [map_map, hC, ← map_map, hf]
  have hEval : aeval (Ideal.Quotient.mk q b) f₀ = 0 := by
    rw [← eval_map_algebraMap, hf₀, eval_map, eval₂_hom, MulSemiringAction.eval_charpoly, map_zero]
  have hSplits : f₀.Splits (algebraMap (A ⧸ p) (B ⧸ q)) := by
    apply (splits_id_iff_splits _).mp
    rw [hf₀, MulSemiringAction.charpoly_eq, Polynomial.map_prod]
    apply splits_prod
    intro g _
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    exact splits_X_sub_C _
  exact ⟨⟨f₀, hMonic.map _, hEval⟩,
    splits_of_splits_of_dvd _ (hMonic.map _).ne_zero hSplits (minpoly.dvd _ _ hEval)⟩

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 110000 in
/-- The kernel of the residue action has order equal to the ramification index
in a finite Galois extension of fraction fields with residue characteristic zero. -/
theorem card_primeInertia_eq_ramificationIdx
    {A B K L : Type} [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B]
    [Algebra A B] [Module.Finite A B] [Field K] [Field L]
    [Algebra A K] [IsFractionRing A K] [Algebra B L] [IsFractionRing B L]
    [Algebra K L] [Algebra A L] [IsScalarTower A B L] [IsScalarTower A K L]
    [FiniteDimensional K L] [IsGalois K L] [IsIntegralClosure B A L]
    (p : Ideal A) [p.IsMaximal] (hp : p ≠ ⊥) [CharZero (A ⧸ p)]
    (Q : Ideal B) [Q.IsPrime] [Q.LiesOver p] :
    Nat.card (Ideal.Quotient.stabilizerHom Q p (B ≃ₐ[A] B)).ker =
      Ideal.ramificationIdx (algebraMap A B) p Q := by
  classical
  let G := B ≃ₐ[A] B
  let s := Ideal.Quotient.stabilizerHom Q p G
  letI : Algebra.IsInvariant A B G := Algebra.isInvariant_of_isGalois' A K L B
  letI : Fintype (L ≃ₐ[K] L) := AlgEquiv.fintype K L
  letI : Finite G := Finite.of_equiv _ (galRestrict A K L B).toEquiv
  have hCardG : Nat.card G = Module.finrank K L := by
    rw [← Nat.card_congr (galRestrict A K L B).toEquiv, Nat.card_eq_fintype_card,
      IsGalois.card_aut_eq_finrank]
  let q₀ := Ideal.primesOver.mk p Q
  letI : MulAction.IsPretransitive G (Ideal.primesOver p B) := Ideal.isPretransitive_of_isGalois p K L
  letI : Finite (Ideal.primesOver p B) := Finite.of_surjective (fun σ : G => σ • q₀)
    (MulAction.exists_smul_eq G q₀)
  letI : Nonempty (Ideal.primesOver p B) := ⟨q₀⟩
  have hPos : 0 < (Ideal.primesOver p B).ncard := by
    rw [← Set.Nat.card_coe_set_eq]
    exact Nat.card_pos
  have hStab : MulAction.stabilizer G q₀ = MulAction.stabilizer G Q := by
    ext σ
    change (σ • q₀ = q₀) ↔ (σ • Q = Q)
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  have hSize := Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup G q₀)
  rw [Nat.card_prod, MulAction.orbit_eq_univ, Set.Nat.card_coe_set_eq, Set.ncard_univ,
    Set.Nat.card_coe_set_eq, hStab, hCardG] at hSize
  have hFund := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn hp B K L
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx p Q K L, Ideal.inertiaDegIn_eq_inertiaDeg p Q K L] at hFund
  have hD : Nat.card (MulAction.stabilizer G Q) =
      Ideal.ramificationIdx (algebraMap A B) p Q * Ideal.inertiaDeg p Q :=
    Nat.eq_of_mul_eq_mul_left hPos (hSize.trans hFund.symm)
  letI : Q.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal Q p
  letI : Field (A ⧸ p) := Ideal.Quotient.field p
  letI : Field (B ⧸ Q) := Ideal.Quotient.field Q
  letI : Normal (A ⧸ p) (B ⧸ Q) := normal_primeQuotient_of_finiteInvariant (G := G) p Q
  letI : IsGalois (A ⧸ p) (B ⧸ Q) := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  letI := AlgEquiv.fintype (A ⧸ p) (B ⧸ Q)
  have hResidue : Nat.card ((B ⧸ Q) ≃ₐ[A ⧸ p] (B ⧸ Q)) = Ideal.inertiaDeg p Q := by
    rw [Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, Ideal.inertiaDeg_algebraMap]
  have hSurj : Function.Surjective s := Ideal.Quotient.stabilizerHom_surjective G p Q
  have hk := s.ker.index_mul_card
  rw [Subgroup.index_ker, s.range_eq_top_of_surjective hSurj, Subgroup.card_top, hResidue, hD, mul_comm] at hk
  exact Nat.eq_of_mul_eq_mul_right (Ideal.inertiaDeg_pos p Q) hk

end

end EValuesFactorization
