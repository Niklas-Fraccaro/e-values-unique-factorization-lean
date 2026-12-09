import EValuesFactorization.FiniteHopfMatrix
import EValuesFactorization.HopfDerivedWords
import EValuesFactorization.HopfInvariantDifferentialTransport
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Lie.Solvable
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing

/-! The Lie algebra of a solvable affine group is solvable. -/

namespace EValuesFactorization

noncomputable section

open WideE LieAlgebra
open scoped TensorProduct

variable {k H : Type} [Field k] [CommRing H] [HopfAlgebra k H]

private local instance liePointGroup (S : Type) [CommRing S] [Algebra k S] :
    Group (H →ₐ[k] S) := hopfPointGroup

local notation "g" => hopfInvariantDerivations k H
local notation "ε" => Bialgebra.counitAlgHom k H

private def tangentPoint {S : Type} [CommRing S] [Algebra k S]
    (t : S) (ht : t * t = 0) (D : g) : H →ₐ[k] S where
  toFun x := algebraMap k S (ε x) + t * algebraMap k S (ε (D.val x))
  map_one' := by simp
  map_zero' := by simp
  map_add' x y := by simp only [map_add, mul_add, add_add_add_comm]
  map_mul' x y := by
    simp only [D.val.leibniz, Algebra.id.smul_eq_mul, map_mul, map_add]
    linear_combination
      -(algebraMap k S (ε (D.val x)) * algebraMap k S (ε (D.val y))) * ht
  commutes' c := by simp

private theorem tangentPoint_postcompose {S T : Type} [CommRing S] [CommRing T]
    [Algebra k S] [Algebra k T] (f : S →ₐ[k] T) (t : S) (ht : t * t = 0) (D : g) :
    f.comp (tangentPoint t ht D) = tangentPoint (f t) (by rw [← map_mul, ht, map_zero]) D := by
  apply AlgHom.ext
  intro x
  change f (algebraMap k S (ε x) + t * algebraMap k S (ε (D.val x))) = _
  rw [map_add, map_mul, f.commutes, f.commutes]
  rfl

private def squareZeroUnit {R : Type*} [Ring R] (a : R) (ha : a * a = 0) : Rˣ :=
  ⟨1 + a, 1 - a,
    (show (1 + a) * (1 - a) = 1 - a * a by noncomm_ring).trans (by rw [ha, sub_zero]),
    (show (1 - a) * (1 + a) = 1 - a * a by noncomm_ring).trans (by rw [ha, sub_zero])⟩

private theorem squareZeroUnit_commutator {R : Type*} [Ring R] {a b : R}
    (ha : a * a = 0) (hb : b * b = 0) (hab : a * b * a = 0) (hba : b * a * b = 0) :
    (⁅squareZeroUnit a ha, squareZeroUnit b hb⁆ : Rˣ).val = 1 + (a * b - b * a) := by
  rw [commutatorElement_def]
  change (1 + a) * (1 + b) * (1 - a) * (1 - b) = _
  calc
    _ = 1 + (a * b - b * a) - a * a - b * b + (a * a) * b + b * a * b -
          a * b * a - a * (b * b) + (a * b * a) * b := by noncomm_ring
    _ = _ := by rw [ha, hb, hab, hba]; simp

private theorem tangentPoint_commutator [Algebra.FiniteType k H] {S : Type}
    [CommRing S] [Algebra k S] (t u : S) (ht : t * t = 0) (hu : u * u = 0) (D E : g) :
    ⁅tangentPoint t ht D, tangentPoint u hu E⁆ =
      tangentPoint (t * u) (by rw [mul_mul_mul_comm, ht, hu, zero_mul]) ⁅D, E⁆ := by
  classical
  obtain ⟨m, P, hGen⟩ := FiniteHopfMatrix.exists_generating (k := k) (H := H)
  let ρ := hopfPointMatrix (A := S) P.matrix P.comul P.counit
  let M := hopfLieMatrixHom P.matrix.val P.comul
  let lift := (algebraMap k S).mapMatrix (m := Fin m)
  let X := lift (M D)
  let Y := lift (M E)
  have hMatrix (t : S) (ht : t * t = 0) (D : g) :
      (ρ (tangentPoint t ht D)).val = 1 + t • lift (M D) := by
    ext i j
    change algebraMap k S (Coalgebra.counit (R := k) (P.matrix.val i j)) +
      t * algebraMap k S (hopfLieMatrix P.matrix.val D i j) = _
    rw [P.counit]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, apply_ite, map_one,
      map_zero, smul_eq_mul]
    rfl
  let a := t • X
  let b := u • Y
  have hMul (v w : S) (L N : Matrix (Fin m) (Fin m) S) :
      (v • L) * (w • N) = (v * w) • (L * N) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have ha : a * a = 0 := by
    dsimp only [a]
    rw [hMul, ht, zero_smul]
  have hb : b * b = 0 := by
    dsimp only [b]
    rw [hMul, hu, zero_smul]
  have hab : a * b * a = 0 := by
    dsimp only [a, b]
    rw [hMul, hMul, show t * u * t = t * t * u by ring, ht, zero_mul, zero_smul]
  have hba : b * a * b = 0 := by
    dsimp only [a, b]
    rw [hMul, hMul, show u * t * u = u * u * t by ring, hu, zero_mul, zero_smul]
  have hA : ρ (tangentPoint t ht D) = squareZeroUnit a ha := Units.ext (hMatrix t ht D)
  have hB : ρ (tangentPoint u hu E) = squareZeroUnit b hb := Units.ext (hMatrix u hu E)
  have hLie : lift (M ⁅D, E⁆) = X * Y - Y * X := by
    rw [LieHom.map_lie]
    change lift (M D * M E - M E * M D) = _
    rw [map_sub, map_mul, map_mul]
  have hEq :
      (ρ ⁅tangentPoint t ht D, tangentPoint u hu E⁆).val =
        (ρ (tangentPoint (t * u) (by rw [mul_mul_mul_comm, ht, hu, zero_mul]) ⁅D, E⁆)).val := by
    rw [map_commutatorElement, hA, hB, squareZeroUnit_commutator _ _ hab hba, hMatrix, hLie]
    dsimp only [a, b]
    rw [hMul, hMul, mul_comm u t, smul_sub]
  apply AlgHom.ext_of_adjoin_eq_top hGen
  rintro _ ⟨⟨i, j⟩, rfl⟩
  exact congrArg (fun W : Matrix (Fin m) (Fin m) S => W i j) hEq

private def balancedLieBrackets : ℕ → Set g
  | 0 => Set.univ
  | n + 1 => {z | ∃ x ∈ balancedLieBrackets n, ∃ y ∈ balancedLieBrackets n, ⁅x, y⁆ = z}

private theorem span_balancedLieBrackets (n : ℕ) :
    Submodule.span k (balancedLieBrackets (k := k) (H := H) n) =
      (LieAlgebra.derivedSeries k g n).toSubmodule := by
  induction n with
  | zero => rw [balancedLieBrackets, Submodule.span_univ, LieAlgebra.derivedSeries_def,
      LieAlgebra.derivedSeriesOfIdeal_zero]; rfl
  | succ n ih =>
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieSubmodule.lieIdeal_oper_eq_linear_span']
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨x, hx, y, hy, rfl⟩
      apply Submodule.subset_span
      refine ⟨x, ?_, y, ?_, rfl⟩
      · change x ∈ (LieAlgebra.derivedSeries k g n).toSubmodule
        rw [← ih]
        exact Submodule.subset_span hx
      · change y ∈ (LieAlgebra.derivedSeries k g n).toSubmodule
        rw [← ih]
        exact Submodule.subset_span hy
    · apply Submodule.span_le.mpr
      rintro _ ⟨x, hx, y, hy, rfl⟩
      rw [← LieAlgebra.derivedSeries_def] at hx hy
      have hx' : x ∈ Submodule.span k (balancedLieBrackets n) := ih.symm ▸ hx
      have hy' : y ∈ Submodule.span k (balancedLieBrackets n) := ih.symm ▸ hy
      clear hx hy
      induction hx', hy' using Submodule.span_induction₂ with
      | mem_mem x y hx hy => exact Submodule.subset_span ⟨x, hx, y, hy, rfl⟩
      | zero_left => rw [zero_lie]; exact Submodule.zero_mem _
      | zero_right => rw [lie_zero]; exact Submodule.zero_mem _
      | add_left x x' y hx hx' hy h₁ h₂ => exact add_lie x x' y ▸ Submodule.add_mem _ h₁ h₂
      | add_right x y y' hx hy hy' h₁ h₂ => exact lie_add x y y' ▸ Submodule.add_mem _ h₁ h₂
      | smul_left r x y hx hy h => exact smul_lie r x y ▸ Submodule.smul_mem _ r h
      | smul_right r x y hx hy h => exact lie_smul r x y ▸ Submodule.smul_mem _ r h

private theorem tmul_ne_zero_of_field {S T : Type} [CommRing S] [CommRing T]
    [Algebra k S] [Algebra k T] {t : S} {u : T} (ht : t ≠ 0) (hu : u ≠ 0) :
    t ⊗ₜ[k] u ≠ 0 := by
  classical
  let b := Basis.ofVectorSpace k S
  let c := Basis.ofVectorSpace k T
  obtain ⟨i, hi⟩ : ∃ i, b.repr t i ≠ 0 := by
    by_contra! h
    exact ht (b.repr.injective (Finsupp.ext fun i => (h i).trans (map_zero b.repr ▸ rfl)))
  obtain ⟨j, hj⟩ : ∃ j, c.repr u j ≠ 0 := by
    by_contra! h
    exact hu (c.repr.injective (Finsupp.ext fun j => (h j).trans (map_zero c.repr ▸ rfl)))
  intro h
  have he := congrArg ((TensorProduct.lid k k).toLinearMap.comp
    (TensorProduct.map (b.coord i) (c.coord j))) h
  rw [map_zero, LinearMap.comp_apply, TensorProduct.map_tmul, LinearEquiv.coe_coe,
    TensorProduct.lid_tmul, smul_eq_mul] at he
  exact mul_ne_zero hi hj he

private theorem exists_tangentPoint_in_balancedCommutatorPoints [Algebra.FiniteType k H]
    (n : ℕ) {D : g} (hD : D ∈ balancedLieBrackets n) :
    ∃ (S : Type) (ring : CommRing S) (alg : letI := ring; Algebra k S),
      letI := ring
      letI := alg
      ∃ (t : S) (ht : t * t = 0), t ≠ 0 ∧ tangentPoint t ht D ∈ balancedCommutatorPoints n := by
  induction n generalizing D with
  | zero =>
    refine ⟨DualNumber k, inferInstance, inferInstance, DualNumber.eps, DualNumber.eps_mul_eps, ?_, trivial⟩
    intro h
    have he := congrArg TrivSqZeroExt.snd h
    simp at he
  | succ n ih =>
    obtain ⟨D, hD, E, hE, rfl⟩ := hD
    obtain ⟨S, ringS, algS, t, ht, htNe, htMem⟩ := ih hD
    obtain ⟨T, ringT, algT, u, hu, huNe, huMem⟩ := ih hE
    letI := ringS
    letI := ringT
    letI := algS
    letI := algT
    let l : S →ₐ[k] S ⊗[k] T := Algebra.TensorProduct.includeLeft
    let r : T →ₐ[k] S ⊗[k] T := Algebra.TensorProduct.includeRight
    let a := l t
    let b := r u
    have ha : a * a = 0 := by
      change l t * l t = 0
      rw [← map_mul, ht, map_zero]
    have hb : b * b = 0 := by
      change r u * r u = 0
      rw [← map_mul, hu, map_zero]
    refine ⟨S ⊗[k] T, inferInstance, inferInstance, a * b,
      by rw [mul_mul_mul_comm, ha, hb, zero_mul], ?_, ?_⟩
    · change (t ⊗ₜ[k] (1 : T)) * ((1 : S) ⊗ₜ[k] u) ≠ 0
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      exact tmul_ne_zero_of_field htNe huNe
    · refine ⟨tangentPoint a ha D, ?_, tangentPoint b hb E, ?_, tangentPoint_commutator a b ha hb D E⟩
      · exact tangentPoint_postcompose l t ht D ▸ balancedCommutatorPoints_postcompose l htMem
      · exact tangentPoint_postcompose r u hu E ▸ balancedCommutatorPoints_postcompose r huMem

/-- The Lie solvability needed for the marked stage follows from solvability
of the original affine group of rational points. -/
theorem hopfLie_isSolvable_of_pointGroup_isSolvable [IsAlgClosed k] [IsDomain H]
    [Algebra.FiniteType k H] (h : _root_.IsSolvable (H →ₐ[k] k)) :
    LieAlgebra.IsSolvable g := by
  classical
  obtain ⟨n, hn⟩ := exists_balancedCommutatorPoints_eq_one h
  refine (LieAlgebra.isSolvable_iff k g).mpr ⟨n, ?_⟩
  rw [← LieSubmodule.toSubmodule_inj, ← span_balancedLieBrackets]
  apply le_antisymm (Submodule.span_le.mpr ?_) bot_le
  intro D hD
  obtain ⟨S, ring, alg, t, ht, htNe, htMem⟩ := exists_tangentPoint_in_balancedCommutatorPoints n hD
  letI := ring
  letI := alg
  have hp := hn S (tangentPoint t ht D) htMem
  suffices D = 0 from (Submodule.mem_bot k).mpr this
  apply hopfInvariantDerivations_ext
  intro x
  have he := AlgHom.congr_fun hp x
  change algebraMap k S (ε x) + t * algebraMap k S (ε (D.val x)) = algebraMap k S (ε x) at he
  suffices hZero : ε (D.val x) = 0 by simpa using hZero
  have hz : t * algebraMap k S (ε (D.val x)) = 0 := by
    exact add_left_cancel (he.trans (add_zero _).symm)
  by_contra hNe
  have hUnit := (isUnit_iff_ne_zero.mpr hNe).map (algebraMap k S)
  exact htNe (hUnit.mul_right_cancel (hz.trans (zero_mul _).symm))

end

end EValuesFactorization
