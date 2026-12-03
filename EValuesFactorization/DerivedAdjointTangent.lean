import EValuesFactorization.DerivedAdjointHopfImage

/-! The literal derived adjoint coordinate image has the expected Lie
differential. -/

noncomputable section

open LieAlgebra WideE
open scoped BigOperators Matrix TensorProduct

namespace EValuesFactorization

universe u v

variable {k H : Type u} {ι μ : Type v} [Field k] [CommRing H] [HopfAlgebra k H]
  [Fintype ι] [DecidableEq ι]

local notation "𝔤" => hopfInvariantDerivations k H
local notation "𝔰" => derivedSeries k 𝔤 1

set_option maxHeartbeats 1500000 in
/-- Differentiating the conjugation coordinates at the counit gives the
commutator with the original faithful tangent matrix. -/
theorem conjugationCoordinateMatrix_tangent
    (U : (Matrix ι ι H)ˣ)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
    (c : μ → Matrix ι ι k →ₗ[k] k) (v : μ → Matrix ι ι k)
    (x : 𝔤) (i j : μ) :
    hopfLieMatrix (conjugationCoordinateMatrix c v U) x i j =
      c i ⁅hopfLieMatrix U.val x, v j⁆ := by
  let ε := Bialgebra.counitAlgHom k H
  let d : H →ₗ[k] k := ε.toLinearMap.comp x.val.toLinearMap
  have hd (a b : H) : d (a * b) = ε a * d b + d a * ε b := by
    change ε (x.val (a * b)) = ε a * ε (x.val b) + ε (x.val a) * ε b
    rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, mul_comm (ε b)]
  have hConst (a : k) : d (algebraMap k H a) = 0 := by
    change ε (x.val (algebraMap k H a)) = 0
    rw [Derivation.map_algebraMap, map_zero]
  have hMat (X Y : Matrix ι ι H) :
      (X * Y).map d = X.map ε * Y.map d + X.map d * Y.map ε := by
    apply Matrix.ext
    intro a b
    simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum, hd, Finset.sum_add_distrib]
  have hC (a : Matrix ι ι k →ₗ[k] k) (X : Matrix ι ι H) :
      d (matrixCoordinateScalarExtension a X) = a (X.map d) := by
    rw [← matrixCoordinateScalarExtension_base a (X.map d)]
    simp only [matrixCoordinateScalarExtension, map_sum, hd, hConst, zero_mul, add_zero,
      AlgHom.commutes, Matrix.map_apply, Algebra.id.map_eq_id, RingHom.id_apply]
  have hU₀ : U.val.map ε = 1 := Matrix.ext fun a b => (hε a b).trans Matrix.one_apply.symm
  have hV₀ : U.inv.map ε = 1 := by
    have h := congrArg (fun X : Matrix ι ι H => ε.toRingHom.mapMatrix X) U.val_inv
    change ε.toRingHom.mapMatrix (U.val * U.inv) = ε.toRingHom.mapMatrix 1 at h
    rw [map_mul, map_one] at h
    change U.val.map ε * U.inv.map ε = 1 at h
    rwa [hU₀, one_mul] at h
  have hV₁ : U.inv.map d = -(U.val.map d) := by
    have h := hMat U.val U.inv
    rw [U.val_inv, hU₀, hV₀, one_mul, mul_one] at h
    have hZ : (1 : Matrix ι ι H).map d = 0 := by
      apply Matrix.ext
      intro a b
      change d ((1 : Matrix ι ι H) a b) = 0
      by_cases hab : a = b
      · rw [Matrix.one_apply, if_pos hab]
        exact (map_one (algebraMap k H)).symm ▸ hConst 1
      · rw [Matrix.one_apply, if_neg hab, map_zero]
    exact eq_neg_of_add_eq_zero_left (h.symm.trans hZ)
  let Y := (v j).map (algebraMap k H)
  have hY₀ : Y.map ε = v j := Matrix.ext fun a b => ε.commutes (v j a b)
  have hY₁ : Y.map d = 0 := Matrix.ext fun a b => hConst (v j a b)
  have hUY : (U.val * Y).map ε = v j := by
    change ε.toRingHom.mapMatrix (U.val * Y) = _
    rw [map_mul]
    change U.val.map ε * Y.map ε = _
    rw [hU₀, hY₀, one_mul]
  change d (matrixCoordinateScalarExtension (c i) (U.val * Y * U.inv)) = _
  rw [hC, hMat, hMat, hUY, hV₁, hV₀, hY₁, hY₀, mul_zero, zero_add, Matrix.mul_one, mul_neg,
    add_comm, ← sub_eq_add_neg, Ring.lie_def]
  rfl

set_option maxHeartbeats 1200000 in
/-- The tangent of the derived adjoint coordinates is the matrix of the
derived bracket in the original chosen basis. -/
theorem derivedAdjointCoordinateMatrix_tangent
    (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
    (s : Basis μ k 𝔰) (c : μ → Matrix ι ι k →ₗ[k] k)
    (hc : ∀ i (y : 𝔰), c i ((hopfLieMatrixHom U.val hΔ) y.val) = s.coord i y)
    (x : 𝔤) (i j : μ) :
    let M := hopfLieMatrixHom U.val hΔ
    let A := conjugationCoordinateMatrix c (fun j => M (s j).val) U
    hopfLieMatrix A x i j =
      s.coord i (⟨⁅x, (s j).val⁆, (derivedSeries k 𝔤 1).lie_mem (s j).property⟩ : 𝔰) := by
  change hopfLieMatrix (conjugationCoordinateMatrix c (fun j => (hopfLieMatrixHom U.val hΔ) (s j).val) U) x i j = _
  rw [conjugationCoordinateMatrix_tangent U hε]
  change c i ⁅(hopfLieMatrixHom U.val hΔ) x, (hopfLieMatrixHom U.val hΔ) (s j).val⁆ = _
  rw [← LieHom.map_lie]
  exact hc i ⟨⁅x, (s j).val⁆, (derivedSeries k 𝔤 1).lie_mem (s j).property⟩

end EValuesFactorization
