import EValuesFactorization.EquivariantRootExponential
import EValuesFactorization.IntegralWeightCocharacter
import EValuesFactorization.RankOneBruhatExchange
import EValuesFactorization.RankOneCartanAction
import WideE.LaurentEtaleFiber

/-! The Weyl word in the affine group simultaneously realizes the exchange and the Cartan action. -/

namespace EValuesFactorization

noncomputable section

open Function LieAlgebra WideE
open scoped Matrix Polynomial TensorProduct

variable {k H L ι η : Type*} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing H] [HopfAlgebra k H] [Fintype ι] [DecidableEq ι] [Fintype η] [DecidableEq η]
  [LieRing L] [LieAlgebra k L]

local notation "g" => hopfInvariantDerivations k H
local notation "G" => (H →ₐ[k] k)

set_option maxHeartbeats 2300000 in
/-- The two polynomial root families and the Laurent coroot give the same
Weyl representative for the rank-one exchange and the action on the Cartan. -/
theorem exists_actualBruhatSimpleRoot
    (b : Basis η k (HopfCotangent k H)) (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
    (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => U.val ij.1 ij.2) = ⊤)
    (F : L →ₗ⁅k⁆ g) (hF : Injective F) (C : LieSubalgebra k L) (α : C →ₗ[k] k)
    (h : C) (e f : L) (ht : IsSl2Triple (h : L) e f)
    (he : ∀ z : C, ⁅(z : L), e⁆ = α z • e)
    (hf : ∀ z : C, ⁅(z : L), f⁆ = (-α z) • f)
    (w : ι → ℤ) (hw : hopfLieMatrix U.val (F h) = Matrix.diagonal (fun i => (w i : k))) :
    letI : Group G := hopfPointGroup
    ∃ (γE γF : H →ₐ[k] k[X]) (γH : H →ₐ[k] LaurentPolynomial k),
      let x (t : k) := (Polynomial.aeval t).comp γE
      let y (t : k) := (Polynomial.aeval t).comp γF
      let n := x 1 * y (-1) * x 1
      (∀ t : k, U.val.map (x t) = IsNilpotent.exp (t • hopfLieMatrix U.val (F e))) ∧
      (∀ t : k, U.val.map (y t) = IsNilpotent.exp (t • hopfLieMatrix U.val (F f))) ∧
      (∀ t : kˣ, U.val.map ((laurentEvalAlg t).comp γH) = integralWeightDiagonal w t) ∧
      (∀ t : kˣ, y (-↑t⁻¹) = x (-↑t) * (laurentEvalAlg t).comp γH * n * x (-↑t)) ∧
      ∀ z : C, hopfAdjointInvariantDerivationsLieEquiv b U hΔ hε hGen n (F z) = F ((z - α z • h : C) : L) := by
  letI : Group G := hopfPointGroup
  let θ := hopfLieVectorInvariantDerivations (k := k) (H := H)
  let T := hopfLieMatrixHom U.val hΔ
  let ρ := T.comp F
  let E := ρ e
  let G₀ := ρ f
  have hI : Injective T := hopfLieMatrixHom_injective U.val hΔ hGen
  have hTr : IsSl2Triple (ρ h) E G₀ := by
    refine ⟨fun hz => ht.h_ne_zero ((hI.comp hF) (hz.trans (LieHom.map_zero ρ).symm)), ?_, ?_, ?_⟩
    · rw [← LieHom.map_lie, ht.lie_e_f]
    · rw [← LieHom.map_lie, ht.lie_h_e_nsmul, two_nsmul, LieHom.map_add, two_nsmul]
    · rw [← LieHom.map_lie, ht.lie_h_f_nsmul, LieHom.map_neg, two_nsmul, LieHom.map_add, two_nsmul]
  have hE : IsNilpotent E := isNilpotent_of_lie_eq_smul_ne_zero (ρ h) E (2 : k) two_ne_zero (hTr.lie_h_e_smul k)
  have hG₀ : IsNilpotent G₀ := isNilpotent_of_lie_eq_smul_ne_zero (ρ h) G₀ (-2 : k)
    (neg_ne_zero.mpr two_ne_zero) (by rw [hTr.lie_lie_smul_f k, neg_smul])
  obtain ⟨γE, hγE⟩ := exists_polynomialExponential_of_nilpotent U hΔ hε hGen (F e) hE
  obtain ⟨γF, hγF⟩ := exists_polynomialExponential_of_nilpotent U hΔ hε hGen (F f) hG₀
  obtain ⟨γH, hγH⟩ := exists_integralWeightCocharacter U hΔ hε hGen (F h) w hw
  let x (t : k) := (Polynomial.aeval t).comp γE
  let y (t : k) := (Polynomial.aeval t).comp γF
  let z (t : kˣ) := (laurentEvalAlg t).comp γH
  let n := x 1 * y (-1) * x 1
  have hZ (t : kˣ) : U.val.map (z t) = integralWeightDiagonal w t := by
    apply Matrix.ext
    intro i j
    change LaurentPolynomial.eval₂ (RingHom.id k) t (γH (U.val i j)) = _
    rw [hγH, integralWeightDiagonal, Matrix.diagonal_apply]
    split_ifs
    · exact LaurentPolynomial.eval₂_T _ _ _
    · exact map_zero _
  let π := hopfPointMatrix (A := k) U hΔ hε
  have hMul (p q : G) : U.val.map (p * q) = U.val.map p * U.val.map q :=
    congrArg Units.val (map_mul π p q)
  have hMatrixN : (π n).val = IsNilpotent.exp E * IsNilpotent.exp (-G₀) * IsNilpotent.exp E := by
    change U.val.map (x 1 * y (-1) * x 1) = _
    simp only [hMul, x, y, hγE, hγF, one_smul, neg_one_smul] <;> rfl
  refine ⟨γE, γF, γH, hγE, hγF, hZ, ?_, ?_⟩
  · intro t
    change y (-↑t⁻¹) = x (-↑t) * z t * n * x (-↑t)
    have hTr' : IsSl2Triple (Matrix.diagonal (fun i => (w i : k))) E G₀ := by
      rw [← hw]
      exact hTr
    have hMatrix : U.val.map (y (-↑t⁻¹)) = U.val.map (x (-↑t) * z t * n * x (-↑t)) := by
      have hN : U.val.map n = _ := hMatrixN
      rw [hMul, hMul, hMul, hZ, hN]
      simpa only [x, y, hγE, hγF] using rankOneBruhatExchange w E G₀ hTr' hE hG₀ t
    apply AlgHom.ext_of_adjoin_eq_top hGen
    rintro _ ⟨⟨i, j⟩, rfl⟩
    exact congrArg (fun M : Matrix ι ι k => M i j) hMatrix
  · intro d
    apply hI
    have hCartE : ⁅ρ d, E⁆ = α d • E := by rw [← LieHom.map_lie, he, LieHom.map_smul]
    have hCartF : ⁅ρ d, G₀⁆ = (-α d) • G₀ := by rw [← LieHom.map_lie, hf, LieHom.map_smul]
    have hAction : (π n).val * ρ d = (ρ d - α d • ρ h) * (π n).val := by
      rw [hMatrixN]
      exact rankOneWeylWord_mul_rootDirection (ρ h) E G₀ (ρ d) hTr hE hG₀ (α d) hCartE hCartF
    change hopfLieMatrix U.val (hopfAdjointInvariantDerivationsLieEquiv b U hΔ hε hGen n (F d)) =
      ρ ((d - α d • h : C) : L)
    rw [hopfAdjointInvariantDerivationsLieEquiv_apply, hopfLieMatrix_invariantDerivations,
      hopfCotangentMatrix_adjoint, ← hopfLieMatrix_invariantDerivations, θ.apply_symm_apply]
    change (π n).val * ρ d * (π n).inv = ρ ((d : L) - α d • (h : L))
    rw [hAction, mul_assoc, Units.val_inv, mul_one, LieHom.map_sub, LieHom.map_smul]

end

end EValuesFactorization
