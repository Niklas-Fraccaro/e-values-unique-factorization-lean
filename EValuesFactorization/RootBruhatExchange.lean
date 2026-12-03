import EValuesFactorization.IntegralWeightCocharacter
import EValuesFactorization.RankOneBruhatExchange
import EValuesFactorization.RootSubgroupExponential
import WideE.LaurentEtaleFiber

/-! The rank-one Bruhat exchange occurs in the actual affine group. -/

namespace EValuesFactorization

noncomputable section

open Function LieAlgebra WideE
open scoped Matrix Polynomial TensorProduct

variable {k H ι : Type*} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing H] [HopfAlgebra k H] [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 1500000 in
/-- The two root families and the coroot family realize the rank-one
exchange relation in the given affine group. -/
theorem exists_rankOneExchange_of_sl2Triple
    (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
    (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => U.val ij.1 ij.2) = ⊤)
    {h e f : hopfInvariantDerivations k H} (ht : IsSl2Triple h e f) (w : ι → ℤ)
    (hWeights : hopfLieMatrix U.val h = Matrix.diagonal (fun i => (w i : k))) :
    ∃ (γE γF : H →ₐ[k] k[X]) (γH : H →ₐ[k] LaurentPolynomial k),
      letI : Group (H →ₐ[k] k) := hopfPointGroup (k := k) (H := H) (A := k)
      let x (t : k) := (Polynomial.aeval t).comp γE
      let y (t : k) := (Polynomial.aeval t).comp γF
      let n := x 1 * y (-1) * x 1
      ∀ t : kˣ,
        y (-↑t⁻¹) = x (-↑t) * (laurentEvalAlg t).comp γH * n * x (-↑t) := by
  let θ := hopfLieVectorInvariantDerivations (k := k) (H := H)
  let ρ := hopfLieMatrixHom U.val hΔ
  let E := hopfLieMatrix U.val e
  let F := hopfLieMatrix U.val f
  have htM : IsSl2Triple (ρ h) (ρ e) (ρ f) := by
    refine ⟨fun hz => ht.h_ne_zero ((hopfLieMatrixHom_injective U.val hΔ hGen)
      (hz.trans (LieHom.map_zero ρ).symm)), ?_, ?_, ?_⟩
    · rw [← LieHom.map_lie, ht.lie_e_f]
    · rw [← LieHom.map_lie, ht.lie_h_e_nsmul, two_nsmul, LieHom.map_add, two_nsmul]
    · rw [← LieHom.map_lie, ht.lie_h_f_nsmul, LieHom.map_neg, two_nsmul, LieHom.map_add, two_nsmul]
  change IsSl2Triple (hopfLieMatrix U.val h) E F at htM
  rw [hWeights] at htM
  have hEw : ⁅Matrix.diagonal (fun i => (w i : k)), E⁆ = ((2 : ℤ) : k) • E := by
    simpa only [Int.cast_ofNat] using htM.lie_h_e_smul k
  have hFw : ⁅Matrix.diagonal (fun i => (w i : k)), F⁆ = ((-2 : ℤ) : k) • F := by
    simpa only [Int.cast_neg, Int.cast_ofNat, neg_smul] using htM.lie_lie_smul_f k
  let wL : ι → ℤᵒᵈ := OrderDual.toDual ∘ w
  have hsE (i j : ι) (hij : ¬wL i < wL j) : E i j = 0 := by
    by_contra hn
    change ¬w j < w i at hij
    have hw := weightDifference_of_diagonalBracket_entry_ne_zero w E 2 hEw i j hn
    omega
  have hsF (i j : ι) (hij : ¬w i < w j) : F i j = 0 := by
    by_contra hn
    have hw := weightDifference_of_diagonalBracket_entry_ne_zero w F (-2) hFw i j hn
    omega
  have hE : IsNilpotent E := isNilpotent_of_strictBlockTriangular wL E hsE
  have hF : IsNilpotent F := isNilpotent_of_strictBlockTriangular w F hsF
  have heMat : hopfCotangentMatrix U.val (θ.symm e) = E := by
    rw [← hopfLieMatrix_invariantDerivations, θ.apply_symm_apply]
  have hfMat : hopfCotangentMatrix U.val (θ.symm f) = F := by
    rw [← hopfLieMatrix_invariantDerivations, θ.apply_symm_apply]
  obtain ⟨γE, _, _, hEeval⟩ := exists_additiveMatrixSubgroup_of_strictBlocks wL U hΔ hε hGen
    (θ.symm e) (by rwa [heMat])
  obtain ⟨γF, _, _, hFeval⟩ := exists_additiveMatrixSubgroup_of_strictBlocks w U hΔ hε hGen
    (θ.symm f) (by rwa [hfMat])
  obtain ⟨γH, hHeval⟩ := exists_integralWeightCocharacter U hΔ hε hGen h w hWeights
  refine ⟨γE, γF, γH, ?_⟩
  letI : Group (H →ₐ[k] k) := hopfPointGroup (k := k) (H := H) (A := k)
  let x (t : k) := (Polynomial.aeval t).comp γE
  let y (t : k) := (Polynomial.aeval t).comp γF
  let z (t : kˣ) := (laurentEvalAlg t).comp γH
  have hx (t : k) : U.val.map (x t) = IsNilpotent.exp (t • E) := by
    simpa only [x, heMat] using hEeval t
  have hy (t : k) : U.val.map (y t) = IsNilpotent.exp (t • F) := by
    simpa only [y, hfMat] using hFeval t
  have hz (t : kˣ) : U.val.map (z t) = integralWeightDiagonal w t := by
    apply Matrix.ext
    intro i j
    change LaurentPolynomial.eval₂ (RingHom.id k) t (γH (U.val i j)) = _
    rw [hHeval, integralWeightDiagonal, Matrix.diagonal_apply]
    split_ifs
    · exact LaurentPolynomial.eval₂_T _ _ _
    · exact map_zero _
  let ρPoint := hopfPointMatrix (A := k) U hΔ hε
  have hMul (p q : H →ₐ[k] k) : U.val.map (p * q) = U.val.map p * U.val.map q :=
    congrArg Units.val (map_mul ρPoint p q)
  change ∀ t : kˣ, y (-↑t⁻¹) = x (-↑t) * z t * (x 1 * y (-1) * x 1) * x (-↑t)
  intro t
  have hMatrix : U.val.map (y (-↑t⁻¹)) = U.val.map
      (x (-↑t) * z t * (x 1 * y (-1) * x 1) * x (-↑t)) := by
    simpa only [hMul, hx, hy, hz, one_smul, neg_one_smul] using rankOneBruhatExchange w E F htM hE hF t
  apply AlgHom.ext_of_adjoin_eq_top hGen
  rintro _ ⟨⟨i, j⟩, rfl⟩
  exact congrArg (fun M : Matrix ι ι k => M i j) hMatrix

end

end EValuesFactorization
