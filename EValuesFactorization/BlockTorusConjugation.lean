import EValuesFactorization.GaussBorelTranslations
import WideE.HopfPointGroup

/-! Conjugation by a diagonal point acts on the coordinate ring of the strict block subgroup. -/

noncomputable section

open WideE
open scoped Matrix TensorProduct

namespace EValuesFactorization

variable {k H ι β : Type*} [Field k] [CommRing H] [HopfAlgebra k H]
  [Fintype ι] [DecidableEq ι] [LinearOrder β]

set_option maxHeartbeats 1500000 in
/-- Diagonal conjugation preserves the literal affine strict block subgroup,
and the opposite diagonal conjugation is its inverse. -/
theorem exists_blockAlgebraEquiv_of_diagonalConjugation (w : ι → β) (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
    (p : H →ₐ[k] k) (a b : ι → k) :
    letI : Group (H →ₐ[k] k) := hopfPointGroup
    let R := H ⧸ blockUnitriangularIdeal w U.val
    let π : H →ₐ[k] R := Ideal.Quotient.mkₐ k _
    let pR := (Algebra.ofId k R).comp p
    letI : Group (H →ₐ[k] R) := hopfPointGroup
    U.val.map p = Matrix.diagonal a → U.val.map (p⁻¹ : H →ₐ[k] k) = Matrix.diagonal b →
    ∃ c : R ≃ₐ[k] R, c.toAlgHom.comp π = pR * π * pR⁻¹ := by
  letI : Group (H →ₐ[k] k) := hopfPointGroup
  intro R π pR
  letI : Group (H →ₐ[k] R) := hopfPointGroup
  intro ha hb
  let σ : (H →ₐ[k] k) →* (H →ₐ[k] R) :=
    { toFun := fun q => (Algebra.ofId k R).comp q
      map_one' := hopfPointOne_postcompose _
      map_mul' := hopfPointMul_postcompose _ }
  let ρ := hopfPointMatrix (A := R) U hΔ hε
  have hMul (u v : H →ₐ[k] R) : U.val.map (u * v) = U.val.map u * U.val.map v :=
    congrArg Units.val (map_mul ρ u v)
  have hM (q : H →ₐ[k] k) (z : ι → k) (hz : U.val.map q = Matrix.diagonal z) :
      U.val.map (σ q) = Matrix.diagonal (fun i => algebraMap k R (z i)) := by
    change (U.val.map q).map (algebraMap k R) = _
    rw [hz, Matrix.diagonal_map (map_zero (algebraMap k R))]
  have hPres (q : H →ₐ[k] k) (z z' : ι → k)
      (hz : U.val.map q = Matrix.diagonal z) (hz' : U.val.map (q⁻¹ : H →ₐ[k] k) = Matrix.diagonal z') :
      BlockUnitriangular w (U.val.map (σ q * π * (σ q)⁻¹)) := by
    rw [hMul, hMul]
    have hInv : (ρ (σ q)).inv = U.val.map ((σ q)⁻¹ : H →ₐ[k] R) :=
      (congrArg Units.val (map_inv ρ (σ q))).symm
    have hDiagInv : (ρ (σ q)).inv = Matrix.diagonal (fun i => algebraMap k R (z' i)) := by
      rw [hInv, ← map_inv σ]
      exact hM (q⁻¹) z' hz'
    rw [← hInv]
    exact blockUnitriangular_conjugate_of_diagonal (ρ (σ q)) _ _ (hM q z hz) hDiagInv _
      (blockUnitriangular_quotientMatrix (k := k) w U)
  have hp := hPres p a b ha hb
  have hp' := hPres p⁻¹ b a hb (by simpa only [inv_inv] using ha)
  let f := blockUnitriangularPointLift w U.val (σ p * π * (σ p)⁻¹) hp
  let g := blockUnitriangularPointLift w U.val (σ p⁻¹ * π * (σ p⁻¹)⁻¹) hp'
  have hf : f.comp π = σ p * π * (σ p)⁻¹ := AlgHom.ext fun x =>
    blockUnitriangularPointLift_mk w U.val _ hp x
  have hg : g.comp π = σ p⁻¹ * π * (σ p⁻¹)⁻¹ := AlgHom.ext fun x =>
    blockUnitriangularPointLift_mk w U.val _ hp' x
  have hFixed (m : R →ₐ[k] R) (q : H →ₐ[k] k) : m.comp (σ q) = σ q :=
    AlgHom.ext fun x => m.commutes (q x)
  have hInverse (f g : R →ₐ[k] R) (q : H →ₐ[k] k)
      (hf : f.comp π = σ q * π * (σ q)⁻¹) (hg : g.comp π = σ q⁻¹ * π * (σ q⁻¹)⁻¹) :
      f.comp g = AlgHom.id k R := by
    have h : (f.comp g).comp π = π := by
      rw [AlgHom.comp_assoc, hg]
      simp only [← map_inv σ, show ∀ a b : H →ₐ[k] R,
        f.comp (a * b) = f.comp a * f.comp b from hopfPointMul_postcompose f]
      rw [hFixed, hFixed, hf, map_inv σ, inv_inv]
      calc
        _ = (σ q)⁻¹ * σ q * π * ((σ q)⁻¹ * σ q) := by simp only [mul_assoc]
        _ = π := by simp only [inv_mul_cancel, one_mul, mul_one]
    apply AlgHom.ext
    intro x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mkₐ_surjective k (blockUnitriangularIdeal w U.val) x
    exact AlgHom.congr_fun h y
  have hfg := hInverse f g p hf hg
  have hgf := hInverse g f p⁻¹ hg (by simpa only [inv_inv] using hf)
  let e : R ≃ₐ[k] R := { f with invFun := g, left_inv := AlgHom.congr_fun hgf, right_inv := AlgHom.congr_fun hfg }
  exact ⟨e, hf⟩

end EValuesFactorization
