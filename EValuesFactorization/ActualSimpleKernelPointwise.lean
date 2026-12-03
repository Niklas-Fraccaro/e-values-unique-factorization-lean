import EValuesFactorization.ActualSimpleKernelConjugation
import EValuesFactorization.MatrixLinearCoordinate
import EValuesFactorization.PolynomialRootConjugation

/-! Closed points of the literal lowest-coordinate kernel are preserved by the simple root curve. -/

namespace EValuesFactorization

noncomputable section

open Function LieAlgebra LieAlgebra.IsKilling LieModule WideE
open scoped Matrix Polynomial TensorProduct
universe u

variable {k H : Type u} {L ι η : Type*} [Field k] [CharZero k]
  [CommRing H] [HopfAlgebra k H] [Fintype ι] [DecidableEq ι] [Fintype η] [DecidableEq η]
  [LieRing L] [LieAlgebra k L] [IsKilling k L] [FiniteDimensional k L]
  {C : LieSubalgebra k L} [C.IsCartanSubalgebra] [IsTriangularizable k C L]

local notation "Φ" => LieAlgebra.IsKilling.rootSystem C
local notation "g" => hopfInvariantDerivations k H
local notation "G" => (H →ₐ[k] k)

set_option maxHeartbeats 2600000 in
/-- Polynomial conjugation by the opposite simple root preserves every
closed point of the actual lowest-coordinate kernel. -/
theorem exists_actualSimpleKernel_pointwiseConjugation
    (c : Basis η k (HopfCotangent k H)) (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
    (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => U.val ij.1 ij.2) = ⊤)
    (F : L →ₗ⁅k⁆ g) (b : (Φ).Base) (w : ι → ℤ)
    (hDiag : hopfLieMatrix U.val (F (principalCartanElement b : L)) = Matrix.diagonal (fun i => (w i : k)))
    (hCompl : ∀ D : g, ∃ d z, z ∈ center k g ∧ D = F d + z)
    (i : b.support) (r : C.root) (hr : (Φ).root r = -(Φ).root i.val)
    (x : L) (hx : x ∈ rootVectorSpace r) (hx₀ : x ≠ 0)
    (ℓ : Matrix ι ι k →ₗ[k] k) (hℓ : ℓ (hopfLieMatrix U.val (F x)) = 1)
    (hDeep : ∀ X ∈ kostantWeightFiltration (k := k)
      (hopfLieMatrix U.val (F (principalCartanElement b : L))) 2, ℓ X = 0)
    (hOmit : ∀ j : C.root, j ≠ r → -(Φ).root j ∈ AddSubmonoid.closure ((Φ).root '' b.support) →
      ∀ v ∈ rootVectorSpace j, ℓ (hopfLieMatrix U.val (F v)) = 0)
    (e : L) (he : e ∈ rootVectorSpace i.val) (γ : H →ₐ[k] k[X])
    (hE : IsNilpotent (hopfLieMatrix U.val (F e)))
    (hγ : ∀ t : k, U.val.map ((Polynomial.aeval t).comp γ) = IsNilpotent.exp (t • hopfLieMatrix U.val (F e))) :
    let A := H ⧸ blockUnitriangularIdeal w U.val
    let α : H →ₐ[k] A := Ideal.Quotient.mkₐ k (blockUnitriangularIdeal w U.val)
    let x := matrixLinearCoordinate ℓ (U.val.map α - 1)
    let J := Ideal.span ({x} : Set A)
    let B := A ⧸ J
    let σ : H →ₐ[k] B := (Ideal.Quotient.mkₐ k J).comp α
    ∀ (t : k) (p : B →ₐ[k] k), ∃ q : B →ₐ[k] k,
      q.comp σ = polynomialRootConjugation γ t (p.comp σ) := by
  letI : Group G := hopfPointGroup
  let ρ := (hopfLieMatrixHom U.val hΔ).comp F
  let A := H ⧸ blockUnitriangularIdeal w U.val
  let α : H →ₐ[k] A := Ideal.Quotient.mkₐ k (blockUnitriangularIdeal w U.val)
  let x₀ := matrixLinearCoordinate ℓ (U.val.map α - 1)
  let J := Ideal.span ({x₀} : Set A)
  let B := A ⧸ J
  let π := Ideal.Quotient.mkₐ k J
  let σ : H →ₐ[k] B := π.comp α
  change ∀ (t : k) (p : B →ₐ[k] k), ∃ q : B →ₐ[k] k,
    q.comp σ = polynomialRootConjugation γ t (p.comp σ)
  intro t p
  let p₀ := p.comp π
  let z := p₀.comp α
  have hEval (a : A →ₐ[k] k) : a x₀ = ℓ (U.val.map (a.comp α) - 1) := by
    change a (matrixLinearCoordinate ℓ (U.val.map α - 1)) = _
    rw [matrixLinearCoordinate_algHom, Matrix.map_sub a a.map_sub, Matrix.map_one a a.map_zero a.map_one,
      matrixLinearCoordinate_self] <;> rfl
  have hz : BlockUnitriangular w (U.val.map z) :=
    (blockUnitriangular_quotientMatrix (k := k) w U).map p₀.toRingHom
  have hz₀ : ℓ (U.val.map z - 1) = 0 := by
    rw [← hEval p₀]
    change p (π x₀) = 0
    rw [show π x₀ = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp [J])), map_zero]
  let u := (Polynomial.aeval t).comp γ
  let v := (Polynomial.aeval (-t)).comp γ
  have hU : U.val.map u = IsNilpotent.exp (hopfLieMatrix U.val (F (t • e))) := by
    change U.val.map u = IsNilpotent.exp (ρ (t • e))
    rw [LieHom.map_smul]
    exact hγ t
  have hEn : IsNilpotent (hopfLieMatrix U.val (F (t • e))) := by
    change IsNilpotent (ρ (t • e))
    rw [LieHom.map_smul]
    exact hE.smul t
  have hUV : u * v = 1 := by
    let M := hopfPointMatrix (A := k) U hΔ hε
    have hMat : U.val.map (u * v) = 1 := by
      rw [show U.val.map (u * v) = U.val.map u * U.val.map v from congrArg Units.val (map_mul M u v),
        show U.val.map u = _ from hγ t, show U.val.map v = _ from hγ (-t), neg_smul]
      exact (hE.smul t).exp_mul_exp_neg_self
    apply AlgHom.ext_of_adjoin_eq_top hGen
    rintro _ ⟨⟨j, l⟩, rfl⟩
    change (u * v) (U.val j l) = Coalgebra.counit (R := k) (U.val j l)
    rw [hε, ← Matrix.one_apply]
    exact congrArg (fun M : Matrix ι ι k => M j l) hMat
  have hInv : v = u⁻¹ := by
    calc
      v = u⁻¹ * (u * v) := by group
      _ = _ := by rw [hUV, mul_one]
  let z' := polynomialRootConjugation γ t (p.comp σ)
  have hZ : z' = u * z * u⁻¹ := by
    change u * (z * v) = u * z * u⁻¹
    rw [hInv, mul_assoc]
  have hKernel := blockUnitriangular_coordinateZero_conjugate_of_simpleRoot c U hΔ hε hGen F b w hDiag
    hCompl i r hr x hx hx₀ ℓ hℓ hDeep hOmit (t • e) ((rootVectorSpace i.val).smul_mem t he) u z hEn hU hz hz₀
  have hStrict : BlockUnitriangular w (U.val.map z') := hZ.symm ▸ hKernel.1
  let q₀ := blockUnitriangularPointLift w U.val z' hStrict
  have hq₀ : q₀.comp α = z' := AlgHom.ext (blockUnitriangularPointLift_mk w U.val z' hStrict)
  have hQ : q₀ x₀ = 0 := by
    rw [hEval q₀, hq₀, hZ]
    exact hKernel.2
  let q := Ideal.Quotient.liftₐ J q₀ (by
    change J ≤ RingHom.ker q₀.toRingHom
    exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hQ))
  exact ⟨q, hq₀⟩

end

end EValuesFactorization
