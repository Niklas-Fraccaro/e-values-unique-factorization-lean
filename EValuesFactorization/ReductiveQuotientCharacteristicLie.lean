import EValuesFactorization.CompatibleReductiveQuotientTower
import EValuesFactorization.PolynomialAdditiveMatrix

/-! The Lie kernel of an actual reductive quotient is preserved by relative
group automorphisms. -/

namespace EValuesFactorization

noncomputable section

open Function LieAlgebra WideE StrictEUnit
open scoped BigOperators Matrix Polynomial

universe u v

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]

/-- In every finite affine group representation, a polynomial group power
curve has nilpotent matrix at its Lie tangent. -/
theorem FiniteHopfMatrix.tangent_nilpotent_of_polynomialPower
    {ι : Type v} [Fintype ι] [DecidableEq ι] (V : FiniteHopfMatrix k H ι)
    {p : H →ₐ[k] k} {γ : H →ₐ[k] k[X]} (hγ : IsHopfPolynomialPower p γ) :
    IsNilpotent (hopfLieMatrix V.matrix.val (polynomialPowerLogarithm hγ)) := by
  letI : Group (H →ₐ[k] k) := hopfPointGroup
  let F : Matrix ι ι k[X] := V.matrix.val.map γ
  let d := polynomialPowerLogarithm hγ
  let N := hopfLieMatrix V.matrix.val d
  have hγ₀ : (Polynomial.aeval (0 : k)).comp γ = Bialgebra.counitAlgHom k H := by
    simpa only [Nat.cast_zero, pow_zero] using hγ 0
  have hOne : F.map (Polynomial.aeval (0 : k)) = 1 := by
    apply Matrix.ext
    intro i j
    exact (AlgHom.congr_fun hγ₀ (V.matrix.val i j)).trans ((V.counit i j).trans Matrix.one_apply.symm)
  let f := γ.toRingHom.mapMatrix (m := ι)
  have hD₀ : matrixDerivative d.val V.matrix.val = V.matrix.val * (algebraMap k H).mapMatrix N :=
    Matrix.ext fun i j => hopfInvariantDerivation_matrixCoefficient V.matrix.val V.comul d i j
  have hD : matrixDerivative (Polynomial.derivative' (R := k)) F =
      F * (algebraMap k k[X]).mapMatrix N := by
    have hF : matrixDerivative (Polynomial.derivative' (R := k)) F = f (matrixDerivative d.val V.matrix.val) :=
      Matrix.ext fun i j => polynomialPower_derivative hγ (V.matrix.val i j)
    rw [hF, hD₀, map_mul]
    congr 1
    exact Matrix.ext fun i j => γ.commutes (N i j)
  exact isNilpotent_matrix_of_polynomialDifferentialEquation F N hOne hD

namespace UnitriangularKernelQuotient

variable [IsAlgClosed k] [IsDomain H] [Algebra.FiniteType k H]

set_option maxHeartbeats 1700000 in
/-- The literal differential kernel of the chosen reductive quotient is
preserved under every relative bialgebra endomorphism with surjective
differential. The kernel's image is solvable and its polynomial power
curves have nilpotent tangent even in the reductive representation. -/
theorem reductiveLieKernel_preserved
    (Q : UnitriangularKernelQuotient k H) (hQ : Q.HasReductiveMatrixData)
    (b : H →ₐc[k] H) (hb : Surjective (hopfInvariantDerivationsMap b)) :
    letI := Q.isHopf.hopfAlgebra
    ∀ x : hopfInvariantDerivations k H, hopfInvariantDerivationsMap Q.projection x = 0 →
      hopfInvariantDerivationsMap Q.projection (hopfInvariantDerivationsMap b x) = 0 := by
  letI : HopfAlgebra k Q.base := Q.isHopf.hopfAlgebra
  letI : Algebra.FiniteType k Q.base := Q.finiteType
  letI : FiniteDimensional k (HopfCotangent k Q.base) := hopfCotangent_finiteDimensional k Q.base
  letI : FiniteDimensional k (hopfInvariantDerivations k Q.base) :=
    (hopfLieVectorInvariantDerivations (k := k) (H := Q.base)).finiteDimensional
  obtain ⟨⟨S, hKilling, hComp⟩, ⟨ι, _, _, V, hGen, hDiag⟩, _⟩ := hQ
  letI : IsKilling k S := hKilling
  let f := hopfInvariantDerivationsMap Q.projection
  let g := hopfInvariantDerivationsMap b
  have hf : Surjective f := hopfInvariantDerivationsMap_surjective_of_injective Q.projection Q.projection_injective
  have hfg : Surjective (f.comp g) := by
    change Surjective ((f : hopfInvariantDerivations k H → _) ∘ (g : hopfInvariantDerivations k H → _))
    exact hf.comp hb
  let K := H ⧸ hopfKernelIdeal Q.projection
  letI : HopfAlgebra k K := (hopfKernelIdeal_isHopf Q.projection).quotientHopf
  have hP : ∃ n, Nonempty (UnitriangularHopfPresentation k K n) := Q.unitriangular
  obtain ⟨n, ⟨P⟩⟩ := hP
  let π := (hopfKernelIdeal_isHopf Q.projection).quotientBialgHom
  let r := hopfInvariantDerivationsMap π
  let c := π.comp (b.comp Q.projection)
  let I := f.ker.map (f.comp g)
  have hπ (x : hopfInvariantDerivations k H) :
      f x = 0 ↔ ∃ z, r z = x := hopfInvariantDerivationsMap_exact_kernel Q.projection x
  let ψ : hopfInvariantDerivations k K →ₗ⁅k⁆ I :=
    { toLinearMap := ((f.comp g).comp r).toLinearMap.codRestrict I.toSubmodule
        (fun z => LieIdeal.mem_map (LieHom.mem_ker.mpr ((hπ (r z)).mpr ⟨z, rfl⟩)))
      map_lie' := fun {_ _} => Subtype.ext (((f.comp g).comp r).map_lie _ _) }
  have hψ : Surjective ψ := by
    intro y
    have hy : y.val ∈ f.ker.map (f.comp g) := y.property
    obtain ⟨x, hx⟩ := LieIdeal.mem_map_of_surjective (f := f.comp g) hfg hy
    obtain ⟨z, hz⟩ := (hπ x.val).mp (LieHom.mem_ker.mp x.property)
    exact ⟨z, Subtype.ext (show f (g (r z)) = y.val by rw [hz]; exact hx)⟩
  letI : IsSolvable (hopfInvariantDerivations k K) := P.lie_isSolvable
  have hRad : I ≤ radical k (hopfInvariantDerivations k Q.base) :=
    (LieIdeal.solvable_iff_le_radical k (hopfInvariantDerivations k Q.base) I).mp hψ.lieAlgebra_isSolvable
  intro x hx
  change f x = 0 at hx
  change f (g x) = 0
  have hCenter : f (g x) ∈ center k (hopfInvariantDerivations k Q.base) := by
    have hR := hRad (LieIdeal.mem_map (f := f.comp g) (LieHom.mem_ker.mpr hx))
    obtain ⟨z, hz, he⟩ := reductiveLieSurjection_radical_lifts_center (LieHom.id (R := k))
      Function.surjective_id S hComp (f (g x)) hR
    exact he ▸ hz
  obtain ⟨z, hz⟩ := (hπ x).mp hx
  obtain ⟨p, hp⟩ := P.logarithm_surjective z
  have hT : hopfInvariantDerivationsMap c (P.logarithm p) = f (g x) := by
    rw [hopfInvariantDerivationsMap_comp_apply, hopfInvariantDerivationsMap_comp_apply, hp]
    exact congrArg (fun d => f (g d)) hz
  have hCurve := (P.powerCurve_isPower p).precompose c
  have hN := V.tangent_nilpotent_of_polynomialPower hCurve
  rw [← polynomialPowerLogarithm_natural (P.powerCurve_isPower p) c] at hN
  change IsNilpotent (hopfLieMatrix V.matrix.val (hopfInvariantDerivationsMap c (P.logarithm p))) at hN
  rw [hT] at hN
  obtain ⟨d, hd⟩ := hDiag (f (g x)) hCenter
  let E : Matrix ι ι k ≃ₐ[k] _ := Matrix.toLinAlgEquiv'
  have hSemi : Module.End.IsSemisimple (E (hopfLieMatrix V.matrix.val (f (g x)))) := by
    rw [hd]
    exact matrixDiagonal_isSemisimple d
  have hZero := Module.End.eq_zero_of_isNilpotent_isSemisimple (hN.map E.toAlgHom) hSemi
  apply hopfLieMatrixHom_injective V.matrix.val V.comul hGen
  apply E.injective
  rw [LieHom.map_zero, map_zero]
  exact hZero

end UnitriangularKernelQuotient

end

end EValuesFactorization
