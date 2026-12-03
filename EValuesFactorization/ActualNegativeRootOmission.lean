import EValuesFactorization.EquivariantRootExponential
import EValuesFactorization.NegativeRootOmissionStability

/-! Positive simple-root conjugation preserves the literal omitted negative-root exponentials. -/

namespace EValuesFactorization

noncomputable section

open LieAlgebra LieAlgebra.IsKilling WideE
open scoped Matrix Polynomial TensorProduct
universe u

variable {k H : Type u} {L ι η : Type*} [Field k] [CharZero k]
  [CommRing H] [HopfAlgebra k H] [Fintype ι] [DecidableEq ι] [Fintype η] [DecidableEq η]
  [LieRing L] [LieAlgebra k L] [IsKilling k L] [FiniteDimensional k L]
  {C : LieSubalgebra k L} [C.IsCartanSubalgebra] [LieModule.IsTriangularizable k C L]

local notation "Φ" => LieAlgebra.IsKilling.rootSystem C
local notation "g" => hopfInvariantDerivations k H
local notation "G" => (H →ₐ[k] k)

set_option maxHeartbeats 2300000 in
/-- The conjugate by any positive simple-root exponential of an actual
omitted negative-root exponential has a logarithm in the same omitted span. -/
theorem exists_conjugate_exponential_mem_negativeRootSpan_omitting
    (c : Basis η k (HopfCotangent k H)) (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
    (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => U.val ij.1 ij.2) = ⊤)
    (F : L →ₗ⁅k⁆ g) (b : (Φ).Base) (i : b.support)
    (r : C.root) (hr : (Φ).root r = -(Φ).root i.val)
    (e : L) (he : e ∈ rootVectorSpace i.val) (v : L)
    (hv : v ∈ ⨆ j : {j : C.root // j ≠ r ∧ -(Φ).root j ∈ AddSubmonoid.closure ((Φ).root '' b.support)},
      rootVectorSpace j.val)
    (p q : G) (hEnil : IsNilpotent (hopfLieMatrix U.val (F e)))
    (hVnil : IsNilpotent (hopfLieMatrix U.val (F v)))
    (hp : U.val.map p = IsNilpotent.exp (hopfLieMatrix U.val (F e)))
    (hq : U.val.map q = IsNilpotent.exp (hopfLieMatrix U.val (F v))) :
    letI : Group G := hopfPointGroup
    ∃ w ∈ ⨆ j : {j : C.root // j ≠ r ∧ -(Φ).root j ∈ AddSubmonoid.closure ((Φ).root '' b.support)},
      rootVectorSpace j.val, U.val.map (p * q * p⁻¹) = IsNilpotent.exp (hopfLieMatrix U.val (F w)) := by
  letI : Group G := hopfPointGroup
  letI : LieAlgebra ℚ g := inferInstanceAs (LieAlgebra ℚ (RestrictScalars ℚ k g))
  let E := hopfLieVectorInvariantDerivations (k := k) (H := H)
  let J := {j : C.root // j ≠ r ∧ -(Φ).root j ∈ AddSubmonoid.closure ((Φ).root '' b.support)}
  let V := ⨆ j : J, rootVectorSpace j.val
  let W := V.map F.toLinearMap
  let D := (leftAdjointDerivation k (F e)).toLinearMap
  obtain ⟨hNil, p', hp', hAdj⟩ := exists_hopfPoint_lieAdjointExp_with_matrix U hΔ hε hGen (F e) hEnil
  have hP : p' = p := by
    apply AlgHom.ext_of_adjoin_eq_top hGen
    rintro _ ⟨⟨j, l⟩, rfl⟩
    exact congrArg (fun M : Matrix ι ι k => M j l) (hp'.trans hp.symm)
  have hStable (z : g) (hz : z ∈ W) : D z ∈ W := by
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hz
    refine ⟨⁅e, y⁆, lie_mem_negativeRootSpan_omitting b i r hr e he y hy, ?_⟩
    change F ⁅e, y⁆ = leftAdjointDerivation k (F e) (F y)
    rw [leftAdjointDerivation_apply, LieHom.map_lie]
  have hPow (n : ℕ) : (D ^ n) (F v) ∈ W := by
    induction n with
    | zero =>
      have h : F v ∈ W := Submodule.mem_map_of_mem hv
      simpa only [pow_zero, Module.End.one_apply] using h
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply]
      exact hStable _ ih
  let A := hopfAdjointInvariantDerivationsLieEquiv c U hΔ hε hGen p
  have hMem : A (F v) ∈ W := by
    rw [hopfAdjointInvariantDerivationsLieEquiv_apply, ← hP, hAdj, E.apply_symm_apply, LieDerivation.exp_map_apply]
    obtain ⟨N, hN⟩ : IsNilpotent D := hNil
    change IsNilpotent.exp D (F v) ∈ W
    rw [IsNilpotent.exp_eq_sum hN, LinearMap.sum_apply]
    refine W.sum_mem fun n _ => ?_
    rw [LinearMap.smul_apply, ← IsScalarTower.algebraMap_smul k]
    exact W.smul_mem _ (hPow n)
  obtain ⟨w, hw, hEq⟩ := Submodule.mem_map.mp hMem
  obtain ⟨γ, δ, hγ, hδ, hConj⟩ :=
    exists_equivariant_polynomialExponential c U hΔ hε hGen p (F v) hVnil
  have hQ : (Polynomial.aeval (1 : k)).comp γ = q := by
    apply AlgHom.ext_of_adjoin_eq_top hGen
    rintro _ ⟨⟨j, l⟩, rfl⟩
    have hMat : U.val.map ((Polynomial.aeval (1 : k)).comp γ) = U.val.map q := by
      rw [hγ, one_smul, hq]
    exact congrArg (fun M : Matrix ι ι k => M j l) hMat
  refine ⟨w, hw, ?_⟩
  have h := hConj 1
  rw [hQ] at h
  rw [← h, hδ, one_smul, ← show F w = A (F v) from hEq]

end

end EValuesFactorization
