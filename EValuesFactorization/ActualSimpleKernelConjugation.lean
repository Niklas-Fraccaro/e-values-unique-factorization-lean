import EValuesFactorization.ActualNegativeRootOmission
import EValuesFactorization.ActualUpperBlockLogarithm
import EValuesFactorization.UnitriangularRootRemoval
import EValuesFactorization.WeylRootTransport

/-! The literal lowest-coordinate kernel is preserved by opposite simple-root conjugation. -/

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

set_option maxHeartbeats 2700000 in
/-- A strict upper point with zero simple-root coordinate has a logarithm
supported on the omitted roots. Conjugation by the opposite simple
exponential preserves both strict upper support and the zero coordinate. -/
theorem blockUnitriangular_coordinateZero_conjugate_of_simpleRoot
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
    (e : L) (he : e ∈ rootVectorSpace i.val) (p q : G)
    (hE : IsNilpotent (hopfLieMatrix U.val (F e)))
    (hp : U.val.map p = IsNilpotent.exp (hopfLieMatrix U.val (F e)))
    (hq : BlockUnitriangular w (U.val.map q)) (hq₀ : ℓ (U.val.map q - 1) = 0) :
    letI : Group G := hopfPointGroup
    BlockUnitriangular w (U.val.map (p * q * p⁻¹)) ∧ ℓ (U.val.map (p * q * p⁻¹) - 1) = 0 := by
  letI : Group G := hopfPointGroup
  let ρ := (hopfLieMatrixHom U.val hΔ).comp F
  let h := principalCartanElement b
  let a := ρ (h : L)
  let N := {j : C.root // -(Φ).root j ∈ AddSubmonoid.closure ((Φ).root '' b.support)}
  let O := {j : C.root // j ≠ r ∧ -(Φ).root j ∈ AddSubmonoid.closure ((Φ).root '' b.support)}
  let V := ⨆ j : N, rootVectorSpace j.val
  let W := ⨆ j : O, rootVectorSpace j.val
  have hLe : W ≤ V := by
    apply iSup_le
    intro j
    exact le_iSup (fun l : N => rootVectorSpace l.val) ⟨j.val, j.prop.2⟩
  have hFil (v : L) (hv : v ∈ V) : ρ v ∈ kostantWeightFiltration (k := k) a 1 := by
    rw [show V = kostantWeightFiltration (k := k) (h : L) 1 from
      iSup_negativeRootSpaces_eq_principalWeightFiltration b] at hv
    exact lieHom_mem_kostantWeightFiltration ρ (h : L) hv
  let q' := blockUnitriangularPointLift w U.val q hq
  obtain ⟨v, hv, hVnil, hvLog⟩ := exists_negativeRootLogarithm_of_actualUpper U hΔ hε hGen F b w hDiag hCompl q'
  have hq' : q'.comp (Ideal.Quotient.mkₐ k (blockUnitriangularIdeal w U.val)) = q :=
    AlgHom.ext (blockUnitriangularPointLift_mk w U.val q hq)
  rw [hq'] at hvLog
  have hvQ : U.val.map q = IsNilpotent.exp (ρ v) := hvLog
  have hv₀ : ℓ (ρ v) = 0 := by
    have h := linear_exp_sub_one_of_weightFiltration a ℓ hDeep (hFil v hv)
    change ℓ (IsNilpotent.exp (ρ v) - 1) = ℓ (ρ v) at h
    rw [← hvQ, hq₀] at h
    exact h.symm
  have hvW : v ∈ W :=
    mem_negativeRootSpan_omitting_of_coordinate_zero ρ ℓ b r x hx hx₀ hℓ hOmit v hv hv₀
  obtain ⟨u, hu, hConj⟩ := exists_conjugate_exponential_mem_negativeRootSpan_omitting c U hΔ hε hGen
    F b i r hr e he v hvW p q hE hVnil hp hvLog
  have hUfil := hFil u (hLe hu)
  have hUnil : IsNilpotent (ρ u) :=
    isNilpotent_of_mem_kostantWeightFiltration a (by decide : 0 < 1) hUfil
  let E := hopfLieVectorInvariantDerivations (k := k) (H := H)
  have hOne (z : C) : hopfAdjointInvariantDerivationsLieEquiv c U hΔ hε hGen (1 : G) (F z) = F z := by
    change hopfAdjointInvariantDerivationsLieEquiv c U hΔ hε hGen (Bialgebra.counitAlgHom k H) (F z) = F z
    rw [hopfAdjointInvariantDerivationsLieEquiv_apply, hopfAdjoint_one_point c, E.apply_symm_apply]
  have hOne' (D : g) : hopfAdjointInvariantDerivationsLieEquiv c U hΔ hε hGen (1 : G) D = D := by
    change hopfAdjointInvariantDerivationsLieEquiv c U hΔ hε hGen (Bialgebra.counitAlgHom k H) D = D
    rw [hopfAdjointInvariantDerivationsLieEquiv_apply, hopfAdjoint_one_point c, E.apply_symm_apply]
  have hStrict' := principalUpperMatrix_of_negativeWeylImages c U hΔ hε hGen F b w hDiag
    1 (LinearEquiv.refl k C) hOne 1 (fun _ _ => rfl)
    {j : C.root | -(Φ).root j ∈ AddSubmonoid.closure ((Φ).root '' b.support)}
    (fun _ hj => hj) u (hLe hu)
  have hStrict : ∀ i j, ¬w i < w j → ρ u i j = 0 := by
    intro i j hij
    have h := hStrict' i j hij
    rwa [hOne'] at h
  have hCoord : ℓ (ρ u) = 0 := by
    refine Submodule.iSup_induction (motive := fun v => ℓ (ρ v) = 0)
      (fun j : O => rootVectorSpace j.val) hu ?_ ?_ ?_
    · exact fun j v hv => hOmit j.val j.prop.1 j.prop.2 v hv
    · change ℓ (ρ 0) = 0
      rw [LieHom.map_zero, map_zero]
    · intro v u hv hu
      change ℓ (ρ (v + u)) = 0
      rw [LieHom.map_add, map_add, hv, hu, add_zero]
  have hM : U.val.map (p * q * p⁻¹) = IsNilpotent.exp (ρ u) := hConj
  rw [hM]
  refine ⟨?_, ?_⟩
  · have hExp : BlockUnitriangular w ((polynomialMatrixExponential (ρ u)).map (Polynomial.aeval (1 : k))) :=
      (polynomialMatrixExponential_blockUnitriangular w (ρ u) hStrict).map (Polynomial.aeval (1 : k)).toRingHom
    rwa [polynomialMatrixExponential_eval _ hUnil, one_smul] at hExp
  · exact (linear_exp_sub_one_of_weightFiltration a ℓ hDeep hUfil).trans hCoord

end

end EValuesFactorization
