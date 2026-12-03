import EValuesFactorization.DerivedAdjointLieKernel
import EValuesFactorization.HopfInvariantDifferentialTransport
import EValuesFactorization.HopfPointTower
import WideE.AdjointCentralizerTransport
import Mathlib.GroupTheory.Subgroup.Center

/-! The actual derived adjoint coordinate image is center-free on scalar points. -/

noncomputable section

open Function LieAlgebra WideE
open scoped BigOperators Matrix TensorProduct

namespace EValuesFactorization

universe u v

variable {k H : Type u} [Field k] [IsAlgClosed k]
  [CommRing H] [HopfAlgebra k H] [IsDomain H] [Algebra.FiniteType k H]

set_option maxHeartbeats 1300000 in
/-- On a finite-type affine domain, a central scalar point acts trivially
on the entire Lie algebra. -/
theorem hopfAdjoint_eq_self_of_central_point
    (p : H →ₐ[k] k)
    (hp : letI : Group (H →ₐ[k] k) := hopfPointGroup; p ∈ Subgroup.center (H →ₐ[k] k))
    (x : HopfLieVector k H k) :
    hopfAdjoint p x = x := by
  letI : Group (H →ₐ[k] k) := hopfPointGroup
  let c := (tensorPoint ((Algebra.ofId k H).comp p) (AlgHom.id k H)).comp (hopfConjugation k H)
  have he {A : Type u} [CommRing A] [Algebra k A] (q : H →ₐ[k] A) :
      q.comp c = (tensorPoint ((Algebra.ofId k A).comp p) q).comp (hopfConjugation k H) := by
    rw [← AlgHom.comp_assoc]
    congr 1
    apply Algebra.TensorProduct.ext'
    intro a b
    simp only [AlgHom.comp_apply, tensorPoint_tmul, Algebra.ofId_apply, map_mul, AlgHom.commutes,
      AlgHom.id_apply]
  have hc : c = AlgHom.id k H := by
    apply AlgHom.ext
    intro a
    by_contra hn
    obtain ⟨q, hq⟩ := exists_algHom_ne_zero_of_finiteType (k := k) (sub_ne_zero.mpr hn)
    apply hq
    rw [map_sub]
    apply sub_eq_zero.mpr
    have h := he q
    change q.comp c = (tensorPoint p q).comp (hopfConjugation k H) at h
    rw [hopfConjugation_eval, ← (Subgroup.mem_center_iff.mp hp q), mul_assoc,
      mul_inv_cancel, mul_one] at h
    exact AlgHom.congr_fun h a
  apply (hopfInfinitesimalPointEquiv k H k).injective
  apply Subtype.ext
  change hopfLieInfinitesimalPoint (hopfAdjoint p x) = hopfLieInfinitesimalPoint x
  rw [← hopfInfinitesimal_conjugation p x]
  have h := he (hopfLieInfinitesimalPoint x)
  rw [hc, AlgHom.comp_id] at h
  exact h.symm

variable {ι η μ : Type v} [Fintype ι] [DecidableEq ι] [Fintype η] [DecidableEq η] [Fintype μ]

local notation "𝔤" => hopfInvariantDerivations k H
local notation "𝔰" => derivedSeries k 𝔤 1

set_option maxHeartbeats 3000000 in
/-- A central point of the literal derived adjoint quotient lifts to a
relative point whose action on the derived Lie algebra is the identity.
Its positive and inverse coordinates therefore give the counit point. -/
theorem derivedAdjointPoint_center_eq_bot
    (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
    (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => U.val ij.1 ij.2) = ⊤)
    (hSplit : IsCompl 𝔰 (center k 𝔤))
    (b : Basis η k (HopfCotangent k H)) (s : Basis μ k 𝔰)
    (c : μ → Matrix ι ι k →ₗ[k] k)
    (hc : ∀ i (y : 𝔰), c i ((hopfLieMatrixHom U.val hΔ) y.val) = s.coord i y)
    (hPoint : ∀ (p : H →ₐ[k] k) (i j : μ),
      p (conjugationCoordinateMatrix c (fun j => (hopfLieMatrixHom U.val hΔ) (s j).val) U i j) =
        s.coord i (derivedLieRestriction (hopfAdjointInvariantDerivationsLieEquiv b U hΔ hε hGen p).toLieHom
          (s j)))
    (hHopf : IsHopfSubalgebra (matrixHopfCoordinateImage (k := k)
      (conjugationCoordinateMatrix c (fun j => (hopfLieMatrixHom U.val hΔ) (s j).val) U))) :
    let D := matrixHopfCoordinateImage (k := k)
      (conjugationCoordinateMatrix c (fun j => (hopfLieMatrixHom U.val hΔ) (s j).val) U)
    letI : HopfAlgebra k D := hHopf.hopfAlgebra
    letI : Group (D →ₐ[k] k) := hopfPointGroup
    Subgroup.center (D →ₐ[k] k) = ⊥ := by
  let M := hopfLieMatrixHom U.val hΔ
  let A := conjugationCoordinateMatrix c (fun j => M (s j).val) U
  let D := matrixHopfCoordinateImage (k := k) A
  letI : HopfAlgebra k D := hHopf.hopfAlgebra
  letI : Group (D →ₐ[k] k) := hopfPointGroup
  letI : Group (H →ₐ[k] k) := hopfPointGroup
  letI : IsDomain D := Function.Injective.isDomain D.val Subtype.val_injective
  letI : Algebra.FiniteType k D := (D.fg_iff_finiteType).mp (Subalgebra.fg_def.mpr
    ⟨_, (Set.finite_range _).union (Set.finite_range _), rfl⟩)
  let j := hHopf.bialgHom
  let f := hopfInvariantDerivationsMap j
  let F := hopfPointPrecompose (A := k) j
  let E := hopfLieVectorInvariantDerivations (k := k) (H := H)
  let E' := hopfLieVectorInvariantDerivations (k := k) (H := D)
  let ψ := hopfLiePullback (A := k) (j : D →ₐ[k] H) (BialgHomClass.counitAlgHom_comp j)
  have hK : f.ker ≤ center k 𝔤 := derivedAdjointLieKernel_le_center U hΔ hε hSplit s c hc hHopf
  have hF : Function.Surjective F := hopfPointRestriction_surjective_of_injective j Subtype.val_injective
  have hE (x : 𝔤) : f x = E' (ψ (E.symm x)) := by
    exact congrFun (hopfInvariantDerivationsMap_eq_cotangentPullback j) x
  let Ad (p : H →ₐ[k] k) := hopfAdjointInvariantDerivationsLieEquiv b U hΔ hε hGen p
  have hFix (p : H →ₐ[k] k) (hp : F p ∈ Subgroup.center (D →ₐ[k] k)) (x : 𝔰) :
      derivedLieRestriction (Ad p).toLieHom x = x := by
    let y := derivedLieRestriction (Ad p).toLieHom x
    have hLie : f y.val = f x.val := by
      change f (Ad p x.val) = f x.val
      have hAd : E.symm (Ad p x.val) = hopfAdjoint p (E.symm x.val) := by
        exact (congrArg E.symm (hopfAdjointInvariantDerivationsLieEquiv_apply b U hΔ hε hGen p x.val)).trans
          (E.symm_apply_apply _)
      calc
        _ = E' (ψ (E.symm (Ad p x.val))) := hE _
        _ = E' (hopfAdjoint (F p) (ψ (E.symm x.val))) :=
          congrArg E' ((congrArg ψ hAd).trans (hopfLiePullback_adjoint_bialg j p (E.symm x.val)))
        _ = E' (ψ (E.symm x.val)) :=
          congrArg E' (hopfAdjoint_eq_self_of_central_point (F p) hp (ψ (E.symm x.val)))
        _ = _ := (hE x.val).symm
    have hYZ : f (y.val - x.val) = 0 :=
      (LieHom.map_sub f y.val x.val).trans (sub_eq_zero.mpr hLie)
    have hMem : (y - x).val ∈ 𝔰 ⊓ center k 𝔤 :=
      ⟨(y - x).property, hK (LieHom.mem_ker.mpr hYZ)⟩
    have hZ : (y - x).val ∈ (⊥ : LieIdeal k 𝔤) := hSplit.inf_eq_bot ▸ hMem
    exact sub_eq_zero.mp (Subtype.ext hZ)
  have hOne (x : 𝔰) : derivedLieRestriction (Ad (1 : H →ₐ[k] k)).toLieHom x = x := by
    apply Subtype.ext
    change Ad (Bialgebra.counitAlgHom k H) x.val = x.val
    rw [hopfAdjointInvariantDerivationsLieEquiv_apply, hopfAdjoint_one_point b, E.apply_symm_apply]
  have hPos (p : H →ₐ[k] k) (hp : F p ∈ Subgroup.center (D →ₐ[k] k)) (i j : μ) :
      p (A i j) = (1 : H →ₐ[k] k) (A i j) := by
    exact (hPoint p i j).trans ((congrArg (s.coord i) ((hFix p hp (s j)).trans (hOne (s j)).symm)).trans
      (hPoint (1 : H →ₐ[k] k) i j).symm)
  change Subgroup.center (D →ₐ[k] k) = ⊥
  apply le_antisymm ?_ bot_le
  intro u hu
  obtain ⟨p, rfl⟩ := hF u
  have hp_inv : F (p⁻¹) ∈ Subgroup.center (D →ₐ[k] k) := by
    rw [map_inv]
    exact (Subgroup.center (D →ₐ[k] k)).inv_mem hu
  have hEval : Set.EqOn p (1 : H →ₐ[k] k)
      (Set.range (fun ij : μ × μ => A ij.1 ij.2) ∪
        Set.range (fun ij : μ × μ => hopfAntipodeAlgHom k H (A ij.1 ij.2))) := by
    rintro a (⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩)
    · exact hPos p hu i j
    · change p⁻¹ (A i j) = (1 : H →ₐ[k] k)⁻¹ (A i j)
      rw [inv_one]
      exact hPos p⁻¹ hp_inv i j
  have hD : Set.EqOn p (1 : H →ₐ[k] k) D := (AlgHom.eqOn_adjoin_iff).mpr hEval
  change F p = 1
  apply AlgHom.ext
  intro x
  have hx := hD x.property
  change F p x = F (1 : H →ₐ[k] k) x at hx
  rwa [map_one] at hx

end EValuesFactorization
