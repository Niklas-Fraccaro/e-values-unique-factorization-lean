import EValuesFactorization.RelativeConjugationLieNormalizer
import EValuesFactorization.HopfMapDifferentialEquality

/-! Comparing actual group maps through the derived adjoint quotient
identifies the regular additive multiplier exactly on scalar points. -/

noncomputable section

open Function LieAlgebra WideE
open scoped BigOperators Matrix Polynomial TensorProduct

namespace EValuesFactorization

universe u v

variable {k H D : Type u} {ι η : Type v} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing H] [HopfAlgebra k H] [IsDomain H] [Algebra.FiniteType k H]
  [CommRing D] [HopfAlgebra k D]
  [Fintype ι] [DecidableEq ι] [Fintype η] [DecidableEq η]

local notation "𝔤" => hopfInvariantDerivations k H
local notation "𝔰" => derivedSeries k 𝔤 1

local instance actualAdjointRelativePoints : Group (H →ₐ[k] k) := hopfPointGroup
local instance actualAdjointQuotientPoints : Group (D →ₐ[k] k) := hopfPointGroup

set_option maxHeartbeats 1300000 in
/-- Scalar conjugation acts regularly on the original affine group and
its differential is the actual adjoint action. -/
theorem exists_actualInnerConjugationBialgHom
    (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
    (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => U.val ij.1 ij.2) = ⊤)
    (b : Basis η k (HopfCotangent k H)) (p : H →ₐ[k] k) :
    ∃ B : H →ₐc[k] H,
      (∀ a : H →ₐ[k] k, a.comp (B : H →ₐ[k] H) = MulAut.conj p a) ∧
      ∀ x : 𝔤, hopfInvariantDerivationsMap B x =
        hopfAdjointInvariantDerivationsLieEquiv b U hΔ hε hGen p x := by
  let r := BialgHom.id k H
  have hr : Surjective r := fun a => ⟨a, rfl⟩
  obtain ⟨B, hB⟩ := exists_relativeConjugationBialgHom r hr p fun a =>
    ⟨MulAut.conj p a, by simpa only [BialgHom.id_toAlgHom, AlgHom.comp_id] using hopfConjugation_eval p a⟩
  refine ⟨B, ?_, ?_⟩
  · intro a
    have h : (B : H →ₐ[k] H) = (tensorPoint ((Algebra.ofId k H).comp p) (AlgHom.id k H)).comp
        (hopfConjugation k H) := by
      change (B : H →ₐ[k] H).comp (AlgHom.id k H) = _ at hB
      rwa [AlgHom.comp_id] at hB
    have hEval : a.comp (tensorPoint ((Algebra.ofId k H).comp p) (AlgHom.id k H)) = tensorPoint p a := by
      apply Algebra.TensorProduct.ext'
      intro x y
      simp only [AlgHom.comp_apply, tensorPoint_tmul, Algebra.ofId_apply, AlgHom.id_apply,
        map_mul, AlgHom.commutes, Algebra.id.map_eq_id, RingHom.id_apply]
    rw [h, ← AlgHom.comp_assoc, hEval]
    exact hopfConjugation_eval p a
  · intro x
    let M := hopfLieMatrixHom U.val hΔ
    let E := hopfLieVectorInvariantDerivations (k := k) (H := H)
    let P := hopfPointMatrix U hΔ hε p
    have h₀ : P.val * M x * P.inv = M (hopfInvariantDerivationsMap B x) :=
      relativeLieMatrix_conjugation r p B hB U hΔ hε U rfl hΔ x
    have h₁ : M (hopfAdjointInvariantDerivationsLieEquiv b U hΔ hε hGen p x) =
        P.val * M x * P.inv := by
      change hopfLieMatrix U.val (hopfAdjointInvariantDerivationsLieEquiv b U hΔ hε hGen p x) = _
      rw [hopfAdjointInvariantDerivationsLieEquiv_apply, hopfLieMatrix_invariantDerivations,
        hopfCotangentMatrix_adjoint, ← hopfLieMatrix_invariantDerivations, E.apply_symm_apply]
      rfl
    exact hopfLieMatrixHom_injective U.val hΔ hGen (h₀.symm.trans h₁.symm)

set_option maxHeartbeats 1500000 in
/-- The polynomial point that matches the actual reductive additive
action on the derived Lie algebra gives an inner multiplier on the
literal derived adjoint quotient. -/
theorem actualAdjointAdditiveMultiplier_of_reductiveInnerPoint
    (i : D →ₐc[k] H)
    (hSplit : IsCompl 𝔰 (center k 𝔤))
    (hKer : (hopfInvariantDerivationsMap i).ker = center k 𝔤)
    (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
    (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => U.val ij.1 ij.2) = ⊤)
    (b : Basis η k (HopfCotangent k H))
    (B : k → H →ₐc[k] H) (hB : ∀ t, Surjective (hopfInvariantDerivationsMap (B t)))
    (p : H →ₐ[k] k[X]) (hp₀ : (Polynomial.aeval (0 : k)).comp p = Bialgebra.counitAlgHom k H)
    (hp : ∀ t (x : 𝔰), hopfInvariantDerivationsMap (B t) x.val =
      hopfAdjointInvariantDerivationsLieEquiv b U hΔ hε hGen ((Polynomial.aeval t).comp p) x.val) :
    let d := p.comp (i : D →ₐ[k] H)
    (Polynomial.aeval (0 : k)).comp d = Bialgebra.counitAlgHom k D ∧
      ∀ t (a : H →ₐ[k] k), (a.comp (B t : H →ₐ[k] H)).comp (i : D →ₐ[k] H) =
        MulAut.conj ((Polynomial.aeval t).comp d) (a.comp (i : D →ₐ[k] H)) := by
  let d := p.comp (i : D →ₐ[k] H)
  refine ⟨?_, fun t a => ?_⟩
  · change (Polynomial.aeval (0 : k)).comp (p.comp (i : D →ₐ[k] H)) = _
    rw [← AlgHom.comp_assoc, hp₀, BialgHomClass.counitAlgHom_comp]
  let P := (Polynomial.aeval t).comp p
  obtain ⟨C, hC, hCD⟩ := exists_actualInnerConjugationBialgHom U hΔ hε hGen b P
  let f := hopfInvariantDerivationsMap i
  let β := hopfInvariantDerivationsMap (B t)
  let γ := hopfInvariantDerivationsMap C
  have hγ : Surjective γ := by
    intro x
    obtain ⟨y, hy⟩ := (hopfAdjointInvariantDerivationsLieEquiv b U hΔ hε hGen P).surjective x
    exact ⟨y, (hCD y).trans hy⟩
  have hCenter (g : 𝔤 →ₗ⁅k⁆ 𝔤) (hg : Surjective g) (z : 𝔤) (hz : z ∈ center k 𝔤) :
      f (g z) = 0 := by
    apply LieHom.mem_ker.mp
    change g z ∈ (hopfInvariantDerivationsMap i).ker
    rw [hKer]
    apply (LieModule.mem_maxTrivSubmodule k 𝔤 𝔤 (g z)).mpr
    intro x
    obtain ⟨y, rfl⟩ := hg x
    rw [← g.map_lie, (LieModule.mem_maxTrivSubmodule k 𝔤 𝔤 z).mp hz y, LieHom.map_zero]
  have hEq : hopfInvariantDerivationsMap ((B t).comp i) = hopfInvariantDerivationsMap (C.comp i) := by
    apply LieHom.ext
    intro x
    rw [hopfInvariantDerivationsMap_comp_apply, hopfInvariantDerivationsMap_comp_apply]
    change f (β x) = f (γ x)
    have hx : x ∈ 𝔰 ⊔ center k 𝔤 := hSplit.sup_eq_top ▸ LieSubmodule.mem_top x
    obtain ⟨y, hy, z, hz, rfl⟩ := (LieSubmodule.mem_sup _ _ x).mp hx
    rw [LieHom.map_add, LieHom.map_add, LieHom.map_add, LieHom.map_add,
      hCenter β (hB t) z hz, hCenter γ hγ z hz, add_zero, add_zero]
    exact congrArg f ((hp t ⟨y, hy⟩).trans (hCD y).symm)
  have hFG := bialgHom_eq_of_equal_differential ((B t).comp i) (C.comp i) hEq
  let F := hopfPointPrecompose (A := k) i
  change F (a.comp (B t : H →ₐ[k] H)) = MulAut.conj (F P) (F a)
  have hRestriction : F (a.comp (B t : H →ₐ[k] H)) = F (a.comp (C : H →ₐ[k] H)) := by
    change a.comp ((B t : H →ₐ[k] H).comp (i : D →ₐ[k] H)) =
      a.comp ((C : H →ₐ[k] H).comp (i : D →ₐ[k] H))
    exact congrArg (fun q : D →ₐc[k] H => a.comp (q : D →ₐ[k] H)) hFG
  rw [hRestriction, hC a]
  change F (P * a * P⁻¹) = F P * F a * (F P)⁻¹
  rw [map_mul, map_mul, map_inv]

end EValuesFactorization
