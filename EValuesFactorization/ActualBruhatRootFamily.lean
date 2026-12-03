import EValuesFactorization.ActualBruhatSimpleRoot
import EValuesFactorization.PrincipalBlockDirections
import EValuesFactorization.PrincipalSimpleRootCoordinate

/-! The simple-root data for the actual Borel come from the corresponding Lie root triples. -/

namespace EValuesFactorization

noncomputable section

open Function LieAlgebra LieAlgebra.IsKilling LieModule WideE
open scoped Matrix Polynomial TensorProduct

universe u

variable {k H : Type u} {L ι η : Type*} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing H] [HopfAlgebra k H] [Fintype ι] [DecidableEq ι] [Fintype η] [DecidableEq η]
  [LieRing L] [LieAlgebra k L] [IsKilling k L] [FiniteDimensional k L]
  {C : LieSubalgebra k L} [C.IsCartanSubalgebra] [IsTriangularizable k C L]

local notation "Φ" => LieAlgebra.IsKilling.rootSystem C
local notation "g" => hopfInvariantDerivations k H
local notation "G" => (H →ₐ[k] k)

/-- The two actual root families, the coroot, and their Weyl word for one
simple root. The negative family is the one contained in the upper Borel. -/
structure ActualBruhatRootFamily
    (c : Basis η k (HopfCotangent k H)) (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
    (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => U.val ij.1 ij.2) = ⊤)
    (F : L →ₗ⁅k⁆ g) (i : C.root) where
  oppositeRoot : C.root
  oppositeRoot_eq : (Φ).root oppositeRoot = -(Φ).root i
  negativeDirection : L
  positiveDirection : L
  negative_mem : negativeDirection ∈ rootVectorSpace oppositeRoot
  positive_mem : positiveDirection ∈ rootVectorSpace i
  negative_ne_zero : negativeDirection ≠ 0
  negativePoint : k → G
  positivePoint : k → G
  corootPoint : kˣ → G
  negative_matrix : ∀ t, U.val.map (negativePoint t) = IsNilpotent.exp (t • hopfLieMatrix U.val (F negativeDirection))
  positive_matrix : ∀ t, U.val.map (positivePoint t) = IsNilpotent.exp (t • hopfLieMatrix U.val (F positiveDirection))
  negative_add : letI : Group G := hopfPointGroup; ∀ s t, negativePoint (s + t) = negativePoint s * negativePoint t
  positive_add : letI : Group G := hopfPointGroup; ∀ s t, positivePoint (s + t) = positivePoint s * positivePoint t
  coroot_diagonal : ∀ (t : kˣ) (i j : ι), i ≠ j → U.val.map (corootPoint t) i j = 0
  exchange : letI : Group G := hopfPointGroup
    let n := negativePoint 1 * positivePoint (-1) * negativePoint 1
    ∀ t : kˣ, positivePoint (-↑t⁻¹) = negativePoint (-↑t) * corootPoint t * n * negativePoint (-↑t)
  coreflection : letI : Group G := hopfPointGroup
    let n := negativePoint 1 * positivePoint (-1) * negativePoint 1
    ∀ z : C, hopfAdjointInvariantDerivationsLieEquiv c U hΔ hε hGen n (F z) = F ((Φ).coreflection i z : C)
  positive_polynomial : ∃ γ : H →ₐ[k] k[X], ∀ t, positivePoint t = (Polynomial.aeval t).comp γ
  coroot_weight : ∃ w : ι → ℤ,
    hopfLieMatrix U.val (F (-(Φ).coroot i : C)) = Matrix.diagonal (fun j => (w j : k)) ∧
      ∀ t, U.val.map (corootPoint t) = integralWeightDiagonal w t

omit [IsAlgClosed k] in
private theorem exponentialPoint_add
    (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
    (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => U.val ij.1 ij.2) = ⊤)
    (X : Matrix ι ι k) (hX : IsNilpotent X) (x : k → G)
    (hx : ∀ t, U.val.map (x t) = IsNilpotent.exp (t • X)) :
    letI : Group G := hopfPointGroup
    ∀ s t, x (s + t) = x s * x t := by
  letI : Group G := hopfPointGroup
  intro s t
  let π := hopfPointMatrix (A := k) U hΔ hε
  have hMul : U.val.map (x s * x t) = U.val.map (x s) * U.val.map (x t) :=
    congrArg Units.val (map_mul π (x s) (x t))
  have hCom : Commute (s • X) (t • X) := ((Commute.refl X).smul_left s).smul_right t
  have hEq : U.val.map (x (s + t)) = U.val.map (x s * x t) := by
    rw [hMul, hx s, hx t, hx (s + t), add_smul, IsNilpotent.exp_add_of_commute hCom (hX.smul s) (hX.smul t)]
  apply AlgHom.ext_of_adjoin_eq_top hGen
  rintro _ ⟨⟨i, j⟩, rfl⟩
  exact congrArg (fun M : Matrix ι ι k => M i j) hEq

set_option maxHeartbeats 2600000 in
/-- The actual matrix representation with diagonal Cartan has both root
families, an integral coroot, and the rank-one exchange for each Cartan root. -/
theorem nonempty_actualBruhatRootFamily
    (c : Basis η k (HopfCotangent k H)) (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
    (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => U.val ij.1 ij.2) = ⊤)
    (S : LieIdeal k g) [IsKilling k S] [FiniteDimensional k S]
    (C : LieSubalgebra k S) [C.IsCartanSubalgebra] [IsTriangularizable k C S]
    (hDiag : ∀ z : C, ∃ d : ι → k, hopfLieMatrix U.val (z : S).val = Matrix.diagonal d)
    (i : C.root) :
    Nonempty (ActualBruhatRootFamily c U hΔ hε hGen S.incl i) := by
  classical
  letI : Group G := hopfPointGroup
  let Φ₀ := LieAlgebra.IsKilling.rootSystem C
  let α : Weight k C S := i.val
  have hα : α.IsNonZero := (Finset.mem_filter.mp i.property).2
  obtain ⟨h, e, f, ht, he, hf⟩ := exists_isSl2Triple_of_weight_isNonZero hα
  let H₀ := Φ₀.coroot i
  have hh : h = (H₀ : S) := ht.h_eq_coroot hα he hf
  have ht' : IsSl2Triple (-(H₀ : S)) f e := hh ▸ ht.symm
  let F := S.incl
  let ρ := (hopfLieMatrixHom U.val hΔ).comp F
  obtain ⟨d, hd⟩ := hDiag (-H₀)
  obtain ⟨w, hw⟩ := integralRepresentationWeights (k := k) U hΔ S ht' d hd
  have hWeights : hopfLieMatrix U.val (F (-H₀ : C)) = Matrix.diagonal (fun i => (w i : k)) :=
    hd.trans (congrArg Matrix.diagonal (funext hw))
  have hFroot : ∀ z : C, ⁅(z : S), f⁆ = (-(Φ₀.root i) z) • f := by
    intro z
    exact lie_eq_smul_of_mem_rootSpace hf z
  have hEroot : ∀ z : C, ⁅(z : S), e⁆ = (-( -Φ₀.root i) z) • e := by
    intro z
    simpa only [LinearMap.neg_apply, neg_neg] using lie_eq_smul_of_mem_rootSpace he z
  obtain ⟨γX, γY, γZ, hX, hY, hZ, hExchange, hAct⟩ :=
    exists_actualBruhatSimpleRoot c U hΔ hε hGen F Subtype.val_injective C (-Φ₀.root i) (-H₀) f e ht'
      hFroot hEroot w hWeights
  let X (t : k) := (Polynomial.aeval t).comp γX
  let Y (t : k) := (Polynomial.aeval t).comp γY
  let Z (t : kˣ) := (laurentEvalAlg t).comp γZ
  obtain ⟨r, hr⟩ := Φ₀.neg_root_mem i
  have hfR : f ∈ rootVectorSpace r := by
    change f ∈ rootSpace C (((Φ₀.root r : C →ₗ[k] k) : C → k))
    rw [hr]
    exact hf
  have heR : e ∈ rootVectorSpace i := he
  have hNX : IsNilpotent (ρ f) := by
    apply isNilpotent_of_lie_eq_smul_ne_zero (ρ (H₀ : S)) (ρ f) (-2 : k) (neg_ne_zero.mpr two_ne_zero)
    rw [← LieHom.map_lie, ← hh, ht.lie_lie_smul_f k, LieHom.map_neg, LieHom.map_smul, neg_smul]
  have hNY : IsNilpotent (ρ e) := by
    apply isNilpotent_of_lie_eq_smul_ne_zero (ρ (H₀ : S)) (ρ e) (2 : k) two_ne_zero
    rw [← LieHom.map_lie, ← hh, ht.lie_h_e_smul k, LieHom.map_smul]
  refine ⟨⟨r, hr, f, e, hfR, heR, ht.f_ne_zero, X, Y, Z, hX, hY,
    exponentialPoint_add U hΔ hε hGen (ρ f) hNX X hX,
    exponentialPoint_add U hΔ hε hGen (ρ e) hNY Y hY, ?_, hExchange, ?_,
    ⟨γY, fun _ => rfl⟩, ⟨w, hWeights, hZ⟩⟩⟩
  · intro t j l hjl
    rw [show U.val.map (Z t) = _ from hZ t, integralWeightDiagonal, Matrix.diagonal_apply_ne _ hjl]
  · change ∀ z : C,
      hopfAdjointInvariantDerivationsLieEquiv c U hΔ hε hGen (X 1 * Y (-1) * X 1) (F z) =
        F (Φ₀.coreflection i z : C)
    intro z
    rw [show hopfAdjointInvariantDerivationsLieEquiv c U hΔ hε hGen (X 1 * Y (-1) * X 1) (F z) = _ from hAct z]
    apply congrArg (fun u : C => F (u : S))
    rw [Φ₀.coreflection_apply, LinearMap.neg_apply, neg_smul, smul_neg, neg_neg]
    rfl

end

end EValuesFactorization
