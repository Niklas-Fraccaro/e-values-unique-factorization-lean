import EValuesFactorization.GeometricIntegrality
import EValuesFactorization.RootSubgroupClosed

/-! The closed root subgroup respects the additive law on coordinate rings. -/

namespace EValuesFactorization

noncomputable section

open Function WideE
open scoped Matrix Polynomial TensorProduct

variable {k H ι β : Type*} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing H] [HopfAlgebra k H] [Fintype ι] [DecidableEq ι] [LinearOrder β]

local notation "P" => Polynomial k
local notation "T" => P ⊗[k] P

private theorem polynomialTensor_eq_of_evaluations (a b : T)
    (h : ∀ r s : k, tensorPoint (Polynomial.aeval r) (Polynomial.aeval s) a =
      tensorPoint (Polynomial.aeval r) (Polynomial.aeval s) b) : a = b := by
  letI : IsDomain T := tensorProduct_isDomain_of_isAlgClosed
  letI : Algebra.FiniteType k P := Algebra.FiniteType.polynomial (R := k)
  letI : Algebra.FiniteType P T := Algebra.FiniteType.baseChange (R := k) P
  letI : Algebra.FiniteType k T := Algebra.FiniteType.trans (S := P) inferInstance inferInstance
  by_contra hab
  obtain ⟨p, hp⟩ := exists_algHom_ne_zero_of_finiteType (k := k) (sub_ne_zero.mpr hab)
  let r := p ((Polynomial.X : P) ⊗ₜ[k] (1 : P))
  let s := p ((1 : P) ⊗ₜ[k] (Polynomial.X : P))
  have hr : p.comp Algebra.TensorProduct.includeLeft = Polynomial.aeval r := by
    apply Polynomial.algHom_ext
    exact (Polynomial.aeval_X r).symm
  have hs : p.comp Algebra.TensorProduct.includeRight = Polynomial.aeval s := by
    apply Polynomial.algHom_ext
    exact (Polynomial.aeval_X s).symm
  have hEval : p = tensorPoint (Polynomial.aeval r) (Polynomial.aeval s) := by
    apply Algebra.TensorProduct.ext'
    intro x y
    rw [tensorPoint_tmul, ← hr, ← hs]
    change p (x ⊗ₜ[k] y) = p (x ⊗ₜ[k] (1 : P)) * p ((1 : P) ⊗ₜ[k] y)
    rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  exact hp (by rw [map_sub, hEval, h r s, sub_self])

omit [Fintype ι] [DecidableEq ι] [LinearOrder β] in
/-- Addition on field-valued polynomial points determines comultiplication
over the polynomial coordinate algebra. -/
theorem polynomialHopfMap_comul_of_pointwise
    (γ : H →ₐ[k] P)
    (hAdd : ∀ r s : k, (Polynomial.aeval (r + s)).comp γ =
      hopfPointMul ((Polynomial.aeval r).comp γ) ((Polynomial.aeval s).comp γ))
    (a : H) :
    Algebra.TensorProduct.map γ γ (Coalgebra.comul (R := k) a) =
      Polynomial.aeval ((Polynomial.X : P) ⊗ₜ[k] (1 : P) + (1 : P) ⊗ₜ[k] (Polynomial.X : P)) (γ a) := by
  apply polynomialTensor_eq_of_evaluations
  intro r s
  let p : T →ₐ[k] k := tensorPoint (Polynomial.aeval r) (Polynomial.aeval s)
  let e := (Polynomial.X : P) ⊗ₜ[k] (1 : P) + (1 : P) ⊗ₜ[k] (Polynomial.X : P)
  have hLeft : p.comp (Algebra.TensorProduct.map γ γ) =
      tensorPoint ((Polynomial.aeval r).comp γ) ((Polynomial.aeval s).comp γ) := by
    apply Algebra.TensorProduct.ext'
    intro u v
    simp only [p, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, tensorPoint_tmul]
  have hRight : p.comp (Polynomial.aeval e) = Polynomial.aeval (r + s) := by
    apply Polynomial.algHom_ext
    simp only [p, e, AlgHom.comp_apply, Polynomial.aeval_X, map_add, tensorPoint_tmul,
      map_one, mul_one, one_mul]
  change (p.comp (Algebra.TensorProduct.map γ γ)) (Coalgebra.comul (R := k) a) =
    (p.comp (Polynomial.aeval e)) (γ a)
  rw [hLeft, hRight]
  exact (DFunLike.congr_fun (hAdd r s) a).symm

set_option maxHeartbeats 900000 in
/-- The root direction defines a closed copy of the additive group. Its
surjective coordinate map respects addition and the identity over the base field. -/
theorem exists_closedRootSubgroup_coordinates
    (w : ι → β) (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
    (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => U.val ij.1 ij.2) = ⊤)
    (x : HopfLieVector k H k) (hx : x ≠ 0)
    (hX : ∀ i j, ¬w i < w j → hopfCotangentMatrix U.val x i j = 0) :
    ∃ γ : H →ₐ[k] P, Surjective γ ∧ BlockUnitriangular w (U.val.map γ) ∧
      (Polynomial.aeval (0 : k)).comp γ = Bialgebra.counitAlgHom k H ∧
      ∀ a : H, Algebra.TensorProduct.map γ γ (Coalgebra.comul (R := k) a) =
        Polynomial.aeval ((Polynomial.X : P) ⊗ₜ[k] (1 : P) + (1 : P) ⊗ₜ[k] (Polynomial.X : P)) (γ a) := by
  obtain ⟨γ, hγ, hU, hAdd⟩ := exists_closedAdditiveMatrixSubgroup_of_strictBlocks w U hΔ hε hGen x hx hX
  refine ⟨γ, hγ, hU, ?_, ?_⟩
  · letI : Group (H →ₐ[k] k) := hopfPointGroup (k := k) (H := H) (A := k)
    let c := (Polynomial.aeval (0 : k)).comp γ
    change c = (1 : H →ₐ[k] k)
    have h : c = c * c := by simpa only [zero_add] using hAdd 0 0
    exact (mul_left_cancel ((mul_one c).trans h)).symm
  · exact polynomialHopfMap_comul_of_pointwise γ hAdd

end

end EValuesFactorization
