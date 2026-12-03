import EValuesFactorization.LaurentSplitBaseChange
import WideE.HopfQuotientBaseChange
import Mathlib.RingTheory.Bialgebra.Equiv
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-! The scalar extension of the split torus has exactly the same character lattice. -/

noncomputable section

open StrictEUnit WideE
open scoped TensorProduct

namespace EValuesFactorization

variable {k J W W' : Type*} [Field k] [Field J] [Algebra k J] [AddCommGroup W] [AddCommGroup W']

/-- A character monomial retains its exponent when the coefficient field is extended. -/
theorem addMonoidAlgebraBaseChangeEquiv_one_tmul_single (w : W) :
    addMonoidAlgebraBaseChangeEquiv k J W ((1 : J) ⊗ₜ[k] AddMonoidAlgebra.single w (1 : k)) =
      AddMonoidAlgebra.single w (1 : J) := by
  let ψ : AddMonoidAlgebra k W →ₐ[k] AddMonoidAlgebra J W :=
    AddMonoidAlgebra.lift k W _ (AddMonoidAlgebra.of J W)
  change Algebra.TensorProduct.lift (Algebra.ofId J (AddMonoidAlgebra J W)) ψ
    (fun _ _ => Commute.all _ _) ((1 : J) ⊗ₜ[k] AddMonoidAlgebra.single w (1 : k)) = _
  rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
  exact AddMonoidAlgebra.lift_of (k := k) (AddMonoidAlgebra.of J W) (Multiplicative.ofAdd w)

set_option maxHeartbeats 1400000 in
/-- The literal character comparison over the new field preserves the
group-like comultiplication and the identity counit. -/
def scalarExtendedTorusBialgEquiv :
    letI : HopfAlgebra J (J ⊗[k] AddMonoidAlgebra k W) := hopfScalarExtension J
    (J ⊗[k] AddMonoidAlgebra k W) ≃ₐc[J] AddMonoidAlgebra J W := by
  let A := AddMonoidAlgebra k W
  let T := J ⊗[k] A
  let C := AddMonoidAlgebra J W
  letI : HopfAlgebra J T := hopfScalarExtension J
  let e := addMonoidAlgebraBaseChangeEquiv k J W
  let c₀ := Bialgebra.counitAlgHom J T
  let c₁ := Bialgebra.counitAlgHom J C
  let d₀ := Bialgebra.comulAlgHom J T
  let d₁ := Bialgebra.comulAlgHom J C
  have hε : c₁.comp e.toAlgHom = c₀ := by
    apply Algebra.TensorProduct.ext
    · apply AlgHom.ext
      intro a
      exact ((c₁.comp e.toAlgHom).commutes a).trans (c₀.commutes a).symm
    · apply AddMonoidAlgebra.algHom_ext
      intro w
      change c₁ (e ((1 : J) ⊗ₜ[k] AddMonoidAlgebra.single w (1 : k))) =
        baseChangeCounit J ((1 : J) ⊗ₜ[k] AddMonoidAlgebra.single w (1 : k))
      rw [addMonoidAlgebraBaseChangeEquiv_one_tmul_single, baseChangeCounit_tmul, one_mul]
      change Coalgebra.counit (R := J) (AddMonoidAlgebra.single w (1 : J)) =
        algebraMap k J (Coalgebra.counit (R := k) (AddMonoidAlgebra.single w (1 : k)))
      rw [AddMonoidAlgebra.counit_single (R := J), AddMonoidAlgebra.counit_single (R := k),
        Bialgebra.counit_one, Bialgebra.counit_one, map_one]
  have hΔ : (Algebra.TensorProduct.map e.toAlgHom e.toAlgHom).comp d₀ = d₁.comp e.toAlgHom := by
    apply Algebra.TensorProduct.ext
    · apply AlgHom.ext
      intro a
      exact (((Algebra.TensorProduct.map e.toAlgHom e.toAlgHom).comp d₀).commutes a).trans
        ((d₁.comp e.toAlgHom).commutes a).symm
    · apply AddMonoidAlgebra.algHom_ext
      intro w
      let x := AddMonoidAlgebra.single w (1 : k)
      let y := AddMonoidAlgebra.single w (1 : J)
      have hx : Coalgebra.comul (R := k) x = x ⊗ₜ[k] x := by
        simp [x, AddMonoidAlgebra.comul_single, Bialgebra.comul_one, Algebra.TensorProduct.one_def]
      have hy : d₁ y = y ⊗ₜ[J] y := by
        change Coalgebra.comul (R := J) (AddMonoidAlgebra.single w (1 : J)) = y ⊗ₜ[J] y
        rw [AddMonoidAlgebra.comul_single (R := J), Bialgebra.comul_one, Algebra.TensorProduct.one_def,
          TensorProduct.map_tmul]
        rfl
      change Algebra.TensorProduct.map e.toAlgHom e.toAlgHom (baseChangeComul J ((1 : J) ⊗ₜ[k] x)) =
        d₁ (e ((1 : J) ⊗ₜ[k] x))
      rw [baseChangeComul_tmul, hx, algebraTensorBaseChangeEquiv_symm_tmul, Algebra.TensorProduct.map_tmul]
      have he : e ((1 : J) ⊗ₜ[k] x) = y := addMonoidAlgebraBaseChangeEquiv_one_tmul_single w
      change e ((1 : J) ⊗ₜ[k] x) ⊗ₜ[J] e ((1 : J) ⊗ₜ[k] x) = d₁ (e ((1 : J) ⊗ₜ[k] x))
      rw [he, hy]
  exact { e.toMulEquiv, e.toLinearEquiv with
    counit_comp := LinearMap.ext fun x => AlgHom.congr_fun hε x
    map_comp_comul := LinearMap.ext fun x => AlgHom.congr_fun hΔ x }

set_option maxHeartbeats 1300000 in
/-- Scalar extension commutes with the literal character-lattice homomorphism
used to enlarge the torus. -/
theorem scalarExtendedTorusBialgEquiv_comp_mapDomain (i : W →+ W') :
    letI : HopfAlgebra J (J ⊗[k] AddMonoidAlgebra k W) := hopfScalarExtension J
    letI : HopfAlgebra J (J ⊗[k] AddMonoidAlgebra k W') := hopfScalarExtension J
    (scalarExtendedTorusBialgEquiv (k := k) (J := J) (W := W')).toAlgEquiv.toAlgHom.comp
      (scalarExtendBialgHom (F := J) (AddMonoidAlgebra.mapDomainBialgHom k i) :
        (J ⊗[k] AddMonoidAlgebra k W) →ₐ[J] (J ⊗[k] AddMonoidAlgebra k W')) =
      (AddMonoidAlgebra.mapDomainBialgHom J i : AddMonoidAlgebra J W →ₐ[J] AddMonoidAlgebra J W').comp
        (scalarExtendedTorusBialgEquiv (k := k) (J := J) (W := W)).toAlgEquiv.toAlgHom := by
  letI : HopfAlgebra J (J ⊗[k] AddMonoidAlgebra k W) := hopfScalarExtension J
  letI : HopfAlgebra J (J ⊗[k] AddMonoidAlgebra k W') := hopfScalarExtension J
  let e := addMonoidAlgebraBaseChangeEquiv k J W
  let e' := addMonoidAlgebraBaseChangeEquiv k J W'
  let j := AddMonoidAlgebra.mapDomainBialgHom k i
  let j' := AddMonoidAlgebra.mapDomainBialgHom J i
  let E := scalarExtendBialgHom (F := J) j
  let E₀ : (J ⊗[k] AddMonoidAlgebra k W) →ₐ[J] (J ⊗[k] AddMonoidAlgebra k W') := E
  let j₀ : AddMonoidAlgebra J W →ₐ[J] AddMonoidAlgebra J W' := j'
  change e'.toAlgHom.comp E₀ = j₀.comp e.toAlgHom
  apply Algebra.TensorProduct.ext
  · apply AlgHom.ext
    intro a
    exact ((e'.toAlgHom.comp E₀).commutes a).trans ((j₀.comp e.toAlgHom).commutes a).symm
  · apply AddMonoidAlgebra.algHom_ext
    intro w
    change e' (E ((1 : J) ⊗ₜ[k] AddMonoidAlgebra.single w (1 : k))) =
      j' (e ((1 : J) ⊗ₜ[k] AddMonoidAlgebra.single w (1 : k)))
    rw [scalarExtendBialgHom_tmul, addMonoidAlgebraBaseChangeEquiv_one_tmul_single]
    have hk : j (AddMonoidAlgebra.single w (1 : k)) = AddMonoidAlgebra.single (i w) (1 : k) :=
      AddMonoidAlgebra.mapDomain_single
    have hJ : j' (AddMonoidAlgebra.single w (1 : J)) = AddMonoidAlgebra.single (i w) (1 : J) :=
      AddMonoidAlgebra.mapDomain_single
    rw [hk, hJ, addMonoidAlgebraBaseChangeEquiv_one_tmul_single]

end EValuesFactorization
