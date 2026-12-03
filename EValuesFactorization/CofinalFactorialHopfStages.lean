import EValuesFactorization.ActualHopfSubalgebraMaps
import EValuesFactorization.IntegralFactorialGroupTransitions

/-! Independently realized factorial Hopf stages suffice for the actual cofinal union. -/

namespace EValuesFactorization

noncomputable section

open Function WideE
open scoped TensorProduct

universe u

attribute [local instance] tensorProduct_isDomain_of_isAlgClosed

variable {k C K : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing C] [HopfAlgebra k C] [IsDomain C] [Field K] [Algebra k K]

/-- A Hopf coordinate stage which is factorial over both the constants
and the scalar field of the final localization. -/
structure IsFactorialHopfStage (K : Type u) [Field K] [Algebra k K] (S : Subalgebra k C) : Prop where
  hopf : IsHopfSubalgebra S
  finiteType : Algebra.FiniteType k S
  factorial : UniqueFactorizationMonoid S
  scalarFactorial : UniqueFactorizationMonoid (K ⊗[k] S)

/-- A factorial affine group realized in the ambient Hopf algebra gives a
factorial stage on its actual image. -/
theorem isFactorialHopfStage_range {B : Type u} [CommRing B] [HopfAlgebra k B] [IsDomain B]
    [Algebra.FiniteType k B] (j : B →ₐc[k] C) (hj : Injective j)
    (hB : UniqueFactorizationMonoid B) (hK : UniqueFactorizationMonoid (K ⊗[k] B)) :
    IsFactorialHopfStage K (j : B →ₐ[k] C).range := by
  let e := AlgEquiv.ofInjective (j : B →ₐ[k] C) hj
  exact ⟨isHopfSubalgebra_bialgHom_range j, (inferInstance : Algebra.FiniteType k B).equiv e,
    e.toMulEquiv.uniqueFactorizationMonoid hB,
    (Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[k] K) e).toMulEquiv.uniqueFactorizationMonoid hK⟩

/-- The unit calculation after scalar extension already forces the units
of the constant Hopf factor to lie in the ground field. -/
theorem constantUnits_of_scalarTensor {K : Type u} [CommRing K] [Nontrivial K] [Algebra k K]
    (hUnits : ∀ u : (K ⊗[k] C)ˣ, ∃ q : K, algebraMap K (K ⊗[k] C) q = (u : K ⊗[k] C)) :
    ∀ u : Cˣ, ∃ c : k, algebraMap k C c = (u : C) := by
  intro u
  let r : C →ₐ[k] K ⊗[k] C := Algebra.TensorProduct.includeRight
  let ε := Bialgebra.counitAlgHom k C
  let p := tensorPoint (AlgHom.id k K) ((Algebra.ofId k K).comp ε)
  obtain ⟨q, hq⟩ := hUnits (Units.map r.toMonoidHom u)
  change q ⊗ₜ[k] (1 : C) = (1 : K) ⊗ₜ[k] (u : C) at hq
  have hEval := congrArg p hq
  simp only [p, tensorPoint_tmul, AlgHom.id_apply, AlgHom.comp_apply,
    Algebra.ofId_apply, map_one, mul_one, one_mul] at hEval
  refine ⟨ε (u : C), ?_⟩
  apply Algebra.TensorProduct.includeRight_injective (A := K) (algebraMap k K).injective
  change (1 : K) ⊗ₜ[k] algebraMap k C (ε (u : C)) = (1 : K) ⊗ₜ[k] (u : C)
  rw [← hq, hEval, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
  exact (TensorProduct.smul_tmul (R := k) (ε (u : C)) (1 : K) (1 : C)).symm

private theorem finiteType_sup_stages (S D : Subalgebra k C)
    (hS : Algebra.FiniteType k S) (hD : Algebra.FiniteType k D) :
    Algebra.FiniteType k (S ⊔ D : Subalgebra k C) := by
  classical
  obtain ⟨s, rfl⟩ := (S.fg_iff_finiteType).mpr hS
  obtain ⟨d, rfl⟩ := (D.fg_iff_finiteType).mpr hD
  exact (Subalgebra.fg_iff_finiteType _).mp ⟨s ∪ d, by rw [Finset.coe_union, Algebra.adjoin_union]⟩

set_option maxHeartbeats 2300000 in
/-- It suffices to realize independent factorial Hopf covers cofinally.
A nested sequence can then be chosen on the actual images, and its
transitions are integral by the calculation of the ambient units. -/
theorem uniqueFactorizationMonoid_tensor_of_cofinalFactorialHopfStages
    (A : ℕ → Subalgebra k C) (hA : ∀ n, Algebra.FiniteType k (A n))
    (hCover : ∀ x : C, ∃ n, x ∈ A n)
    (hGood : ∀ D : Subalgebra k C, Algebra.FiniteType k D →
      ∃ S : Subalgebra k C, D ≤ S ∧ IsFactorialHopfStage K S)
    (hUnits : ∀ u : Cˣ, ∃ c : k, algebraMap k C c = (u : C)) :
    UniqueFactorizationMonoid (K ⊗[k] C) := by
  let Ready := {S : Subalgebra k C // IsFactorialHopfStage K S}
  have hInitial : ∃ S : Ready, A 0 ≤ S.val := by
    obtain ⟨S, h, hS⟩ := hGood (A 0) (hA 0)
    exact ⟨⟨S, hS⟩, h⟩
  have hNext (n : ℕ) (S : Ready) : ∃ D : Ready, S.val ≤ D.val ∧ A (n + 1) ≤ D.val := by
    obtain ⟨D, h, hD⟩ := hGood (S.val ⊔ A (n + 1))
      (finiteType_sup_stages S.val (A (n + 1)) S.property.finiteType (hA (n + 1)))
    exact ⟨⟨D, hD⟩, le_sup_left.trans h, le_sup_right.trans h⟩
  let S : ℕ → Ready := Nat.rec hInitial.choose (fun n S => (hNext n S).choose)
  let B (n : ℕ) := (S n).val
  have hMono : Monotone B := monotone_nat_of_le_succ
    fun n => (hNext n (S n)).choose_spec.1
  have hAB (n : ℕ) : A n ≤ B n := by
    cases n with
    | zero => exact hInitial.choose_spec
    | succ n => exact (hNext n (S n)).choose_spec.2
  letI : ∀ n, HopfAlgebra k (B n) := fun n => (S n).property.hopf.hopfAlgebra
  letI : ∀ n, Algebra.FiniteType k (B n) := fun n => (S n).property.finiteType
  let f {i j : ℕ} (h : i ≤ j) : B i →ₐc[k] B j :=
    hopfSubalgebraInclusion (S i).property.hopf (S j).property.hopf (hMono h)
  have hAll (x : C) : ∃ (n : ℕ) (y : B n), (B n).val y = x := by
    obtain ⟨n, hn⟩ := hCover x
    exact ⟨n, ⟨x, hAB n hn⟩, rfl⟩
  refine uniqueFactorizationMonoid_tensorUnion_of_integralKernelTransitions
    (fun n => ↥(B n)) (fun n => (B n).val) (fun _ => Subtype.val_injective) hAll @f
    (fun h => AlgHom.ext fun x => rfl) ?_ (fun n => (S n).property.scalarFactorial)
  intro i j h
  letI : UniqueFactorizationMonoid (B i) := (S i).property.factorial
  have hInj : Injective (f h) := by
    intro x y he
    apply Subtype.ext
    change (f h x : C) = (f h y : C)
    exact congrArg (fun z : B j => (z : C)) he
  apply isDomain_hopfKernel_of_factorial_constantUnits (f h) hInj
  intro u
  obtain ⟨c, hc⟩ := hUnits (Units.map (B j).val.toMonoidHom u)
  exact ⟨c, Subtype.ext hc⟩

/-- Independently realized factorial covers of the specified nested stages
suffice for factoriality of the actual scalar-extended union. -/
theorem uniqueFactorizationMonoid_tensor_of_realizedFactorialHopfStages_of_constantUnits
    (A : ℕ → Subalgebra k C) (hA : ∀ n, Algebra.FiniteType k (A n))
    (hMono : Monotone A) (hCover : ∀ x : C, ∃ n, x ∈ A n)
    (hRealized : ∀ n, ∃ S : Subalgebra k C, A n ≤ S ∧ IsFactorialHopfStage K S)
    (hUnits : ∀ u : Cˣ, ∃ c : k, algebraMap k C c = (u : C)) :
    UniqueFactorizationMonoid (K ⊗[k] C) := by
  classical
  refine uniqueFactorizationMonoid_tensor_of_cofinalFactorialHopfStages A hA hCover ?_ hUnits
  intro D hD
  obtain ⟨s, rfl⟩ := (D.fg_iff_finiteType).mpr hD
  have hFinite (s : Finset C) : ∃ n, (s : Set C) ⊆ A n := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert x s hx ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨j, hj⟩ := hCover x
      refine ⟨max n j, ?_⟩
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hMono (le_max_right n j) hj
      · exact hMono (le_max_left n j) (hn hy)
  obtain ⟨n, hn⟩ := hFinite s
  obtain ⟨S, h, hS⟩ := hRealized n
  exact ⟨S, ((Algebra.adjoin_le_iff).mpr hn).trans h, hS⟩

/-- Scalar units after extension suffice for the cofinal factorial-stage argument. -/
theorem uniqueFactorizationMonoid_tensor_of_realizedFactorialHopfStages
    (A : ℕ → Subalgebra k C) (hA : ∀ n, Algebra.FiniteType k (A n))
    (hMono : Monotone A) (hCover : ∀ x : C, ∃ n, x ∈ A n)
    (hRealized : ∀ n, ∃ S : Subalgebra k C, A n ≤ S ∧ IsFactorialHopfStage K S)
    (hUnits : ∀ u : (K ⊗[k] C)ˣ, ∃ q : K, algebraMap K (K ⊗[k] C) q = (u : K ⊗[k] C)) :
    UniqueFactorizationMonoid (K ⊗[k] C) :=
  uniqueFactorizationMonoid_tensor_of_realizedFactorialHopfStages_of_constantUnits
    A hA hMono hCover hRealized (constantUnits_of_scalarTensor hUnits)

end

end EValuesFactorization
