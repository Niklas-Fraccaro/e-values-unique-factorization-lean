import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.TensorProduct.Basic

/-! Scalar extension commutes with the finite tensor product of commutative algebras. -/

noncomputable section

open scoped TensorProduct BigOperators

namespace EValuesFactorization

open PiTensorProduct

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
  {A : ι → Type*} [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)]

/-- The algebra map induced by maps from every factor into a commutative algebra. -/
def finiteTensorLift {D : Type*} [CommRing D] [Algebra R D]
    (f : ∀ i, A i →ₐ[R] D) : (⨂[R] i, A i) →ₐ[R] D :=
  PiTensorProduct.liftAlgHom
    ((MultilinearMap.mkPiAlgebra R ι D).compLinearMap fun i => (f i).toLinearMap)
    (by simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
      Pi.one_apply, AlgHom.toLinearMap_apply, map_one, Finset.prod_const_one])
    (by intro x y; simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
      Pi.mul_apply, AlgHom.toLinearMap_apply, map_mul, Finset.prod_mul_distrib])

omit [DecidableEq ι] in
@[simp] theorem finiteTensorLift_tprod {D : Type*} [CommRing D] [Algebra R D]
    (f : ∀ i, A i →ₐ[R] D) (x : ∀ i, A i) :
    finiteTensorLift f (PiTensorProduct.tprod R x) = ∏ i, f i (x i) := by
  simp [finiteTensorLift, MultilinearMap.mkPiAlgebra_apply]

@[simp] theorem finiteTensorLift_single {D : Type*} [CommRing D] [Algebra R D]
    (f : ∀ i, A i →ₐ[R] D) (i : ι) (a : A i) :
    finiteTensorLift f (PiTensorProduct.singleAlgHom i a) = f i a := by
  change finiteTensorLift f (PiTensorProduct.tprod R (MonoidHom.mulSingle A i a)) = _
  rw [finiteTensorLift_tprod, Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.mulSingle_eq_of_ne hj]
  · simp

section Congruence

variable {A' : ι → Type*} [∀ i, CommRing (A' i)] [∀ i, Algebra R (A' i)]

/-- Factorwise algebra equivalences induce an equivalence of the finite tensor products. -/
def finiteTensorCongr (e : ∀ i, A i ≃ₐ[R] A' i) : (⨂[R] i, A i) ≃ₐ[R] (⨂[R] i, A' i) := by
  let f : (⨂[R] i, A i) →ₐ[R] (⨂[R] i, A' i) :=
    finiteTensorLift fun i => (PiTensorProduct.singleAlgHom i).comp (e i).toAlgHom
  let g : (⨂[R] i, A' i) →ₐ[R] (⨂[R] i, A i) :=
    finiteTensorLift fun i => (PiTensorProduct.singleAlgHom i).comp (e i).symm.toAlgHom
  refine AlgEquiv.ofAlgHom f g ?_ ?_
  · apply PiTensorProduct.algHom_ext
    intro i
    apply AlgHom.ext
    intro x
    change f (g (PiTensorProduct.singleAlgHom i x)) = PiTensorProduct.singleAlgHom i x
    simp only [f, g, finiteTensorLift_single, AlgHom.comp_apply, AlgEquiv.coe_algHom,
      AlgEquiv.apply_symm_apply]
  · apply PiTensorProduct.algHom_ext
    intro i
    apply AlgHom.ext
    intro x
    change g (f (PiTensorProduct.singleAlgHom i x)) = PiTensorProduct.singleAlgHom i x
    simp only [f, g, finiteTensorLift_single, AlgHom.comp_apply, AlgEquiv.coe_algHom,
      AlgEquiv.symm_apply_apply]

@[simp] theorem finiteTensorCongr_single (e : ∀ i, A i ≃ₐ[R] A' i) (i : ι) (x : A i) :
    finiteTensorCongr e (PiTensorProduct.singleAlgHom i x) = PiTensorProduct.singleAlgHom i (e i x) := by
  change finiteTensorLift (fun j => (PiTensorProduct.singleAlgHom j).comp (e j).toAlgHom)
    (PiTensorProduct.singleAlgHom i x) = _
  rw [finiteTensorLift_single]
  rfl

end Congruence

section ScalarExtension

variable (S : Type*) [CommRing S] [Algebra R S]

local notation "A₀" => (⨂[R] i, A i)
local notation "P" => (fun i => S ⊗[R] A i)
local notation "A₁" => (⨂[S] i, P i)

private def scalarExtensionFactor (i : ι) : A i →ₐ[R] A₁ :=
  ((PiTensorProduct.singleAlgHom (R := S) (A := P) i).restrictScalars R).comp
    Algebra.TensorProduct.includeRight

/-- The canonical map from the scalar extension of the tensor product to
the tensor product of the extended factors. -/
def finiteTensorBaseChange (A : ι → Type*) [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)] :
    (S ⊗[R] (⨂[R] i, A i)) →ₐ[S] (⨂[S] i, S ⊗[R] A i) :=
  Algebra.TensorProduct.lift (Algebra.ofId S _) (finiteTensorLift (scalarExtensionFactor (A := A) S))
    (fun _ _ => Commute.all _ _)

private def tensorOfExtendedFactors : A₁ →ₐ[S] S ⊗[R] A₀ :=
  finiteTensorLift fun i =>
    Algebra.TensorProduct.map (AlgHom.id S S) (PiTensorProduct.singleAlgHom (R := R) (A := A) i)

@[simp] theorem finiteTensorBaseChange_include {i : ι} (a : A i) :
    finiteTensorBaseChange S A ((1 : S) ⊗ₜ[R] PiTensorProduct.singleAlgHom i a) =
      PiTensorProduct.singleAlgHom (R := S) (A := P) i ((1 : S) ⊗ₜ[R] a) := by
  simp only [finiteTensorBaseChange, Algebra.TensorProduct.lift_tmul, map_one, one_mul,
    finiteTensorLift_single]
  rfl

private theorem extendedFactors_include {i : ι} (a : A i) :
    tensorOfExtendedFactors (A := A) S
      (PiTensorProduct.singleAlgHom (R := S) (A := P) i ((1 : S) ⊗ₜ[R] a)) =
        (1 : S) ⊗ₜ[R] PiTensorProduct.singleAlgHom (R := R) (A := A) i a := by
  simp only [tensorOfExtendedFactors, finiteTensorLift_single, Algebra.TensorProduct.map_tmul,
    AlgHom.id_apply]

/-- Scalar extension distributes over finite tensor products of commutative algebras. -/
def finiteTensorBaseChangeEquiv :
    S ⊗[R] A₀ ≃ₐ[S] A₁ := by
  let f := finiteTensorBaseChange (R := R) S A
  let g := tensorOfExtendedFactors (R := R) (A := A) S
  have hfg : f.comp g = AlgHom.id S A₁ := by
    apply PiTensorProduct.algHom_ext
    intro i
    let j := PiTensorProduct.singleAlgHom (R := S) (A := P) i
    apply Algebra.TensorProduct.ext
    · exact AlgHom.ext fun a => (((f.comp g).comp j).commutes a).trans
        (((AlgHom.id S A₁).comp j).commutes a).symm
    · apply AlgHom.ext
      intro a
      change f (g (PiTensorProduct.singleAlgHom (R := S) (A := P) i ((1 : S) ⊗ₜ[R] a))) =
        PiTensorProduct.singleAlgHom (R := S) (A := P) i ((1 : S) ⊗ₜ[R] a)
      rw [extendedFactors_include S, finiteTensorBaseChange_include S]
  have hgf : g.comp f = AlgHom.id S (S ⊗[R] A₀) := by
    apply Algebra.TensorProduct.ext
    · exact AlgHom.ext fun a => ((g.comp f).commutes a).trans
        ((AlgHom.id S (S ⊗[R] A₀)).commutes a).symm
    · apply PiTensorProduct.algHom_ext (R := R) (A := A)
      intro i
      apply AlgHom.ext
      intro a
      change g (f ((1 : S) ⊗ₜ[R] PiTensorProduct.singleAlgHom (R := R) (A := A) i a)) = _
      rw [finiteTensorBaseChange_include S, extendedFactors_include S]
      rfl
  exact AlgEquiv.ofAlgHom f g hfg hgf

@[simp] theorem finiteTensorBaseChangeEquiv_include {i : ι} (a : A i) :
    finiteTensorBaseChangeEquiv (A := A) S
      ((1 : S) ⊗ₜ[R] PiTensorProduct.singleAlgHom (R := R) (A := A) i a) =
      PiTensorProduct.singleAlgHom (R := S) (A := P) i ((1 : S) ⊗ₜ[R] a) := by
  change finiteTensorBaseChange (R := R) S A
    ((1 : S) ⊗ₜ[R] PiTensorProduct.singleAlgHom (R := R) (A := A) i a) = _
  exact finiteTensorBaseChange_include (R := R) S a

@[simp] theorem finiteTensorBaseChangeEquiv_symm_single {i : ι} (x : S ⊗[R] A i) :
    (finiteTensorBaseChangeEquiv (A := A) S).symm
      (PiTensorProduct.singleAlgHom (R := S) (A := P) i x) =
      Algebra.TensorProduct.map (AlgHom.id S S) (PiTensorProduct.singleAlgHom (R := R) (A := A) i) x := by
  change tensorOfExtendedFactors (R := R) (A := A) S
    (PiTensorProduct.singleAlgHom (R := S) (A := P) i x) = _
  simp only [tensorOfExtendedFactors, finiteTensorLift_single]

end ScalarExtension

end EValuesFactorization
