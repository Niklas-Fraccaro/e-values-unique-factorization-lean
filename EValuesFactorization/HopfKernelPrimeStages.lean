import EValuesFactorization.IntegralKernelTransitions
import EValuesFactorization.PrimeTransitionFactorial
import EValuesFactorization.TensorFactorialUnion
import WideE.AffineGroupQuotient

/-! Factoriality of the base-changed union using the actual Hopf transitions. -/

namespace EValuesFactorization

noncomputable section

open Function WideE
open scoped TensorProduct

universe u

attribute [local instance] tensorProduct_isDomain_of_isAlgClosed

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- A dominant map with integral kernel preserves prime elements after base
change on the constants. The primes can themselves have coefficients in the
larger ring. -/
theorem prime_tensor_hopf_inclusion_of_integralKernel
    {k K A S : Type u} [Field k] [IsAlgClosed k]
    [CommRing K] [Algebra k K] [CommRing A] [CommRing S] [IsDomain S]
    [HopfAlgebra k A] [HopfAlgebra k S] [Algebra.FiniteType k A] [Algebra.FiniteType k S]
    (f : A →ₐc[k] S) (hf : Injective f) (hKernel : IsDomain (S ⧸ hopfKernelIdeal f))
    {p : K ⊗[k] A} (hp : Prime p) :
    Prime (Algebra.TensorProduct.map (AlgHom.id k K) (f : A →ₐ[k] S) p) := by
  let F : A →ₐ[k] S := f
  letI : Algebra A S := F.toRingHom.toAlgebra
  letI : IsScalarTower k A S := IsScalarTower.of_algHom F
  letI : HopfAlgebra k (S ⧸ hopfKernelIdeal f) := (hopfKernelIdeal_isHopf f).quotientHopf
  letI : IsDomain (S ⧸ hopfKernelIdeal f) := hKernel
  let T := regularKernelTorsor f (affineGroupQuotient_faithfullyFlat f hf)
  let B := A ⊗[k] K
  let e₀ : K ⊗[k] A ≃ₐ[k] B := Algebra.TensorProduct.comm k K A
  let e₁ : B ⊗[A] S ≃ₐ[k] K ⊗[k] S :=
    ((Algebra.TensorProduct.comm A B S).restrictScalars k).trans
      (((Algebra.TensorProduct.cancelBaseChange k A A S K).restrictScalars k).trans
        (Algebra.TensorProduct.comm k S K))
  have h := affineHopfTorsor_prime_map_of_integralKernel (T.baseChange (A := B))
    (prime_image_ringEquiv e₀.toRingEquiv hp)
  have he (x : K ⊗[k] A) : e₁ (algebraMap B (B ⊗[A] S) (e₀ x)) =
      Algebra.TensorProduct.map (AlgHom.id k K) F x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul c a =>
      change (Algebra.TensorProduct.comm k S K)
        ((Algebra.TensorProduct.cancelBaseChange k A A S K) ((1 : S) ⊗ₜ[A] (a ⊗ₜ[k] c))) =
        Algebra.TensorProduct.map (AlgHom.id k K) F (c ⊗ₜ[k] a)
      rw [Algebra.TensorProduct.cancelBaseChange_tmul, Algebra.TensorProduct.comm_tmul,
        Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Algebra.smul_def, mul_one]
      rfl
  have h' : Prime (e₁ (algebraMap B (B ⊗[A] S) (e₀ p))) := prime_image_ringEquiv e₁.toRingEquiv h
  rwa [he] at h'

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- The factoriality criterion for an exhaustive tower of finite-type Hopf
domains uses connected transition kernels in place of product splittings. -/
theorem uniqueFactorizationMonoid_tensorUnion_of_integralKernelTransitions
    {k K C : Type u} [Field k] [IsAlgClosed k] [Field K] [Algebra k K]
    [CommRing C] [IsDomain C] [Algebra k C] {ι : Type*} [SemilatticeSup ι]
    (S : ι → Type u) [∀ i, CommRing (S i)] [∀ i, IsDomain (S i)]
    [∀ i, HopfAlgebra k (S i)] [∀ i, Algebra.FiniteType k (S i)]
    (j : ∀ i, S i →ₐ[k] C) (hj : ∀ i, Injective (j i))
    (hCover : ∀ x : C, ∃ i y, j i y = x)
    (f : ∀ {i l : ι}, i ≤ l → S i →ₐc[k] S l)
    (hf : ∀ {i l : ι} (h : i ≤ l), (j l).comp (f h : S i →ₐ[k] S l) = j i)
    (hKernel : ∀ {i l : ι} (h : i ≤ l), IsDomain (S l ⧸ hopfKernelIdeal (f h)))
    (factorial : ∀ i, UniqueFactorizationMonoid (K ⊗[k] S i)) :
    UniqueFactorizationMonoid (K ⊗[k] C) := by
  letI : IsDomain (K ⊗[k] C) := tensorProduct_isDomain_of_isAlgClosed
  let J (i : ι) := Algebra.TensorProduct.map (AlgHom.id k K) (j i)
  let A (i : ι) := (J i).range.toSubring
  let e (i : ι) : K ⊗[k] S i ≃ₐ[k] (J i).range := by
    apply AlgEquiv.ofInjective
    change Injective (J i).toLinearMap
    have heq : (J i).toLinearMap = TensorProduct.map (LinearMap.id : K →ₗ[k] K)
        (j i).toLinearMap := TensorProduct.ext' fun _ _ => rfl
    rw [heq]
    exact TensorProduct.map_injective_of_flat_flat _ _ injective_id (hj i)
  let g {i l : ι} (h : i ≤ l) :=
    Algebra.TensorProduct.map (AlgHom.id k K) (f h : S i →ₐ[k] S l)
  have hg {i l : ι} (h : i ≤ l) (x : K ⊗[k] S i) : J l (g h x) = J i x := by
    suffices heq : (J l).comp (g h) = J i from DFunLike.congr_fun heq x
    rw [show (J l).comp (g h) = Algebra.TensorProduct.map
      ((AlgHom.id k K).comp (AlgHom.id k K)) ((j l).comp (f h : S i →ₐ[k] S l)) from
      (Algebra.TensorProduct.map_comp _ _ _ _).symm, hf, AlgHom.id_comp]
  have hA : Monotone A := by
    rintro i j h x ⟨y, rfl⟩
    exact ⟨g h y, hg h y⟩
  have hAll (x : K ⊗[k] C) : ∃ i, x ∈ A i := by
    induction x using TensorProduct.induction_on with
    | zero =>
      obtain ⟨i, _, _⟩ := hCover 0
      exact ⟨i, (A i).zero_mem⟩
    | tmul a b =>
      obtain ⟨i, y, rfl⟩ := hCover b
      exact ⟨i, a ⊗ₜ[k] y, rfl⟩
    | add x y hx hy =>
      obtain ⟨i, hi⟩ := hx
      obtain ⟨l, hl⟩ := hy
      exact ⟨i ⊔ l, (A (i ⊔ l)).add_mem (hA le_sup_left hi) (hA le_sup_right hl)⟩
  refine uniqueFactorizationMonoid_of_primeStageTransitions A hA hAll
    (fun i => (e i).toMulEquiv.uniqueFactorizationMonoid (factorial i)) ?_
  intro i l h p hp
  obtain ⟨x, rfl⟩ := (e i).surjective p
  have hx : Prime x := (MulEquiv.prime_iff (e i).toMulEquiv).mp hp
  have hf' : Injective (f h) := by
    intro a b hab
    apply hj i
    rw [← hf h]
    exact congrArg (j l) hab
  have hy : Prime (g h x) := prime_tensor_hopf_inclusion_of_integralKernel (f h) hf' (hKernel h) hx
  have hIncl : Subring.inclusion (hA h) (e i x) = e l (g h x) :=
    Subtype.ext (hg h x).symm
  rw [hIncl]
  exact prime_image_ringEquiv (e l).toRingEquiv hy

end

end EValuesFactorization
