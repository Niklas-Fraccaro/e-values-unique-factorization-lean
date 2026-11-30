import EValuesFactorization.InvertibleIdeal
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.RingTheory.TensorProduct.Basic

/-! The fractional-ideal description of rank-one projective modules. -/

noncomputable section

namespace EValuesFactorization

open FractionalIdeal
open scoped TensorProduct nonZeroDivisors

variable {R F M : Type*} [CommRing R] [IsDomain R] [Field F] [Algebra R F]
  [IsFractionRing R F] [AddCommGroup M] [Module R M] [Module.Finite R M]
  [Module.Projective R M]

/-- A finite projective module that becomes one-dimensional over the fraction
field is represented by an invertible fractional ideal. -/
theorem exists_invertible_fractionalIdeal_of_projective_rankOne
    (e : (F ⊗[R] M) ≃ₗ[F] F) :
    ∃ I : FractionalIdeal R⁰ F, IsUnit I ∧ Nonempty (M ≃ₗ[R] (I : Submodule R F)) := by
  classical
  obtain ⟨s, hs⟩ := Module.Projective.out (R := R) (P := M)
  let f : M →ₗ[R] F := (e.toLinearMap.restrictScalars R).comp (TensorProduct.mk R F M 1)
  let g (i : M) : (F ⊗[R] M) →ₗ[F] F :=
    ((Algebra.linearMap R F).comp ((Finsupp.lapply i).comp s)).liftBaseChange F
  let b (i : M) : F := g i (e.symm 1)
  have hPair (i x : M) : f x * b i = algebraMap R F (s x i) := by
    have hTensor : f x • e.symm 1 = (1 : F) ⊗ₜ[R] x := by
      rw [← map_smul, smul_eq_mul, mul_one]
      exact e.symm_apply_apply ((1 : F) ⊗ₜ[R] x)
    calc
      f x * b i = g i (f x • e.symm 1) := (map_smul (g i) (f x) (e.symm 1)).symm
      _ = algebraMap R F (s x i) := by
        rw [hTensor]
        dsimp only [g]
        rw [LinearMap.liftBaseChange_one_tmul]
        rfl
  have hInject : Function.Injective f := by
    intro x y hxy
    apply hs.injective
    ext i
    apply IsFractionRing.injective R F
    rw [← hPair, ← hPair, hxy]
  have hRange : Function.Surjective f.rangeRestrict := by
    rintro ⟨y, ⟨x, hx⟩⟩
    exact ⟨x, Subtype.ext hx⟩
  have hFG : (LinearMap.range f).FG :=
    Module.Finite.iff_fg.mp (Module.Finite.of_surjective f.rangeRestrict hRange)
  let I : FractionalIdeal R⁰ F := ⟨LinearMap.range f, isFractional_of_fg hFG⟩
  have hMem (x : M) : f x ∈ I := ⟨x, rfl⟩
  have hNonzero : ∃ x : M, f x ≠ 0 := by
    apply Classical.byContradiction
    intro h
    push_neg at h
    have hVanishing (t : F ⊗[R] M) : e t = 0 := by
      induction t using TensorProduct.induction_on with
      | zero => exact map_zero e
      | tmul a x =>
          have ht : a • ((1 : F) ⊗ₜ[R] x) = a ⊗ₜ[R] x := by
            rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
          rw [← ht, map_smul, show e ((1 : F) ⊗ₜ[R] x) = f x from rfl, h x, smul_zero]
      | add u v hu hv => rw [map_add, hu, hv, add_zero]
    exact one_ne_zero ((e.apply_symm_apply 1).symm.trans (hVanishing (e.symm 1)))
  obtain ⟨x, hx⟩ := hNonzero
  have hI : I ≠ 0 := by
    intro h
    have hxI := hMem x
    rw [h] at hxI
    exact hx ((mem_zero_iff R⁰).mp hxI)
  have hb (i : M) : b i ∈ 1 / I := by
    apply (mem_div_iff_of_nonzero hI).mpr
    rintro _ ⟨y, rfl⟩
    rw [mul_comm, hPair]
    exact coe_mem_one R⁰ _
  have hSplit : ∑ i ∈ (s x).support, (s x i) • i = x := by
    simpa only [Finsupp.linearCombination_apply, Finsupp.sum, id_eq] using hs x
  have hTrace : ∑ i ∈ (s x).support, f i * b i = 1 := by
    apply mul_left_cancel₀ hx
    calc
      f x * (∑ i ∈ (s x).support, f i * b i) =
          ∑ i ∈ (s x).support, f x * (f i * b i) := Finset.mul_sum _ _ _
      _ = ∑ i ∈ (s x).support, f ((s x i) • i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [show f x * (f i * b i) = (f x * b i) * f i by ring, hPair,
          ← Algebra.smul_def, ← map_smul]
      _ = f x * 1 := by rw [← map_sum, hSplit, mul_one]
  refine ⟨I, ?_, ⟨LinearEquiv.ofInjective f hInject⟩⟩
  apply isUnit_of_mul_eq_one I (1 / I)
  apply le_antisymm mul_one_div_le_one
  have hSum : (∑ i ∈ (s x).support, f i * b i) ∈ I * (1 / I) :=
    ((I * (1 / I) : FractionalIdeal R⁰ F) : Submodule R F).sum_mem
      fun i _ => mul_mem_mul (hMem i) (hb i)
  have hOne : (1 : F) ∈ I * (1 / I) := hTrace ▸ hSum
  calc
    (1 : FractionalIdeal R⁰ F) = spanSingleton R⁰ (1 : F) := spanSingleton_one.symm
    _ ≤ I * (1 / I) := spanSingleton_le_iff_mem.mpr hOne

/-- Finite projective modules of generic rank one over a UFD are free of rank one. -/
theorem projective_rankOne_nonempty_linearEquiv [UniqueFactorizationMonoid R]
    (e : (F ⊗[R] M) ≃ₗ[F] F) : Nonempty (R ≃ₗ[R] M) := by
  obtain ⟨I, hI, ⟨hM⟩⟩ := exists_invertible_fractionalIdeal_of_projective_rankOne e
  obtain ⟨hR⟩ := fractionalIdeal_nonempty_linearEquiv_of_isUnit hI
  exact ⟨hR.trans hM.symm⟩

namespace TateDisk

open NNReal Polynomial

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {r : ℝ≥0} [Fact (0 < r)]

/-- Every finite projective line module over the fixed-radius Tate–Laurent
logarithmic algebra is free of rank one. -/
theorem laurentLog_projective_rankOne_nonempty_linearEquiv
    (L : Type*) [CommRing L] [Algebra (TateDisk K r) L]
    [IsLocalization.Away (coordinate (K := K) r) L]
    {Q N : Type*} [Field Q] [Algebra L[X] Q] [IsFractionRing L[X] Q]
    [AddCommGroup N] [Module L[X] N] [Module.Finite L[X] N] [Module.Projective L[X] N]
    (hRank : Module.finrank Q (Q ⊗[L[X]] N) = 1) : Nonempty (L[X] ≃ₗ[L[X]] N) := by
  letI := isDomain_laurent (K := K) (r := r) L
  letI := uniqueFactorizationMonoid_laurentLog (K := K) (r := r) L
  obtain ⟨b⟩ := (finrank_eq_one_iff Unit).mp hRank
  exact projective_rankOne_nonempty_linearEquiv (b.equivFun.trans (LinearEquiv.funUnique Unit Q Q))

end TateDisk

end EValuesFactorization
