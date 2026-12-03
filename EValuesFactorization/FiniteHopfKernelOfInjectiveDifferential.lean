import EValuesFactorization.HopfKernelLieExact
import EValuesFactorization.GeometricIntegrality
import WideE.HopfSmoothLocus
import Mathlib.RingTheory.Ideal.IdempotentFG

/-! An actual affine Hopf kernel with zero Lie algebra is finite. -/

noncomputable section

open Function WideE

namespace EValuesFactorization

universe u

variable {k H K : Type u} [Field k] [IsAlgClosed k]
  [CommRing H] [HopfAlgebra k H] [CommRing K] [HopfAlgebra k K] [Algebra.FiniteType k K]

set_option maxHeartbeats 1500000 in
/-- If the invariant Lie algebra of a finite-type affine group vanishes,
evaluation at finitely many of its scalar points is faithful. -/
theorem finite_of_zero_hopfInvariantDerivations
    (hLie : ∀ D : hopfInvariantDerivations k K, D = 0) : Module.Finite k K := by
  classical
  let ε := Bialgebra.counitAlgHom k K
  let I := hopfAugmentationIdeal k K
  letI : FiniteDimensional k (HopfCotangent k K) := hopfCotangent_finiteDimensional k K
  letI : IsNoetherianRing K := Algebra.FiniteType.isNoetherianRing k K
  let B := Module.finBasis k (HopfCotangent k K)
  let e := hopfLieVectorInvariantDerivations (k := k) (H := K)
  have hCot (x : HopfCotangent k K) : x = 0 := by
    apply B.repr.injective
    ext i
    have h : B.coord i = 0 := e.injective ((hLie (e (B.coord i))).trans e.map_zero.symm)
    change (B.coord i) x = (B.coord i) 0
    rw [h, LinearMap.zero_apply, LinearMap.zero_apply]
  letI : Subsingleton (HopfCotangent k K) := subsingleton_of_forall_eq 0 hCot
  have hId : IsIdempotentElem I := (Ideal.cotangent_subsingleton_iff I).mp inferInstance
  obtain ⟨a, ha, hI⟩ := (Ideal.isIdempotentElem_iff_of_fg I (IsNoetherian.noetherian I)).mp hId
  have hεa : ε a = 0 := by
    apply RingHom.mem_ker.mp
    change a ∈ I
    rw [hI]
    exact Ideal.subset_span (Set.mem_singleton a)
  let w (p : K →ₐ[k] k) := (hopfTranslation p).symm (1 - a)
  have hOne (p : K →ₐ[k] k) : p (w p) = 1 := by
    rw [← hopfTranslation_counit p, show hopfTranslation p (w p) = 1 - a from (hopfTranslation p).apply_symm_apply _,
      map_sub, map_one, hεa, sub_zero]
  have hKill (p : K →ₐ[k] k) (x : K) (hx : p x = 0) : x * w p = 0 := by
    let T := hopfTranslation p
    apply T.injective
    rw [map_mul, map_zero T, show T (w p) = 1 - a from T.apply_symm_apply _]
    have hz : T x ∈ I := by
      change ε (T x) = 0
      exact (hopfTranslation_counit p x).trans hx
    rw [hI] at hz
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp hz
    rw [← hz, mul_assoc]
    have h : a * (1 - a) = 0 := by rw [mul_sub, mul_one, ha.eq, sub_self]
    rw [h, mul_zero]
  have hSpan : Ideal.span (Set.range w) = ⊤ := Classical.byContradiction fun hn => by
    obtain ⟨m, hm, hLe⟩ := Ideal.exists_le_maximal _ hn
    letI : IsJacobsonRing K := isJacobsonRing_of_finiteType (A := k) (B := K)
    letI : m.IsMaximal := hm
    letI : Field (K ⧸ m) := Ideal.Quotient.field m
    letI : Module.Finite k (K ⧸ m) := finite_of_finite_type_of_isJacobsonRing k (K ⧸ m)
    let l : k ≃ₐ[k] K ⧸ m := AlgEquiv.ofBijective (Algebra.ofId k (K ⧸ m))
      IsAlgClosed.algebraMap_bijective_of_isIntegral
    let p : K →ₐ[k] k := l.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k m)
    have hMem : w p ∈ m := hLe (Ideal.subset_span (Set.mem_range_self p))
    have hZero : p (w p) = 0 := by
      change l.symm (Ideal.Quotient.mk m (w p)) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hMem, map_zero]
    exact one_ne_zero ((hOne p).symm.trans hZero)
  obtain ⟨s, hs, hs'⟩ := (Ideal.span_eq_top_iff_finite (Set.range w)).mp hSpan
  let point (i : ↥s) : K →ₐ[k] k := (hs i.property).choose
  let F : K →ₗ[k] (↥s → k) := LinearMap.pi fun i => (point i).toLinearMap
  have hF : Injective F := (injective_iff_map_eq_zero F).mpr fun x hx => by
    let J : Ideal K := LinearMap.ker (LinearMap.mulLeft K x)
    have hJ : Ideal.span (s : Set K) ≤ J := by
      apply Ideal.span_le.mpr
      intro a ha'
      let i : ↥s := ⟨a, ha'⟩
      have hW : w (point i) = a := (hs i.property).choose_spec
      have hEval : point i x = 0 := congrFun hx i
      apply LinearMap.mem_ker.mpr
      change x * a = 0
      exact hW ▸ hKill (point i) x hEval
    have h1 : (1 : K) ∈ J := hJ (hs'.symm ▸ Submodule.mem_top)
    have h0 := LinearMap.mem_ker.mp h1
    change x * 1 = 0 at h0
    rwa [mul_one] at h0
  exact FiniteDimensional.of_injective F hF

omit [Algebra.FiniteType k K] in
/-- Injectivity of the Lie differential implies finiteness of the actual
scheme-theoretic kernel coordinate algebra. -/
theorem finite_hopfKernel_of_injective_differential [Algebra.FiniteType k H]
    (q : K →ₐc[k] H) (hLie : Injective (hopfInvariantDerivationsMap q)) :
    Module.Finite k (H ⧸ hopfKernelIdeal q) := by
  let J := H ⧸ hopfKernelIdeal q
  letI : HopfAlgebra k J := (hopfKernelIdeal_isHopf q).quotientHopf
  let π := (hopfKernelIdeal_isHopf q).quotientBialgHom
  have hπ : Surjective π := Ideal.Quotient.mkₐ_surjective k (hopfKernelIdeal q)
  letI : Algebra.FiniteType k J := Algebra.FiniteType.of_surjective inferInstance (π : H →ₐ[k] J) hπ
  apply finite_of_zero_hopfInvariantDerivations
  intro D
  apply hopfInvariantDerivationsMap_injective_of_surjective π hπ
  apply hLie
  rw [LieHom.map_zero, LieHom.map_zero]
  exact (hopfInvariantDerivationsMap_exact_kernel q _).mpr ⟨D, rfl⟩

end EValuesFactorization
