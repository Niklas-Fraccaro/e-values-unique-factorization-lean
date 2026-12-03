import WideE.IdentityComponentHopf
import WideE.HopfAntipode
import Mathlib.RingTheory.Bialgebra.Equiv

/-! The components of the prescribed product model of the cyclic quotient. -/

open scoped BigOperators

namespace EValuesFactorization

open WideE

noncomputable section

universe u

section ProductComponents

variable {k H D I : Type u} [Field k] [CommRing H] [CommRing D]
  [HopfAlgebra k H] [Algebra k D] [Fintype I] [DecidableEq I]

private def productComponentIdempotent (e : H ≃ₐ[k] (I → D)) (i : I) : H :=
  e.symm (Pi.single i (1 : D))

set_option maxHeartbeats 850000 in
/-- The fiber of a marked coordinate in a product of connected schemes is
the quotient by the complementary idempotent. -/
theorem exists_equiv_productComponent (e : H ≃ₐ[k] (I → D)) (i : I) :
    ∃ c : QuotientComponent H (productComponentIdempotent e i) ≃ₐ[k] D,
      c.toAlgHom.comp (Ideal.Quotient.mkₐ k _) = (Pi.evalAlgHom k (fun _ : I => D) i).comp e.toAlgHom := by
  let b := productComponentIdempotent e i
  let p := (Pi.evalAlgHom k (fun _ : I => D) i).comp e.toAlgHom
  have hb (j : I) : e b j = (Pi.single i (1 : D) : I → D) j :=
    congrFun (e.apply_symm_apply (Pi.single i (1 : D))) j
  have hKer : Ideal.span {1 - b} = RingHom.ker p.toRingHom := by
    apply le_antisymm
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      apply RingHom.mem_ker.mpr
      change e (1 - b) i = 0
      rw [map_sub, map_one, Pi.sub_apply, Pi.one_apply, hb, Pi.single_eq_same, sub_self]
    · intro a ha
      rw [RingHom.mem_ker] at ha
      change e a i = 0 at ha
      rw [Ideal.mem_span_singleton]
      refine ⟨a, e.injective ?_⟩
      ext j
      rw [map_mul, map_sub, map_one, Pi.mul_apply, Pi.sub_apply, Pi.one_apply, hb]
      by_cases hj : j = i
      · subst j
        rw [ha, mul_zero]
      · rw [Pi.single_eq_of_ne hj, sub_zero, one_mul]
  have hp : Function.Surjective p := by
    intro a
    exact ⟨e.symm (fun _ => a), congrFun (e.apply_symm_apply _) i⟩
  let c := (Ideal.quotientEquivAlgOfEq k hKer).trans (Ideal.quotientKerAlgEquivOfSurjective hp)
  exact ⟨c, AlgHom.ext fun _ => rfl⟩

set_option maxHeartbeats 850000 in
/-- The given product model determines a component presentation with the
same coordinates and no new choice of connected components. -/
abbrev productComponentHopfPresentation [ConnectedSpace (PrimeSpectrum D)]
    (e : H ≃ₐ[k] (I → D)) : ComponentHopfPresentation k H where
  Index := I
  index_finite := inferInstance
  idempotent := productComponentIdempotent e
  complete := by
    have hEntry (i j : I) : e (productComponentIdempotent e i) j = (Pi.single i (1 : D) : I → D) j :=
      congrFun (e.apply_symm_apply (Pi.single i (1 : D))) j
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i
      apply e.injective
      ext j
      rw [map_mul, Pi.mul_apply, hEntry]
      by_cases h : j = i <;> simp [Pi.single_apply, h]
    · intro i j hij
      apply e.injective
      ext a
      rw [map_mul, map_zero, Pi.mul_apply, Pi.zero_apply, hEntry, hEntry]
      by_cases ha : a = i
      · subst a
        rw [Pi.single_eq_same, Pi.single_eq_of_ne hij, mul_zero]
      · rw [Pi.single_eq_of_ne ha, zero_mul]
    · apply e.injective
      ext j
      rw [map_sum, map_one, Finset.sum_apply, Pi.one_apply]
      simp only [hEntry]
      rw [Finset.sum_eq_single j, Pi.single_eq_same]
      · intro a _ ha
        change (Pi.single a (1 : D) : I → D) j = 0
        simp [Pi.single_apply, ha.symm]
      · simp
  connected := fun i =>
    let c := Classical.choose (exists_equiv_productComponent e i)
    let M := (PrimeSpectrum.homeomorphOfRingEquiv c.toRingEquiv).symm
    M.surjective.connectedSpace M.continuous
  inversion := hopfAntipodeAlgHom k H
  inversion_eq := hopfAntipodeAlgHom_toLinearMap

set_option maxHeartbeats 850000 in
/-- The inclusion of the component functions is the literal scalar-valued
inclusion in the given product model. -/
theorem productComponentHopfPresentation_inclusion [IsAlgClosed k]
    [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum D)]
    (e : H ≃ₐ[k] (I → D)) (a : I → k) (i : I) :
    e ((productComponentHopfPresentation e).inclusion a) i = algebraMap k D (a i) := by
  let G := productComponentHopfPresentation e
  let f := ((Pi.evalAlgHom k (fun _ : I => D) i).comp
    (e.toAlgHom.comp G.inclusion)).toLinearMap
  let g := ((Algebra.ofId k D).comp (Pi.evalAlgHom k (fun _ : I => k) i)).toLinearMap
  have h : f = g := by
    apply (Pi.basisFun k I).ext
    intro j
    rw [Pi.basisFun_apply]
    change e (G.inclusion (Pi.single j (1 : k))) i =
      algebraMap k D ((Pi.single j (1 : k) : I → k) i)
    rw [show G.inclusion (Pi.single j (1 : k)) = G.idempotent j from
      componentScalarInclusion_indicator (k := k) G.idempotent G.complete j]
    change e (e.symm (Pi.single j (1 : D))) i = _
    rw [e.apply_symm_apply]
    by_cases hij : i = j
    · subst j
      rw [Pi.single_eq_same, Pi.single_eq_same, map_one]
    · rw [Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hij, map_zero]
  exact DFunLike.congr_fun h a

end ProductComponents

variable {k H D I : Type u} [Field k] [CommRing H] [CommRing D]
  [HopfAlgebra k H] [HopfAlgebra k D] [Fintype I] [DecidableEq I]

set_option maxHeartbeats 1300000 in
/-- A prescribed Hopf projection onto a marked factor identifies that factor
with the identity component, keeping the exact projection map. -/
theorem exists_equiv_productIdentityComponent [IsAlgClosed k] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum D)]
    (e : H ≃ₐ[k] (I → D)) (i : I) (π : H →ₐc[k] D)
    (hπ : ∀ a, π a = e a i) :
    let G := productComponentHopfPresentation e
    letI := G.identityHopf
    ∃ b : G.IdentityComponent ≃ₐc[k] D, ∀ a, b (G.identityQuotient a) = π a := by
  intro G
  let C := G.IdentityComponent
  letI : HopfAlgebra k C := G.identityHopf
  have hProj : π (G.idempotent i) = 1 := by
    rw [hπ]
    change e (e.symm (Pi.single i (1 : D))) i = 1
    rw [e.apply_symm_apply, Pi.single_eq_same]
  have hOne : Bialgebra.counitAlgHom k H (G.idempotent i) = 1 := by
    rw [← DFunLike.congr_fun (BialgHomClass.counitAlgHom_comp π) (G.idempotent i)]
    change Bialgebra.counitAlgHom k D (π (G.idempotent i)) = 1
    rw [hProj, map_one]
  have hIndex : G.identityIndex = i :=
    G.exists_identityIndex.unique G.identityIndex_counit hOne
  obtain ⟨c, hc⟩ := exists_equiv_productComponent e G.identityIndex
  have hC (a : H) : c (G.identityQuotient a) = π a := by
    have h := DFunLike.congr_fun hc a
    change c (G.identityQuotient a) = e a G.identityIndex at h
    exact h.trans ((congrArg (e a) hIndex).trans (hπ a).symm)
  let b : C ≃ₐc[k] D :=
    { c.toLinearEquiv, c.toMulEquiv with
      counit_comp := by
        apply LinearMap.ext
        intro z
        obtain ⟨a, rfl⟩ := G.identityQuotient_surjective z
        change Bialgebra.counitAlgHom k D (c (G.identityQuotient a)) =
          G.identityCounit (G.identityQuotient a)
        rw [hC]
        exact (DFunLike.congr_fun (BialgHomClass.counitAlgHom_comp π) a).trans
          (DFunLike.congr_fun G.identityCounit_comp_quotient a).symm
      map_comp_comul := by
        apply LinearMap.ext
        intro z
        obtain ⟨a, rfl⟩ := G.identityQuotient_surjective z
        change Algebra.TensorProduct.map c.toAlgHom c.toAlgHom
          (G.identityComul (G.identityQuotient a)) = Bialgebra.comulAlgHom k D (c (G.identityQuotient a))
        rw [G.identityComul_quotient, hC]
        have hMap : (Algebra.TensorProduct.map c.toAlgHom c.toAlgHom).comp
            (Algebra.TensorProduct.map G.identityQuotient G.identityQuotient) =
            Algebra.TensorProduct.map (π : H →ₐ[k] D) (π : H →ₐ[k] D) := by
          rw [← Algebra.TensorProduct.map_comp, show c.toAlgHom.comp G.identityQuotient =
            (π : H →ₐ[k] D) from AlgHom.ext hC]
        exact (DFunLike.congr_fun hMap (Bialgebra.comulAlgHom k H a)).trans
          (DFunLike.congr_fun (BialgHomClass.map_comp_comulAlgHom π) a) }
  exact ⟨b, hC⟩

end

end EValuesFactorization
