import EValuesFactorization.ScalarCoordinateStageTower
import EValuesFactorization.ScalarStageEtale
import EValuesFactorization.EtaleStageSplitting

/-! Scalar models for finite étale algebras on the union of the finite stages. -/

namespace EValuesFactorization

noncomputable section

open Function
open scoped TensorProduct

attribute [local instance 4000] Algebra.toModule Algebra.toSMul finiteCoordinateRing finiteCoordinateScalar

/-- The classification respects an isomorphism of bases over the scalar field. -/
theorem HasScalarEtaleModels.of_algEquiv
    {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (h : HasScalarEtaleModels K B) (e : A ≃ₐ[K] B) : HasScalarEtaleModels K A := by
  intro D _ _ _ _
  letI : Algebra B A := e.symm.toRingEquiv.toRingHom.toAlgebra
  letI : Algebra B D := ((algebraMap A D).comp e.symm.toRingEquiv.toRingHom).toAlgebra
  letI : IsScalarTower B A D := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let e' : B ≃ₐ[B] A := { e.symm.toRingEquiv with commutes' := fun _ => rfl }
  letI : Module.Finite B A := Module.Finite.of_surjective (Algebra.linearMap B A) e'.surjective
  letI : Module.Finite B D := Module.Finite.trans A D
  letI : IsLocalization.Away (1 : B) A := IsLocalization.away_of_isUnit_of_bijective A isUnit_one e'.bijective
  letI : Algebra.Etale B A := Algebra.Etale.of_isLocalization_Away (1 : B)
  letI : Algebra.Etale B D := Algebra.Etale.comp B A D
  obtain ⟨T, ring, scalars, hFinite, hEtale, ⟨g⟩⟩ := h D
  letI : CommRing T := ring
  letI : Algebra K T := scalars
  let v := Algebra.TensorProduct.congr e (AlgEquiv.refl : T ≃ₐ[K] T)
  let u : (A ⊗[K] T) ≃ₐ[A] D :=
    { v.toRingEquiv.trans g.toRingEquiv with
      commutes' := fun a => by
        change g (e a ⊗ₜ[K] (1 : T)) = algebraMap A D a
        exact (g.commutes (e a)).trans (congrArg (algebraMap A D) (e.symm_apply_apply a)) }
  exact ⟨T, ring, scalars, hFinite, hEtale, ⟨u⟩⟩

set_option maxHeartbeats 2300000 in
set_option synthInstance.maxHeartbeats 170000 in
/-- The scalar classification for the finite coordinates passes to their union. -/
theorem SemisimpleTensorCoordinates.scalarCoordinate_hasScalarEtaleModels
    {k K C J : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Field K] [Countable K] [Algebra k K] [CommRing C] [Algebra k C]
    (F : SemisimpleTensorCoordinates k C) (hFactors : ∀ i, GeometricallyFactorial k (F.factor i))
    (s : ℕ → Finset J) (t : ℕ → Finset F.index) (hs : Monotone s) (ht : Monotone t)
    (hJ : ∀ u : Finset J, ∃ n, u ⊆ s n) (hI : ∀ u : Finset F.index, ∃ n, u ⊆ t n)
    (ε : (MvPolynomial J k ⊗[k] C) →ₐ[k] k)
    (hUnits : ∀ u : (AlgebraicClosure K ⊗[k] (MvPolynomial J k ⊗[k] C))ˣ,
      ∃ a : AlgebraicClosure K,
        algebraMap (AlgebraicClosure K) (AlgebraicClosure K ⊗[k] (MvPolynomial J k ⊗[k] C)) a =
          (u : AlgebraicClosure K ⊗[k] (MvPolynomial J k ⊗[k] C))) :
    HasScalarEtaleModels K (K ⊗[k] (MvPolynomial J k ⊗[k] C)) := by
  let P := MvPolynomial J k ⊗[k] C
  let R := K ⊗[k] P
  let q : R →ₐ[K] K := (Algebra.TensorProduct.rid k K K).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id K K) ε)
  letI : Nontrivial R := domain_nontrivial q.toRingHom q.map_zero q.map_one
  let B (n : ℕ) := (scalarCoordinateStageMap (K := K) F.factor (s n) (t n)).range
  have hB : Monotone B := fun _ _ h => scalarCoordinateStage_range_mono F.factor (hs h) (ht h)
  have hCover : (⨆ n, (B n).toSubring) = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨n, hn⟩ := scalarCoordinateStage_cover F.factor F.tensor s t hs ht hJ hI x
    exact (le_iSup (fun n => (B n).toSubring) n) hn
  have hFlat (n : ℕ) : Module.FaithfullyFlat (B n).toSubring R :=
    faithfullyFlat_of_subring_exhaustion (fun n => (B n).toSubring) (fun _ _ h => hB h) hCover n
      (fun m h => scalarCoordinateStage_transition_faithfullyFlat F.factor F.tensor (hs h) (ht h))
  have hStage n : HasScalarEtaleModels K (B n) := by
    let A := finiteValueCoordinateAlgebra F.factor (s n) (t n)
    let i := scalarCoordinateStageMap (K := K) F.factor (s n) (t n)
    let e := AlgEquiv.ofInjective i (scalarCoordinateStageMap_injective F.factor F.tensor (s n) (t n))
    apply HasScalarEtaleModels.of_algEquiv (B := K ⊗[k] A) _ e.symm
    let Ω := AlgebraicClosure K
    let j := scalarCoordinateStageMap (K := Ω) F.factor (s n) (t n)
    have hJ := scalarCoordinateStageMap_injective (K := Ω) F.factor F.tensor (s n) (t n)
    have hU (u : (Ω ⊗[k] A)ˣ) : ∃ a : Ω, algebraMap Ω (Ω ⊗[k] A) a = (u : Ω ⊗[k] A) := by
      obtain ⟨a, ha⟩ := hUnits (Units.map j.toMonoidHom u)
      exact ⟨a, hJ ((j.commutes a).trans ha)⟩
    exact F.finiteCoordinate_scalarEtaleModel (s n) (t n) hFactors
      (ε.comp (finiteValueCoordinateMap F.factor (s n) (t n))) hU
  intro D _ _ _ _
  exact exists_scalar_model_finiteEtale_of_stages B hB hCover hFlat hStage D

end

end EValuesFactorization
