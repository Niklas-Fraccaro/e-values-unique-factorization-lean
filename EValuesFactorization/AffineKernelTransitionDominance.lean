import EValuesFactorization.HopfDominantDifferential
import EValuesFactorization.HopfKernelLieExact
import EValuesFactorization.HopfSemisimpleLift
import EValuesFactorization.ReductiveKernelTransition
import EValuesFactorization.UnitriangularLieSolvable
import EValuesFactorization.UnitriangularTransitionCriterion

/-! Compatible unitriangular kernels of reductive quotients have dominant transitions. -/

namespace EValuesFactorization

noncomputable section

open Function LieAlgebra WideE

universe u v w

section Naturality

variable {k A B C : Type u} [Field k]
  [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B] [CommRing C] [HopfAlgebra k C]

/-- Invariant derivation pullback is contravariantly functorial. -/
theorem hopfInvariantDerivationsMap_comp_apply
    (f : A →ₐc[k] B) (g : B →ₐc[k] C) (D : hopfInvariantDerivations k C) :
    hopfInvariantDerivationsMap (g.comp f) D =
      hopfInvariantDerivationsMap f (hopfInvariantDerivationsMap g D) := by
  apply hopfInvariantDerivations_ext
  intro x
  rw [hopfInvariantDerivationsMap_counit, hopfInvariantDerivationsMap_counit,
    hopfInvariantDerivationsMap_counit]
  rfl

end Naturality

section Dominance

variable {k Q A S B : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing Q] [HopfAlgebra k Q] [Algebra.FiniteType k Q]
  [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]
  [CommRing S] [HopfAlgebra k S] [Algebra.FiniteType k S]
  [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B] [IsDomain B]
  {ι : Type v} {κ : Type w} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

set_option maxHeartbeats 1700000 in
/-- A commuting square with a reductive upper quotient and unitriangular
actual kernels gives a dominant kernel transition when central quotient
tangents are semisimple and smaller kernel tangents are nilpotent in the
specified faithful representations. -/
theorem hopfKernelMap_injective_of_reductive_quotient
    (q : Q →ₐc[k] A) (p : S →ₐc[k] B) (i : A →ₐc[k] B) (r : Q →ₐc[k] S)
    (hSquare : i.comp q = p.comp r) (hi : Injective i) (hp : Injective p)
    (J : LieIdeal k (hopfInvariantDerivations k S)) [IsKilling k J]
    (hJ : IsCompl J (center k (hopfInvariantDerivations k S)))
    (U : FiniteHopfMatrix k S ι) (hU : U.Generates)
    (hCentral : ∀ D ∈ center k (hopfInvariantDerivations k S),
      Module.End.IsSemisimple (Matrix.toLinAlgEquiv' (hopfLieMatrix U.matrix.val D)))
    (V : FiniteHopfMatrix k A κ) (hV : V.Generates)
    (hNil : ∀ D : hopfInvariantDerivations k A, hopfInvariantDerivationsMap q D = 0 →
      IsNilpotent (hopfLieMatrix V.matrix.val D))
    {n m : ℕ} :
    let K := A ⧸ hopfKernelIdeal q
    let L := B ⧸ hopfKernelIdeal p
    letI : HopfAlgebra k K := (hopfKernelIdeal_isHopf q).quotientHopf
    letI : HopfAlgebra k L := (hopfKernelIdeal_isHopf p).quotientHopf
    ∀ (_ : UnitriangularHopfPresentation k K n) (_ : UnitriangularHopfPresentation k L m),
      Injective (hopfKernelMap q p i r hSquare) := by
  intro K L P₁ P₂
  letI : HopfAlgebra k K := (hopfKernelIdeal_isHopf q).quotientHopf
  letI : HopfAlgebra k L := (hopfKernelIdeal_isHopf p).quotientHopf
  let π := (hopfKernelIdeal_isHopf q).quotientBialgHom
  let π' := (hopfKernelIdeal_isHopf p).quotientBialgHom
  let ψ := hopfKernelMap q p i r hSquare
  let f := hopfInvariantDerivationsMap i
  let q₁ := hopfInvariantDerivationsMap q
  let q₂ := hopfInvariantDerivationsMap p
  letI : FiniteDimensional k (HopfCotangent k A) := hopfCotangent_finiteDimensional k A
  letI : FiniteDimensional k (HopfCotangent k S) := hopfCotangent_finiteDimensional k S
  letI : FiniteDimensional k (hopfInvariantDerivations k A) :=
    (hopfLieVectorInvariantDerivations (k := k) (H := A)).finiteDimensional
  letI : FiniteDimensional k (hopfInvariantDerivations k S) :=
    (hopfLieVectorInvariantDerivations (k := k) (H := S)).finiteDimensional
  have hf : Surjective f := hopfInvariantDerivationsMap_surjective_of_injective i hi
  have hq₂ : Surjective q₂ := hopfInvariantDerivationsMap_surjective_of_injective p hp
  have hSq (D : hopfInvariantDerivations k B) :
      q₁ (f D) = hopfInvariantDerivationsMap r (q₂ D) := by
    rw [← hopfInvariantDerivationsMap_comp_apply, ← hopfInvariantDerivationsMap_comp_apply, hSquare]
  have hKer : q₂.ker.map f ≤ q₁.ker := by
    intro x hx
    obtain ⟨d, rfl⟩ := LieIdeal.mem_map_of_surjective hf hx
    apply LieHom.mem_ker.mpr
    rw [hSq, LieHom.mem_ker.mp d.property, LieHom.map_zero]
  have hExact := hopfInvariantDerivationsMap_exact_kernel q
  have hExact' := hopfInvariantDerivationsMap_exact_kernel p
  let ρ := hopfInvariantDerivationsMap π
  let ρ' := hopfInvariantDerivationsMap π'
  let τ : hopfInvariantDerivations k K →ₗ⁅k⁆ q₁.ker :=
    { toLinearMap := ρ.toLinearMap.codRestrict q₁.ker.toSubmodule
        (fun x => LieHom.mem_ker.mpr ((hExact (ρ x)).mpr ⟨x, rfl⟩))
      map_lie' := fun {_ _} => Subtype.ext (ρ.map_lie _ _) }
  have hτ : Surjective τ := by
    intro x
    obtain ⟨y, hy⟩ := (hExact x.val).mp (LieHom.mem_ker.mp x.property)
    exact ⟨y, Subtype.ext hy⟩
  letI : IsSolvable (hopfInvariantDerivations k K) := P₁.lie_isSolvable
  letI : IsSolvable q₁.ker := hτ.lieAlgebra_isSolvable
  have hLift (z : hopfInvariantDerivations k S) (hz : z ∈ center k (hopfInvariantDerivations k S)) :
      ∃ d : hopfInvariantDerivations k B, q₂ d = z ∧ (f d ∈ q₁.ker → f d = 0) := by
    obtain ⟨d, hd, hSemi⟩ := exists_semisimple_tangent_lift p hq₂ U hU (V.map i) z (hCentral z hz)
    refine ⟨d, hd, fun h => ?_⟩
    rw [FiniteHopfMatrix.map_tangent] at hSemi
    let E : Matrix κ κ k ≃ₐ[k] Module.End k (κ → k) := Matrix.toLinAlgEquiv'
    have hZ := Module.End.eq_zero_of_isNilpotent_isSemisimple
      ((hNil (f d) (LieHom.mem_ker.mp h)).map E.toAlgHom) hSemi
    apply hopfLieMatrixHom_injective V.matrix.val V.comul hV
    apply E.injective
    rw [LieHom.map_zero, map_zero]
    exact hZ
  have hψSq : ψ.comp π = π'.comp i :=
    BialgHom.ext fun x => hopfKernelMap_apply q p i r hSquare x
  apply (unitriangularHopfMap_injective_iff_differential_surjective P₁ P₂ ψ).mpr
  intro x
  have hx : ρ x ∈ q₁.ker :=
    LieHom.mem_ker.mpr ((hExact (ρ x)).mpr ⟨x, rfl⟩)
  obtain ⟨y, hy, hxy⟩ := exists_lieKernel_lift_of_reductive_quotient f q₂ q₁ hf hq₂ hKer J hJ hLift (ρ x) hx
  obtain ⟨z, hz⟩ := (hExact' y).mp (LieHom.mem_ker.mp hy)
  have hπ : Surjective π := Ideal.Quotient.mkₐ_surjective k (hopfKernelIdeal q)
  refine ⟨z, hopfInvariantDerivationsMap_injective_of_surjective π hπ ?_⟩
  calc
    ρ (hopfInvariantDerivationsMap ψ z) = hopfInvariantDerivationsMap (ψ.comp π) z :=
      (hopfInvariantDerivationsMap_comp_apply π ψ z).symm
    _ = hopfInvariantDerivationsMap (π'.comp i) z := congrArg (fun t => hopfInvariantDerivationsMap t z) hψSq
    _ = f (ρ' z) := hopfInvariantDerivationsMap_comp_apply i π' z
    _ = ρ x := (congrArg f hz).trans hxy

end Dominance

end

end EValuesFactorization
