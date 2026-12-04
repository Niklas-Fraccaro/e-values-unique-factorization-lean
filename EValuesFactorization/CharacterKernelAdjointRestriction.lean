import EValuesFactorization.CharacterKernelAdjointFinite
import EValuesFactorization.DerivedAdjointConstantUnits
import EValuesFactorization.DerivedAdjointRestriction

/-! On a reductive quotient the derived adjoint ring restricts to the
same adjoint ring on the literal character fiber. -/

namespace EValuesFactorization

noncomputable section

open Function LieAlgebra WideE

universe u

variable {k C H : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing C] [HopfAlgebra k C] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]

local notation "𝔤" => hopfInvariantDerivations k H
local notation "𝔰" => derivedSeries k 𝔤 1

set_option maxHeartbeats 1300000 in
/-- When the characters kill the derived ideal and detect the center,
the literal character fiber has the same first derived Lie ideal as
the ambient reductive group, through its actual differential. -/
theorem derivedLieMap_characterKernel_bijective (c : C →ₐc[k] H)
    [IsKilling k 𝔰] (hSplit : IsCompl 𝔰 (center k 𝔤))
    (hChar : 𝔰 ≤ (hopfInvariantDerivationsMap c).ker)
    (hDetect : ∀ x : 𝔤, x ∈ center k 𝔤 → hopfInvariantDerivationsMap c x = 0 → x = 0) :
    letI := (hopfKernelIdeal_isHopf c).quotientHopf
    Bijective (derivedLieMap
      (hopfInvariantDerivationsMap (hopfKernelIdeal_isHopf c).quotientBialgHom)) := by
  let K := H ⧸ hopfKernelIdeal c
  letI : HopfAlgebra k K := (hopfKernelIdeal_isHopf c).quotientHopf
  let π := (hopfKernelIdeal_isHopf c).quotientBialgHom
  let f := hopfInvariantDerivationsMap π
  let g := hopfInvariantDerivationsMap c
  have hπ : Surjective π := Ideal.Quotient.mkₐ_surjective k (hopfKernelIdeal c)
  have hf : Injective f := hopfInvariantDerivationsMap_injective_of_surjective π hπ
  have hKer : g.ker = 𝔰 := by
    apply le_antisymm ?_ hChar
    intro x hx
    have hMem : x ∈ 𝔰 ⊔ center k 𝔤 := hSplit.sup_eq_top ▸ LieSubmodule.mem_top x
    obtain ⟨a, ha, b, hb, rfl⟩ := (LieSubmodule.mem_sup _ _ x).mp hMem
    have hA : g a = 0 := LieHom.mem_ker.mp (hChar ha)
    have hB : g b = 0 := by
      have h := LieHom.mem_ker.mp hx
      change g (a + b) = 0 at h
      rwa [LieHom.map_add, hA, zero_add] at h
    rw [hDetect b hb hB, add_zero]
    exact ha
  let F : hopfInvariantDerivations k K →ₗ⁅k⁆ 𝔰 :=
    { toLinearMap := f.toLinearMap.codRestrict (𝔰).toSubmodule (fun x =>
        hKer ▸ LieHom.mem_ker.mpr ((hopfInvariantDerivationsMap_exact_kernel c _).mpr ⟨x, rfl⟩))
      map_lie' := fun {_ _} => Subtype.ext (f.map_lie _ _) }
  have hF : Bijective F := by
    refine ⟨fun x y h => hf (show f x = f y from congrArg (fun z : 𝔰 => z.val) h), ?_⟩
    intro y
    obtain ⟨x, hx⟩ := (hopfInvariantDerivationsMap_exact_kernel c y.val).mp
      (LieHom.mem_ker.mp (hChar y.property))
    exact ⟨x, Subtype.ext (show f x = y.val from hx)⟩
  let e := LieEquiv.ofBijective F hF
  letI : IsKilling k (hopfInvariantDerivations k K) := e.symm.isKilling
  letI : FiniteDimensional k (HopfCotangent k H) := hopfCotangent_finiteDimensional k H
  letI : FiniteDimensional k 𝔤 := hopfLieVectorInvariantDerivations.finiteDimensional
  letI : FiniteDimensional k (hopfInvariantDerivations k K) :=
    FiniteDimensional.of_injective f.toLinearMap hf
  have hPerfect : derivedSeries k (hopfInvariantDerivations k K) 1 = ⊤ :=
    derivedSeries_eq_top_of_semisimple
  constructor
  · intro x y h
    exact Subtype.ext (hf (show f x.val = f y.val from congrArg (fun z : 𝔰 => z.val) h))
  · intro y
    refine ⟨⟨e.symm y, hPerfect.symm ▸ LieSubmodule.mem_top _⟩, ?_⟩
    exact Subtype.ext (show f (e.symm y) = y.val from
      congrArg (fun z : 𝔰 => z.val) (e.apply_symm_apply y))

/-- The literal image of ambient adjoint coordinates on the character
fiber equals the adjoint subalgebra of that fiber. -/
theorem derivedAdjointMatrixImage_base_map_eq_characterKernel {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (c : C →ₐc[k] H) [IsDomain (H ⧸ hopfKernelIdeal c)]
    [IsKilling k 𝔰] (hSplit : IsCompl 𝔰 (center k 𝔤))
    (hChar : 𝔰 ≤ (hopfInvariantDerivationsMap c).ker)
    (hDetect : ∀ x : 𝔤, x ∈ center k 𝔤 → hopfInvariantDerivationsMap c x = 0 → x = 0)
    (M : DerivedAdjointMatrixImage k H ι)
    (N : letI := (hopfKernelIdeal_isHopf c).quotientHopf
      DerivedAdjointMatrixImage k (H ⧸ hopfKernelIdeal c) κ) :
    letI := (hopfKernelIdeal_isHopf c).quotientHopf
    M.base.map ((hopfKernelIdeal_isHopf c).quotientBialgHom : H →ₐ[k] (H ⧸ hopfKernelIdeal c)) =
      N.base := by
  let K := H ⧸ hopfKernelIdeal c
  letI : HopfAlgebra k K := (hopfKernelIdeal_isHopf c).quotientHopf
  let π := (hopfKernelIdeal_isHopf c).quotientBialgHom
  letI : Algebra.FiniteType k K := Algebra.FiniteType.of_surjective inferInstance
    (π : H →ₐ[k] K) (Ideal.Quotient.mkₐ_surjective k (hopfKernelIdeal c))
  exact derivedAdjointMatrixImage_base_map_eq_of_derived_bijective π
    (derivedLieMap_characterKernel_bijective c hSplit hChar hDetect) M N

end
end EValuesFactorization
