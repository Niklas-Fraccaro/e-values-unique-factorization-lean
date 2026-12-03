import EValuesFactorization.FiniteHopfKernelOfInjectiveDifferential
import EValuesFactorization.HopfDominantDifferential
import EValuesFactorization.HopfDominanceFromDifferential
import EValuesFactorization.HopfInvariantDifferentialTransport
import Mathlib.Algebra.Lie.Solvable
import Mathlib.Algebra.Lie.Abelian

/-! Over the actual character kernel the proper adjoint map has finite
kernel and an injective coordinate inclusion. -/

noncomputable section

open Function LieAlgebra WideE

namespace EValuesFactorization

universe u

variable {k C D H : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing C] [HopfAlgebra k C] [CommRing D] [HopfAlgebra k D]
  [IsDomain D] [Algebra.FiniteType k D]
  [CommRing H] [HopfAlgebra k H] [IsDomain H] [Algebra.FiniteType k H]

set_option maxHeartbeats 1500000 in
/-- On the marked identity fiber of the character map, the actual adjoint
coordinate inclusion is faithful and the actual kernel is finite.
This keeps the quotient map literally equal to its composition with the
character-kernel projection. -/
theorem adjoint_finite_over_characterKernel
    (i : D →ₐc[k] H) (hi : Injective i) (c : C →ₐc[k] H)
    (hSplit : IsCompl (derivedSeries k (hopfInvariantDerivations k H) 1)
      (center k (hopfInvariantDerivations k H)))
    (hAdj : (hopfInvariantDerivationsMap i).ker = center k (hopfInvariantDerivations k H))
    (hChar : derivedSeries k (hopfInvariantDerivations k H) 1 ≤ (hopfInvariantDerivationsMap c).ker)
    (hDetect : ∀ x : hopfInvariantDerivations k H, x ∈ center k (hopfInvariantDerivations k H) →
      hopfInvariantDerivationsMap c x = 0 → x = 0) :
    letI := (hopfKernelIdeal_isHopf c).quotientHopf
    let q := (hopfKernelIdeal_isHopf c).quotientBialgHom.comp i
    Injective q ∧ Module.Finite k ((H ⧸ hopfKernelIdeal c) ⧸ hopfKernelIdeal q) := by
  let J := H ⧸ hopfKernelIdeal c
  letI : HopfAlgebra k J := (hopfKernelIdeal_isHopf c).quotientHopf
  let π := (hopfKernelIdeal_isHopf c).quotientBialgHom
  let q := π.comp i
  have hπ : Surjective π := Ideal.Quotient.mkₐ_surjective k (hopfKernelIdeal c)
  letI : Algebra.FiniteType k J := Algebra.FiniteType.of_surjective inferInstance (π : H →ₐ[k] J) hπ
  let f := hopfInvariantDerivationsMap i
  let g := hopfInvariantDerivationsMap π
  let d := hopfInvariantDerivationsMap q
  have hd (x : hopfInvariantDerivations k J) : d x = f (g x) :=
    hopfInvariantDerivationsMap_comp_apply i π x
  have hg (x : hopfInvariantDerivations k J) : hopfInvariantDerivationsMap c (g x) = 0 :=
    (hopfInvariantDerivationsMap_exact_kernel c (g x)).mpr ⟨x, rfl⟩
  have hf : Surjective f := hopfInvariantDerivationsMap_surjective_of_injective i hi
  have hSurj : Surjective d := by
    intro x
    obtain ⟨y, rfl⟩ := hf x
    have hy : y ∈ derivedSeries k (hopfInvariantDerivations k H) 1 ⊔
        center k (hopfInvariantDerivations k H) := hSplit.sup_eq_top ▸ LieSubmodule.mem_top y
    obtain ⟨a, ha, b, hb, rfl⟩ := (LieSubmodule.mem_sup _ _ y).mp hy
    obtain ⟨z, hz⟩ := (hopfInvariantDerivationsMap_exact_kernel c a).mp (LieHom.mem_ker.mp (hChar ha))
    have hb' : f b = 0 := LieHom.mem_ker.mp (hAdj.symm ▸ hb)
    exact ⟨z, by rw [hd, show g z = a from hz, LieHom.map_add, hb', add_zero]⟩
  have hInj : Injective d := by
    change Injective d.toLinearMap
    apply (injective_iff_map_eq_zero d.toLinearMap).mpr
    intro x hx
    have hx₀ : f (g x) = 0 := (hd x).symm.trans hx
    have hX : g x = 0 := hDetect (g x) (hAdj ▸ LieHom.mem_ker.mpr hx₀) (hg x)
    exact (hopfInvariantDerivationsMap_injective_of_surjective π hπ) (hX.trans (LieHom.map_zero g).symm)
  exact ⟨injective_hopfMap_of_surjective_differential q hSurj, finite_hopfKernel_of_injective_differential q hInj⟩

end EValuesFactorization
