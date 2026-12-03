import EValuesFactorization.HopfInvariantDifferentialTransport
import EValuesFactorization.ReductiveCartanLiePullback
import Mathlib.Algebra.Lie.Weights.Basic
import WideE.HopfLieMatrix

/-! A reductive Cartan pulls back through a covering Lie equivalence and lifts in the covering torus. -/

namespace EValuesFactorization

noncomputable section

open Function LieAlgebra LieModule WideE
open scoped Matrix

variable {k H H' Q Q' : Type*} [Field k] [IsAlgClosed k]
  [CommRing H] [HopfAlgebra k H] [CommRing H'] [HopfAlgebra k H']
  [CommRing Q] [HopfAlgebra k Q] [CommRing Q'] [HopfAlgebra k Q']

local notation "g" => hopfInvariantDerivations k H
local notation "g'" => hopfInvariantDerivations k H'

set_option maxHeartbeats 1500000 in
/-- Pull back the Killing ideal, its complement and its Cartan through
the cover differential. The pulled-back Cartan and center belong to the
Lie image of the specified covering torus. -/
theorem reductiveCartanPullback_of_torusSquare
    (j : H →ₐc[k] H')
    (hj : Bijective (hopfLiePullback (A := k) (j : H →ₐ[k] H') (BialgHomClass.counitAlgHom_comp j)))
    (S : LieIdeal k g) [IsKilling k S] [FiniteDimensional k S]
    (hCompl : IsCompl S (center k g))
    (C : LieSubalgebra k S) [C.IsCartanSubalgebra]
    (π : H →ₐc[k] Q) (π' : H' →ₐc[k] Q') (i : Q →ₐc[k] Q')
    (hSquare : π'.comp j = i.comp π)
    (hi : Surjective (hopfLiePullback (A := k) (i : Q →ₐ[k] Q') (BialgHomClass.counitAlgHom_comp i)))
    (hLift : ∀ z : C, ∃ v : hopfInvariantDerivations k Q, hopfInvariantDerivationsMap π v = S.incl z)
    (hCenter : ∀ z : center k g, ∃ v : hopfInvariantDerivations k Q, hopfInvariantDerivationsMap π v = z.val) :
    let e := hopfInvariantDerivationsEquiv_of_cotangentPullback j hj
    let S₀ := LieIdeal.comap e.toLieHom S
    let eS := lieIdealComapEquiv e S
    let C₀ := C.comap eS.toLieHom
    IsCompl S₀ (center k g') ∧ IsKilling k S₀ ∧ FiniteDimensional k S₀ ∧
      C₀.IsCartanSubalgebra ∧ IsTriangularizable k C₀ S₀ ∧
      (∀ z : C₀, ∃ v : hopfInvariantDerivations k Q', hopfInvariantDerivationsMap π' v = S₀.incl z) ∧
      ∀ z : center k g', ∃ v : hopfInvariantDerivations k Q', hopfInvariantDerivationsMap π' v = z.val := by
  let e := hopfInvariantDerivationsEquiv_of_cotangentPullback j hj
  let S₀ := LieIdeal.comap e.toLieHom S
  let eS := lieIdealComapEquiv e S
  let C₀ := C.comap eS.toLieHom
  letI : FiniteDimensional k S₀ := FiniteDimensional.of_injective eS.toLinearMap eS.injective
  letI : C₀.IsCartanSubalgebra := isCartanSubalgebra_comap_of_lieEquiv eS C
  have hTri : IsTriangularizable k C₀ S₀ := inferInstance
  have hTor := hopfInvariantDerivationsMap_surjective_of_cotangentPullback i hi
  have hTransfer (D : g') (hD : ∃ v : hopfInvariantDerivations k Q, hopfInvariantDerivationsMap π v = e D) :
      ∃ v : hopfInvariantDerivations k Q', hopfInvariantDerivationsMap π' v = D := by
    obtain ⟨v, hv⟩ := hD
    obtain ⟨v', hv'⟩ := hTor v
    refine ⟨v', e.injective ?_⟩
    change hopfInvariantDerivationsMap j (hopfInvariantDerivationsMap π' v') = e D
    rw [← hopfInvariantDerivationsMap_comp_apply, hSquare, hopfInvariantDerivationsMap_comp_apply, hv', hv]
  refine ⟨isCompl_center_comap_of_lieEquiv e S hCompl, eS.symm.isKilling,
    inferInstance, inferInstance, hTri, ?_, ?_⟩
  · intro z
    exact hTransfer (S₀.incl z) (hLift (lieSubalgebraComapEquiv eS C z))
  · intro z
    have hZ : e z.val ∈ center k g := (lieEquiv_mem_center_iff e z.val).mpr z.prop
    exact hTransfer z.val (hCenter ⟨e z.val, hZ⟩)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- In the weight basis of the covering torus, every tangent lifted
from that torus has a literally diagonal matrix. -/
theorem hopfLieMatrix_diagonal_of_coveringTorusLift
    (U : Matrix ι ι H') (π' : H' →ₐc[k] Q')
    (hOff : ∀ i j, i ≠ j → π' (U i j) = 0)
    (D : hopfInvariantDerivations k Q') :
    ∃ d : ι → k, hopfLieMatrix U (hopfInvariantDerivationsMap π' D) = Matrix.diagonal d := by
  let d (i : ι) := Bialgebra.counitAlgHom k Q' (D.val (π' (U i i)))
  refine ⟨d, Matrix.ext fun i j => ?_⟩
  change Bialgebra.counitAlgHom k H' ((hopfInvariantDerivationsMap π' D).val (U i j)) = _
  rw [hopfInvariantDerivationsMap_counit, Matrix.diagonal_apply]
  split_ifs with h
  · subst j
    rfl
  · rw [hOff i j h, map_zero, map_zero]

end

end EValuesFactorization
