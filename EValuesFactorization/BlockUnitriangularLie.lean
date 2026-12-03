import EValuesFactorization.BlockUnitriangularSubgroup
import WideE.AdjointCentralizerTangent
import WideE.HopfLieMatrixAdjoint

/-! Infinitesimal points of the strict block unitriangular subgroup. -/

namespace EValuesFactorization

noncomputable section

open Function WideE
open scoped Matrix TensorProduct

variable {k H ι β : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [Fintype ι]
  [DecidableEq ι] [LinearOrder β] (w : ι → β) (U : (Matrix ι ι H)ˣ)
  (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
  (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)

local notation "I" => blockUnitriangularIdeal w U.val
local notation "Q" => H ⧸ I
local notation "hI" => blockUnitriangularIdeal_isHopf w U hΔ hε

/-- Every strictly upper block triangular tangent lifts to the closed subgroup. -/
theorem exists_blockUnitriangularLieLift (x : HopfLieVector k H k)
    (hx : ∀ i j, ¬w i < w j → hopfCotangentMatrix U.val x i j = 0) :
    letI := (hI).quotientHopf
    let π := (hI).quotientBialgHom
    ∃ y : HopfLieVector k Q k,
      hopfLiePullback (π : H →ₐ[k] Q) (BialgHomClass.counitAlgHom_comp π) y = x := by
  letI := (hI).quotientHopf
  let π := (hI).quotientBialgHom
  let p := hopfLieInfinitesimalPoint x
  have hp : BlockUnitriangular w (U.val.map p) := by
    apply (blockUnitriangular_iff_eq_one_on_nonstrict w _).mpr
    intro i j hij
    apply TrivSqZeroExt.ext
    · change (p (U.val i j)).fst = _
      rw [hopfLieInfinitesimalPoint_fst, Algebra.id.map_eq_id, RingHom.id_apply,
        Bialgebra.counitAlgHom_apply, hε, Matrix.one_apply]
      split_ifs <;> rfl
    · change (p (U.val i j)).snd = _
      rw [hopfLieInfinitesimalPoint_snd, Matrix.one_apply]
      change hopfCotangentMatrix U.val x i j = _
      rw [hx i j hij]
      split_ifs <;> rfl
  let q := blockUnitriangularPointLift w U.val p hp
  have hq (a : Q) : (q a).fst = algebraMap k k (Bialgebra.counitAlgHom k Q a) := by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
    change (p b).fst = algebraMap k k (Bialgebra.counitAlgHom k Q (π b))
    rw [hopfLieInfinitesimalPoint_fst]
    exact congrArg (algebraMap k k) (DFunLike.congr_fun (BialgHomClass.counitAlgHom_comp π) b).symm
  let e := hopfInfinitesimalPointEquiv k Q k
  let y := e.symm ⟨q, hq⟩
  refine ⟨y, ?_⟩
  apply (hopfInfinitesimalPointEquiv k H k).injective
  apply Subtype.ext
  simp only [hopfInfinitesimalPointEquiv_val, hopfLieInfinitesimalPoint_pullback]
  have hy : hopfLieInfinitesimalPoint y = q := by
    exact congrArg Subtype.val (e.apply_symm_apply ⟨q, hq⟩)
  rw [hy]
  rfl

end

end EValuesFactorization
