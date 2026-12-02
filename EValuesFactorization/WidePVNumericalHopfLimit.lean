import EValuesFactorization.WidePVNumericalEmbedding
import EValuesFactorization.ExhaustiveNumericalHopfLimit

/-! Compatible Picard–Vessiot charts put the limit Hopf algebra on the
actual union of numerical Frobenius value stages. -/

namespace EValuesFactorization

noncomputable section

open Function WideE StrictEUnit WideEIntegralClosed
open scoped WideE

local notation "k₀" => WideE.AlgebraicComplex

attribute [local instance] StrictEUnit.formalAmbientBaseAlgebra StrictEUnit.formalAmbientBaseTower
attribute [local instance 4000] widePVGroupCoordinateRing
attribute [local instance 3000] originalPVConstantsAlgebra
attribute [local instance 4000] Algebra.toModule

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

private theorem exists_numericalHopfLimit_of_charts
    {k L : Type*} [Field k] [Field L] [Algebra k L]
    {H : ℕ → Type*} [∀ n, CommRing (H n)] [∀ n, HopfAlgebra k (H n)]
    (A : Subalgebra k L) (S : ℕ → Subalgebra k L) (hS : Monotone S)
    (hA : ∀ n, S n ≤ A) (cover : ∀ a : A, ∃ n, (a : L) ∈ S n)
    (e : ∀ n, S n ≃ₐ[k] H n) (j : ∀ n, H n →ₐc[k] H (n + 1))
    (he : ∀ n (v : S n), e (n + 1) (Subalgebra.inclusion (hS n.le_succ) v) = j n (e n v)) :
    ∃ hp : HopfAlgebra k A,
      letI : HopfAlgebra k A := hp
      letI : Algebra k A := hp.toBialgebra.toAlgebra
      ∃ (ev : A →ₐ[k] L) (ι : ∀ n, H n →ₐc[k] A),
        (∀ x : A, ev x = (x : L)) ∧
        (∀ n, Injective (ι n)) ∧ (∀ a : A, ∃ n x, ι n x = a) ∧
        (∀ n, (ι (n + 1)).comp (j n) = ι n) ∧
        ∀ n x, (ι n x : L) = ((e n).symm x : L) := by
  let i (n : ℕ) : H n →ₐ[k] A := (Subalgebra.inclusion (hA n)).comp (e n).symm.toAlgHom
  have hi (n : ℕ) : Injective (i n) :=
    (Subalgebra.inclusion_injective (hA n)).comp (e n).symm.injective
  have hcover (a : A) : ∃ n x, i n x = a := by
    obtain ⟨n, hn⟩ := cover a
    let b : S n := ⟨a.val, hn⟩
    refine ⟨n, e n b, ?_⟩
    change Subalgebra.inclusion (hA n) ((e n).symm (e n b)) = a
    rw [AlgEquiv.symm_apply_apply]
    rfl
  have hc (n : ℕ) : (i (n + 1)).comp (j n : H n →ₐ[k] H (n + 1)) = i n := by
    apply AlgHom.ext
    intro x
    obtain ⟨v, rfl⟩ := (e n).surjective x
    change Subalgebra.inclusion (hA (n + 1)) ((e (n + 1)).symm (j n (e n v))) =
      Subalgebra.inclusion (hA n) ((e n).symm (e n v))
    rw [← he n v, AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply]
    rfl
  obtain ⟨hp, ev, ι, hVal, hι, hInj, hCover, hStep⟩ :=
    exists_exhaustiveNumericalHopfLimit j i hi hcover hc A.val
  refine ⟨hp, ev, ι, hVal, hInj, hCover, hStep, ?_⟩
  intro n x
  rw [hι]
  rfl

variable {d : ℕ → ℕ} (F : ∀ n, BroadArithmeticFrame (Fin (d n)))
  (P : ∀ n, RamifiedFundamental (F n) 0)

local notation "Vₙ" => (fun n => wideFrobeniusAlgebra (F n))
local notation "Dₙ" => (fun n => wideStageValues (Vₙ n))
local notation "Hₙ" => (fun n => widePVGroup (P n))

local instance numericalLimitStageHopf (n : ℕ) : HopfAlgebra k₀ (Hₙ n) := widePVGroupHopf (P n)

/-- In the actual union, the numerical embeddings preserve the group coordinates
simultaneously. The resulting Hopf structure is over the original coefficient field. -/
theorem exists_widePVNumericalHopfLimit
    (A : Subalgebra k₀ ℂ) (hV : Monotone Vₙ)
    (hD : ∀ n, Dₙ n ≤ A) (cover : ∀ a : A, ∃ n, (a : ℂ) ∈ Dₙ n)
    (p : ∀ n, Dₙ n →ₐ[k₀] k₀) (j : ∀ n, Hₙ n →ₐc[k₀] Hₙ (n + 1))
    (hchart : ∀ (n : ℕ) (v : Dₙ n),
      widePVActualNumericalChart (P (n + 1)) (p (n + 1))
        (Subalgebra.inclusion (wideStageValues_mono (hV n.le_succ)) v) =
        j n (widePVActualNumericalChart (P n) (p n) v)) :
    ∃ hopf : HopfAlgebra k₀ A,
      letI : HopfAlgebra k₀ A := hopf
      letI : Algebra k₀ A := hopf.toBialgebra.toAlgebra
      ∃ (e : A →ₐ[k₀] ℂ) (ι : ∀ n, Hₙ n →ₐc[k₀] A),
        (∀ x : A, e x = (x : ℂ)) ∧
        (∀ n, Injective (ι n)) ∧ (∀ a : A, ∃ n x, ι n x = a) ∧
        (∀ n, (ι (n + 1)).comp (j n) = ι n) ∧
        ∀ n x, (ι n x : ℂ) = widePVActualNumericalEmbedding (P n) (p n) x := by
  exact exists_numericalHopfLimit_of_charts (k := k₀) (L := ℂ) (H := fun n => ↥(Hₙ n))
    A Dₙ (wideStageValues_mono.comp hV) hD cover
    (fun n => widePVActualNumericalChart (F := F n) (Y := 0) (P n) (p n)) j hchart

end

end EValuesFactorization
