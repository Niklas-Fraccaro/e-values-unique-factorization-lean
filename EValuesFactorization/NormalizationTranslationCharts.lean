import EValuesFactorization.NormalizationTranslation
import EValuesFactorization.BigCellTranslationCover

/-! Lifted translations extend the big cell to a principal open cover of the normalization. -/

noncomputable section

namespace EValuesFactorization

open WideE

variable {k A L : Type*} [Field k] [IsAlgClosed k]
  [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]
  [Field L] [Algebra k L] [Algebra A L] [IsScalarTower k A L]

local notation "S" => integralClosure A L

/-- Once the lower translations lift to the covering field, their normalized
charts are isomorphic copies of the original normalized chart and cover the
normalization. -/
theorem normalization_translationCharts_cover
    (d : A) (hd : Bialgebra.counitAlgHom k A d ≠ 0)
    (t : ∀ p : A →ₐ[k] k, L ≃ₐ[k] L)
    (h : ∀ (p : A →ₐ[k] k) (a : A), t p (algebraMap A L a) =
      algebraMap A L (hopfTranslation p a)) :
    Ideal.span (Set.range fun p : A →ₐ[k] k => algebraMap A S (hopfTranslation p d)) = ⊤ ∧
      ∀ p : A →ₐ[k] k, Nonempty (Localization.Away (algebraMap A S d) ≃ₐ[k]
        Localization.Away (algebraMap A S (hopfTranslation p d))) := by
  constructor
  · have hh := congrArg (Ideal.map (algebraMap A S)) (span_hopfTranslation_eq_top d hd)
    simpa only [Ideal.map_span, Ideal.map_top, ← Set.range_comp] using hh
  · intro p
    let e := normalizationAutomorphism (hopfTranslation p) (t p) (h p)
    have he : e (algebraMap A S d) = algebraMap A S (hopfTranslation p d) := by
      apply Subtype.ext
      exact h p d
    refine ⟨IsLocalization.algEquivOfAlgEquiv
      (M := Submonoid.powers (algebraMap A S d))
      (T := Submonoid.powers (algebraMap A S (hopfTranslation p d))) _ _ e ?_⟩
    rw [Submonoid.map_powers, he]

end EValuesFactorization
