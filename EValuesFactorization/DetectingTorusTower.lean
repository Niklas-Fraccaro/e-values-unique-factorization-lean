import EValuesFactorization.CompatibleCharacterTori
import WideE.AffineGroupQuotient

/-! Compatible detecting tori for a countable tower of affine groups. -/

namespace EValuesFactorization

noncomputable section

open WideE

universe u

/-- A split closed torus whose restriction detects the characters of the ambient group. -/
structure DetectingSplitTorus (k H : Type u) [Field k] [CommRing H] [HopfAlgebra k H] where
  rows : ℕ
  columns : ℕ
  weights : Fin rows → Fin columns → k
  quotient : H →ₐc[k] diagonalWeightAlgebra k weights
  surjective : Function.Surjective quotient
  detects : Function.Injective (splitTorusCharacterRestriction k quotient)

abbrev DetectingSplitTorus.Coordinates {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    (T : DetectingSplitTorus k H) := diagonalWeightAlgebra k T.weights

variable {k H A : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing H] [IsDomain H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [CommRing A] [IsDomain A] [HopfAlgebra k A] [Algebra.FiniteType k A]

theorem nonempty_detectingSplitTorus : Nonempty (DetectingSplitTorus k H) := by
  obtain ⟨l, m, d, f, hf, hd, _, _⟩ := exists_characterDetectingTorus (k := k) (H := H)
  exact ⟨⟨l, m, d, f, hf, hd⟩⟩

omit [IsDomain H] in
/-- A detecting torus can be extended along the next faithfully flat group transition. -/
theorem exists_detectingSplitTorus_transition (T : DetectingSplitTorus k H)
    (i : H →ₐc[k] A) (hi : Function.Injective i)
    (hFlat : letI : Algebra H A := (i : H →ₐ[k] A).toRingHom.toAlgebra; Module.FaithfullyFlat H A) :
    ∃ (S : DetectingSplitTorus k A) (t : T.Coordinates →ₐc[k] S.Coordinates),
      Function.Injective t ∧ t.comp T.quotient = S.quotient.comp i := by
  obtain ⟨l, m, d, f, t, hf, ht, hComp, hd, _, _⟩ :=
    exists_characterDetectingTorus_lift T.weights T.quotient T.surjective T.detects i hi hFlat
  exact ⟨⟨l, m, d, f, hf, hd⟩, t, ht, hComp⟩

/-- Choose detecting split tori and injective coordinate transitions
simultaneously along a countable faithfully flat tower. -/
theorem exists_compatible_characterDetectingTori (D : ℕ → Type u)
    [∀ n, CommRing (D n)] [∀ n, IsDomain (D n)] [∀ n, HopfAlgebra k (D n)]
    [∀ n, Algebra.FiniteType k (D n)]
    (i : ∀ n, D n →ₐc[k] D (n + 1)) (hi : ∀ n, Function.Injective (i n)) :
    ∃ (T : ∀ n, DetectingSplitTorus k (D n))
      (t : ∀ n, (T n).Coordinates →ₐc[k] (T (n + 1)).Coordinates),
      ∀ n, Function.Injective (t n) ∧ (t n).comp (T n).quotient = (T (n + 1)).quotient.comp (i n) := by
  have hFlat (n : ℕ) : letI : Algebra (D n) (D (n + 1)) :=
      (i n : D n →ₐ[k] D (n + 1)).toRingHom.toAlgebra
      Module.FaithfullyFlat (D n) (D (n + 1)) :=
    affineGroupQuotient_faithfullyFlat (i n) (hi n)
  let T : ∀ n, DetectingSplitTorus k (D n) :=
    Nat.rec (Classical.choice nonempty_detectingSplitTorus) fun n Tn =>
      (exists_detectingSplitTorus_transition Tn (i n) (hi n) (hFlat n)).choose
  have hStep (n : ℕ) :
      ∃ (t : (T n).Coordinates →ₐc[k] (T (n + 1)).Coordinates),
        Function.Injective t ∧ t.comp (T n).quotient = (T (n + 1)).quotient.comp (i n) :=
    (exists_detectingSplitTorus_transition (T n) (i n) (hi n) (hFlat n)).choose_spec
  choose t ht using hStep
  exact ⟨T, t, ht⟩

end

end EValuesFactorization
