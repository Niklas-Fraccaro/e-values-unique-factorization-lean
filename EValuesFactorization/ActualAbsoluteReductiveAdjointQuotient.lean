import EValuesFactorization.AbsoluteDeckReductiveInnerMultiplier
import EValuesFactorization.AbsoluteRamifiedDeckConjugation
import EValuesFactorization.ReductiveDeckBialgAction
import EValuesFactorization.DerivedAdjointConstantUnits
import EValuesFactorization.RelativeDerivedAdjointLift
import EValuesFactorization.ActualAdjointAdditiveMultiplier
import EValuesFactorization.AbsoluteFiniteQuotientFromAdjointDeck
import EValuesFactorization.AbsoluteAdjointDeckMarks

/-! The original absolute group has its literal finite semidirect quotient
over the derived adjoint group of one chosen reductive quotient. -/

noncomputable section

open Function LieAlgebra WideE
open scoped BigOperators Matrix Polynomial TensorProduct

namespace EValuesFactorization

universe u

variable {k G H : Type u} {C σ ι : Type*} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing G] [HopfAlgebra k G] [CommRing H] [HopfAlgebra k H] [IsDomain H]
  [Algebra.FiniteType k H] [Group C] [Fintype C] [DecidableEq C] [Fintype σ] [DecidableEq σ]
  [Fintype ι] [DecidableEq ι]

local instance actualAbsoluteReductiveAbsolutePoints : Group (G →ₐ[k] k) := hopfPointGroup
local instance actualAbsoluteReductiveRelativePoints : Group (H →ₐ[k] k) := hopfPointGroup

section PointTransport

variable {J D : Type u} [CommRing J] [HopfAlgebra k J] [CommRing D] [HopfAlgebra k D]

omit [CharZero k] [IsAlgClosed k] in
private theorem adjointDeck_innerOnQuotient
    (i : D →ₐc[k] J) (B : J →ₐc[k] J) (A : D →ₐc[k] D)
    (h : i.comp A = B.comp i)
    (hs : Surjective (fun v : J →ₐ[k] k => v.comp (i : D →ₐ[k] J)))
    (d : D →ₐ[k] k)
    (hInner : ∀ v : J →ₐ[k] k,
      (v.comp (B : J →ₐ[k] J)).comp (i : D →ₐ[k] J) =
        @MulAut.conj (D →ₐ[k] k) hopfPointGroup d (v.comp (i : D →ₐ[k] J)))
    (v : D →ₐ[k] k) :
    v.comp (A : D →ₐ[k] D) = @MulAut.conj (D →ₐ[k] k) hopfPointGroup d v := by
  obtain ⟨w, rfl⟩ := hs v
  have he (x : D) : i (A x) = B (i x) := DFunLike.congr_fun h x
  have heq : (w.comp (i : D →ₐ[k] J)).comp (A : D →ₐ[k] D) =
      (w.comp (B : J →ₐ[k] J)).comp (i : D →ₐ[k] J) :=
    AlgHom.ext (fun x => congrArg w (he x))
  exact heq.trans (hInner w)

omit [CharZero k] [IsAlgClosed k] in
private theorem adjointDeck_mulOnQuotient (i : D →ₐc[k] J) (p q r : J →ₐ[k] k)
    (h : hopfPointMul p q = r) :
    hopfPointMul (p.comp (i : D →ₐ[k] J)) (q.comp (i : D →ₐ[k] J)) =
      r.comp (i : D →ₐ[k] J) := by
  letI : Group (J →ₐ[k] k) := hopfPointGroup
  letI : Group (D →ₐ[k] k) := hopfPointGroup
  let f := hopfPointPrecompose (A := k) i
  exact (map_mul f p q).symm.trans (congrArg f h)

omit [CharZero k] [IsAlgClosed k] [IsDomain H] [Algebra.FiniteType k H] in
private theorem adjointDeck_applyCompatible
    (q : J →ₐc[k] H) (i : D →ₐc[k] J)
    (B : H →ₐc[k] H) (R : J →ₐc[k] J) (S : D →ₐc[k] D)
    (hq : q.comp R = B.comp q) (hi : i.comp S = R.comp i)
    (x y : H →ₐ[k] k) (hy : x.comp (B : H →ₐ[k] H) = y) :
    y.comp (q.comp i : D →ₐc[k] H) =
      (x.comp (q.comp i : D →ₐc[k] H)).comp (S : D →ₐ[k] D) := by
  subst y
  have h : B.comp (q.comp i) = (q.comp i).comp S := by
    rw [← BialgHom.comp_assoc, ← hq, BialgHom.comp_assoc, ← hi, BialgHom.comp_assoc]
  exact AlgHom.ext (fun a => congrArg x (DFunLike.congr_fun h a))

end PointTransport

/-- The marked quotient, carrying the relative adjoint injection, its tangent
kernel and the properties of the coordinate ring needed for the factorial cover. -/
def AbsoluteReductiveAdjointQuotientData
    (e : σ ≃ C) (chart : G ≃ₐ[k] (σ → H[X]))
    (φ : C × Multiplicative k →* MulAut (H →ₐ[k] k))
    (F : ((H →ₐ[k] k) ⋊[φ] (C × Multiplicative k)) ≃* (G →ₐ[k] k))
    (Q : UnitriangularKernelQuotient k H) : Prop :=
  ∃ (D : Type u) (ringD : CommRing D),
    letI : CommRing D := ringD
    ∃ (hopfD : HopfAlgebra k D) (_domD : IsDomain D),
      letI : HopfAlgebra k D := hopfD
      letI : HopfAlgebra k Q.base := Q.isHopf.hopfAlgebra
      Algebra.FiniteType k D ∧ IsKilling k (hopfInvariantDerivations k D) ∧
      (∀ a : Dˣ, ∃ t : k, algebraMap k D t = (a : D)) ∧
      ∃ i : D →ₐc[k] Q.base, Injective i ∧
        (hopfInvariantDerivationsMap i).ker = center k (hopfInvariantDerivations k Q.base) ∧
        let j : D →ₐ[k] H := (Q.projection.comp i : D →ₐc[k] H)
        AbsoluteAdjointDeckData φ F j (absoluteAdjointDeckRingMap e chart j)

/-- The marked quotient together with the literal coordinates of the relative adjoint model. -/
def AbsoluteReductiveAdjointQuotientDataWithLiteralAdjoint
    (e : σ ≃ C) (chart : G ≃ₐ[k] (σ → H[X]))
    (φ : C × Multiplicative k →* MulAut (H →ₐ[k] k))
    (F : ((H →ₐ[k] k) ⋊[φ] (C × Multiplicative k)) ≃* (G →ₐ[k] k))
    (Q : UnitriangularKernelQuotient k H) : Prop :=
  ∃ (D : Type u) (ringD : CommRing D),
    letI : CommRing D := ringD
    ∃ (hopfD : HopfAlgebra k D) (_domD : IsDomain D),
      letI : HopfAlgebra k D := hopfD
      letI : HopfAlgebra k Q.base := Q.isHopf.hopfAlgebra
      Algebra.FiniteType k D ∧ IsKilling k (hopfInvariantDerivations k D) ∧
      (∀ a : Dˣ, ∃ t : k, algebraMap k D t = (a : D)) ∧
      ∃ i : D →ₐc[k] Q.base, Injective i ∧
        (hopfInvariantDerivationsMap i).ker = center k (hopfInvariantDerivations k Q.base) ∧
        HasLiteralDerivedAdjointCoordinates i ∧
        let j : D →ₐ[k] H := (Q.projection.comp i : D →ₐc[k] H)
        AbsoluteAdjointDeckData φ F j (absoluteAdjointDeckRingMap e chart j)

/-- Forget the literal coordinate witness while retaining the marked deck. -/
theorem AbsoluteReductiveAdjointQuotientDataWithLiteralAdjoint.forget
    {e : σ ≃ C} {chart : G ≃ₐ[k] (σ → H[X])}
    {φ : C × Multiplicative k →* MulAut (H →ₐ[k] k)}
    {F : ((H →ₐ[k] k) ⋊[φ] (C × Multiplicative k)) ≃* (G →ₐ[k] k)}
    {Q : UnitriangularKernelQuotient k H}
    (h : AbsoluteReductiveAdjointQuotientDataWithLiteralAdjoint e chart φ F Q) :
    AbsoluteReductiveAdjointQuotientData e chart φ F Q := by
  obtain ⟨D, ringD, hopfD, domD, ftD, hKD, hUnits, i, hi, hKer, _, hDeck⟩ := h
  exact ⟨D, ringD, hopfD, domD, ftD, hKD, hUnits, i, hi, hKer, hDeck⟩

omit [CharZero k] in
set_option maxHeartbeats 900000 in
private theorem absoluteReductiveAdjointQuotient_of_points
    {D : Type u} [CommRing D] [HopfAlgebra k D] [IsDomain D] [Algebra.FiniteType k D]
    (e : σ ≃ C) (chart : G ≃ₐ[k] (σ → H[X]))
    (φ : C × Multiplicative k →* MulAut (H →ₐ[k] k))
    (F : ((H →ₐ[k] k) ⋊[φ] (C × Multiplicative k)) ≃* (G →ₐ[k] k))
    (hF : ∀ p c a, F ⟨p, (c, a)⟩ = (polynomialDeckPoint (e.symm c) a.toAdd p).comp chart.toAlgHom)
    (Q : UnitriangularKernelQuotient k H) (hKD : IsKilling k (hopfInvariantDerivations k D))
    (hUnits : ∀ a : Dˣ, ∃ t : k, algebraMap k D t = (a : D)) :
    letI : HopfAlgebra k Q.base := Q.isHopf.hopfAlgebra
    ∀ (i : D →ₐc[k] Q.base) (_hi : Injective i)
      (_hKer : (hopfInvariantDerivationsMap i).ker = center k (hopfInvariantDerivations k Q.base))
      (_hLiteral : HasLiteralDerivedAdjointCoordinates i),
    let j := Q.projection.comp i
    ∀ (S : DeckBialgPullback k D (C × Multiplicative k))
      (_hSPoint : ∀ c a x, (φ (c, a) x).comp (j : D →ₐ[k] H) =
        (x.comp (j : D →ₐ[k] H)).comp (S.map (c, a) : D →ₐ[k] D))
      (d : D →ₐ[k] k[X])
      (_hd₀ : (Polynomial.aeval (0 : k)).comp d = Bialgebra.counitAlgHom k D)
      (_hdMul : ∀ t u : k, hopfPointMul ((Polynomial.aeval t).comp d) ((Polynomial.aeval u).comp d) =
        (Polynomial.aeval (t + u)).comp d)
      (_hInner : ∀ a (p : D →ₐ[k] k), p.comp (S.map (1, a) : D →ₐ[k] D) =
        @MulAut.conj (D →ₐ[k] k) hopfPointGroup ((Polynomial.aeval a.toAdd).comp d) p)
      (_hCenter : @Subgroup.center (D →ₐ[k] k) hopfPointGroup = ⊥),
    AbsoluteReductiveAdjointQuotientDataWithLiteralAdjoint e chart φ F Q := by
  intro i hi hKer hLiteral j S hSPoint d hd₀ hdMul hInner hCenter
  letI : HopfAlgebra k Q.base := Q.isHopf.hopfAlgebra
  have hJ : Injective j := Q.projection_injective.comp hi
  have hDeck :=
    exists_absoluteFiniteQuotient_of_adjointDeck e chart φ F hF j hJ S.map S.map_one S.map_mul
      hSPoint d hd₀ hdMul hInner hCenter (fun z hz => exists_algHom_ne_zero_of_finiteType hz)
      (scalarPoints_separate_polynomialDeckChart chart)
  exact ⟨D, inferInstance, inferInstance, inferInstance, inferInstance, hKD, hUnits, i, hi, hKer, hLiteral, hDeck⟩

set_option maxHeartbeats 3200000 in
/-- The marked polynomial absolute chart maps regularly and injectively in
coordinates from the finite cyclic semidirect product with the literal
derived adjoint quotient. The scalar map is the original relative
projection followed by the regular additive multiplier, on the same
cyclic branch. -/
theorem exists_actualAbsoluteReductiveAdjointQuotient_withLiteralAdjoint
    (Q : UnitriangularKernelQuotient k H) (hQ : Q.HasReductiveMatrixData)
    (e : σ ≃ C) (chart : G ≃ₐ[k] (σ → H[X]))
    (φ : C × Multiplicative k →* MulAut (H →ₐ[k] k))
    (F : ((H →ₐ[k] k) ⋊[φ] (C × Multiplicative k)) ≃* (G →ₐ[k] k))
    (hF : ∀ p c a, F ⟨p, (c, a)⟩ = (polynomialDeckPoint (e.symm c) a.toAdd p).comp chart.toAlgHom)
    (U : FiniteHopfMatrix k G ι) (hU : U.Generates) :
    AbsoluteReductiveAdjointQuotientDataWithLiteralAdjoint e chart φ F Q := by
  letI : HopfAlgebra k Q.base := Q.isHopf.hopfAlgebra
  letI : Algebra.FiniteType k Q.base := Q.finiteType
  letI : IsDomain Q.base := Function.Injective.isDomain Q.base.val Subtype.val_injective
  let 𝔤 := hopfInvariantDerivations k Q.base
  let 𝔰 := derivedSeries k 𝔤 1
  letI : FiniteDimensional k (HopfCotangent k Q.base) := hopfCotangent_finiteDimensional k Q.base
  let E := hopfLieVectorInvariantDerivations (k := k) (H := Q.base)
  letI : FiniteDimensional k 𝔤 := E.finiteDimensional
  letI : FiniteDimensional k 𝔰 := FiniteDimensional.of_injective 𝔰.toSubmodule.subtype Subtype.val_injective
  obtain ⟨_, V, hV⟩ := FiniteHopfMatrix.exists_generating (k := k) (H := Q.base)
  let b := Module.finBasis k (HopfCotangent k Q.base)
  let s := Module.finBasis k 𝔰
  obtain ⟨hKilling, hSplit⟩ := Q.derived_isKilling_and_isCompl hQ
  letI : IsKilling k 𝔰 := hKilling
  obtain ⟨M, D, ringD, hopfD, domD, ftD, i, hi, hKer, hCenter, hRange, hRestriction⟩ :=
    exists_relativeDerivedAdjointLift_withModel V hV b s hSplit
  letI : CommRing D := ringD
  letI : HopfAlgebra k D := hopfD
  letI : Group (D →ₐ[k] k) := hopfPointGroup
  letI : IsDomain D := domD
  letI : Algebra.FiniteType k D := ftD
  let j := Q.projection.comp i
  let i₀ := e.symm (1 : C)
  let add := MonoidHom.inr C (Multiplicative k)
  have hRel (p : H →ₐ[k] k) : F ⟨p, 1⟩ = (polynomialDeckPoint i₀ 0 p).comp chart.toAlgHom :=
    hF p 1 1
  have hA (t : k) : F ⟨1, add (Multiplicative.ofAdd t)⟩ =
      (polynomialDeckPoint i₀ t (Bialgebra.counitAlgHom k H)).comp chart.toAlgHom :=
    hF 1 1 (Multiplicative.ofAdd t)
  obtain ⟨r, B₀, p, hr, hSurj, hB₀, hp₀, hp, hpMul⟩ :=
    exists_absoluteDeckReductiveInnerMultiplier Q hQ chart.symm i₀ φ F add hRel hA U hU
  have hR (p : H →ₐ[k] k) : p.comp (r : G →ₐ[k] H) = F (SemidirectProduct.inl (φ := φ) p) := by
    rw [hr, absoluteDeckRelativeRestriction_comp_point, AlgEquiv.symm_symm]
    exact (hRel p).symm
  obtain ⟨B, hB, hBPoint, hBOne, hBMul⟩ := exists_absoluteDeckBialgConjugations r hSurj φ F hR
  obtain ⟨R, hRho, hROne, hRMul⟩ := exists_reductiveDeckBialgAction Q hQ B hBOne hBMul
  have hKD := derivedAdjointLie_isKilling i hi hSplit hKer
  have hUnits := constantUnits_of_perfectHopfLie (derivedAdjointLie_is_perfect i hi hSplit hKer)
  obtain ⟨S, hS⟩ := exists_deckBialgPullbackFactor i hi ⟨R, hROne, hRMul⟩
    (fun c' => hRestriction (R c') (bijective_hopfDeck_differential R hROne hRMul c'))
  have hEqual (t : k) : B (1, Multiplicative.ofAdd t) = B₀ t := by
    have hAbs : ((Polynomial.aeval t).comp (absoluteDeckAdditiveRestriction chart.symm i₀)) =
        F (SemidirectProduct.inr (φ := φ) (1, Multiplicative.ofAdd t)) := by
      rw [absoluteDeckAdditiveRestriction_eq_polynomialDeckPoint]
      exact (hA t).symm
    have h := hB₀ t
    rw [hAbs, ← hB (1, Multiplicative.ofAdd t)] at h
    apply BialgHom.ext
    intro x
    obtain ⟨y, rfl⟩ := hSurj x
    exact (AlgHom.congr_fun h y).symm
  let f := hopfInvariantDerivationsMap Q.projection
  have hf : Surjective f := hopfInvariantDerivationsMap_surjective_of_injective Q.projection Q.projection_injective
  have hDiff (t : k) (x : 𝔰) :
      hopfInvariantDerivationsMap (R (1, Multiplicative.ofAdd t)) x.val =
        hopfAdjointInvariantDerivationsLieEquiv b V.matrix V.comul V.counit hV
          ((Polynomial.aeval t).comp p) x.val := by
    obtain ⟨y, hy⟩ := hf x.val
    have h := congrArg (fun q => hopfInvariantDerivationsMap q y) (hRho (1, Multiplicative.ofAdd t))
    change hopfInvariantDerivationsMap (Q.projection.comp (R (1, Multiplicative.ofAdd t))) y =
      hopfInvariantDerivationsMap ((B (1, Multiplicative.ofAdd t)).comp Q.projection) y at h
    rw [hopfInvariantDerivationsMap_comp_apply, hopfInvariantDerivationsMap_comp_apply, hEqual] at h
    change hopfInvariantDerivationsMap (R (1, Multiplicative.ofAdd t)) (f y) =
      f (hopfInvariantDerivationsMap (B₀ t) y) at h
    rw [← hy, hopfAdjointInvariantDerivationsLieEquiv_apply]
    exact h.trans (hp t y (hy.symm ▸ x.property))
  obtain ⟨hd₀, hInnerQ⟩ := actualAdjointAdditiveMultiplier_of_reductiveInnerPoint i hSplit hKer
    V.matrix V.comul V.counit hV b (fun t => R (1, Multiplicative.ofAdd t))
    (fun t => (bijective_hopfDeck_differential R hROne hRMul (1, Multiplicative.ofAdd t)).surjective)
    p hp₀ hDiff
  let d := p.comp (i : D →ₐ[k] Q.base)
  have hLift := hopfPointRestriction_surjective_of_injective i hi
  have hInner (a : Multiplicative k) (u : D →ₐ[k] k) :
      u.comp (S.map (1, a) : D →ₐ[k] D) = MulAut.conj ((Polynomial.aeval a.toAdd).comp d) u :=
    adjointDeck_innerOnQuotient i (R (1, a)) (S.map (1, a)) (hS (1, a)) hLift
      ((Polynomial.aeval a.toAdd).comp d) (hInnerQ a.toAdd) u
  have hdMul (t u : k) : hopfPointMul ((Polynomial.aeval t).comp d) ((Polynomial.aeval u).comp d) =
      (Polynomial.aeval (t + u)).comp d :=
    adjointDeck_mulOnQuotient i ((Polynomial.aeval t).comp p) ((Polynomial.aeval u).comp p)
      ((Polynomial.aeval (t + u)).comp p) (hpMul t u)
  have hSPoint (c' : C) (a : Multiplicative k) (x : H →ₐ[k] k) :
      (φ (c', a) x).comp (j : D →ₐ[k] H) = (x.comp (j : D →ₐ[k] H)).comp (S.map (c', a) : D →ₐ[k] D) :=
    adjointDeck_applyCompatible Q.projection i (B (c', a)) (R (c', a)) (S.map (c', a))
      (hRho (c', a)) (hS (c', a)) x (φ (c', a) x) (hBPoint (c', a) x)
  have forQuotient := absoluteReductiveAdjointQuotient_of_points (D := D) e chart φ F hF Q
  have forAdjointAlgebra := forQuotient hKD hUnits
  have hLiteral : HasLiteralDerivedAdjointCoordinates i := ⟨Module.finrank k 𝔰, M, hRange⟩
  have forInclusion := forAdjointAlgebra i hi hKer hLiteral
  have forDeckAction := forInclusion S
  have forScalarPoints := forDeckAction hSPoint
  have forMultiplier := forScalarPoints d hd₀ hdMul
  have forInnerAction := forMultiplier hInner
  have hQuotient := forInnerAction hCenter
  exact hQuotient

/-- The arithmetic quotient with its original marked deck interface. -/
theorem exists_actualAbsoluteReductiveAdjointQuotient
    (Q : UnitriangularKernelQuotient k H) (hQ : Q.HasReductiveMatrixData)
    (e : σ ≃ C) (chart : G ≃ₐ[k] (σ → H[X]))
    (φ : C × Multiplicative k →* MulAut (H →ₐ[k] k))
    (F : ((H →ₐ[k] k) ⋊[φ] (C × Multiplicative k)) ≃* (G →ₐ[k] k))
    (hF : ∀ p c a, F ⟨p, (c, a)⟩ = (polynomialDeckPoint (e.symm c) a.toAdd p).comp chart.toAlgHom)
    (U : FiniteHopfMatrix k G ι) (hU : U.Generates) :
    AbsoluteReductiveAdjointQuotientData e chart φ F Q := by
  exact (exists_actualAbsoluteReductiveAdjointQuotient_withLiteralAdjoint Q hQ e chart φ F hF U hU).forget

end EValuesFactorization
