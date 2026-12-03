import EValuesFactorization.AbsoluteDeckReductiveInnerMultiplier
import EValuesFactorization.AbsoluteRamifiedDeckConjugation
import EValuesFactorization.ReductiveDeckBialgAction
import EValuesFactorization.DerivedAdjointAutomorphismDescent
import EValuesFactorization.DerivedAdjointCenterFree
import EValuesFactorization.DerivedAdjointLieKernelEquality
import EValuesFactorization.ActualAdjointAdditiveMultiplier
import EValuesFactorization.AbsoluteFiniteQuotientFromAdjointDeck

/-! The original absolute group has its literal finite semidirect quotient
over the derived adjoint group of one chosen reductive quotient. -/

noncomputable section

open Function LieAlgebra WideE
open scoped BigOperators Matrix Polynomial TensorProduct

namespace EValuesFactorization

universe u v

variable {k G H : Type u} {C σ ι : Type*} {ι' η μ : Type v} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing G] [HopfAlgebra k G] [CommRing H] [HopfAlgebra k H] [IsDomain H]
  [Algebra.FiniteType k H] [Group C] [Fintype C] [DecidableEq C] [Fintype σ] [DecidableEq σ]
  [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype η] [DecidableEq η]
  [Fintype μ] [DecidableEq μ]

local instance actualAbsoluteReductiveAbsolutePoints : Group (G →ₐ[k] k) := hopfPointGroup
local instance actualAbsoluteReductiveRelativePoints : Group (H →ₐ[k] k) := hopfPointGroup

set_option maxHeartbeats 3200000 in
/-- The marked polynomial absolute chart maps regularly and injectively in
coordinates from the finite cyclic semidirect product with the literal
derived adjoint quotient. The scalar map is the original relative
projection followed by the regular additive multiplier, on the same
cyclic branch. -/
theorem exists_actualAbsoluteReductiveAdjointQuotient
    (Q : UnitriangularKernelQuotient k H) (hQ : Q.HasReductiveMatrixData)
    (e : σ ≃ C) (chart : G ≃ₐ[k] (σ → H[X]))
    (φ : C × Multiplicative k →* MulAut (H →ₐ[k] k))
    (F : ((H →ₐ[k] k) ⋊[φ] (C × Multiplicative k)) ≃* (G →ₐ[k] k))
    (hF : ∀ p c a, F ⟨p, (c, a)⟩ = (polynomialDeckPoint (e.symm c) a.toAdd p).comp chart.toAlgHom)
    (U : FiniteHopfMatrix k G ι) (hU : U.Generates) :
    letI := Q.isHopf.hopfAlgebra
    ∀ (V : FiniteHopfMatrix k Q.base ι') (hV : V.Generates)
      (b : Basis η k (HopfCotangent k Q.base))
      (s : Basis μ k (derivedSeries k (hopfInvariantDerivations k Q.base) 1))
      (c : μ → Matrix ι' ι' k →ₗ[k] k),
    let 𝔤 := hopfInvariantDerivations k Q.base
    let 𝔰 := derivedSeries k 𝔤 1
    let M := hopfLieMatrixHom V.matrix.val V.comul
    let A := conjugationCoordinateMatrix c (fun j => M (s j).val) V.matrix
    let D := matrixHopfCoordinateImage (k := k) A
    ∀ (_hCoord : ∀ i (x : 𝔰), c i (M x.val) = s.coord i x)
      (_hPoint : ∀ (p : Q.base →ₐ[k] k) (i j : μ),
        p (A i j) = s.coord i (derivedLieRestriction
          (hopfAdjointInvariantDerivationsLieEquiv b V.matrix V.comul V.counit hV p).toLieHom (s j)))
      (hHopf : IsHopfSubalgebra D),
    letI : HopfAlgebra k D := hHopf.hopfAlgebra
    letI : Group (D →ₐ[k] k) := hopfPointGroup
    let j := Q.projection.comp hHopf.bialgHom
    let f₀ (d : D →ₐ[k] k[X]) :=
      (chart.symm.toAlgHom.comp (absoluteFiniteSemidirectCoordinate e (j : D →ₐ[k] H) d)).toRingHom
    ∃ (d : D →ₐ[k] k[X]) (θc : C → D →ₐc[k] D)
      (θ : C →* MulAut (D →ₐ[k] k)) (I : HopfAlgebra k (C → D)),
      letI : Algebra k (C → D) := I.toBialgebra.toAlgebra
      letI : HopfAlgebra k (C → D) := I
      ∃ (f : (C → D) →ₐc[k] G) (l : (D →ₐ[k] k) → C → ((C → D) →ₐ[k] k)),
        (∀ c p, θ c p = p.comp (θc c : D →ₐ[k] D)) ∧
        θc 1 = BialgHom.id k D ∧
        (∀ c c', θc (c * c') = (θc c').comp (θc c)) ∧
        Injective f ∧
        (f : (C → D) →ₐ[k] G).toRingHom = f₀ d ∧
        (∀ p c x, l p c x = p (x c)) ∧
        (l (Bialgebra.counitAlgHom k D) 1 = Bialgebra.counitAlgHom k (C → D)) ∧
        (∀ p q c c', hopfPointMul (l p c) (l q c') =
          l (hopfPointMul p (q.comp (θc c : D →ₐ[k] D))) (c * c')) ∧
        ∀ p c a, (F ⟨p, (c, a)⟩).comp (f : (C → D) →ₐ[k] G) =
          l ((p.comp (j : D →ₐ[k] H)) * ((Polynomial.aeval a.toAdd).comp d)) c := by
  intro V hV b s c 𝔤 𝔰 M A D hCoord hPoint hHopf j f₀
  letI : HopfAlgebra k Q.base := Q.isHopf.hopfAlgebra
  letI : HopfAlgebra k D := hHopf.hopfAlgebra
  letI : Group (D →ₐ[k] k) := hopfPointGroup
  letI : Algebra.FiniteType k Q.base := Q.finiteType
  letI : IsDomain Q.base := Function.Injective.isDomain Q.base.val Subtype.val_injective
  letI : FiniteDimensional k (HopfCotangent k Q.base) := hopfCotangent_finiteDimensional k Q.base
  let E := hopfLieVectorInvariantDerivations (k := k) (H := Q.base)
  letI : FiniteDimensional k 𝔤 := E.finiteDimensional
  letI : IsDomain D := Function.Injective.isDomain D.val Subtype.val_injective
  have hSplit : IsCompl 𝔰 (center k 𝔤) := by
    obtain ⟨⟨J, hJ, hComp⟩, _⟩ := hQ
    letI : IsKilling k J := hJ
    change IsCompl (derivedSeries k 𝔤 1) (center k 𝔤)
    rw [reductiveDerived_eq_killingComplement J hComp]
    exact hComp
  have hCenter : Subgroup.center (D →ₐ[k] k) = ⊥ :=
    derivedAdjointPoint_center_eq_bot V.matrix V.comul V.counit hV hSplit b s c hCoord hPoint hHopf
  have hKer : (hopfInvariantDerivationsMap hHopf.bialgHom).ker = center k 𝔤 :=
    derivedAdjointLieKernel_eq_center V.matrix V.comul V.counit hSplit s c hCoord hHopf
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
  let i := hHopf.bialgHom
  have hi : Injective i := Subtype.val_injective
  letI : Algebra.FiniteType k D := (D.fg_iff_finiteType).mp (Subalgebra.fg_def.mpr
    ⟨_, (Set.finite_range _).union (Set.finite_range _), rfl⟩)
  obtain ⟨S, hS, hSOne, hSMul⟩ := exists_deckPullbackFactor i hi R hROne hRMul
    (fun c' => exists_derivedAdjointBialgRestriction V.matrix V.comul V.counit hV b s c hPoint hHopf
      (R c') (bijective_hopfDeck_differential R hROne hRMul c'))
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
  have hInner (a : Multiplicative k) (u : D →ₐ[k] k) :
      u.comp (S (1, a) : D →ₐ[k] D) = MulAut.conj ((Polynomial.aeval a.toAdd).comp d) u := by
    obtain ⟨v, rfl⟩ := hopfPointRestriction_surjective_of_injective i hi u
    rw [AlgHom.comp_assoc, show (i : D →ₐ[k] Q.base).comp (S (1, a) : D →ₐ[k] D) =
      (R (1, a) : Q.base →ₐ[k] Q.base).comp (i : D →ₐ[k] Q.base) from
      congrArg (fun g : D →ₐc[k] Q.base => (g : D →ₐ[k] Q.base)) (hS (1, a)),
      ← AlgHom.comp_assoc]
    exact hInnerQ a.toAdd v
  have hdMul (t u : k) : hopfPointMul ((Polynomial.aeval t).comp d) ((Polynomial.aeval u).comp d) =
      (Polynomial.aeval (t + u)).comp d := by
    letI : Group (Q.base →ₐ[k] k) := hopfPointGroup
    let iP := hopfPointPrecompose (A := k) i
    change iP ((Polynomial.aeval t).comp p) * iP ((Polynomial.aeval u).comp p) =
      iP ((Polynomial.aeval (t + u)).comp p)
    rw [← map_mul]
    exact congrArg iP (hpMul t u)
  have hJ : Injective j := Q.projection_injective.comp hi
  have hSPoint (c' : C) (a : Multiplicative k) (x : H →ₐ[k] k) :
      (φ (c', a) x).comp (j : D →ₐ[k] H) = (x.comp (j : D →ₐ[k] H)).comp (S (c', a) : D →ₐ[k] D) := by
    have hSq : (B (c', a)).comp j = j.comp (S (c', a)) := by
      change (B (c', a)).comp (Q.projection.comp i) = (Q.projection.comp i).comp (S (c', a))
      rw [← BialgHom.comp_assoc, ← hRho, BialgHom.comp_assoc, ← hS, BialgHom.comp_assoc]
    rw [← hBPoint, AlgHom.comp_assoc, AlgHom.comp_assoc]
    exact congrArg (fun g : D →ₐc[k] H => x.comp (g : D →ₐ[k] H)) hSq
  obtain ⟨θ, I, f, l, hθ, hf, hf₀, hl, hlOne, hlMul, hlComp⟩ :=
    exists_absoluteFiniteQuotient_of_adjointDeck e chart φ F hF j hJ S hSOne hSMul
      hSPoint d hd₀ hdMul hInner hCenter (fun z hz => exists_algHom_ne_zero_of_finiteType hz)
      (scalarPoints_separate_polynomialDeckChart chart)
  refine ⟨d, fun c' => S (c', 1), θ, I, f, l, hθ, hSOne, ?_, hf, hf₀, hl, hlOne, hlMul, hlComp⟩
  intro c c'
  simpa only [Prod.mk_mul_mk, one_mul] using hSMul (c, 1) (c', 1)

end EValuesFactorization
