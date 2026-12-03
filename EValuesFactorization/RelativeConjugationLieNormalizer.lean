import EValuesFactorization.DerivedAdjointCoordinates
import EValuesFactorization.HopfInvariantDifferentialTransport
import EValuesFactorization.HopfMapFromPoints
import WideE.GaloisKernelReduction

/-! Scalar normalization of an actual relative group normalizes its original
faithful derived Lie matrices. -/

noncomputable section

open LieAlgebra WideE
open scoped BigOperators Matrix TensorProduct

namespace EValuesFactorization

variable {k G H ι : Type*} [Field k] [IsAlgClosed k]
  [CommRing G] [HopfAlgebra k G] [CommRing H] [HopfAlgebra k H]
  [IsDomain H] [Algebra.FiniteType k H] [Fintype ι] [DecidableEq ι]

omit [IsAlgClosed k] [IsDomain H] [Algebra.FiniteType k H] in
private theorem tensorPoint_comp_conjugation {A : Type*} [CommRing A] [Algebra k A]
    (r : G →ₐ[k] H) (a : G →ₐ[k] k) (p : H →ₐ[k] A) :
    p.comp ((tensorPoint ((Algebra.ofId k H).comp a) r).comp (hopfConjugation k G)) =
      (tensorPoint ((Algebra.ofId k A).comp a) (p.comp r)).comp (hopfConjugation k G) := by
  rw [← AlgHom.comp_assoc]
  congr 1
  apply Algebra.TensorProduct.ext'
  intro x y
  simp only [AlgHom.comp_apply, tensorPoint_tmul, Algebra.ofId_apply, map_mul, AlgHom.commutes]

set_option maxHeartbeats 1300000 in
/-- Scalar normalization yields the relative conjugation morphism over the
original relative group, keeping the literal comparison with universal
conjugation. -/
theorem exists_relativeConjugationBialgHom
    (r : G →ₐc[k] H) (hr : Function.Surjective r) (a : G →ₐ[k] k)
    (hNorm : ∀ p : H →ₐ[k] k, ∃ q : H →ₐ[k] k,
      (tensorPoint a (p.comp (r : G →ₐ[k] H))).comp (hopfConjugation k G) =
        q.comp (r : G →ₐ[k] H)) :
    ∃ b : H →ₐc[k] H,
      (b : H →ₐ[k] H).comp (r : G →ₐ[k] H) =
        (tensorPoint ((Algebra.ofId k H).comp a) (r : G →ₐ[k] H)).comp
          (hopfConjugation k G) := by
  let R : G →ₐ[k] H := r
  let u := (tensorPoint ((Algebra.ofId k H).comp a) R).comp (hopfConjugation k G)
  letI : Group (G →ₐ[k] k) := hopfPointGroup
  letI : Group (H →ₐ[k] k) := hopfPointGroup
  let F := hopfPointPrecompose (A := k) r
  have hU (p : H →ₐ[k] k) : p.comp u = MulAut.conj a (F p) := by
    rw [tensorPoint_comp_conjugation]
    change (tensorPoint a (p.comp R)).comp (hopfConjugation k G) = _
    exact hopfConjugation_eval a (p.comp R)
  have hKill (x : G) (hx : x ∈ RingHom.ker R.toRingHom) : u x = 0 := by
    by_contra hn
    obtain ⟨p, hp⟩ := exists_algHom_ne_zero_of_finiteType (k := k) hn
    obtain ⟨q, hq⟩ := hNorm p
    have h : p.comp u = q.comp R := by
      rw [hU p]
      exact (hopfConjugation_eval a (p.comp R)).symm.trans hq
    exact hp ((AlgHom.congr_fun h x).trans (map_zero q ▸ congrArg q (RingHom.mem_ker.mp hx)))
  let e := Ideal.quotientKerAlgEquivOfSurjective (f := R) hr
  let v := (Ideal.Quotient.liftₐ (RingHom.ker R.toRingHom) u hKill).comp e.symm.toAlgHom
  have hv : v.comp R = u := by
    apply AlgHom.ext
    intro x
    change Ideal.Quotient.liftₐ (RingHom.ker R.toRingHom) u hKill (e.symm (R x)) = _
    rw [show R x = e (Ideal.Quotient.mk (RingHom.ker R.toRingHom) x) from rfl, e.symm_apply_apply]
    rfl
  have hAction (p : H →ₐ[k] k) : F (p.comp v) = MulAut.conj a (F p) := by
    change (p.comp v).comp R = _
    rw [AlgHom.comp_assoc, hv, hU]
  have hInj : Function.Injective F := by
    intro p q hpq
    apply AlgHom.ext
    intro x
    obtain ⟨y, rfl⟩ := hr x
    exact AlgHom.congr_fun hpq y
  have hε : (Bialgebra.counitAlgHom k H).comp v = Bialgebra.counitAlgHom k H := by
    change (1 : H →ₐ[k] k).comp v = 1
    apply hInj
    rw [hAction, map_one, map_one]
  have hMul (p q : H →ₐ[k] k) : (hopfPointMul p q).comp v = hopfPointMul (p.comp v) (q.comp v) := by
    change (p * q).comp v = p.comp v * q.comp v
    apply hInj
    rw [hAction, map_mul F, map_mul, map_mul F, hAction, hAction]
  exact ⟨bialgHom_of_groupPoints v hε hMul, hv⟩

omit [IsAlgClosed k] [IsDomain H] [Algebra.FiniteType k H] in
set_option maxHeartbeats 1600000 in
/-- The differential of a factored relative conjugation is the literal
absolute matrix conjugation in the same faithful space. -/
theorem relativeLieMatrix_conjugation
    (r : G →ₐc[k] H) (a : G →ₐ[k] k) (b : H →ₐc[k] H)
    (hb : (b : H →ₐ[k] H).comp (r : G →ₐ[k] H) =
        (tensorPoint ((Algebra.ofId k H).comp a) (r : G →ₐ[k] H)).comp
          (hopfConjugation k G))
    (U : (Matrix ι ι G)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
    (V : (Matrix ι ι H)ˣ) (hV : V.val = U.val.map (r : G →ₐ[k] H))
    (hΔV : ∀ i j, Coalgebra.comul (R := k) (V.val i j) = ∑ l, V.val i l ⊗ₜ[k] V.val l j)
    (y : hopfInvariantDerivations k H) :
    let M := hopfLieMatrixHom V.val hΔV
    let A := hopfPointMatrix U hΔ hε a
    A.val * M y * A.inv = M (hopfInvariantDerivationsMap b y) := by
  let R : G →ₐ[k] H := r
  let B : H →ₐ[k] H := b
  let E := hopfLieVectorInvariantDerivations (k := k) (H := H)
  let M := hopfLieMatrixHom V.val hΔV
  let A := hopfPointMatrix U hΔ hε a
  let f := hopfInvariantDerivationsMap b
  let π := hopfLiePullback (A := k) R (BialgHomClass.counitAlgHom_comp r)
  let ξ := hopfLiePullback (A := k) B (BialgHomClass.counitAlgHom_comp b)
  have hMatrix (x : hopfInvariantDerivations k H) :
      hopfCotangentMatrix U.val (π (E.symm x)) = M x := by
    apply Matrix.ext
    intro i j
    change π (E.symm x) (hopfCotangentProjection k G (U.val i j)) = hopfLieMatrix V.val x i j
    rw [hopfLiePullback_projection, ← show V.val i j = R (U.val i j) from congrArg (fun X => X i j) hV]
    have h := hopfLieMatrix_invariantDerivations V.val (E.symm x)
    change hopfLieMatrix V.val (E (E.symm x)) = _ at h
    rw [E.apply_symm_apply] at h
    exact congrArg (fun X : Matrix ι ι k => X i j) h.symm
  have hCot (w : HopfLieVector k H k) : π (ξ w) = hopfAdjoint a (π w) := by
    apply (hopfInfinitesimalPointEquiv k G k).injective
    apply Subtype.ext
    change hopfLieInfinitesimalPoint (π (ξ w)) = hopfLieInfinitesimalPoint (hopfAdjoint a (π w))
    rw [hopfLieInfinitesimalPoint_pullback, hopfLieInfinitesimalPoint_pullback, AlgHom.comp_assoc]
    rw [hb, tensorPoint_comp_conjugation, ← hopfLieInfinitesimalPoint_pullback]
    exact hopfInfinitesimal_conjugation a (π w)
  change A.val * M y * A.inv = M (f y)
  rw [← hMatrix y, ← hMatrix (f y), ← hopfCotangentMatrix_adjoint U hΔ hε a]
  have hf : E.symm (f y) = ξ (E.symm y) := by
    rw [hopfInvariantDerivationsMap_eq_cotangentPullback, Function.comp_apply,
      Function.comp_apply, E.symm_apply_apply]
  rw [hf, hCot]

set_option maxHeartbeats 1600000 in
/-- The literal absolute conjugation of the original relative derived
Lie matrices lands in the same relative derived Lie image. -/
theorem exists_relativeDerivedMatrix_conjugate
    (r : G →ₐc[k] H) (hr : Function.Surjective r) (a : G →ₐ[k] k)
    (hNorm : ∀ p : H →ₐ[k] k, ∃ q : H →ₐ[k] k,
      (tensorPoint a (p.comp (r : G →ₐ[k] H))).comp (hopfConjugation k G) =
        q.comp (r : G →ₐ[k] H))
    (U : (Matrix ι ι G)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
    (V : (Matrix ι ι H)ˣ) (hV : V.val = U.val.map (r : G →ₐ[k] H))
    (hΔV : ∀ i j, Coalgebra.comul (R := k) (V.val i j) = ∑ l, V.val i l ⊗ₜ[k] V.val l j)
    (y : derivedSeries k (hopfInvariantDerivations k H) 1) :
    let M := hopfLieMatrixHom V.val hΔV
    let A := hopfPointMatrix U hΔ hε a
    ∃ z : derivedSeries k (hopfInvariantDerivations k H) 1,
      A.val * M y.val * A.inv = M z.val := by
  obtain ⟨b, hb⟩ := exists_relativeConjugationBialgHom r hr a hNorm
  exact ⟨derivedLieRestriction (hopfInvariantDerivationsMap b) y,
    relativeLieMatrix_conjugation r a b hb U hΔ hε V hV hΔV y.val⟩

end EValuesFactorization
