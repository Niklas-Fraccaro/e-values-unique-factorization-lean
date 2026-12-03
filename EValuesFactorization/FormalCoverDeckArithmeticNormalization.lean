import EValuesFactorization.FormalCoverNormalFrames
import EValuesFactorization.FormalCoverOrdinaryFrame
import EValuesFactorization.NumberFieldTameCoverOfDeckFrames

/-! The exact original cover frame, ranked deck packet, and finite right factor. -/

noncomputable section

open HahnSeries StrictEUnit WideE
open scoped LaurentSeries Matrix Polynomial

namespace EValuesFactorization

variable {k : Type*} [Field k] [CharZero k]

local notation "L" => LaurentSeries k
local notation "B" => (LaurentSeries k)[X]
local notation "I" d:max => Fin (d + 1)

omit [CharZero k] in
/-- Evaluating the original finite right factor in the Laurent-log field
retains the chosen Laurent prefactor. -/
theorem formalCover_ambientFactorization {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ℕ} (hq : 0 < q) (Y : Matrix ι ι B) (F : Matrix ι ι L) (W : Matrix ι ι (LaurentLogBase k))
    (hY : Y = F.map (fun x => Polynomial.C (TateDisk.formalLaurentExpand k q hq x)) *
        W.map laurentLogToSeriesPolynomial) :
    Y.map stage38_logAmbient =
      F.map ((RatFunc.C : L →+* RatFunc L).comp (TateDisk.formalLaurentExpand k q hq)) *
        W.map formalBaseEmbedding.toRingHom := by
  let l := (stage38_logAmbient : B →ₐ[k] RatFunc L).toRingHom
  change l.mapMatrix Y = _
  rw [hY, map_mul]
  congr 1

omit [CharZero k] in
private theorem formalCoverLog_mapBase_scalar (x : k) :
    laurentLogToSeriesPolynomial (algebraMap k (LaurentLogBase k) x) = algebraMap k B x := by
  change (Polynomial.C (algebraMap k (LaurentPolynomial k) x)).map
    laurentPolynomialToSeries.toRingHom = Polynomial.C (algebraMap k L x)
  rw [Polynomial.map_C]
  exact congrArg Polynomial.C (laurentPolynomialToSeries.commutes x)

variable [IsAlgClosed k]

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 85000 in
/-- The origin and infinity evaluations of the original fundamental matrix
produce the deck packet and the factorization of that original matrix.
The constant basis used for the origin deck is included in the finite factor. -/
theorem exists_fourierCoverDeckFrame_of_formalCoverPoints {d : ℕ} {α : Type*}
    {q qi : ℕ} (hq : 0 < q) (hqi : 0 < qi)
    (ζ ζi : kˣ) (hζ : IsPrimitiveRoot (ζ : k) q) (hζi : IsPrimitiveRoot (ζi : k) qi)
    (wt : (α →₀ ℤ) →+ k) (hwt : Function.Injective wt)
    (A : Matrix (I d) (I d) (LaurentPolynomial k)) (Y₀ : (Matrix (I d) (I d) B)ˣ)
    (Yinf : (Matrix (I d) (I d) (LaurentLattice α B))ˣ)
    (hY₀ : matrixDerivative (formalLaurentLogDerivation q) Y₀.val =
      (((single (1 : ℤ) (1 : k) • (A.map laurentPolynomialToSeries)ᵀ).map
        (TateDisk.formalLaurentExpand k q hq)).map Polynomial.C) * Y₀.val)
    (hYinf : matrixDerivative (phaseDerivation (formalInfinityLaurentLogDerivation qi) wt) Yinf.val =
      (AddMonoidAlgebra.singleZeroRingHom : B →+* LaurentLattice α B).mapMatrix
        (((Aᵀ.map laurentPolynomialToSeriesAtInfinity).map
          (TateDisk.formalLaurentExpand k qi hqi)).map Polynomial.C) * Yinf.val) :
    ∃ (deck : FourierCoverDeckFrame k d) (W : (Matrix (I d) (I d) (LaurentLogBase k))ˣ),
      deck.originDegree = q ∧ deck.infinityDegree = qi ∧ deck.connection = A ∧
      Y₀.val = deck.prefactor.val.map (fun x => Polynomial.C (TateDisk.formalLaurentExpand k q hq x)) *
        W.val.map laurentLogToSeriesPolynomial := by
  let C₀ := single (1 : ℤ) (1 : k) • (A.map laurentPolynomialToSeries)ᵀ
  obtain ⟨P, w, Z, hZ, hOrigin, hDeck⟩ :=
    exists_originDeckFrame_of_ordinaryFrame hq ζ hζ C₀ Y₀ hY₀
  obtain ⟨_, _, _, _, phase, wi, Zinf, _, _, hInfinity, hDeckInf⟩ :=
    exists_infinityDeckFrame_of_formalPhasePoint hqi ζi hζi wt hwt
      (Aᵀ.map laurentPolynomialToSeriesAtInfinity) Yinf hYinf
  obtain ⟨F, N, hN, _, hFactor, _⟩ := exists_formalCoverEulerPrefactor_of_deckFrame hq ζ hζ w C₀ Z hOrigin hDeck
  let W₀ := ramifiedBaseMatrix (fun j => ((w j).val : ℤ)) N hN
  let W₁ := Units.map (algebraMap k (LaurentLogBase k)).mapMatrix.toMonoidHom P⁻¹
  let W := W₀ * W₁
  refine ⟨{
    originDegree := q
    infinityDegree := qi
    originDegree_pos := hq
    infinityDegree_pos := hqi
    originRoot := ζ
    infinityRoot := ζi
    originPrimitive := hζ
    infinityPrimitive := hζi
    originWeight := w
    infinityWeight := wi
    connection := A
    phase := phase
    origin := Z
    infinity := Zinf
    originEquation := hOrigin
    originDeck := hDeck
    infinityEquation := hInfinity
    infinityDeck := hDeckInf
    prefactor := F
    logGenerator := N
    nilpotentGenerator := hN
    originFactorization := hFactor }, W, rfl, rfl, rfl, ?_⟩
  have hZ' : Z.val = F.val.map (fun x => Polynomial.C (TateDisk.formalLaurentExpand k q hq x)) *
      W₀.val.map laurentLogToSeriesPolynomial := by
    rw [hFactor, formalCoverLog_baseFactor, Matrix.map_mul, Matrix.mul_assoc]
    rfl
  have hW₁ : W₁.val.map laurentLogToSeriesPolynomial = (algebraMap k B).mapMatrix (P⁻¹).val :=
    Matrix.ext fun i j => formalCoverLog_mapBase_scalar ((P⁻¹).val i j)
  change Y₀.val = F.val.map (fun x => Polynomial.C (TateDisk.formalLaurentExpand k q hq x)) *
    (W₀.val * W₁.val).map laurentLogToSeriesPolynomial
  rw [Matrix.map_mul, ← Matrix.mul_assoc, ← hZ', hW₁, hZ, Matrix.mul_assoc,
    ← map_mul, P.mul_inv, map_one, Matrix.mul_one]

end EValuesFactorization
