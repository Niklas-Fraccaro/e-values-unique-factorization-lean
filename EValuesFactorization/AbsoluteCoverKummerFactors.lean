import EValuesFactorization.FormalCoverOrdinaryFrame
import EValuesFactorization.RamifiedRelativeStage

/-! The finite Laurent–log factor is a genuine relative Kummer coordinate. -/

noncomputable section

namespace EValuesFactorization

open StrictEUnit WideE HahnSeries
open scoped LaurentSeries Matrix Polynomial

variable {k ι : Type*} [Field k] [CharZero k] [IsAlgClosed k]
  [Fintype ι] [DecidableEq ι]

local notation "L" => LaurentSeries k
local notation "B" => (LaurentSeries k)[X]

local instance : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective

omit [CharZero k] [IsAlgClosed k] in
/-- The finite Laurent-log factor embeds into the ambient field through its
actual relative Kummer base. -/
theorem exists_absoluteCoverKummerFactor_of_factorization
    {q : ℕ} (hq : 0 < q) (Y : Matrix ι ι B) (F : Matrix ι ι L)
    (V : Matrix ι ι (LaurentLogBase k))
    (hV : Y = F.map (fun x => Polynomial.C (TateDisk.formalLaurentExpand k q hq x)) *
        V.map laurentLogToSeriesPolynomial) :
    ∃ W : Matrix ι ι (RamifiedLogBase k q),
      Y.map stage38_logAmbient =
        F.map ((RatFunc.C : L →+* RatFunc L).comp (stage38_laurentRamification q hq.ne').toRingHom) *
          W.map (fun b => formalBaseEmbedding (b.map (KummerExtension.toLaurent k q).toRingHom)) := by
  let e := KummerExtension.toLaurent k q
  let l : B →+* RatFunc L := (stage38_logAmbient : B →ₐ[k] RatFunc L).toRingHom
  let W := V.map (Polynomial.mapRingHom e.symm.toRingHom)
  have hW (i j : ι) : (W i j).map e.toRingHom = V i j := by
    apply Polynomial.ext
    intro n
    change (((V i j).map e.symm.toRingHom).map e.toRingHom).coeff n = _
    rw [Polynomial.coeff_map, Polynomial.coeff_map]
    exact e.apply_symm_apply _
  refine ⟨W, ?_⟩
  have hL : l.mapMatrix (F.map (fun x => Polynomial.C (TateDisk.formalLaurentExpand k q hq x))) =
      F.map ((RatFunc.C : L →+* RatFunc L).comp (stage38_laurentRamification q hq.ne').toRingHom) := by
    apply Matrix.ext
    intro i j
    change (algebraMap B (RatFunc L)) (Polynomial.C (TateDisk.formalLaurentExpand k q hq (F i j))) =
      RatFunc.C (stage38_laurentRamification q hq.ne' (F i j))
    rw [RatFunc.algebraMap_C] <;> rfl
  have hR : l.mapMatrix (V.map laurentLogToSeriesPolynomial) =
      W.map (fun b => formalBaseEmbedding (b.map (KummerExtension.toLaurent k q).toRingHom)) := by
    apply Matrix.ext
    intro i j
    change stage38_logAmbient (laurentLogToSeriesPolynomial (V i j)) =
      formalBaseEmbedding ((W i j).map e.toRingHom)
    rw [hW] <;> rfl
  change l.mapMatrix Y = _
  rw [hV, map_mul l.mapMatrix, hL, hR]

/-- The horizontal formal matrix has the exact prefactor and Kummer part
required by the later-stage group realization. -/
theorem exists_absoluteCoverKummerFactors
    {q : ℕ} (hq : 0 < q) (ζ : kˣ) (hζ : IsPrimitiveRoot (ζ : k) q)
    (A : Matrix ι ι L) (Y : (Matrix ι ι B)ˣ)
    (hY : matrixDerivative (formalLaurentLogDerivation q) Y.val =
      (A.map (TateDisk.formalLaurentExpand k q hq)).map Polynomial.C * Y.val) :
    ∃ (F : (Matrix ι ι L)ˣ) (W : Matrix ι ι (RamifiedLogBase k q)),
      Y.val.map stage38_logAmbient =
        F.val.map ((RatFunc.C : L →+* RatFunc L).comp (stage38_laurentRamification q hq.ne').toRingHom) *
          W.map (fun b => formalBaseEmbedding (b.map (KummerExtension.toLaurent k q).toRingHom)) := by
  obtain ⟨F, V, hV⟩ := exists_formalCoverOrdinaryPrefactor hq ζ hζ A Y hY
  obtain ⟨W, hW⟩ := exists_absoluteCoverKummerFactor_of_factorization hq Y.val F.val V.val hV
  exact ⟨F, W, hW⟩

omit [IsAlgClosed k] in
/-- The literal prefactor of the origin deck frame has the required finite
Kummer factor in the field of the relative stage. -/
theorem exists_absoluteCoverKummerFactor_of_deckPrefactor
    {q : ℕ} (hq : 0 < q) (w : ι → Fin q) (Y : Matrix ι ι B) (F : Matrix ι ι L)
    (N : Matrix ι ι k) (hN : IsNilpotent N)
    (hY : Y = ((F.map (TateDisk.formalLaurentExpand k q hq)) *
          Matrix.diagonal (fun j => single ((w j).val : ℤ) 1)).map Polynomial.C *
        finiteLogMatrixExponential (N.map (algebraMap k L))) :
    ∃ W : Matrix ι ι (RamifiedLogBase k q),
      Y.map stage38_logAmbient =
        F.map ((RatFunc.C : L →+* RatFunc L).comp (stage38_laurentRamification q hq.ne').toRingHom) *
          W.map (fun b => formalBaseEmbedding (b.map (KummerExtension.toLaurent k q).toRingHom)) := by
  let V := ramifiedBaseMatrix (fun j => ((w j).val : ℤ)) N hN
  apply exists_absoluteCoverKummerFactor_of_factorization hq Y F V.val
  rw [hY, formalCoverLog_baseFactor, Matrix.map_mul, mul_assoc]
  rfl

end EValuesFactorization
