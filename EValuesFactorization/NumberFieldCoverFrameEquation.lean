import EValuesFactorization.NumberFieldCoverFrameModel
import EValuesFactorization.FormalDeckHorizontal

/-! The exact local equations descend with a Laurent–log frame. -/

noncomputable section

namespace EValuesFactorization

open HahnSeries StrictEUnit
open scoped LaurentSeries Matrix Polynomial

variable {k ι : Type*} [Field k] [CharZero k] [Algebra ℚ k] [Fintype ι] [DecidableEq ι]

local notation "B" f:max => (LaurentSeries f)[X]

set_option synthInstance.maxHeartbeats 85000

private theorem formalCoverFieldMap_deck {K L : Type*} [Field K] [Field L]
    (e : K →+* L) (ζ : Kˣ) (f : B K) :
    stage38_logMap e (formalLogRescale ζ f) =
      formalLogRescale (Units.map e.toMonoidHom ζ) (stage38_logMap e f) := by
  apply Polynomial.ext
  intro d
  apply HahnSeries.ext
  funext n
  rw [stage38_logMap_coeff]
  change e (((f.map (formalLaurentRescale ζ)).coeff d).coeff n) =
    (((stage38_logMap e f).map (formalLaurentRescale (Units.map e.toMonoidHom ζ))).coeff d).coeff n
  rw [Polynomial.coeff_map, Polynomial.coeff_map, formalLaurentRescale_coeff, formalLaurentRescale_coeff,
    stage38_logMap_coeff, map_mul, map_zpow₀]
  rfl

set_option maxHeartbeats 1300000 in
/-- The horizontal and deck equations over the coefficient field are
reflections of the literal equations in the original formal ring. -/
theorem exists_deckFrameEquation_over_coefficientField (F : IntermediateField ℚ k)
    (ζ : Fˣ) (D : (B F) → (B F)) (D' : (B k) → (B k))
    (A : Matrix ι ι (B F)) (a : ι → F) (w : ι → ℕ)
    (Y : (Matrix ι ι (B k))ˣ)
    (hD : ∀ f, stage38_logMap F.toSubfield.subtype (D f) = D' (stage38_logMap F.toSubfield.subtype f))
    (hY : Y.val.map D' + Y.val * Matrix.diagonal (fun j => algebraMap k (B k) ((a j : F) : k)) =
      (stage38_logMap F.toSubfield.subtype).mapMatrix A * Y.val)
    (hDeck : Y.val.map (formalLogRescale (Units.map F.toSubfield.subtype.toMonoidHom ζ)) =
      Y.val * Matrix.diagonal (fun j => algebraMap k (B k) ((((ζ : F) ^ w j) : F) : k)))
    (hCoeff : ∀ i j d n, ((Y.val i j).coeff d).coeff n ∈ F) :
    ∃ Z : (Matrix ι ι (B F))ˣ,
      (stage38_logMap F.toSubfield.subtype).mapMatrix Z.val = Y.val ∧
      Z.val.map D + Z.val * Matrix.diagonal (fun j => algebraMap F (B F) (a j)) = A * Z.val ∧
      Z.val.map (formalLogRescale ζ) =
        Z.val * Matrix.diagonal (fun j => algebraMap F (B F) ((ζ : F) ^ w j)) := by
  let e := F.toSubfield.subtype
  let φ := stage38_logMap e
  let M : Matrix ι ι (B F) →+* Matrix ι ι (B k) := φ.mapMatrix
  have hφ : Function.Injective φ := by
    intro p r h
    apply Polynomial.ext
    intro d
    apply HahnSeries.ext
    funext n
    have h' := congrArg (fun x : (B k) => (x.coeff d).coeff n) h
    exact e.injective (by simpa only [φ, stage38_logMap_coeff] using h')
  have hM : Function.Injective M := Matrix.map_injective hφ
  obtain ⟨Z, hZ⟩ := exists_logLaurentMatrixUnit_over_coefficientField F Y hCoeff
  have hZ' : M Z.val = Y.val := hZ
  have hDiag (v : ι → F) :
      M (Matrix.diagonal (fun j => algebraMap F (B F) (v j))) =
        Matrix.diagonal (fun j => algebraMap k (B k) (e (v j))) := by
    change (Matrix.diagonal _).map φ = _
    rw [Matrix.diagonal_map (map_zero φ)]
    exact congrArg Matrix.diagonal (funext fun j => formalCoverFieldMap_scalar e (v j))
  refine ⟨Z, hZ, ?_, ?_⟩
  · apply hM
    have hDZ : M (Z.val.map D) = Y.val.map D' := by
      rw [← hZ']
      exact Matrix.ext fun i j => hD (Z.val i j)
    rw [M.map_add, M.map_mul, M.map_mul, hDZ, hZ', hDiag]
    exact hY
  · apply hM
    have hDeckZ : M (Z.val.map (formalLogRescale ζ)) =
        Y.val.map (formalLogRescale (Units.map e.toMonoidHom ζ)) := by
      rw [← hZ']
      exact Matrix.ext fun i j => formalCoverFieldMap_deck e ζ (Z.val i j)
    rw [map_mul M, hDeckZ, hZ', hDiag]
    exact hDeck

end EValuesFactorization
