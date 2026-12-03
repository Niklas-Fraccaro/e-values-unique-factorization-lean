import EValuesFactorization.FormalCoverDeck
import EValuesFactorization.FormalCoverLogGauge

/-! The deck action respects the horizontal equation on formal cover frames. -/

noncomputable section

namespace EValuesFactorization

open StrictEUnit HahnSeries
open scoped LaurentSeries Polynomial

variable {k : Type*} [Field k]

local notation "B" => (k⸨X⸩)[X]

/-- The deck action on Laurent coefficients fixes the logarithm. -/
def formalLogRescale (ζ : kˣ) : B →+* B :=
  Polynomial.mapRingHom (formalLaurentRescale ζ)

theorem formalLaurentRescale_constant (ζ : kˣ) (c : k) :
    formalLaurentRescale ζ (HahnSeries.single 0 c) = HahnSeries.single 0 c := by
  apply HahnSeries.ext
  funext n
  rw [formalLaurentRescale_coeff]
  by_cases hn : n = 0
  · simp [hn]
  · simp [HahnSeries.coeff_single, hn, Ne.symm hn]

private theorem formalLaurentRescale_euler (ζ : kˣ) (f : k⸨X⸩) :
    formalLaurentRescale ζ (laurentEuler f) = laurentEuler (formalLaurentRescale ζ f) := by
  apply HahnSeries.ext
  funext n
  rw [formalLaurentRescale_coeff, laurentEuler_coeff, laurentEuler_coeff, formalLaurentRescale_coeff]
  exact mul_left_comm _ _ _

private theorem formalLogRescale_euler (ζ : kˣ) (N : k) (p : B) :
    formalLogRescale ζ (logPolynomialEuler N p) = logPolynomialEuler N (formalLogRescale ζ p) := by
  unfold formalLogRescale
  apply Polynomial.ext
  intro n
  change ((logPolynomialEuler N p).map (formalLaurentRescale ζ)).coeff n =
    (logPolynomialEuler N (p.map (formalLaurentRescale ζ))).coeff n
  rw [Polynomial.coeff_map, logPolynomialEuler_coeff, logPolynomialEuler_coeff,
    Polynomial.coeff_map, Polynomial.coeff_map, map_add, map_mul, map_mul, map_add, map_natCast,
    map_one, formalLaurentRescale_constant, formalLaurentRescale_euler]

theorem formalLogRescale_algebraMap (ζ : kˣ) (c : k) :
    formalLogRescale ζ (algebraMap k B c) = algebraMap k B c := by
  change (algebraMap k B c).map (formalLaurentRescale ζ) = _
  rw [Polynomial.algebraMap_apply, Polynomial.map_C, LaurentSeries.algebraMap_apply,
    HahnSeries.C_apply, formalLaurentRescale_constant]

/-- The finite period of Laurent rescaling persists with logarithms. -/
theorem formalLogRescale_iterate_of_pow_eq_one (ζ : kˣ) (q : ℕ)
    (hζ : (ζ : k) ^ q = 1) (p : B) : (formalLogRescale ζ)^[q] p = p := by
  have hCoeff (r n : ℕ) :
      ((formalLogRescale ζ)^[r] p).coeff n = (formalLaurentRescale ζ)^[r] (p.coeff n) := by
    induction r with
    | zero => rfl
    | succ r hr =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        change ((((formalLogRescale ζ)^[r] p).map (formalLaurentRescale ζ)).coeff n) = _
        rw [Polynomial.coeff_map, hr]
  apply Polynomial.ext
  intro n
  exact (hCoeff q n).trans (formalLaurentRescale_iterate_of_pow_eq_one ζ q hζ _)

/-- Deck transport preserves normalized Euler horizontality. -/
theorem formalLogRescale_differential [CharZero k] (ζ : kˣ) (q : ℕ) (p : B) :
    formalLogRescale ζ (formalLaurentLogDerivation q p) =
      formalLaurentLogDerivation q (formalLogRescale ζ p) := by
  change formalLogRescale ζ (algebraMap k B ((q : k)⁻¹) * logPolynomialEuler (q : k) p) =
    algebraMap k B ((q : k)⁻¹) * logPolynomialEuler (q : k) (formalLogRescale ζ p)
  rw [map_mul, formalLogRescale_algebraMap, formalLogRescale_euler]

/-- If the connection has deck-invariant coefficients, the corresponding
formal frames differ by a constant matrix. -/
theorem exists_formalCoverDeckTransition [CharZero k]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (ζ : kˣ) (q : ℕ) (hq : q ≠ 0)
    (A : Matrix ι ι (LaurentSeries k)) (Y : (Matrix ι ι B)ˣ)
    (hA : A.map (formalLaurentRescale ζ) = A)
    (hY : matrixDerivative (formalLaurentLogDerivation q) Y.val = A.map Polynomial.C * Y.val) :
    ∃ G : Matrix ι ι k, Y.val.map (formalLogRescale ζ) = Y.val * G.map (algebraMap k B) := by
  let D := formalLaurentLogDerivation (k := k) q
  let e := formalLogRescale ζ
  let Z := Y.val.map e
  have hDZ : matrixDerivative D Z = (matrixDerivative D Y.val).map e := by
    apply Matrix.ext
    intro i j
    exact (formalLogRescale_differential ζ q (Y.val i j)).symm
  have hInvariant : (A.map Polynomial.C).map e = A.map Polynomial.C := by
    apply Matrix.ext
    intro i j
    change (Polynomial.C (A i j)).map (formalLaurentRescale ζ) = Polynomial.C (A i j)
    rw [Polynomial.map_C]
    exact congrArg Polynomial.C (congrArg (fun M : Matrix ι ι (LaurentSeries k) => M i j) hA)
  have hZ : matrixDerivative D Z = A.map Polynomial.C * Z := by
    rw [hDZ, hY, Matrix.map_mul, hInvariant]
  let M := (Y⁻¹).val * Z
  have hM : matrixDerivative D M = 0 :=
    fundamental_matrix_transition_constant D (A.map Polynomial.C) Y Z hY hZ
  have hConst (i j : ι) : ∃ c : k, M i j = algebraMap k B c := by
    have h := congrArg (fun V : Matrix ι ι B => V i j) hM
    change algebraMap k B ((q : k)⁻¹) * logPolynomialEuler (q : k) (M i j) = 0 at h
    have hq' : (q : k) ≠ 0 := Nat.cast_ne_zero.mpr hq
    have hInv : algebraMap k B ((q : k)⁻¹) ≠ 0 :=
      (map_ne_zero (algebraMap k B)).mpr (inv_ne_zero hq')
    obtain ⟨c, hc⟩ := (logPolynomialEuler_eq_zero_iff_exists_scalar (q : k) hq' (M i j)).mp
      ((mul_eq_zero.mp h).resolve_left hInv)
    exact ⟨c, by rw [hc, Polynomial.algebraMap_apply, LaurentSeries.algebraMap_apply, C_apply]⟩
  choose g hG using hConst
  let G : Matrix ι ι k := g
  have hG' : M = G.map (algebraMap k B) := Matrix.ext hG
  refine ⟨G, ?_⟩
  rw [← hG', show M = (Y⁻¹).val * Z from rfl, ← mul_assoc, Y.mul_inv, one_mul]

/-- The deck generator acts on the formal solution frame through a constant
matrix whose period divides the degree of the cover. -/
theorem exists_formalCoverDeckTransition_of_root [CharZero k]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (ζ : kˣ) (q : ℕ) (hq : q ≠ 0)
    (hζ : (ζ : k) ^ q = 1) (A : Matrix ι ι (LaurentSeries k)) (Y : (Matrix ι ι B)ˣ)
    (hA : A.map (formalLaurentRescale ζ) = A)
    (hY : matrixDerivative (formalLaurentLogDerivation q) Y.val = A.map Polynomial.C * Y.val) :
    ∃ G : Matrix ι ι k, G ^ q = 1 ∧
      Y.val.map (formalLogRescale ζ) = Y.val * G.map (algebraMap k B) := by
  obtain ⟨G, hG⟩ := exists_formalCoverDeckTransition ζ q hq A Y hA hY
  let e := formalLogRescale ζ
  let f := algebraMap k B
  let T := f.mapMatrix G
  have hT : e.mapMatrix T = T :=
    Matrix.ext fun i j => formalLogRescale_algebraMap ζ (G i j)
  have hIter (n : ℕ) : Y.val.map (fun p => e^[n] p) = Y.val * T ^ n := by
    induction n with
    | zero => simp [Function.iterate_zero]
    | succ n hn =>
        have hStep : Y.val.map (fun p => e^[n + 1] p) =
            e.mapMatrix (Y.val.map (fun p => e^[n] p)) := by
          apply Matrix.ext
          intro i j
          exact Function.iterate_succ_apply' _ _ _
        rw [hStep, hn, map_mul, map_pow, hT]
        change (Y.val.map e) * T ^ n = _
        rw [hG, mul_assoc, pow_succ']
        rfl
  have hP : Y.val.map (fun p => e^[q] p) = Y.val :=
    Matrix.ext fun i j => formalLogRescale_iterate_of_pow_eq_one ζ q hζ (Y.val i j)
  have hIdentity : T ^ q = 1 :=
    Y.isUnit.mul_left_cancel ((hIter q).symm.trans (hP.trans (mul_one Y.val).symm))
  refine ⟨G, ?_, hG⟩
  apply Matrix.map_injective f.injective
  change f.mapMatrix (G ^ q) = f.mapMatrix 1
  rw [map_pow, map_one]
  exact hIdentity

end EValuesFactorization
