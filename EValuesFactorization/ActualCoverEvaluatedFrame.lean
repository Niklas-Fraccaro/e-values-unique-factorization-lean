import EValuesFactorization.FormalCoverNormalFrames

/-! The selected origin and infinity points evaluate the same cover frame. -/

noncomputable section

namespace EValuesFactorization

open HahnSeries StrictEUnit WideE
open scoped LaurentSeries Matrix Polynomial TensorProduct

variable {k S ι α : Type*} [Field k] [CommRing S]
  [Algebra k S] [Algebra (LaurentPolynomial k) S] [Fintype ι] [DecidableEq ι]

local notation "R" => LaurentPolynomial k
local notation "B" => (LaurentSeries k)[X]
local notation "L" => LaurentLattice α B

set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 85000 in
/-- The two differential equations use the evaluations of one invertible
matrix of the cover algebra. The infinity equation converts the Euler
coefficient matrix to the connection in the original variable. -/
theorem evaluatedCoverFrame_equations
    (D : Derivation k S S) (Y : (Matrix ι ι S)ˣ) (C : Matrix ι ι R)
    (hY : matrixDerivative D Y.val = (algebraMap R S).mapMatrix C * Y.val)
    {q qi : ℕ} (hq : 0 < q) (hqi : 0 < qi) (w : (α →₀ ℤ) →+ k)
    (s₀ : S →ₐ[k] B) (si : S →ₐ[k] L)
    (h₀ : ∀ a, formalLaurentLogDerivation q (s₀ a) = s₀ (D a))
    (hi : ∀ a, phaseDerivation (formalInfinityLaurentLogDerivation qi) w (si a) =
      si (algebraMap R S (LaurentPolynomial.T (-1)) * D a))
    (hBase₀ : ∀ a : R, s₀ (algebraMap R S a) =
      Polynomial.C (TateDisk.formalLaurentExpand k q hq (laurentPolynomialToSeries a)))
    (hBasei : ∀ a : R, si (algebraMap R S a) =
      (AddMonoidAlgebra.singleZeroRingHom : B →+* L)
        (Polynomial.C (TateDisk.formalLaurentExpand k qi hqi (laurentPolynomialToSeriesAtInfinity a)))) :
    let A := (((LaurentPolynomial.T (-1) : R) • C)ᵀ)
    let Y₀ := Units.map s₀.toRingHom.mapMatrix.toMonoidHom Y
    let Yi := Units.map si.toRingHom.mapMatrix.toMonoidHom Y
    (matrixDerivative (formalLaurentLogDerivation q) Y₀.val =
      (((single (1 : ℤ) (1 : k) • (A.map laurentPolynomialToSeries)ᵀ).map
        (TateDisk.formalLaurentExpand k q hq)).map Polynomial.C) * Y₀.val) ∧
      matrixDerivative (phaseDerivation (formalInfinityLaurentLogDerivation qi) w) Yi.val =
        (AddMonoidAlgebra.singleZeroRingHom : B →+* L).mapMatrix
          (((Aᵀ.map laurentPolynomialToSeriesAtInfinity).map
            (TateDisk.formalLaurentExpand k qi hqi)).map Polynomial.C) * Yi.val := by
  intro A Y₀ Yi
  let t : R := LaurentPolynomial.T (-1)
  let e := (Polynomial.C : LaurentSeries k →+* B).comp (TateDisk.formalLaurentExpand k q hq)
  let ei := (AddMonoidAlgebra.singleZeroRingHom : B →+* L).comp
    ((Polynomial.C : LaurentSeries k →+* B).comp (TateDisk.formalLaurentExpand k qi hqi))
  have hOne : laurentPolynomialToSeries (LaurentPolynomial.T 1 : R) = single (1 : ℤ) (1 : k) :=
    laurentPolynomialToSeries_single 1 1
  have ht (a : R) : single (1 : ℤ) (1 : k) * laurentPolynomialToSeries (t * a) =
      laurentPolynomialToSeries a := by
    rw [← hOne, ← map_mul]
    change laurentPolynomialToSeries (LaurentPolynomial.T 1 * (LaurentPolynomial.T (-1) * a)) =
      laurentPolynomialToSeries a
    rw [← mul_assoc, ← LaurentPolynomial.T_add, show (1 : ℤ) + (-1) = 0 by decide,
      LaurentPolynomial.T_zero, one_mul]
  constructor
  · have hMap : matrixDerivative (formalLaurentLogDerivation q) Y₀.val =
        s₀.toRingHom.mapMatrix (matrixDerivative D Y.val) :=
      Matrix.ext fun i j => h₀ (Y.val i j)
    rw [hMap, hY, map_mul]
    congr 1
    apply Matrix.ext
    intro i j
    change s₀ (algebraMap R S (C i j)) = e (single (1 : ℤ) (1 : k) * laurentPolynomialToSeries (t * C i j))
    rw [ht]
    exact hBase₀ (C i j)
  · let Di : Derivation k S S := (algebraMap R S t) • D
    have hDi : matrixDerivative Di Y.val = (algebraMap R S).mapMatrix (t • C) * Y.val := by
      change (algebraMap R S t) • matrixDerivative D Y.val = (algebraMap R S).mapMatrix (t • C) * Y.val
      rw [hY, ← smul_mul_assoc]
      congr 1
      ext i j
      simp only [Matrix.smul_apply, RingHom.mapMatrix_apply, Matrix.map_apply, smul_eq_mul, map_mul]
    have hMap : matrixDerivative (phaseDerivation (formalInfinityLaurentLogDerivation qi) w) Yi.val =
        si.toRingHom.mapMatrix (matrixDerivative Di Y.val) :=
      Matrix.ext fun i j => hi (Y.val i j)
    rw [hMap, hDi, map_mul]
    congr 1
    apply Matrix.ext
    intro i j
    change si (algebraMap R S (t * C i j)) = ei (laurentPolynomialToSeriesAtInfinity (t * C i j))
    exact hBasei (t * C i j)

omit [Algebra R S] in
/-- The same matrix is equivariant after mapping it to the relative cover
algebra with its prescribed connected coaction. -/
theorem coverFrame_map_stage_of_coaction
    {A H : Type*} [CommRing A] [CommRing H] [Algebra k A] [Algebra k H]
    (a : S →ₐ[k] A) (ρ : S →ₐ[k] S ⊗[k] H) (σ : A →ₐ[k] A ⊗[k] H)
    (ha : ∀ s, σ (a s) = Algebra.TensorProduct.map a (AlgHom.id k H) (ρ s))
    (Y : Matrix ι ι S) (U : Matrix ι ι H)
    (hY : Y.map ρ.toRingHom =
      Y.map (Algebra.TensorProduct.includeLeft : S →ₐ[k] S ⊗[k] H).toRingHom *
        U.map (Algebra.TensorProduct.includeRight : H →ₐ[k] S ⊗[k] H).toRingHom) :
    (Y.map a.toRingHom).map σ.toRingHom =
      (Y.map a.toRingHom).map (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] H).toRingHom *
        U.map (Algebra.TensorProduct.includeRight : H →ₐ[k] A ⊗[k] H).toRingHom := by
  let e := (Algebra.TensorProduct.map a (AlgHom.id k H)).toRingHom
  let lS : S →ₐ[k] S ⊗[k] H := Algebra.TensorProduct.includeLeft
  let rS : H →ₐ[k] S ⊗[k] H := Algebra.TensorProduct.includeRight
  let lA : A →ₐ[k] A ⊗[k] H := Algebra.TensorProduct.includeLeft
  let rA : H →ₐ[k] A ⊗[k] H := Algebra.TensorProduct.includeRight
  have hl (s : S) : e (lS s) = lA (a s) := by
    change (Algebra.TensorProduct.map a (AlgHom.id k H)) (s ⊗ₜ[k] (1 : H)) =
      a s ⊗ₜ[k] (1 : H)
    rw [Algebra.TensorProduct.map_tmul, map_one]
  have hr (u : H) : e (rS u) = rA u := by
    change (Algebra.TensorProduct.map a (AlgHom.id k H)) ((1 : S) ⊗ₜ[k] u) =
      (1 : A) ⊗ₜ[k] u
    rw [Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]
  calc
    _ = e.mapMatrix (Y.map ρ.toRingHom) := Matrix.ext fun i j => ha (Y i j)
    _ = e.mapMatrix (Y.map lS.toRingHom) * e.mapMatrix (U.map rS.toRingHom) := by
      rw [hY, map_mul]
    _ = _ := congrArg₂ (· * ·) (Matrix.ext fun i j => hl (Y i j)) (Matrix.ext fun i j => hr (U i j))

omit [Algebra R S] in
/-- The selected polynomial-logarithmic origin points give the same
horizontal points and power-cover equality in the fraction field. -/
theorem selectedCoverOrigin_to_ambient
    {Rold : Type*} [CommRing Rold] [Algebra k Rold] [Algebra Rold S] [CharZero k]
    {q m : ℕ} (hq : 0 < q) (hm : 0 < m)
    (δ : Derivation k Rold Rold) (D : Derivation k S S)
    (b₀ : Rold →ₐ[k] B) (s₀ : S →ₐ[k] B)
    (hb : ∀ a, formalLaurentLogDerivation q (b₀ a) = b₀ (δ a))
    (hs : ∀ a, formalLaurentLogDerivation (q * m) (s₀ a) = s₀ (D a))
    (hMatch : ∀ a, s₀ (algebraMap Rold S a) = stage38_logRamification m hm.ne' (b₀ a)) :
    let b := stage38_logAmbient.comp b₀
    let s := stage38_logAmbient.comp s₀
    (∀ a, formalAmbientDerivation q hq.ne' (b a) = b (δ a)) ∧
      (∀ a, formalAmbientDerivation (q * m) (Nat.mul_pos hq hm).ne' (s a) = s (D a)) ∧
      ∀ a, s (algebraMap Rold S a) = TateDisk.formalRatFuncExpand k m hm (b a) := by
  intro b s
  let L₀ := RatFunc (LaurentSeries k)
  let e := algebraMap B L₀
  refine ⟨?_, ?_, ?_⟩
  · intro a
    exact (formalLaurentLogDerivation_to_field q hq.ne' (b₀ a)).trans (congrArg e (hb a))
  · intro a
    exact (formalLaurentLogDerivation_to_field (q * m) (Nat.mul_pos hq hm).ne' (s₀ a)).trans
      (congrArg e (hs a))
  · intro a
    exact (congrArg e (hMatch a)).trans (TateDisk.formalRatFuncExpand_algebraMap m hm (b₀ a)).symm

end EValuesFactorization
