import EValuesFactorization.KummerDeckEquiv
import EValuesFactorization.PolynomialTensorRight
import EValuesFactorization.RamifiedDeckAction
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.RingTheory.TensorProduct.Pi

/-! The absolute Kummer–logarithmic base has split cyclic branches and a
polynomial coordinate for the difference of the two logarithms. -/

noncomputable section

open WideE
open scoped TensorProduct Polynomial

namespace EValuesFactorization

variable {k : Type*} [Field k] {q : ℕ}

local notation "R" => LaurentPolynomial k
local notation "A" => KummerExtension k q
local notation "Q" => A[X]

private theorem deckRoot_pow (ζ : k) (hζ : IsPrimitiveRoot ζ q) (i : ℕ) :
    (ζ ^ i) ^ q = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- The absolute base chart evaluates the ramified coefficient on each cyclic
branch and sends the second logarithm to the first plus the free difference. -/
theorem exists_kummerLogDeckChart (hq : 0 < q) (ζ : k) (hζ : IsPrimitiveRoot ζ q) :
    ∃ e : (Q ⊗[R] Q) ≃ₐ[Q] (Fin q → Q[X]),
      (∀ a : Q, ∀ b : A, ∀ i : Fin q,
        e (a ⊗ₜ[R] Polynomial.C b) i = Polynomial.C
          (a * Polynomial.C (kummerDeckFromRoot hq (ζ ^ i.val) (deckRoot_pow ζ hζ i.val) b))) ∧
      ∀ i : Fin q, e ((1 : Q) ⊗ₜ[R] (Polynomial.X : Q)) i = Polynomial.X + Polynomial.C Polynomial.X := by
  obtain ⟨eK, heK⟩ := exists_kummerSplitChart hq ζ hζ
  let eBase : (Q ⊗[A] (A ⊗[R] A)) ≃ₐ[Q] (Q ⊗[R] A) :=
    Algebra.TensorProduct.cancelBaseChange R A Q Q A
  let eSplit := Algebra.TensorProduct.congr (AlgEquiv.refl : Q ≃ₐ[Q] Q) eK
  let ePi := Algebra.TensorProduct.piRight A Q Q (fun _ : Fin q => A)
  let eUnits := AlgEquiv.piCongrRight (fun _ : Fin q => Algebra.TensorProduct.rid A Q Q)
  let eCoeff : (Q ⊗[R] A) ≃ₐ[Q] (Fin q → Q) :=
    eBase.symm.trans (eSplit.trans (ePi.trans eUnits))
  have hCoeff (a : Q) (b : A) (i : Fin q) :
      eCoeff (a ⊗ₜ[R] b) i =
        a * Polynomial.C (kummerDeckFromRoot hq (ζ ^ i.val) (deckRoot_pow ζ hζ i.val) b) := by
    have hBase : eBase.symm (a ⊗ₜ[R] b) = a ⊗ₜ[A] ((1 : A) ⊗ₜ[R] b) := by
      apply eBase.injective
      rw [eBase.apply_symm_apply, Algebra.TensorProduct.cancelBaseChange_tmul, one_smul]
    change eUnits (ePi (eSplit (eBase.symm (a ⊗ₜ[R] b)))) i = _
    rw [hBase]
    change eUnits (ePi (a ⊗ₜ[A] eK ((1 : A) ⊗ₜ[R] b))) i = _
    rw [Algebra.TensorProduct.piRight_tmul]
    change Algebra.TensorProduct.rid A Q Q (a ⊗ₜ[A] eK ((1 : A) ⊗ₜ[R] b) i) = _
    rw [Algebra.TensorProduct.rid_tmul, Algebra.smul_def, heK, one_mul, mul_comm a]
    rfl
  let ePoly : (Fin q → Q)[X] ≃ₐ[Q] (Fin q → Q[X]) :=
    { Polynomial.piEquiv (fun _ : Fin q => Q) with
      commutes' := fun a => by
        funext i
        change (Polynomial.C (fun _ : Fin q => a)).map (Pi.evalRingHom _ i) = Polynomial.C a
        rw [Polynomial.map_C]
        rfl }
  let eShift := AlgEquiv.piCongrRight
    (fun _ : Fin q => Polynomial.algEquivAevalXAddC (Polynomial.X : Q))
  have hShift (p : Fin q → Q[X]) (i : Fin q) :
      eShift p i = (p i).comp (Polynomial.X + Polynomial.C (Polynomial.X : Q)) := by
    change Polynomial.algEquivAevalXAddC (Polynomial.X : Q) (p i) = _
    rw [Polynomial.algEquivAevalXAddC_apply]
    rfl
  have hPoly (p : (Fin q → Q)[X]) (i : Fin q) :
      ePoly p i = p.map (Pi.evalRingHom _ i) := rfl
  let e₀ : (Q ⊗[R] Q) ≃ₐ[Q] (Q ⊗[R] A)[X] := polynomialTensorRightEquiv
  let e := e₀.trans ((Polynomial.mapAlgEquiv eCoeff).trans (ePoly.trans eShift))
  refine ⟨e, ?_, ?_⟩
  · intro a b i
    change eShift (ePoly (Polynomial.mapAlgEquiv eCoeff (e₀ (a ⊗ₜ[R] Polynomial.C b)))) i = _
    rw [show e₀ (a ⊗ₜ[R] Polynomial.C b) = Polynomial.C (a ⊗ₜ[R] b) from
      polynomialTensorRightEquiv_tmul_C a b]
    rw [hShift, hPoly]
    change (((Polynomial.C (a ⊗ₜ[R] b)).map eCoeff.toRingHom).map (Pi.evalRingHom _ i)).comp _ = _
    rw [Polynomial.map_C, Polynomial.map_C, Polynomial.C_comp]
    change Polynomial.C (eCoeff (a ⊗ₜ[R] b) i) = _
    rw [hCoeff]
  · intro i
    change eShift (ePoly (Polynomial.mapAlgEquiv eCoeff
      (e₀ ((1 : Q) ⊗ₜ[R] (Polynomial.X : Q))))) i = _
    rw [show e₀ ((1 : Q) ⊗ₜ[R] (Polynomial.X : Q)) = Polynomial.X from
      polynomialTensorRightEquiv_one_tmul_X]
    rw [hShift, hPoly]
    change (((Polynomial.X : (Q ⊗[R] A)[X]).map eCoeff.toRingHom).map (Pi.evalRingHom _ i)).comp _ = _
    rw [Polynomial.map_X, Polynomial.map_X, Polynomial.X_comp]

set_option maxHeartbeats 850000 in
/-- Branch zero at zero logarithmic difference is the multiplication map
on the original base. -/
theorem kummerLogDeckChart_identity (hq : 0 < q) (ζ : k) (hζ : IsPrimitiveRoot ζ q)
    (e : (Q ⊗[R] Q) ≃ₐ[Q] (Fin q → Q[X]))
    (hC : ∀ a : Q, ∀ b : A, ∀ i : Fin q,
      e (a ⊗ₜ[R] Polynomial.C b) i =
        Polynomial.C (a * Polynomial.C (kummerDeckFromRoot hq (ζ ^ i.val) (deckRoot_pow ζ hζ i.val) b)))
    (hX : ∀ i : Fin q, e ((1 : Q) ⊗ₜ[R] (Polynomial.X : Q)) i = Polynomial.X + Polynomial.C Polynomial.X)
    (a b : Q) :
    (e (a ⊗ₜ[R] b) ⟨0, hq⟩).eval 0 = a * b := by
  let i₀ : Fin q := ⟨0, hq⟩
  let ι : Q →ₐ[R] Q ⊗[R] Q := Algebra.TensorProduct.includeRight
  let ev := Polynomial.evalRingHom (0 : Q)
  let g : Q →+* Q := ev.comp ((Pi.evalRingHom (fun _ : Fin q => Q[X]) i₀).comp
    (e.toRingHom.comp ι.toRingHom))
  have hD : kummerDeckFromRoot hq (ζ ^ i₀.val) (deckRoot_pow ζ hζ i₀.val) = AlgHom.id R A := by
    apply kummerExtension_algHom_ext hq
    rw [kummerDeckFromRoot_coordinate]
    simp [i₀]
  have hg : g = RingHom.id Q := by
    apply Polynomial.ringHom_ext
    · intro c
      change (e ((1 : Q) ⊗ₜ[R] Polynomial.C c) i₀).eval 0 = Polynomial.C c
      rw [hC, hD, AlgHom.id_apply, one_mul, Polynomial.eval_C]
    · change (e ((1 : Q) ⊗ₜ[R] (Polynomial.X : Q)) i₀).eval 0 = _
      rw [hX, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add]
      rfl
  have hLeft : e (a ⊗ₜ[R] (1 : Q)) i₀ = Polynomial.C a := congrFun (e.commutes a) i₀
  have hRight : (e ((1 : Q) ⊗ₜ[R] b) i₀).eval 0 = b := RingHom.congr_fun hg b
  have hSplit : a ⊗ₜ[R] b = (a ⊗ₜ[R] (1 : Q)) * ((1 : Q) ⊗ₜ[R] b) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  change (e (a ⊗ₜ[R] b) i₀).eval 0 = _
  rw [hSplit, map_mul, Pi.mul_apply, Polynomial.eval_mul, hLeft, Polynomial.eval_C, hRight]

/-- The unit used by the cyclic branch of the absolute deck chart. -/
def kummerLogDeckUnit (hq : 0 < q) (ζ : k) (hζ : IsPrimitiveRoot ζ q) (i : Fin q) : kˣ :=
  Units.mk0 (ζ ^ i.val) (pow_ne_zero _ (hζ.ne_zero hq.ne'))

theorem kummerLogDeckUnit_pow (hq : 0 < q) (ζ : k) (hζ : IsPrimitiveRoot ζ q) (i : Fin q) :
    kummerLogDeckUnit hq ζ hζ i ^ q = 1 := by
  apply Units.ext
  exact deckRoot_pow ζ hζ i.val

set_option maxHeartbeats 850000 in
/-- Specializing the logarithmic difference gives the prescribed deck
automorphism on both the Kummer and logarithmic coordinates. -/
theorem kummerLogDeckChart_eval (hq : 0 < q) (ζ : k) (hζ : IsPrimitiveRoot ζ q)
    (e : (Q ⊗[R] Q) ≃ₐ[Q] (Fin q → Q[X]))
    (hC : ∀ a : Q, ∀ b : A, ∀ i : Fin q,
      e (a ⊗ₜ[R] Polynomial.C b) i = Polynomial.C
        (a * Polynomial.C (kummerDeckFromRoot hq (ζ ^ i.val) (deckRoot_pow ζ hζ i.val) b)))
    (hX : ∀ i : Fin q, e ((1 : Q) ⊗ₜ[R] (Polynomial.X : Q)) i = Polynomial.X + Polynomial.C Polynomial.X)
    (i : Fin q) (x : k) (b : Q) :
    (e ((1 : Q) ⊗ₜ[R] b) i).eval (algebraMap k Q x) =
      ramifiedLogDeck k (kummerLogDeckUnit hq ζ hζ i) (kummerLogDeckUnit_pow hq ζ hζ i) x b := by
  let u := kummerLogDeckUnit hq ζ hζ i
  let g : Q →+* Q := (Polynomial.evalRingHom (algebraMap k Q x)).comp
    ((Pi.evalRingHom (fun _ : Fin q => Q[X]) i).comp
      (e.toRingHom.comp (Algebra.TensorProduct.includeRight : Q →ₐ[R] Q ⊗[R] Q).toRingHom))
  let d := ramifiedLogDeck k u (kummerLogDeckUnit_pow hq ζ hζ i) x
  have hg : g = d.toRingHom := by
    apply Polynomial.ringHom_ext
    · intro c
      change (e ((1 : Q) ⊗ₜ[R] Polynomial.C c) i).eval (algebraMap k Q x) = d (Polynomial.C c)
      rw [hC, one_mul, Polynomial.eval_C]
      change Polynomial.C (kummerDeckFromRoot hq (ζ ^ i.val) (deckRoot_pow ζ hζ i.val) c) =
        laurentLogDeck k u x (Polynomial.C c)
      rw [laurentLogDeck_C]
      let r : A →ₐ[R] A := AlgHom.mk (WideE.laurentScale u).toRingHom (fun a => by
        have he := d.commutes a
        change laurentLogDeck k u x (Polynomial.C (WideE.kummer k q a)) =
          Polynomial.C (WideE.kummer k q a) at he
        rw [laurentLogDeck_C] at he
        exact Polynomial.C_injective he)
      have h := kummerExtension_algHom_ext hq (f := kummerDeckFromRoot hq (ζ ^ i.val)
        (deckRoot_pow ζ hζ i.val)) (g := r) (by
          rw [kummerDeckFromRoot_coordinate]
          change LaurentPolynomial.C (ζ ^ i.val) * LaurentPolynomial.T 1 =
            WideE.laurentScale u (LaurentPolynomial.T 1)
          simpa only [Nat.cast_one, pow_one] using (WideE.laurentScale_T_nat u 1).symm)
      exact congrArg Polynomial.C (AlgHom.congr_fun h c)
    · change (e ((1 : Q) ⊗ₜ[R] (Polynomial.X : Q)) i).eval (algebraMap k Q x) = d Polynomial.X
      rw [hX, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      change algebraMap k Q x + Polynomial.X = laurentLogDeck k u x Polynomial.X
      rw [laurentLogDeck_X, add_comm]
      rfl
  exact RingHom.congr_fun hg b

end EValuesFactorization
