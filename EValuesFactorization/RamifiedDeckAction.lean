import EValuesFactorization.RamifiedStageRefinement
import EValuesFactorization.KummerDeck
import Mathlib.Algebra.Polynomial.Taylor

/-! The deck action on the ramified Laurent–log base fixes the original
Laurent coordinate and extends by the identity on the prefactors. -/

namespace EValuesFactorization

noncomputable section

open LaurentPolynomial
open scoped TensorProduct

variable (k : Type*) [Field k]

local notation "R" => LaurentPolynomial k
local notation "Q" => Polynomial R

private def polynomialTranslation (a : R) : Q ≃ₐ[R] Q :=
  AlgEquiv.ofAlgHom (Polynomial.taylorAlgHom a) (Polynomial.taylorAlgHom (-a))
    (AlgHom.ext fun p => by
      change Polynomial.taylor a (Polynomial.taylor (-a) p) = p
      rw [Polynomial.taylor_taylor, add_neg_cancel, Polynomial.taylor_zero])
    (AlgHom.ext fun p => by
      change Polynomial.taylor (-a) (Polynomial.taylor a p) = p
      rw [Polynomial.taylor_taylor, neg_add_cancel, Polynomial.taylor_zero])

/-- On the ramified variable and logarithm, this is `u ↦ ζu, ℓ ↦ ℓ+a`. -/
def laurentLogDeck (ζ : kˣ) (a : k) : Q ≃ₐ[k] Q :=
  (Polynomial.mapAlgEquiv (WideE.laurentScale ζ)).trans
    ((polynomialTranslation k (C a)).restrictScalars k)

@[simp] theorem laurentLogDeck_C (ζ : kˣ) (a : k) (p : R) :
    laurentLogDeck k ζ a (Polynomial.C p) = Polynomial.C (WideE.laurentScale ζ p) := by
  change Polynomial.taylor (C a) ((Polynomial.C p).map (WideE.laurentScale ζ).toRingHom) = _
  rw [Polynomial.map_C, Polynomial.taylor_apply, Polynomial.C_comp]
  rfl

@[simp] theorem laurentLogDeck_X (ζ : kˣ) (a : k) :
    laurentLogDeck k ζ a (Polynomial.X : Q) = Polynomial.X + Polynomial.C (C a) := by
  change Polynomial.taylor (C a) ((Polynomial.X : Q).map (WideE.laurentScale ζ).toRingHom) = _
  rw [Polynomial.map_X, Polynomial.taylor_apply, Polynomial.X_comp]

private theorem laurentScale_mul_apply (ζ ξ : kˣ) (p : R) :
    WideE.laurentScale ζ (WideE.laurentScale ξ p) = WideE.laurentScale (ζ * ξ) p := by
  have he : (WideE.laurentScale ζ).toAlgHom.comp (WideE.laurentScale ξ).toAlgHom =
      (WideE.laurentScale (ζ * ξ)).toAlgHom := by
    apply WideE.laurentAlgHom_ext
    change WideE.laurentScale ζ (WideE.laurentScale ξ (T 1)) = WideE.laurentScale (ζ * ξ) (T 1)
    have ht (u : kˣ) : WideE.laurentScale u (T 1) = C (u : k) * T 1 := by
      simpa only [Nat.cast_one, pow_one] using WideE.laurentScale_T_nat u 1
    rw [ht ξ, map_mul, WideE.laurentScale_C, ht ζ, ht (ζ * ξ), ← mul_assoc,
      ← (LaurentPolynomial.C : k →+* R).map_mul, Units.val_mul, mul_comm (ξ : k) (ζ : k)]
  exact DFunLike.congr_fun he p

/-- The Kummer scaling and logarithmic translations compose independently. -/
theorem laurentLogDeck_comp (ζ ξ : kˣ) (a b : k) (p : Q) :
    laurentLogDeck k ζ a (laurentLogDeck k ξ b p) = laurentLogDeck k (ζ * ξ) (a + b) p := by
  have hX : laurentLogDeck k ζ a (laurentLogDeck k ξ b (Polynomial.X : Q)) =
      laurentLogDeck k (ζ * ξ) (a + b) (Polynomial.X : Q) := by
    rw [laurentLogDeck_X, map_add, laurentLogDeck_X, laurentLogDeck_C, WideE.laurentScale_C,
      laurentLogDeck_X, map_add, map_add, add_assoc]
  induction p using Polynomial.induction_on' with
  | add p d hp hd => simp only [map_add, hp, hd]
  | monomial n b =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [map_mul, map_pow, laurentLogDeck_C, hX, laurentScale_mul_apply]

private theorem laurentScale_fixes_kummer {q : ℕ} (ζ : kˣ) (hζ : ζ ^ q = 1) (p : R) :
    WideE.laurentScale ζ (WideE.kummer k q p) = WideE.kummer k q p := by
  have he : (WideE.laurentScale ζ).toAlgHom.comp (WideE.kummerAlgHom k q) = WideE.kummerAlgHom k q := by
    apply WideE.laurentAlgHom_ext
    have hpow : (ζ : k) ^ q = 1 := congrArg Units.val hζ
    change WideE.laurentScale ζ (WideE.kummer k q (T 1)) = WideE.kummer k q (T 1)
    rw [WideE.kummer_T, mul_one, WideE.laurentScale_T_nat, hpow, map_one, one_mul]
  exact DFunLike.congr_fun he p

/-- The deck map is an algebra automorphism over the original Laurent base. -/
def ramifiedLogDeck {q : ℕ} (ζ : kˣ) (hζ : ζ ^ q = 1) (a : k) :
    RamifiedLogBase k q ≃ₐ[R] RamifiedLogBase k q :=
  AlgEquiv.ofRingEquiv (f := (laurentLogDeck k ζ a).toRingEquiv) fun p => by
    change laurentLogDeck k ζ a (Polynomial.C (WideE.kummer k q p)) =
      Polynomial.C (WideE.kummer k q p)
    rw [laurentLogDeck_C, laurentScale_fixes_kummer k ζ hζ]

variable {S : Type*} [CommRing S] [Algebra (LaurentPolynomial k) S]

/-- Extend the logarithmic and Kummer deck map to the relative stage,
fixing every actual prefactor. -/
def ramifiedRelativeDeck {q : ℕ} (ζ : kˣ) (hζ : ζ ^ q = 1) (a : k) :
    RamifiedRelativeStage k q S ≃ₐ[R] RamifiedRelativeStage k q S :=
  Algebra.TensorProduct.congr (AlgEquiv.refl : S ≃ₐ[R] S) (ramifiedLogDeck k ζ hζ a)

@[simp] theorem ramifiedRelativeDeck_tmul {q : ℕ} (ζ : kˣ) (hζ : ζ ^ q = 1) (a : k)
    (s : S) (p : RamifiedLogBase k q) :
    ramifiedRelativeDeck k ζ hζ a (s ⊗ₜ[R] p) = s ⊗ₜ[R] ramifiedLogDeck k ζ hζ a p := rfl

/-- The deck transformations on the prefactor algebra have the same product law. -/
theorem ramifiedRelativeDeck_comp {q : ℕ} (ζ ξ : kˣ) (hζ : ζ ^ q = 1) (hξ : ξ ^ q = 1)
    (a b : k) (x : RamifiedRelativeStage k q S) :
    ramifiedRelativeDeck k ζ hζ a (ramifiedRelativeDeck k ξ hξ b x) =
      ramifiedRelativeDeck k (ζ * ξ) (by rw [mul_pow, hζ, hξ, mul_one]) (a + b) x := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s p =>
    simp only [ramifiedRelativeDeck_tmul]
    exact congrArg (fun b : RamifiedLogBase k q => s ⊗ₜ[R] b) (laurentLogDeck_comp k ζ ξ a b p)

end

end EValuesFactorization
