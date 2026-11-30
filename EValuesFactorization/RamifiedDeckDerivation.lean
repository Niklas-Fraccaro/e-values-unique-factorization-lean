import EValuesFactorization.RamifiedDeckAction
import EValuesFactorization.RamifiedStageDerivation

/-! The Kummer and logarithmic deck transformations are differential. -/

namespace EValuesFactorization

noncomputable section

open LaurentPolynomial StrictEUnit
open scoped TensorProduct

variable (k : Type*) [Field k]

local notation "R" => LaurentPolynomial k
local notation "Q" => LaurentLogBase k

set_option maxRecDepth 4096

theorem euler_log_coordinate (q : ℕ) :
    manuscriptBaseDerivation q (Polynomial.X : Q) = 1 := by
  apply Polynomial.ext
  intro j
  apply Finsupp.ext
  intro n
  rw [manuscriptBaseDerivation_coeff]
  have hOne : (1 : R) n = if n = 0 then 1 else 0 := by
    rw [← LaurentPolynomial.T_zero]
    change Finsupp.single (0 : ℤ) (1 : k) n = _
    by_cases hn : n = 0
    · subst n
      rw [Finsupp.single_eq_same, if_pos rfl]
    · rw [Finsupp.single_eq_of_ne (Ne.symm hn), if_neg hn]
  cases j with
  | zero => simp [Polynomial.coeff_X, Polynomial.coeff_one]
  | succ j =>
    cases j with
    | zero => by_cases hn : n = 0 <;> simp [Polynomial.coeff_X, Polynomial.coeff_one, hOne, hn]
    | succ j => simp [Polynomial.coeff_X, Polynomial.coeff_one]

theorem euler_laurent_monomial (q : ℕ) (m : ℤ) :
    manuscriptBaseDerivation q (Polynomial.C (T m) : Q) =
      (((q : k)⁻¹ * (m : k)) : k) • (Polynomial.C (T m) : Q) := by
  apply Polynomial.ext
  intro j
  apply Finsupp.ext
  intro n
  rw [manuscriptBaseDerivation_coeff, Polynomial.coeff_smul, Finsupp.smul_apply]
  cases j with
  | zero =>
    simp only [Nat.zero_add, Polynomial.coeff_C_zero, Polynomial.coeff_C_succ,
      Finsupp.zero_apply, zero_mul, zero_add, smul_eq_mul]
    by_cases h : n = m
    · rw [h]
    · have hz : (T m : R) n = 0 := Finsupp.single_eq_of_ne (Ne.symm h)
      rw [hz, mul_zero, mul_zero]
  | succ j =>
    simp only [Polynomial.coeff_C_succ, Finsupp.zero_apply, zero_mul, mul_zero, zero_add, smul_zero]

/-- Both substitutions commute with the logarithmic Euler derivation. -/
theorem laurentLogDeck_differential (q : ℕ) (ζ : kˣ) (a : k) (p : Q) :
    manuscriptBaseDerivation q (laurentLogDeck k ζ a p) =
      laurentLogDeck k ζ a (manuscriptBaseDerivation q p) := by
  let D : Derivation k Q Q := manuscriptBaseDerivation q
  let σ : Q ≃ₐ[k] Q := laurentLogDeck k ζ a
  let G : Subalgebra k Q :=
    { carrier := {x | D (σ x) = σ (D x)}
      zero_mem' := by simp
      one_mem' := by simp
      algebraMap_mem' := fun c => by
        change D (σ (algebraMap k Q c)) = σ (D (algebraMap k Q c))
        simp only [σ.commutes, D.map_algebraMap, map_zero]
      add_mem' := fun {x y} hx hy => by
        change D (σ (x + y)) = σ (D (x + y))
        change D (σ x) = σ (D x) at hx
        change D (σ y) = σ (D y) at hy
        simp only [map_add, hx, hy]
      mul_mem' := fun {x y} hx hy => by
        change D (σ (x * y)) = σ (D (x * y))
        change D (σ x) = σ (D x) at hx
        change D (σ y) = σ (D y) at hy
        simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, hx, hy] }
  have hX : (Polynomial.X : Q) ∈ G := by
    change D (σ Polynomial.X) = σ (D Polynomial.X)
    have hC : Polynomial.C (C a) = algebraMap k Q a := rfl
    rw [show σ Polynomial.X = _ from laurentLogDeck_X k ζ a, map_add, hC, D.map_algebraMap,
      add_zero, show D Polynomial.X = 1 from euler_log_coordinate k q, map_one]
  have hU : (Polynomial.C (T 1) : Q) ∈ G := by
    change D (σ (Polynomial.C (T 1))) = σ (D (Polynomial.C (T 1)))
    have hScale : σ (Polynomial.C (T 1)) = (ζ : k) • (Polynomial.C (T 1) : Q) := by
      have ht : WideE.laurentScale ζ (T 1) = C (ζ : k) * T 1 := by
        simpa only [Nat.cast_one, pow_one] using WideE.laurentScale_T_nat ζ 1
      rw [show σ (Polynomial.C (T 1)) = _ from laurentLogDeck_C k ζ a _, ht, map_mul, Algebra.smul_def]
      rfl
    have hD : D (Polynomial.C (T 1)) = (q : k)⁻¹ • (Polynomial.C (T 1) : Q) := by
      simpa only [Int.cast_one, mul_one] using euler_laurent_monomial k q 1
    calc
      D (σ (Polynomial.C (T 1))) = (ζ : k) • ((q : k)⁻¹ • (Polynomial.C (T 1) : Q)) := by
        rw [hScale]
        exact (D.toLinearMap.map_smul (ζ : k) (Polynomial.C (T 1))).trans (congrArg ((ζ : k) • ·) hD)
      _ = σ (D (Polynomial.C (T 1))) := by rw [hD, map_smul, hScale, smul_comm]
  have hInv : (Polynomial.C (T (-1)) : Q) ∈ G := by
    let u : Q := Polynomial.C (T 1)
    let v : Q := Polynomial.C (T (-1))
    have huv : u * v = 1 := by
      rw [show u = Polynomial.C (T 1) from rfl, show v = Polynomial.C (T (-1)) from rfl,
        ← map_mul, ← T_add, show (1 : ℤ) + -1 = 0 by decide, T_zero, map_one]
    have hu : D (σ u) = σ (D u) := hU
    change D (σ v) = σ (D v)
    apply (isUnit_of_mul_eq_one _ _ (by rw [← map_mul, huv, map_one] : σ u * σ v = 1)).mul_left_cancel
    apply add_right_cancel (b := σ v * σ (D u))
    calc
      σ u * D (σ v) + σ v * σ (D u) = D (σ (u * v)) := by
        rw [map_mul, D.leibniz, smul_eq_mul, smul_eq_mul, hu]
      _ = σ (D (u * v)) := by rw [huv, map_one, D.map_one_eq_zero, map_zero]
      _ = σ u * σ (D v) + σ v * σ (D u) := by
        rw [D.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
  have hT (n : ℤ) : (Polynomial.C (T n) : Q) ∈ G := by
    refine Int.induction_on n ?_ ?_ ?_
    · simp only [T_zero, map_one]; exact G.one_mem
    · intro n hn
      rw [T_add, map_mul]
      exact G.mul_mem hn hU
    · intro n hn
      rw [sub_eq_add_neg, T_add, map_mul]
      exact G.mul_mem hn hInv
  have hC (f : R) : Polynomial.C f ∈ G := by
    induction f using LaurentPolynomial.induction_on' with
    | add f g hf hg => rw [map_add]; exact G.add_mem hf hg
    | C_mul_T m b =>
      rw [map_mul]
      exact G.mul_mem (G.algebraMap_mem b) (hT m)
  change p ∈ G
  induction p using Polynomial.induction_on' with
  | add p r hp hr => exact G.add_mem hp hr
  | monomial n b => rw [← Polynomial.C_mul_X_pow_eq_monomial]; exact G.mul_mem (hC b) (G.pow_mem hX n)

variable {S : Type*} [CommRing S] [Algebra k S] [Algebra (LaurentPolynomial k) S]
  [IsScalarTower k (LaurentPolynomial k) S]

/-- The Kummer scales and logarithmic translations act by Laurent-base algebra automorphisms. -/
def ramifiedRelativeDeckAction (q : ℕ) : rootsOfUnity q k × Multiplicative k →*
    (RamifiedRelativeStage k q S ≃ₐ[R] RamifiedRelativeStage k q S) :=
  MonoidHom.mk'
    (fun g => ramifiedRelativeDeck k (g.1 : kˣ) ((mem_rootsOfUnity q _).mp g.1.property)
      g.2.toAdd)
    (fun g h => AlgEquiv.ext fun x =>
      (ramifiedRelativeDeck_comp k (g.1 : kˣ) (h.1 : kˣ)
        ((mem_rootsOfUnity q _).mp g.1.property) ((mem_rootsOfUnity q _).mp h.1.property)
        g.2.toAdd h.2.toAdd x).symm)

/-- The deck automorphism is differential on the relative prefactor stage. -/
theorem ramifiedRelativeDeck_differential {q : ℕ} (hq : 0 < q) [CharZero k]
    (ζ : kˣ) (hζ : ζ ^ q = 1) (a : k) (dS : Derivation k S S)
    (hS : ∀ b, dS (algebraMap R S b) = algebraMap R S (WideE.laurentEulerDerivation b))
    (x : RamifiedRelativeStage k q S) :
    let D := ramifiedRelativeStageEulerDerivation k hq dS hS
    D (ramifiedRelativeDeck k ζ hζ a x) = ramifiedRelativeDeck k ζ hζ a (D x) := by
  let D := ramifiedRelativeStageEulerDerivation k hq dS hS
  change D (ramifiedRelativeDeck k ζ hζ a x) = ramifiedRelativeDeck k ζ hζ a (D x)
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s p =>
    simp only [D, ramifiedRelativeDeck_tmul, ramifiedRelativeStageEulerDerivation_tmul, map_add]
    congr 2
    exact laurentLogDeck_differential k q ζ a p

theorem ramifiedRelativeDeckAction_differential {q : ℕ} (hq : 0 < q) [CharZero k]
    (g : rootsOfUnity q k × Multiplicative k) (dS : Derivation k S S)
    (hS : ∀ b, dS (algebraMap R S b) = algebraMap R S (WideE.laurentEulerDerivation b))
    (x : RamifiedRelativeStage k q S) :
    let D := ramifiedRelativeStageEulerDerivation k hq dS hS
    D (ramifiedRelativeDeckAction k q g x) = ramifiedRelativeDeckAction k q g (D x) :=
  ramifiedRelativeDeck_differential k hq (g.1 : kˣ) ((mem_rootsOfUnity q _).mp g.1.property)
    g.2.toAdd dS hS x

end

end EValuesFactorization
