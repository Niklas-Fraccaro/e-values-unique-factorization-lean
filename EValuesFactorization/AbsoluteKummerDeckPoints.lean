import EValuesFactorization.KummerLogDeckChart
import EValuesFactorization.RamifiedDeckDerivation

/-! The exact ramified base detects the two deck parameters. -/

noncomputable section

open WideE LaurentPolynomial
open scoped TensorProduct Polynomial

namespace EValuesFactorization

variable {k : Type*} [Field k] {q : ℕ}

/-- The branches of the polynomial chart enumerate the original Kummer
group. -/
def kummerLogDeckBranches (hq : 0 < q) (ζ : k) (hζ : IsPrimitiveRoot ζ q) :
    Fin q ≃ rootsOfUnity q k := by
  let f (i : Fin q) : rootsOfUnity q k :=
    ⟨kummerLogDeckUnit hq ζ hζ i, (mem_rootsOfUnity q _).mpr (kummerLogDeckUnit_pow hq ζ hζ i)⟩
  apply Equiv.ofBijective f
  constructor
  · intro i j h
    apply Fin.ext
    exact hζ.pow_inj i.isLt j.isLt (congrArg (fun u : rootsOfUnity q k => (u.val : k)) h)
  · intro u
    letI : NeZero q := ⟨hq.ne'⟩
    have hu : (u.val : k) ^ q = 1 := congrArg Units.val ((mem_rootsOfUnity q _).mp u.property)
    obtain ⟨i, hi, h⟩ := hζ.eq_pow_of_pow_eq_one hu
    exact ⟨⟨i, hi⟩, Subtype.ext (Units.ext h)⟩

@[simp] theorem kummerLogDeckBranches_zero (hq : 0 < q) (ζ : k) (hζ : IsPrimitiveRoot ζ q) :
    kummerLogDeckBranches hq ζ hζ ⟨0, hq⟩ = 1 := by
  apply Subtype.ext
  apply Units.ext
  exact pow_zero ζ

/-- In the same branch enumeration, the original primitive root itself
determines the cyclic step, including when the period is one. -/
theorem exists_kummerLogDeckBranch_generator (hq : 0 < q) (ζ : k) (hζ : IsPrimitiveRoot ζ q) :
    ∃ c : rootsOfUnity q k, c ^ q = 1 ∧
      ζ ^ ((kummerLogDeckBranches hq ζ hζ).symm c).val = ζ := by
  let u := Units.mk0 ζ (hζ.ne_zero hq.ne')
  have hu : u ^ q = 1 := Units.ext hζ.pow_eq_one
  let c : rootsOfUnity q k := ⟨u, (mem_rootsOfUnity q _).mpr hu⟩
  refine ⟨c, Subtype.ext hu, ?_⟩
  have h := congrArg (fun x : rootsOfUnity q k => (x.val : k))
    ((kummerLogDeckBranches hq ζ hζ).apply_symm_apply c)
  exact h

variable {S : Type*} [CommRing S] [Algebra (LaurentPolynomial k) S]

local notation "R" => LaurentPolynomial k
local notation "Q" => RamifiedLogBase k q
local notation "P" => RamifiedRelativeStage k q S

theorem ramifiedRelativeDeckAction_branch_eq
    [Algebra k S] [IsScalarTower k R S]
    (hq : 0 < q) (ζ : k) (hζ : IsPrimitiveRoot ζ q) (i : Fin q) (x : Multiplicative k) :
    ramifiedRelativeDeckAction (S := S) k q (kummerLogDeckBranches hq ζ hζ i, x) =
      ramifiedRelativeDeck k (kummerLogDeckUnit hq ζ hζ i) (kummerLogDeckUnit_pow hq ζ hζ i) x.toAdd := rfl

set_option maxHeartbeats 850000 in
/-- A deck step fixes the original embedded ramified base only when both
its Kummer and its additive parameters are the identity. -/
theorem ramifiedRelativeDeckAction_eq_one_of_fixes_base
    (g : rootsOfUnity q k × Multiplicative k)
    [Algebra k S] [IsScalarTower k R S]
    (hj : Function.Injective (Algebra.TensorProduct.includeRight : Q →ₐ[R] P))
    (h : ∀ a : Q, ramifiedRelativeDeckAction k q g ((1 : S) ⊗ₜ[R] a) = (1 : S) ⊗ₜ[R] a) :
    g = 1 := by
  let u := (g.1 : kˣ)
  let x := g.2.toAdd
  let d := ramifiedLogDeck k u ((mem_rootsOfUnity q _).mp g.1.property) x
  have hd (a : Q) : d a = a := by
    apply hj
    exact h a
  have hu : u = 1 := by
    have h₁ := hd (Polynomial.C (KummerExtension.power k q 1))
    change laurentLogDeck k u x (Polynomial.C (T 1)) = Polynomial.C (T 1) at h₁
    rw [laurentLogDeck_C] at h₁
    have h₂ := Polynomial.C_injective h₁
    have hscale : WideE.laurentScale u (T 1) = C (u : k) * T 1 := by
      simpa only [Nat.cast_one, pow_one] using WideE.laurentScale_T_nat u 1
    rw [hscale] at h₂
    have h₃ : C (u : k) = (1 : R) :=
      (show IsUnit (T 1 : R) from isUnit_T 1).mul_right_cancel (by simpa only [one_mul] using h₂)
    apply Units.ext
    exact (algebraMap k R).injective (h₃.trans (map_one (algebraMap k R)).symm)
  have hx : x = 0 := by
    have h₁ := hd (Polynomial.X : Q)
    change laurentLogDeck k u x Polynomial.X = Polynomial.X at h₁
    rw [laurentLogDeck_X] at h₁
    have h₂ : (Polynomial.C (C x) : Q) = 0 := add_left_cancel (h₁.trans (add_zero _).symm)
    have h₃ := Polynomial.C_injective (h₂.trans Polynomial.C_0.symm)
    exact (algebraMap k R).injective (h₃.trans (map_zero (algebraMap k R)).symm)
  apply Prod.ext
  · exact Subtype.ext hu
  · exact congrArg Multiplicative.ofAdd hx

end EValuesFactorization
