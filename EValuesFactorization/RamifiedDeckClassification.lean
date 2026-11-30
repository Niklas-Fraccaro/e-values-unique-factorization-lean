import EValuesFactorization.RamifiedDeckDerivation

/-! Differential automorphisms of the ramified Laurent–log base. -/

namespace EValuesFactorization

noncomputable section

open LaurentPolynomial StrictEUnit

variable (k : Type*) [Field k] [CharZero k]

local notation "R" => LaurentPolynomial k
local notation "Q" => LaurentLogBase k

/-- The ramified Laurent–log base already has exact ground constants. -/
theorem ramifiedLogBase_constants (q : ℕ) (hq : 0 < q) (x : Q)
    (hx : manuscriptBaseDerivation q x = 0) : ∃ c : k, algebraMap k Q c = x := by
  have h : formalAmbientDerivation q hq.ne' (formalBaseEmbedding x) = 0 := by
    rw [formalBaseEmbedding_differential, hx, map_zero]
  obtain ⟨c, hc⟩ := (formalAmbientDerivation_constants q hq.ne' _).mp h
  exact ⟨c, formalBaseEmbedding_injective ((formalBaseEmbedding (k := k)).commutes c |>.trans hc)⟩

omit [CharZero k] in
private theorem ramifiedLogBase_coordinate_power (q : ℕ) :
    (Polynomial.C (T 1) : RamifiedLogBase k q) ^ q = algebraMap R (RamifiedLogBase k q) (T 1) := by
  change (Polynomial.C (T 1) : Q) ^ q = Polynomial.C (WideE.kummer k q (T 1))
  rw [← map_pow, T_pow, mul_one, WideE.kummer_T, mul_one]

/-- A differential Laurent-base automorphism is a Kummer scale and a logarithmic translation. -/
theorem exists_ramifiedLogDeck_of_differential (q : ℕ) (hq : 0 < q)
    (e : RamifiedLogBase k q ≃ₐ[R] RamifiedLogBase k q)
    (he : ∀ x, ramifiedLogEulerDerivation k q (e x) = e (ramifiedLogEulerDerivation k q x)) :
    ∃ (ζ : kˣ) (hζ : ζ ^ q = 1) (a : k), e = ramifiedLogDeck k ζ hζ a := by
  let D : Derivation k Q Q := manuscriptBaseDerivation q
  let σ : Q ≃ₐ[k] Q := e.restrictScalars k
  let u : Q := Polynomial.C (T 1)
  let v : Q := Polynomial.C (T (-1))
  let L : Q := Polynomial.X
  let γ : k := (q : k)⁻¹
  have hσ (x : Q) : D (σ x) = σ (D x) := he x
  have huv : u * v = 1 := by
    change Polynomial.C (T 1) * Polynomial.C (T (-1)) = (1 : Q)
    rw [← map_mul, ← T_add, show (1 : ℤ) + -1 = 0 by decide, T_zero, map_one]
  have hu : IsUnit u := isUnit_of_mul_eq_one u v huv
  have hdU : D u = γ • u := by
    simpa only [D, u, γ, Int.cast_one, mul_one] using euler_laurent_monomial k q 1
  have hdV : D v = (-γ) • v := by
    simpa only [D, v, γ, Int.cast_neg, Int.cast_one, mul_neg, mul_one] using euler_laurent_monomial k q (-1)
  have hdL : D L = 1 := euler_log_coordinate k q
  have hdσU : D (σ u) = γ • σ u := by rw [hσ, hdU, map_smul]
  have hcU : D (σ u * v) = 0 := by
    rw [D.leibniz, smul_eq_mul, smul_eq_mul, hdσU, hdV, Algebra.smul_def, Algebra.smul_def, map_neg]
    ring
  have hcL : D (σ L - L) = 0 := by rw [map_sub, hσ, hdL, map_one, sub_self]
  obtain ⟨c, hc⟩ := ramifiedLogBase_constants k q hq _ hcU
  obtain ⟨a, ha⟩ := ramifiedLogBase_constants k q hq _ hcL
  have hUimage : σ u = algebraMap k Q c * u := by
    rw [hc, mul_assoc, mul_comm v u, huv, mul_one]
  have hLimage : σ L = L + algebraMap k Q a := by
    rw [ha]
    ring
  have hqU : σ u ^ q = u ^ q := by
    have h := (e.commutes (T 1 : R)).trans (ramifiedLogBase_coordinate_power k q).symm
    rw [← ramifiedLogBase_coordinate_power k q, map_pow] at h
    exact h
  have hcpow : c ^ q = 1 := by
    apply (algebraMap k Q).injective
    apply mul_right_cancel₀ (pow_ne_zero q hu.ne_zero)
    rw [(algebraMap k Q).map_pow, ← mul_pow, ← hUimage, hqU, map_one, one_mul]
  let ζ := Units.mk0 c (by intro h; rw [h, zero_pow hq.ne'] at hcpow; exact zero_ne_one hcpow)
  have hζ : ζ ^ q = 1 := Units.ext hcpow
  refine ⟨ζ, hζ, a, ?_⟩
  let τ := laurentLogDeck k ζ a
  let i : R →ₐ[k] Q := Polynomial.CAlgHom
  have hC : σ.toAlgHom.comp i = τ.toAlgHom.comp i := by
    apply WideE.laurentAlgHom_ext
    change σ u = τ u
    have hScale : WideE.laurentScale ζ (T 1) = C (ζ : k) * T 1 := by
      simpa only [Nat.cast_one, pow_one] using WideE.laurentScale_T_nat ζ 1
    rw [hUimage, show τ u = Polynomial.C (WideE.laurentScale ζ (T 1)) from laurentLogDeck_C k ζ a _,
      hScale, map_mul]
    rfl
  have hL : σ L = τ L := by
    rw [hLimage, show τ L = L + Polynomial.C (C a) from laurentLogDeck_X k ζ a]
    rfl
  apply AlgEquiv.ext
  intro x
  change σ (x : Q) = τ (x : Q)
  induction x using Polynomial.induction_on' with
  | add x y hx hy => simp only [map_add, hx, hy]
  | monomial n b =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow, hL]
    exact congrArg (fun z : Q => z * τ L ^ n) (DFunLike.congr_fun hC b)

end

end EValuesFactorization
