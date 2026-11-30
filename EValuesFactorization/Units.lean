import EValuesFactorization.ExponentialIndependence
import EValuesFactorization.ScalarPrime
import WideE.StrictCorollary
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Unit agreement for the two rings of Siegel E-values and their exponential subring. -/

noncomputable section

namespace EValuesFactorization

local notation "k" => WideE.AlgebraicComplex
local instance : Algebra k exponentialAlgebra := exponentialAlgebra.algebra
local instance : IsAlgClosed k := IsAlgClosure.isAlgClosed ℚ

private theorem isUnit_inclusion_iff {R : Subring ℂ} (h : exponentialAlgebra.toSubring ≤ R)
    (classify : ∀ z : R, IsUnit z → WideE.IsAlgebraicScalarExp (z : ℂ))
    (x : exponentialAlgebra) : IsUnit (Subring.inclusion h x) ↔ IsUnit x := by
  constructor
  · rintro ⟨u, hu⟩
    have hb : ((↑(u⁻¹) : R) : ℂ) ∈ exponentialAlgebra :=
      scalarExp_mem_exponentialAlgebra (classify _ (u⁻¹).isUnit)
    let y : exponentialAlgebra := ⟨_, hb⟩
    refine isUnit_of_mul_eq_one x y (Subtype.ext ?_)
    exact congrArg (fun z : R => (z : ℂ)) (show Subring.inclusion h x * ↑(u⁻¹) = 1 by
      rw [← hu, Units.mul_inv])
  · exact fun hx => hx.map (Subring.inclusion h)

/-- The strict value ring and the exponential ring have the same units on exponential elements. -/
theorem isUnit_exponentialToStrict_iff (x : exponentialAlgebra) :
    IsUnit (exponentialToStrict x) ↔ IsUnit x :=
  isUnit_inclusion_iff exponentialAlgebra_le_strict
    (fun z => (WideE.isUnit_strictEValueSubring_iff_algebraicScalarExp z).mp) x

/-- The wide value ring and the exponential ring have the same units on exponential elements. -/
theorem isUnit_exponentialToWide_iff (x : exponentialAlgebra) :
    IsUnit (exponentialToWide x) ↔ IsUnit x :=
  isUnit_inclusion_iff exponentialAlgebra_le_wide
    (fun z => (WideE.isUnit_valueSubring_iff_algebraicScalarExp z).mp) x

/-- The units of the exponential ring are exactly the nonzero scalar monomials. -/
theorem isUnit_exponentialAlgebra_iff_algebraicScalarExp (x : exponentialAlgebra) :
    IsUnit x ↔ WideE.IsAlgebraicScalarExp (x : ℂ) :=
  (isUnit_exponentialToWide_iff x).symm.trans
    (WideE.isUnit_valueSubring_iff_algebraicScalarExp (exponentialToWide x))

/-- Every irreducible element of the exponential coefficient ring is prime. -/
theorem prime_of_irreducible_in_exponentialAlgebra {x : exponentialAlgebra}
    (hx : Irreducible x) : Prime x :=
  prime_of_irreducible_exponential exponentialIndependence
    (fun z => (isUnit_exponentialAlgebra_iff_algebraicScalarExp z).mp) hx

/-- Multiplication by a unit preserves simplicity at the same support line. -/
theorem IsSimpleOnLine.of_associated {x y : exponentialAlgebra}
    {line : Submodule ℚ WideE.AlgebraicComplex} (hx : IsSimpleOnLine x line)
    (hxy : Associated x y) : IsSimpleOnLine y line := by
  obtain ⟨hx0, hxu, a, b, p, hb, hline, hp⟩ := hx
  obtain ⟨u, hu⟩ := hxy
  have huExp := (isUnit_exponentialAlgebra_iff_algebraicScalarExp ↑u).mp u.isUnit
  obtain ⟨c, d, hc, _, hd, hud⟩ := huExp
  let α : WideE.AlgebraicComplex := ⟨c, mem_algebraicClosure_iff.mpr hc⟩
  let β : WideE.AlgebraicComplex := ⟨d, mem_algebraicClosure_iff.mpr hd⟩
  refine ⟨?_, ?_, a + β, b, Polynomial.C α * p, hb, hline, ?_⟩
  · rw [← hu]
    exact mul_ne_zero hx0 u.ne_zero
  · rw [← hu]
    exact fun h => hxu (isUnit_of_mul_isUnit_left h)
  · have hcoe := congrArg (fun z : exponentialAlgebra => (z : ℂ)) hu
    change (x : ℂ) * ((u : exponentialAlgebra) : ℂ) = (y : ℂ) at hcoe
    rw [← hcoe, hp, hud, Polynomial.eval₂_mul, Polynomial.eval₂_C]
    change Complex.exp (a : ℂ) * p.eval₂ _ (Complex.exp (b : ℂ)) *
      (c * Complex.exp d) =
      Complex.exp ((a : ℂ) + d) * (c * p.eval₂ _ (Complex.exp (b : ℂ)))
    rw [Complex.exp_add]
    ac_rfl

theorem simpleClassOnLine_of_iff {x : exponentialAlgebra} (hx : x ≠ 0)
    (line : Submodule ℚ WideE.AlgebraicComplex) :
    SimpleClassOnLine line (FactorClasses.of x hx) ↔ IsSimpleOnLine x line := by
  constructor
  · rintro ⟨y, _, hy, hsimple⟩
    exact hsimple.of_associated (Associates.mk_eq_mk_iff_associated.mp (congrArg Subtype.val hy))
  · exact fun hsimple => ⟨x, hx, rfl, hsimple⟩

/-- A binomial with distinct exponents and nonzero coefficients is a nonunit. -/
theorem not_isUnit_exponentialValue_sub_scalar (hindep : ExponentialIndependence)
    {b c : k} (hb : b ≠ 0) (hc : c ≠ 0) :
    ¬ IsUnit (exponentialValue b - algebraMap k exponentialAlgebra c) := by
  classical
  intro hu
  obtain ⟨a, d, ha, _, hd, h⟩ :=
    (isUnit_exponentialAlgebra_iff_algebraicScalarExp _).mp hu
  let α : k := ⟨a, mem_algebraicClosure_iff.mpr ha⟩
  let δ : k := ⟨d, mem_algebraicClosure_iff.mpr hd⟩
  have heq : AddMonoidAlgebra.single b (1 : k) - AddMonoidAlgebra.single 0 c =
      AddMonoidAlgebra.single δ α := by
    apply exponentialEval_injective hindep
    change Complex.exp (b : ℂ) - (c : ℂ) = (a : ℂ) * Complex.exp d at h
    simpa only [map_sub, exponentialEval_single, MulOneClass.one_mul, ZeroMemClass.coe_zero,
      OneMemClass.coe_one, Complex.exp_zero, mul_one] using h
  have hδ : δ = b := by
    by_contra hne
    have hcoeff := congrArg (fun z : AddMonoidAlgebra k k => z b) heq
    change Finsupp.single b (1 : k) b - Finsupp.single (0 : k) c b = Finsupp.single δ α b at hcoeff
    simp [Finsupp.single_apply, hb, Ne.symm hb, hne, Ne.symm hne] at hcoeff
  have hcoeff := congrArg (fun z : AddMonoidAlgebra k k => z 0) (heq.trans (by rw [hδ]))
  change Finsupp.single b (1 : k) 0 - Finsupp.single (0 : k) c 0 = Finsupp.single b α 0 at hcoeff
  simp [Finsupp.single_apply, hb, Ne.symm hb, hc] at hcoeff

/-- Splitting the nonzero root and halving the exponent gives two nonunit factors. -/
theorem not_irreducible_exponentialValue_sub_scalar (hindep : ExponentialIndependence)
    {b c : k} (hb : b ≠ 0) (hc : c ≠ 0) :
    ¬ Irreducible (exponentialValue b - algebraMap k exponentialAlgebra c) := by
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq c zero_lt_two
  have hd0 : d ≠ 0 := fun h => hc (by simpa [h] using hd.symm)
  have hb0 : b / 2 ≠ 0 := div_ne_zero hb (by norm_num)
  have hd' : (algebraMap k exponentialAlgebra d) ^ 2 = algebraMap k exponentialAlgebra c := by
    rw [← map_pow, hd]
  have hb' : exponentialValue (b / 2) ^ 2 = exponentialValue b := by
    apply Subtype.ext
    change Complex.exp ((b / 2 : k) : ℂ) ^ 2 = Complex.exp (b : ℂ)
    rw [← Complex.exp_nat_mul _ 2]
    congr 1
    change (2 : ℂ) * algebraMap k ℂ (b / 2) = algebraMap k ℂ b
    have h : (2 : k) * (b / 2) = b := by
      rw [mul_comm, div_mul_cancel₀ _ (by norm_num)]
    simpa using congrArg (algebraMap k ℂ) h
  have hfactor : exponentialValue b - algebraMap k exponentialAlgebra c =
      (exponentialValue (b / 2) - algebraMap k exponentialAlgebra d) *
        (exponentialValue (b / 2) + algebraMap k exponentialAlgebra d) := by
    rw [← hb', ← hd']
    ring
  intro hi
  rcases hi.isUnit_or_isUnit hfactor with h | h
  · exact not_isUnit_exponentialValue_sub_scalar hindep hb0 hd0 h
  · exact not_isUnit_exponentialValue_sub_scalar hindep hb0 (neg_ne_zero.mpr hd0)
      (by simpa only [map_neg, sub_neg_eq_add] using h)

private theorem coe_eval₂_exponentialValue (p : Polynomial k) (b : k) :
    ((p.eval₂ (algebraMap k exponentialAlgebra) (exponentialValue b) : exponentialAlgebra) : ℂ) =
      p.eval₂ (algebraMap k ℂ) (Complex.exp (b : ℂ)) := by
  have h : exponentialAlgebra.val.comp (Polynomial.aeval (exponentialValue b)) =
      Polynomial.aeval (Complex.exp (b : ℂ)) := by
    apply Polynomial.algHom_ext
    simp
  exact congrArg (fun f : Polynomial k →ₐ[k] ℂ => f p) h

/-- A simple nonunit has a binomial divisor which splits after halving its exponent. -/
theorem IsSimpleOnLine.not_irreducible (hindep : ExponentialIndependence)
    {x : exponentialAlgebra} {line : Submodule ℚ k} (hx : IsSimpleOnLine x line) :
    ¬ Irreducible x := by
  classical
  obtain ⟨hx0, hxu, a, b, p, hb, _, hval⟩ := hx
  have hp : p ≠ 0 := fun h => hx0 (Subtype.ext (by simpa [h] using hval))
  have hroot : ∃ c ∈ p.roots, c ≠ 0 := by
    by_contra! h
    have hmap : (p.roots.map fun c => Polynomial.X - Polynomial.C c) =
        p.roots.map (fun _ => (Polynomial.X : Polynomial k)) :=
      Multiset.map_congr rfl (fun c hc => by simp [h c hc])
    have hf := Polynomial.eq_prod_roots_of_splits_id (IsAlgClosed.splits p)
    rw [hmap, Multiset.map_const', Multiset.prod_replicate] at hf
    have heval := congrArg (Polynomial.eval₂ (algebraMap k ℂ) (Complex.exp (b : ℂ))) hf
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow] at heval
    let n := p.roots.card
    let γ : k := a + n • b
    have hγ : (γ : ℂ) = (a : ℂ) + (n : ℂ) * (b : ℂ) := by
      change algebraMap k ℂ (a + n • b) =
        algebraMap k ℂ a + (n : ℂ) * algebraMap k ℂ b
      simp only [map_add, map_nsmul, nsmul_eq_mul, map_mul, map_natCast]
    have hlc : ((p.leadingCoeff : k) : ℂ) ≠ 0 :=
      fun h0 => (Polynomial.leadingCoeff_ne_zero.mpr hp) (Subtype.ext h0)
    apply hxu ((isUnit_exponentialAlgebra_iff_algebraicScalarExp x).mpr ?_)
    refine ⟨p.leadingCoeff, γ, mem_algebraicClosure_iff.mp p.leadingCoeff.property, hlc,
      mem_algebraicClosure_iff.mp γ.property, ?_⟩
    change (x : ℂ) = (p.leadingCoeff : ℂ) * Complex.exp (γ : ℂ)
    change _ = (p.leadingCoeff : ℂ) * Complex.exp (b : ℂ) ^ n at heval
    rw [hval, heval, hγ, Complex.exp_add, Complex.exp_nat_mul]
    ring
  obtain ⟨c, hcr, hc⟩ := hroot
  have hr := (Polynomial.mem_roots hp).mp hcr
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hr
  let y := exponentialValue b - algebraMap k exponentialAlgebra c
  let z := exponentialValue a * q.eval₂ (algebraMap k exponentialAlgebra) (exponentialValue b)
  have hfactor : x = y * z := by
    apply Subtype.ext
    change (x : ℂ) = ((y * z : exponentialAlgebra) : ℂ)
    rw [hval, hq, Polynomial.eval₂_mul, Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
    simp only [y, z, Subalgebra.coe_mul, Subalgebra.coe_sub, Subalgebra.coe_algebraMap,
      exponentialValue_coe]
    rw [coe_eval₂_exponentialValue q b]
    ring
  intro hi
  rcases hi.isUnit_or_isUnit hfactor with hy | hz
  · exact not_isUnit_exponentialValue_sub_scalar hindep hb hc hy
  · obtain ⟨u, hu⟩ := hz
    have hassoc : Associated y x := ⟨u, by rw [hu, ← hfactor]⟩
    exact not_irreducible_exponentialValue_sub_scalar hindep hb hc
      (hassoc.irreducible_iff.mpr hi)

end EValuesFactorization
