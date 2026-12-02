import EValuesFactorization.PolynomialPowerTangent

/-! Polynomial powers are determined by their tangent at the counit. -/

namespace EValuesFactorization

noncomputable section

open WideE
open scoped Polynomial TensorProduct

variable {k H : Type*} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]

/-- Over a characteristic-zero field, nonnegative integers determine a polynomial. -/
theorem polynomial_eq_of_nat_eval {a b : k[X]}
    (h : ∀ n : ℕ, a.eval (n : k) = b.eval (n : k)) : a = b := by
  by_contra hn
  apply Set.infinite_range_of_injective (Nat.cast_injective (R := k))
  apply (Polynomial.finite_setOf_isRoot (sub_ne_zero.mpr hn)).subset
  rintro _ ⟨n, rfl⟩
  change (a - b).eval (n : k) = 0
  rw [Polynomial.eval_sub, h, sub_self]

private def constantPolynomialPoint (p : H →ₐ[k] k) : H →ₐ[k] k[X] :=
  (Algebra.ofId k k[X]).comp p

private theorem polynomialPower_shift {p : H →ₐ[k] k} {γ : H →ₐ[k] k[X]}
    (hγ : IsHopfPolynomialPower p γ) (n : ℕ) :
    letI : Group (H →ₐ[k] k) := hopfPointGroup
    (Polynomial.aeval (Polynomial.X + Polynomial.C (n : k))).comp γ =
      hopfPointMul (constantPolynomialPoint (p ^ n)) γ := by
  letI : Group (H →ₐ[k] k) := hopfPointGroup
  let b := constantPolynomialPoint (p ^ n)
  let f : k[X] →ₐ[k] k[X] := Polynomial.aeval (Polynomial.X + Polynomial.C (n : k))
  apply AlgHom.ext
  intro a
  apply polynomial_eq_of_nat_eval
  intro m
  have hShift : (Polynomial.aeval (m : k)).comp f = Polynomial.aeval (((n + m : ℕ) : k)) := by
    rw [← Polynomial.aeval_algHom]
    congr 1
    simp [f, Nat.cast_add, add_comm]
  have hb : (Polynomial.aeval (m : k)).comp b = p ^ n := by
    apply AlgHom.ext
    intro x
    change (Polynomial.C ((p ^ n) x)).eval (m : k) = (p ^ n) x
    exact Polynomial.eval_C
  have hLeft := DFunLike.congr_fun (hγ (n + m)) a
  have hRight := hopfPointMul_postcompose (Polynomial.aeval (m : k)) b γ
  rw [hb, hγ m] at hRight
  change (Polynomial.aeval (m : k)) (f (γ a)) =
    (Polynomial.aeval (m : k)) (hopfPointMul b γ a)
  calc
    _ = (Polynomial.aeval (((n + m : ℕ) : k))) (γ a) := DFunLike.congr_fun hShift (γ a)
    _ = (p ^ (n + m)) a := hLeft
    _ = _ := by
      rw [pow_add]
      exact (DFunLike.congr_fun hRight a).symm

private theorem derivative_eval_zero_eq_coeff_one (p : k[X]) :
    p.derivative.eval 0 = p.coeff 1 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
  simp

private theorem polynomial_comp_translate_coeff_one (p : k[X]) (r : k) :
    (p.comp (Polynomial.X + Polynomial.C r)).coeff 1 = p.derivative.eval r := by
  rw [← derivative_eval_zero_eq_coeff_one, Polynomial.derivative_comp]
  simp [Polynomial.eval_comp]

omit [CharZero k] in
private theorem invariantDerivation_counitTensor (D : hopfInvariantDerivations k H) (a : H) :
    D.val a = TensorProduct.rid k H
      (((Bialgebra.counitAlgHom k H).toLinearMap.comp D.val.toLinearMap).lTensor H
        (Coalgebra.comul (R := k) a)) := by
  let ε := Bialgebra.counitAlgHom k H
  let e (z : H ⊗[k] H) := TensorProduct.rid k H (ε.toLinearMap.lTensor H z)
  have he (x : H) : e (Coalgebra.comul (R := k) x) = x := by
    change TensorProduct.rid k H (ε.toLinearMap.lTensor H (Coalgebra.comul (R := k) x)) = x
    rw [show ε.toLinearMap.lTensor H (Coalgebra.comul (R := k) x) = (TensorProduct.rid k H).symm x from
      Coalgebra.lTensor_counit_comul x, LinearEquiv.apply_symm_apply]
  have h := congrArg e (D.property a)
  change e (Coalgebra.comul (R := k) (D.val a)) =
    e (D.val.toLinearMap.lTensor H (Coalgebra.comul (R := k) a)) at h
  rw [he] at h
  simpa only [e, LinearMap.lTensor_comp, LinearMap.comp_apply] using h

private theorem convolution_coeff_one {p : H →ₐ[k] k} {γ : H →ₐ[k] k[X]}
    (hγ : IsHopfPolynomialPower p γ) (q : H →ₐ[k] k) (a : H) :
    (hopfPointMul (constantPolynomialPoint q) γ a).coeff 1 =
      q ((polynomialPowerLogarithm hγ).val a) := by
  let D := polynomialPowerLogarithm hγ
  let L := (Bialgebra.counitAlgHom k H).toLinearMap.comp D.val.toLinearMap
  have ht (z : H ⊗[k] H) : (tensorPoint (constantPolynomialPoint q) γ z).coeff 1 =
      q (TensorProduct.rid k H (L.lTensor H z)) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, Polynomial.coeff_add, hx, hy]
    | tmul x y =>
      rw [tensorPoint_tmul]
      change (Polynomial.C (q x) * γ y).coeff 1 = _
      rw [Polynomial.coeff_C_mul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_smul]
      change q x * (γ y).coeff 1 = (Bialgebra.counitAlgHom k H (D.val y)) * q x
      rw [polynomialPowerLogarithm_counit, mul_comm]
  change (tensorPoint (constantPolynomialPoint q) γ (Coalgebra.comul (R := k) a)).coeff 1 =
    q (D.val a)
  rw [invariantDerivation_counitTensor D a]
  exact ht (Coalgebra.comul (R := k) a)

/-- Differentiating a polynomial power curve applies its invariant Lie
tangent to the coordinate algebra. -/
theorem polynomialPower_derivative {p : H →ₐ[k] k} {γ : H →ₐ[k] k[X]}
    (hγ : IsHopfPolynomialPower p γ) (a : H) :
    (γ a).derivative = γ ((polynomialPowerLogarithm hγ).val a) := by
  letI : Group (H →ₐ[k] k) := hopfPointGroup
  apply polynomial_eq_of_nat_eval
  intro n
  have h := congrArg (fun f : H →ₐ[k] k[X] => (f a).coeff 1) (polynomialPower_shift hγ n)
  change ((γ a).comp (Polynomial.X + Polynomial.C (n : k))).coeff 1 =
    (hopfPointMul (constantPolynomialPoint (p ^ n)) γ a).coeff 1 at h
  rw [polynomial_comp_translate_coeff_one, convolution_coeff_one hγ] at h
  exact h.trans (DFunLike.congr_fun (hγ n) ((polynomialPowerLogarithm hγ).val a)).symm

/-- A polynomial solution of a prescribed derivation equation is determined
by its value at zero. -/
theorem polynomialAlgHom_eq_of_derivative_eq (D : H → H) (γ η : H →ₐ[k] k[X])
    (hzero : (Polynomial.aeval (0 : k)).comp γ = (Polynomial.aeval (0 : k)).comp η)
    (hγ : ∀ a, (γ a).derivative = γ (D a))
    (hη : ∀ a, (η a).derivative = η (D a)) : γ = η := by
  have h (n : ℕ) (a : H) : (γ a).coeff n = (η a).coeff n := by
    induction n generalizing a with
    | zero =>
      rw [Polynomial.coeff_zero_eq_aeval_zero, Polynomial.coeff_zero_eq_aeval_zero]
      exact DFunLike.congr_fun hzero a
    | succ n ih =>
      have h₁ := congrArg (fun c : k[X] => c.coeff n) (hγ a)
      have h₂ := congrArg (fun c : k[X] => c.coeff n) (hη a)
      change (γ a).derivative.coeff n = (γ (D a)).coeff n at h₁
      change (η a).derivative.coeff n = (η (D a)).coeff n at h₂
      rw [Polynomial.coeff_derivative] at h₁ h₂
      have hn : (n : k) + 1 ≠ 0 := by
        rw [← Nat.cast_succ]
        exact Nat.cast_ne_zero.mpr n.succ_ne_zero
      exact mul_right_cancel₀ hn (h₁.trans ((ih (D a)).trans h₂.symm))
  exact AlgHom.ext fun a => Polynomial.ext fun n => h n a

/-- Two polynomial power curves with identical logarithms are equal. -/
theorem IsHopfPolynomialPower.eq_of_logarithm_eq {p q : H →ₐ[k] k} {γ η : H →ₐ[k] k[X]}
    (hγ : IsHopfPolynomialPower p γ) (hη : IsHopfPolynomialPower q η)
    (hLog : polynomialPowerLogarithm hγ = polynomialPowerLogarithm hη) : γ = η := by
  apply polynomialAlgHom_eq_of_derivative_eq (polynomialPowerLogarithm hγ).val
  · simpa only [Nat.cast_zero, pow_zero] using (hγ 0).trans (hη 0).symm
  · exact polynomialPower_derivative hγ
  · rw [hLog]
    exact polynomialPower_derivative hη

end

end EValuesFactorization
