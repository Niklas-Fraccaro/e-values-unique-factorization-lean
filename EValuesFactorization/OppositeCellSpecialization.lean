import EValuesFactorization.BruhatDoubleCosets
import Mathlib.Algebra.Polynomial.Roots
import WideE.HopfProductDerivative

/-! Polynomial root curves specialize from one opposite Borel cell to another. -/

namespace EValuesFactorization

noncomputable section

private theorem neg_inv_coe_mk0_inv_neg {k : Type*} [Field k] (s : k) (hs : s ≠ 0) :
    -(((Units.mk0 (-s⁻¹) (neg_ne_zero.mpr (inv_ne_zero hs)))⁻¹ : kˣ) : k) = s := by
  simp

/-- The rank-one exchange places the punctured root curve through `n * v`
inside the opposite cell of `v` when the transported negative root stays
in the upper Borel. -/
theorem exists_oppositeCell_factorization_rankOne_curve {k G : Type*} [Field k] [Group G]
    (Bneg Bpos : Subgroup G) (n v : G) (x y : k → G) (z : kˣ → G)
    (hSquare : n * n ∈ Bneg) (hx : ∀ t, n * x t * n⁻¹ ∈ Bneg)
    (hz : ∀ t, n * z t * n⁻¹ ∈ Bneg) (hv : ∀ t, v⁻¹ * x t * v ∈ Bpos)
    (hExchange : ∀ t : kˣ, y (-↑t⁻¹) = x (-↑t) * z t * n * x (-↑t))
    (s : k) (hs : s ≠ 0) :
    ∃ l ∈ Bneg, ∃ r ∈ Bpos, n * y s * v = l * v * r := by
  let t := Units.mk0 (-s⁻¹) (neg_ne_zero.mpr (inv_ne_zero hs))
  let q := -(t : k)
  let l := n * x q * n⁻¹ * (n * z t * n⁻¹) * (n * n)
  let r := v⁻¹ * x q * v
  refine ⟨l, Bneg.mul_mem (Bneg.mul_mem (hx q) (hz t)) hSquare, r, hv q, ?_⟩
  rw [← neg_inv_coe_mk0_inv_neg s hs, hExchange t]
  dsimp only [l, r, q]
  group

open WideE
open scoped Polynomial

variable {k H : Type*} [Field k] [Infinite k] [CommRing H] [HopfAlgebra k H]

/-- Vanishing on the punctured root curve implies vanishing at its special
point, and this holds after arbitrary translations by both Borels. -/
theorem vanishing_on_oppositeCell_specialization
    (γ : H →ₐ[k] k[X]) (n v : H →ₐ[k] k) :
    letI : Group (H →ₐ[k] k) := hopfPointGroup
    ∀ Bneg Bpos : Subgroup (H →ₐ[k] k),
      let y (s : k) := (Polynomial.aeval s).comp γ
      y 0 = 1 →
      (∀ s : k, s ≠ 0 → ∃ l ∈ Bneg, ∃ r ∈ Bpos, n * y s * v = l * v * r) →
      ∀ a : H, (∀ l ∈ Bneg, ∀ r ∈ Bpos, (l * v * r) a = 0) →
        ∀ l ∈ Bneg, ∀ r ∈ Bpos, (l * (n * v) * r) a = 0 := by
  letI : Group (H →ₐ[k] k) := hopfPointGroup
  let y (s : k) := (Polynomial.aeval s).comp γ
  change ∀ Bneg Bpos : Subgroup (H →ₐ[k] k), y 0 = 1 →
    (∀ s : k, s ≠ 0 → ∃ l ∈ Bneg, ∃ r ∈ Bpos, n * y s * v = l * v * r) →
    ∀ a : H, (∀ l ∈ Bneg, ∀ r ∈ Bpos, (l * v * r) a = 0) →
      ∀ l ∈ Bneg, ∀ r ∈ Bpos, (l * (n * v) * r) a = 0
  intro Bneg Bpos h₀ hCurve a ha l hl r hr
  let η (p : H →ₐ[k] k) := (Algebra.ofId k k[X]).comp p
  let f := hopfPointMul (hopfPointMul (hopfPointMul (η l) (η n)) γ) (η (v * r))
  have hEval (s : k) : Polynomial.eval s (f a) = (l * (n * y s * v) * r) a := by
    have hConst (p : H →ₐ[k] k) : (Polynomial.aeval s).comp (η p) = p := by
      apply AlgHom.ext
      intro x
      exact (Polynomial.aeval s).commutes (p x)
    have he : (Polynomial.aeval s).comp f =
        hopfPointMul (hopfPointMul (hopfPointMul l n) (y s)) (v * r) := by
      change (Polynomial.aeval s).comp
        (hopfPointMul (hopfPointMul (hopfPointMul (η l) (η n)) γ) (η (v * r))) = _
      rw [hopfPointMul_postcompose, hopfPointMul_postcompose, hopfPointMul_postcompose,
        hConst, hConst, hConst]
    rw [← Polynomial.coe_aeval_eq_eval s, ← AlgHom.comp_apply, he]
    change (l * n * y s * (v * r)) a = _
    simp only [mul_assoc]
  have hRoots : Set.Infinite {s : k | Polynomial.IsRoot (f a) s} := by
    apply ((Set.infinite_univ : (Set.univ : Set k).Infinite).diff (Set.finite_singleton 0)).mono
    intro s hs
    have hs₀ : s ≠ 0 := by simpa only [Set.mem_singleton_iff] using hs.2
    obtain ⟨u, hu, w, hw, hEq⟩ := hCurve s hs₀
    change Polynomial.eval s (f a) = 0
    rw [hEval, hEq, ← mul_assoc, ← mul_assoc, mul_assoc (l * u * v)]
    exact ha (l * u) (Bneg.mul_mem hl hu) (w * r) (Bpos.mul_mem hw hr)
  have he := hEval 0
  rw [Polynomial.eq_zero_of_infinite_isRoot _ hRoots, Polynomial.eval_zero, h₀, mul_one] at he
  exact he.symm

end

end EValuesFactorization
