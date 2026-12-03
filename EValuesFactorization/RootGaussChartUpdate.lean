import EValuesFactorization.LiftedRootGaussPoint
import EValuesFactorization.PrimitiveKernelFactorization
import EValuesFactorization.PolynomialRootConjugation

/-! Simple-root translation of the enlarged big cell from the omitted-root kernel. -/

noncomputable section

open Function LieAlgebra WideE
open scoped Matrix Polynomial TensorProduct

namespace EValuesFactorization

variable {k J H A B B' C ι : Type*} [Field k] [CharZero k] [IsAlgClosed k]
  [Field J] [CharZero J] [Algebra k J] [CommRing H] [HopfAlgebra k H] [IsDomain H]
  [Algebra.FiniteType k H] [CommRing A] [HopfAlgebra k A] [IsDomain A] [Algebra.FiniteType k A]
  [CommRing B] [HopfAlgebra k B] [CommRing B'] [HopfAlgebra k B']
  [CommRing C] [HopfAlgebra k C] [Fintype ι] [DecidableEq ι]

local notation "G" => (H →ₐ[k] J)
local notation "Mat" => Matrix ι ι J
local notation "exp" => IsNilpotent.exp

set_option maxHeartbeats 1500000 in
/-- The polynomial kernel projection and the rank-one formula give the
translated coordinates on the enlarged chart, including the exact new
simple-root parameter. -/
theorem exists_rootGaussChartUpdate
    (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
    (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => U.val ij.1 ij.2) = ⊤)
    (πL : H →ₐc[k] A) (hπL : Surjective πL) (πD : H →ₐc[k] B) (πU : H →ₐc[k] C)
    (i : B →ₐc[k] B')
    (w : ι → ℤ) (E F : Mat) (h : IsSl2Triple (Matrix.diagonal (fun i => (w i : J))) E F)
    (hE : IsNilpotent E) (hF : IsNilpotent F)
    (ξ : A) (hξ : Coalgebra.comul (R := k) ξ = ξ ⊗ₜ[k] (1 : A) + (1 : A) ⊗ₜ[k] ξ)
    (γx : C →ₐ[k] k[X]) (γy : A →ₐ[k] k[X]) (hγy : γy ξ = Polynomial.X)
    (hγy₀ : (Polynomial.aeval (0 : k)).comp γy = Bialgebra.counitAlgHom k A)
    (hγyD : ∀ t : A, Algebra.TensorProduct.map γy γy (Coalgebra.comul (R := k) t) =
      Polynomial.aeval ((Polynomial.X : k[X]) ⊗ₜ[k] (1 : k[X]) +
        (1 : k[X]) ⊗ₜ[k] (Polynomial.X : k[X])) (γy t))
    (z : Jˣ → B' →ₐ[k] J)
    (hx : ∀ t : J, U.val.map (((Polynomial.aeval t).comp γx).comp (πU : H →ₐ[k] C)) = exp (t • E))
    (hy : ∀ t : J, U.val.map (((Polynomial.aeval t).comp γy).comp (πL : H →ₐ[k] A)) = exp (t • F))
    (hz : ∀ v, U.val.map (((z v).comp (i : B →ₐ[k] B')).comp (πD : H →ₐ[k] B)) =
      integralWeightDiagonal w v)
    (hClosed : let Q := A ⧸ Ideal.span ({ξ} : Set A)
      let π := (Ideal.Quotient.mkₐ k (Ideal.span ({ξ} : Set A))).comp (πL : H →ₐ[k] A)
      ∀ (t : k) (p : Q →ₐ[k] k), ∃ q : Q →ₐ[k] k,
        q.comp π = polynomialRootConjugation (γx.comp (πU : H →ₐ[k] C)) t (p.comp π))
    (L : A →ₐ[k] J) (D : B' →ₐ[k] J) (P : C →ₐ[k] J)
    (a scale : J) (v : Jˣ) (hv : (v : J) = 1 + a * L ξ)
    (hD : ∀ c : J, hopfPointMul (((Polynomial.aeval c).comp γx).comp (πU : H →ₐ[k] C))
        ((D.comp (i : B →ₐ[k] B')).comp (πD : H →ₐ[k] B)) =
      hopfPointMul ((D.comp (i : B →ₐ[k] B')).comp (πD : H →ₐ[k] B))
        (((Polynomial.aeval (scale * c)).comp γx).comp (πU : H →ₐ[k] C))) :
    ∃ L' : A →ₐ[k] J, L' ξ = L ξ / ↑v ∧
      hopfPointMul (((Polynomial.aeval a).comp γx).comp (πU : H →ₐ[k] C))
        ((tripleChartPoint L (D.comp (i : B →ₐ[k] B')) P).comp (tripleHopfProduct πL πD πU)) =
      (tripleChartPoint L' ((hopfPointMul (z v) D).comp (i : B →ₐ[k] B'))
        (hopfPointMul ((Polynomial.aeval (scale * (a / ↑v))).comp γx) P)).comp
        (tripleHopfProduct πL πD πU) := by
  let I := Ideal.span ({ξ} : Set A)
  let Q := A ⧸ I
  let π := Ideal.Quotient.mkₐ k I
  let σ := π.comp (πL : H →ₐ[k] A)
  let x (t : J) := (Polynomial.aeval t).comp γx
  let y (t : J) := (Polynomial.aeval t).comp γy
  obtain ⟨r, _, hr⟩ := exists_primitiveKernelProjection ξ hξ γy hγy hγy₀
  have hr' : Injective r := Function.LeftInverse.injective (AlgHom.congr_fun hr)
  letI : IsDomain Q := hr'.isDomain r
  letI : Algebra.FiniteType k Q := Algebra.FiniteType.of_surjective inferInstance π
    (Ideal.Quotient.mkₐ_surjective k I)
  obtain ⟨q, hq⟩ := exists_primitiveKernel_factorization ξ hξ γy hγy hγy₀ hγyD L
  obtain ⟨q', hq'⟩ := exists_polynomialRootConjugation_of_pointwise σ
    ((Ideal.Quotient.mkₐ_surjective k I).comp hπL) (γx.comp (πU : H →ₐ[k] C)) hClosed a q
  let L' := hopfPointMul (q'.comp π) (y (L ξ / ↑v))
  refine ⟨L', ?_, ?_⟩
  · have hπ : π ξ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    change tensorPoint (q'.comp π) (y (L ξ / ↑v)) (Coalgebra.comul (R := k) ξ) = L ξ / ↑v
    rw [hξ, map_add, tensorPoint_tmul, tensorPoint_tmul]
    simp [hπ, y, hγy]
  · letI : Group G := hopfPointGroup
    let x₀ (s : J) := (x s).comp (πU : H →ₐ[k] C)
    have hInv : x₀ (-a) * x₀ a = 1 := by
      let ρ := hopfPointMatrix (A := J) U hΔ hε
      have hMul := congrArg Units.val (map_mul ρ (x₀ (-a)) (x₀ a))
      change U.val.map (x₀ (-a) * x₀ a) = U.val.map (x₀ (-a)) * U.val.map (x₀ a) at hMul
      rw [show U.val.map (x₀ (-a)) = _ from hx (-a), show U.val.map (x₀ a) = _ from hx a,
        neg_smul, IsNilpotent.exp_neg_mul_exp_self (hE.smul a)] at hMul
      apply AlgHom.ext_of_adjoin_eq_top hGen
      rintro _ ⟨⟨j, l⟩, rfl⟩
      change (x₀ (-a) * x₀ a) (U.val j l) = algebraMap k J (Coalgebra.counit (R := k) (U.val j l))
      have he := congrArg (fun M : Mat => M j l) hMul
      change (x₀ (-a) * x₀ a) (U.val j l) = (1 : Mat) j l at he
      rw [hε]
      by_cases hjl : j = l <;> simpa only [hjl, if_true, if_false, map_one, map_zero,
        Matrix.one_apply] using he
    have hQ : x₀ a * ((q.comp π).comp (πL : H →ₐ[k] A)) =
        ((q'.comp π).comp (πL : H →ₐ[k] A)) * x₀ a := by
      have h' : (q'.comp π).comp (πL : H →ₐ[k] A) =
          x₀ a * (((q.comp π).comp (πL : H →ₐ[k] A)) * x₀ (-a)) := hq'
      rw [h', mul_assoc, mul_assoc, hInv, mul_one]
    conv_lhs => rw [hq]
    exact liftedRoot_mul_gaussPoint U hΔ hε hGen πL πD πU i w E F h hE hF x y z hx hy hz
      (q.comp π) (q'.comp π) D P a (L ξ) scale v hv hQ hD

end EValuesFactorization
