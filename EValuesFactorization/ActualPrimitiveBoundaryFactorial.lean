import EValuesFactorization.ActualBoundaryCharacterOrder
import EValuesFactorization.BorelOrbitDensity
import EValuesFactorization.FactorialityFromBoundaryCurves
import EValuesFactorization.GaussBorelOrbitParameters
import EValuesFactorization.GaussCharacterNumerator
import EValuesFactorization.PointwiseLDUChart

/-! Literal simple Gauss curves with primitive Cartan characters give factoriality of a covered stage. -/

namespace EValuesFactorization

noncomputable section

open Function WideE
open scoped Matrix Polynomial TensorProduct
universe u

attribute [local instance] tensorProduct_isDomain_of_isAlgClosed

variable {k H A C W R : Type u} {ι β I : Type*} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing H] [HopfAlgebra k H] [IsDomain H] [IsNoetherianRing H] [IsIntegrallyClosed H] [Algebra.FiniteType k H]
  [CommRing A] [HopfAlgebra k A] [IsDomain A] [Algebra.FiniteType k A]
  [CommRing C] [HopfAlgebra k C] [IsDomain C] [Algebra.FiniteType k C]
  [CommRing R] [Algebra k R] [IsDomain R] [IsNoetherianRing R] [UniqueFactorizationMonoid R]
  [AddCommGroup W] [Fintype ι] [DecidableEq ι] [LinearOrder β] [Fintype I] [DecidableEq I]

local notation "G" => (H →ₐ[k] k)

set_option maxHeartbeats 4900000 in
/-- Once a literal Cartan lattice contains the primitive characters,
its actual Gauss chart and simple curves establish tensor factoriality. -/
theorem uniqueFactorizationMonoid_tensor_of_actualPrimitiveBoundary
    (w : ι → β) (M : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (M.val i j) = ∑ l, M.val i l ⊗ₜ[k] M.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (M.val i j) = if i = j then 1 else 0)
    (d : ι → W) [IsDomain (diagonalWeightAlgebra k d)] [Algebra.FiniteType k (diagonalWeightAlgebra k d)]
    (π : H →ₐc[k] diagonalWeightAlgebra k d) (hπ : ∀ i j, i ≠ j → π (M.val i j) = 0)
    (πL : H →ₐc[k] A) (πR : H →ₐc[k] C)
    (hL : ∀ p : G, BlockUnitriangular (OrderDual.toDual ∘ w : ι → βᵒᵈ) (M.val.map p) ↔
      ∃ q : A →ₐ[k] k, q.comp (πL : H →ₐ[k] A) = p)
    (hR : ∀ p : G, BlockUnitriangular w (M.val.map p) ↔
      ∃ q : C →ₐ[k] k, q.comp (πR : H →ₐ[k] C) = p)
    (hPL : ∀ p : G, p ∈ blockTriangularPoints (k := k) (OrderDual.toDual ∘ w : ι → βᵒᵈ) M hΔ hε ↔
      ∃ q : (diagonalWeightAlgebra k d ⊗[k] A) →ₐ[k] k, q.comp (hopfPointMul
        (Algebra.TensorProduct.includeLeft.comp (π : H →ₐ[k] diagonalWeightAlgebra k d))
        (Algebra.TensorProduct.includeRight.comp (πL : H →ₐ[k] A))) = p)
    (hPR : ∀ p : G, p ∈ blockTriangularPoints (k := k) w M hΔ hε ↔
      ∃ q : (diagonalWeightAlgebra k d ⊗[k] C) →ₐ[k] k, q.comp (hopfPointMul
        (Algebra.TensorProduct.includeLeft.comp (π : H →ₐ[k] diagonalWeightAlgebra k d))
        (Algebra.TensorProduct.includeRight.comp (πR : H →ₐ[k] C))) = p)
    (b : H) (hb : b ≠ 0) {r mL mR : ℕ}
    (chart : Localization.Away b ≃ₐ[k] MvPolynomial (Fin mR) (MvPolynomial (Fin mL) (LaurentLattice (Fin r) k)))
    (mulChart : Localization.Away b ≃ₐ[k] ((A ⊗[k] diagonalWeightAlgebra k d) ⊗[k] C))
    (hMulChart : ∀ x : H, mulChart (algebraMap H (Localization.Away b) x) = tripleHopfProduct πL π πR x)
    (ν : I → diagonalCharacterLattice d →+ ℤ) (χ : I → diagonalCharacterLattice d)
    (hPrimitive : ∀ i j, ν j (χ i) = (if i = j then 1 else 0 : ℤ))
    (n : I → G) (γ : I → H →ₐ[k] k[X])
    (hCenter : ∀ i, (Polynomial.aeval (0 : k)).comp (γ i) = n i)
    (hGauss : letI : Group G := hopfPointGroup
      ∀ (i : I) (s : kˣ), ∃ l r : G,
        BlockUnitriangular (OrderDual.toDual ∘ w : ι → βᵒᵈ) (M.val.map l) ∧
        BlockUnitriangular w (M.val.map r) ∧
        (Polynomial.aeval (s : k)).comp (γ i) =
          l * ((laurentEvalAlg s).comp (diagonalWeightCocharacter d (ν i))).comp
            (π : H →ₐ[k] diagonalWeightAlgebra k d) * r)
    (P : I → Ideal H) (hPrime : ∀ i, (P i).IsPrime)
    (hClosure : letI : Group G := hopfPointGroup
      ∀ i x, x ∈ P i ↔ ∀ l ∈ blockTriangularPoints (k := k) (OrderDual.toDual ∘ w : ι → βᵒᵈ) M hΔ hε,
        ∀ r ∈ blockTriangularPoints (k := k) w M hΔ hε, (l * n i * r) x = 0)
    (hDetect : ∀ x : H, (∀ i, x ∈ P i) → ∀ p : G, p b = 0 → p x = 0) :
    UniqueFactorizationMonoid (R ⊗[k] H) := by
  letI : Group G := hopfPointGroup
  let Q := diagonalWeightAlgebra k d
  let LQ := Q ⊗[k] A
  let RQ := Q ⊗[k] C
  let T := LQ ⊗[k] RQ
  let l : H →ₐ[k] LQ := hopfPointMul (Algebra.TensorProduct.includeLeft.comp (π : H →ₐ[k] Q))
    (Algebra.TensorProduct.includeRight.comp (πL : H →ₐ[k] A))
  let r : H →ₐ[k] RQ := hopfPointMul (Algebra.TensorProduct.includeLeft.comp (π : H →ₐ[k] Q))
    (Algebra.TensorProduct.includeRight.comp (πR : H →ₐ[k] C))
  let Bneg : Subgroup G := blockTriangularPoints (k := k) (OrderDual.toDual ∘ w : ι → βᵒᵈ) M hΔ hε
  let Bpos : Subgroup G := blockTriangularPoints (k := k) w M hΔ hε
  have hInNeg (t : Q →ₐ[k] k) : t.comp (π : H →ₐ[k] Q) ∈ Bneg := by
    change (M.val.map (t.comp (π : H →ₐ[k] Q))).BlockTriangular (OrderDual.toDual ∘ w : ι → βᵒᵈ)
    intro i j hij
    change t (π (M.val i j)) = 0
    rw [hπ i j (fun h => hij.ne (congrArg (OrderDual.toDual ∘ w) h.symm)), map_zero]
  have hOpen (p : G) (hp : p b ≠ 0) : ∃ u ∈ Bneg, ∃ v ∈ Bpos, p = u * v := by
    obtain ⟨x, y, z, h⟩ := tripleFactorization_of_mulChart πL π πR mulChart hMulChart p
      (isUnit_iff_ne_zero.mpr hp)
    let X := x.comp (πL : H →ₐ[k] A)
    let Y := y.comp (π : H →ₐ[k] Q)
    let Z := z.comp (πR : H →ₐ[k] C)
    have hX : X ∈ Bneg := ((hL X).mpr ⟨x, rfl⟩).1
    have hZ : Z ∈ Bpos := ((hR Z).mpr ⟨z, rfl⟩).1
    refine ⟨X * Y, Bneg.mul_mem hX (hInNeg y), Z, hZ, ?_⟩
    exact h.trans (mul_assoc X Y Z).symm
  have hDense (i : I) (x : H) :
      (∀ p : LQ →ₐ[k] k, ∀ q : RQ →ₐ[k] k,
        (p.comp l * (Polynomial.aeval (1 : k)).comp (γ i) * q.comp r) x = 0) → x = 0 := by
    let γ₁ : G := (Polynomial.aeval (1 : k)).comp (γ i)
    apply eq_zero_of_vanishing_on_open_borelOrbit b hb l γ₁ r Bneg Bpos
      (fun p hp => (hPL p).mp hp) (fun p hp => (hPR p).mp hp) hOpen ?_ x
    obtain ⟨x, y, hx, hy, h⟩ := hGauss i (1 : kˣ)
    let z := (laurentEvalAlg (1 : kˣ)).comp (diagonalWeightCocharacter d (ν i))
    exact ⟨x * z.comp (π : H →ₐ[k] Q), Bneg.mul_mem hx.1 (hInNeg z), y, hy.1, h⟩
  let μ (i : I) : Q := MonoidAlgebra.of k _ (Multiplicative.ofAdd (χ i))
  have hμ (i : I) : IsUnit (μ i) := by
    apply isUnit_iff_exists_inv.mpr
    refine ⟨MonoidAlgebra.of k _ (Multiplicative.ofAdd (χ i))⁻¹, ?_⟩
    change (MonoidAlgebra.of k _ (Multiplicative.ofAdd (χ i))) *
      (MonoidAlgebra.of k _ (Multiplicative.ofAdd (χ i))⁻¹) = 1
    rw [← map_mul, mul_inv_cancel, map_one]
  choose a m hUnit hNum using fun i => exists_gaussCharacter_numerator_with_unit πL π πR b mulChart hMulChart (μ i)
  let N (i j : I) : ℕ := if i = j then 1 else 0
  have hN (i j : I) : ν j (χ i) = (N i j : ℤ) := by
    rw [hPrimitive]
    by_cases h : i = j <;> simp [N, h]
  have hCurve (i j : I) :=
    exists_actualBoundaryCharacter_polynomial_order w M hΔ hε d π hπ πL πR hL hR (ν j) (χ i)
      (N i j) (hN i j) (a i) b (m i)
      (fun x y z => by simpa only [mul_assoc] using hNum i k x y z) (γ j) (hGauss j) (hDense j)
  choose F c hF hOrd hEval hZero using hCurve
  letI : Algebra.FiniteType Q LQ := Algebra.FiniteType.baseChange (R := k) Q
  letI : Algebra.FiniteType Q RQ := Algebra.FiniteType.baseChange (R := k) Q
  letI : Algebra.FiniteType k LQ := Algebra.FiniteType.trans (S := Q) inferInstance inferInstance
  letI : Algebra.FiniteType k RQ := Algebra.FiniteType.trans (S := Q) inferInstance inferInstance
  have hFsame (i j : I) (x : H) : F i j x = F j j x := by
    apply polynomial_eq_of_tensorPoint_aeval_eq
    intro t ht p q
    rw [hEval i j, hEval j j]
  have hEq (i j : I) : F j j (a i) = Polynomial.C (c i j : T) * Polynomial.X ^ (N i j) * F j j b ^ m i := by
    rw [← hFsame i j (a i), ← hFsame i j b, hOrd]
  have hConst (i : I) (x : H) : x ∈ P i ↔ (F i i x).coeff 0 = 0 := by
    rw [hZero i i, hClosure i x]
    constructor
    · intro h p q
      rw [hCenter i]
      exact h (p.comp l) ((hPL _).mpr ⟨p, rfl⟩) (q.comp r) ((hPR _).mpr ⟨q, rfl⟩)
    · intro h p hp q hq
      obtain ⟨x, hx⟩ := (hPL p).mp hp
      obtain ⟨y, hy⟩ := (hPR q).mp hq
      have h' := h x y
      rw [hCenter i, hx, hy] at h'
      exact h'
  exact uniqueFactorizationMonoid_tensor_of_laurentChart_simpleBoundaryCurves (R := R) (D := T)
    b hb chart P hPrime hDetect
    (fun j => (F j j).toRingHom) (fun j => hF j j) hConst a m
    (fun i => hUnit i (hμ i)) c hEq

end

end EValuesFactorization
