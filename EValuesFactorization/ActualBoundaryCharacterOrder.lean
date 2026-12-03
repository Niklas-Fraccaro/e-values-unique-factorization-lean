import EValuesFactorization.BoundaryCurvePolynomial
import EValuesFactorization.CartanCorootPairing
import EValuesFactorization.GaussBorelTranslations

/-! The integer pairing is the polynomial order of a Gauss character on a translated rank-one curve. -/

namespace EValuesFactorization

noncomputable section

open Function WideE
open scoped Matrix Polynomial TensorProduct
universe u

variable {k H A C W : Type u} {ι β : Type*} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing H] [HopfAlgebra k H] [IsDomain H]
  [CommRing A] [HopfAlgebra k A] [IsDomain A] [Algebra.FiniteType k A]
  [CommRing C] [HopfAlgebra k C] [IsDomain C] [Algebra.FiniteType k C]
  [AddCommGroup W] [Fintype ι] [DecidableEq ι] [LinearOrder β]

local notation "G" => (H →ₐ[k] k)

set_option maxHeartbeats 4100000 in
set_option synthInstance.maxHeartbeats 140000 in
/-- On the polynomial curve translated by two opposite Borel parameters,
the Gauss character numerator equals its chart denominator times the
parameter to the coroot pairing, up to a unit in the coefficient ring. -/
theorem exists_actualBoundaryCharacter_polynomial_order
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
    (ν : diagonalCharacterLattice d →+ ℤ) (χ : diagonalCharacterLattice d) (n : ℕ)
    (hν : ν χ = (n : ℤ)) (a b : H) (m : ℕ)
    (hNum : letI : Group G := hopfPointGroup
      ∀ (l : A →ₐ[k] k) (t : diagonalWeightAlgebra k d →ₐ[k] k) (r : C →ₐ[k] k),
        let p := (l.comp (πL : H →ₐ[k] A)) * (t.comp (π : H →ₐ[k] diagonalWeightAlgebra k d)) *
          (r.comp (πR : H →ₐ[k] C))
        p a = t (MonoidAlgebra.of k _ (Multiplicative.ofAdd χ)) * p b ^ m)
    (γ : H →ₐ[k] k[X])
    (hGauss : letI : Group G := hopfPointGroup
      ∀ s : kˣ, ∃ l r : G,
        BlockUnitriangular (OrderDual.toDual ∘ w : ι → βᵒᵈ) (M.val.map l) ∧
        BlockUnitriangular w (M.val.map r) ∧
        (Polynomial.aeval (s : k)).comp γ =
          l * ((((laurentEvalAlg s).comp (diagonalWeightCocharacter d ν)).comp
            (π : H →ₐ[k] diagonalWeightAlgebra k d))) * r) :
    letI : Group G := hopfPointGroup
    let Q := diagonalWeightAlgebra k d
    let L := Q ⊗[k] A
    let R := Q ⊗[k] C
    let T := L ⊗[k] R
    let l : H →ₐ[k] L := hopfPointMul (Algebra.TensorProduct.includeLeft.comp (π : H →ₐ[k] Q))
      (Algebra.TensorProduct.includeRight.comp (πL : H →ₐ[k] A))
    let r : H →ₐ[k] R := hopfPointMul (Algebra.TensorProduct.includeLeft.comp (π : H →ₐ[k] Q))
      (Algebra.TensorProduct.includeRight.comp (πR : H →ₐ[k] C))
    (∀ x : H, (∀ p : L →ₐ[k] k, ∀ q : R →ₐ[k] k,
      (p.comp l * (Polynomial.aeval (1 : k)).comp γ * q.comp r : G) x = 0) → x = 0) →
    ∃ (f : H →ₐ[k] T[X]) (c : Tˣ),
      Injective f ∧ f a = Polynomial.C (c : T) * Polynomial.X ^ n * f b ^ m ∧
      (∀ s : k, ∀ p : L →ₐ[k] k, ∀ q : R →ₐ[k] k, ∀ x : H,
        tensorPoint (k := k) (F := k) p q (Polynomial.aeval (R := T) (algebraMap k T s) (f x)) =
          (p.comp l * (Polynomial.aeval s).comp γ * q.comp r : G) x) ∧
      ∀ x : H, (f x).coeff 0 = 0 ↔
        ∀ p : L →ₐ[k] k, ∀ q : R →ₐ[k] k,
          (p.comp l * (Polynomial.aeval (0 : k)).comp γ * q.comp r : G) x = 0 := by
  letI : Group G := hopfPointGroup
  let Q := diagonalWeightAlgebra k d
  letI : Group (Q →ₐ[k] k) := hopfPointGroup
  let L := Q ⊗[k] A
  let R := Q ⊗[k] C
  let T := L ⊗[k] R
  letI : CommRing T := inferInstanceAs (CommRing (L ⊗[k] R))
  let lT : Q →ₐ[k] L := Algebra.TensorProduct.includeLeft
  let lU : A →ₐ[k] L := Algebra.TensorProduct.includeRight
  let rT : Q →ₐ[k] R := Algebra.TensorProduct.includeLeft
  let rU : C →ₐ[k] R := Algebra.TensorProduct.includeRight
  let l := hopfPointMul (lT.comp (π : H →ₐ[k] Q)) (lU.comp (πL : H →ₐ[k] A))
  let r := hopfPointMul (rT.comp (π : H →ₐ[k] Q)) (rU.comp (πR : H →ₐ[k] C))
  let j := hopfPointPrecompose (A := k) π
  change (∀ x : H, (∀ p : L →ₐ[k] k, ∀ q : R →ₐ[k] k,
      (p.comp l * (Polynomial.aeval (1 : k)).comp γ * q.comp r) x = 0) → x = 0) →
    ∃ (f : H →ₐ[k] T[X]) (c : Tˣ),
      Injective f ∧ f a = Polynomial.C (c : T) * Polynomial.X ^ n * f b ^ m ∧
      (∀ s : k, ∀ p : L →ₐ[k] k, ∀ q : R →ₐ[k] k, ∀ x : H,
        tensorPoint (k := k) (F := k) p q (Polynomial.aeval (R := T) (algebraMap k T s) (f x)) =
          (p.comp l * (Polynomial.aeval s).comp γ * q.comp r : G) x) ∧
      ∀ x : H, (f x).coeff 0 = 0 ↔
        ∀ p : L →ₐ[k] k, ∀ q : R →ₐ[k] k,
          (p.comp l * (Polynomial.aeval (0 : k)).comp γ * q.comp r) x = 0
  intro hDense
  letI : IsDomain L := tensorProduct_isDomain_of_isAlgClosed
  letI : IsDomain R := tensorProduct_isDomain_of_isAlgClosed
  letI : Algebra.FiniteType Q L := Algebra.FiniteType.baseChange (R := k) Q
  letI : Algebra.FiniteType Q R := Algebra.FiniteType.baseChange (R := k) Q
  letI : Algebra.FiniteType k L := Algebra.FiniteType.trans (S := Q) inferInstance inferInstance
  letI : Algebra.FiniteType k R := Algebra.FiniteType.trans (S := Q) inferInstance inferInstance
  obtain ⟨f, hf, hEval, hZero⟩ := exists_injective_orbitCurve_coordinate (A := L) (C := R) l γ r 1 hDense
  let μ : Q := MonoidAlgebra.of k _ (Multiplicative.ofAdd χ)
  let Jl : L →ₐ[k] T := Algebra.TensorProduct.includeLeft
  let Jr : R →ₐ[k] T := Algebra.TensorProduct.includeRight
  have hUnit : IsUnit μ := by
    apply isUnit_iff_exists_inv.mpr
    refine ⟨MonoidAlgebra.of k _ (Multiplicative.ofAdd χ)⁻¹, ?_⟩
    change (MonoidAlgebra.of k _ (Multiplicative.ofAdd χ)) *
      (MonoidAlgebra.of k _ (Multiplicative.ofAdd χ)⁻¹) = 1
    rw [← map_mul, mul_inv_cancel, map_one]
  let jL : Q →* T := (Jl.toRingHom.comp lT.toRingHom).toMonoidHom
  let jR : Q →* T := (Jr.toRingHom.comp rT.toRingHom).toMonoidHom
  let c : Tˣ := Units.map jL hUnit.unit * Units.map jR hUnit.unit
  have hCoeffValue : (c : T) = Jl (lT μ) * Jr (rT μ) := by
    change jL (hUnit.unit : Q) * jR (hUnit.unit : Q) = _
    rw [hUnit.unit_spec] <;> rfl
  refine ⟨f, c, hf, ?_, hEval, hZero⟩
  apply polynomial_eq_of_tensorPoint_aeval_eq
  intro s hs p q
  let s' := Units.mk0 s hs
  let qₛ : Q →ₐ[k] k := (laurentEvalAlg s').comp (diagonalWeightCocharacter d ν)
  let Lp := p.comp lT
  let Rp := q.comp rT
  let l₀ := (p.comp lU).comp (πL : H →ₐ[k] A)
  let r₀ := (q.comp rU).comp (πR : H →ₐ[k] C)
  have hl₀ := (hL l₀).mpr ⟨p.comp lU, rfl⟩
  have hr₀ := (hR r₀).mpr ⟨q.comp rU, rfl⟩
  obtain ⟨x, y, hx, hy, hxy⟩ := hGauss s'
  have hmid : (Polynomial.aeval s).comp γ = x * j qₛ * y := hxy
  obtain ⟨x', y', hx', hy', hs'⟩ :=
    exists_gaussFactorization_of_borelTranslations w M hΔ hε π hπ Lp qₛ Rp l₀ x y r₀ hl₀ hx hy hr₀
  obtain ⟨xl, hxl⟩ := (hL x').mp hx'
  obtain ⟨yr, hyr⟩ := (hR y').mp hy'
  have hl : p.comp l = j Lp * l₀ := by
    change p.comp (hopfPointMul (lT.comp (π : H →ₐ[k] Q)) (lU.comp (πL : H →ₐ[k] A))) = _
    rw [hopfPointMul_postcompose, ← AlgHom.comp_assoc, ← AlgHom.comp_assoc]
    rfl
  have hr : q.comp r = j Rp * r₀ := by
    change q.comp (hopfPointMul (rT.comp (π : H →ₐ[k] Q)) (rU.comp (πR : H →ₐ[k] C))) = _
    rw [hopfPointMul_postcompose, ← AlgHom.comp_assoc, ← AlgHom.comp_assoc]
    rfl
  let z := p.comp l * (Polynomial.aeval s).comp γ * q.comp r
  have hz : z = x' * j (Lp * qₛ * Rp) * y' := by
    change (p.comp l * (Polynomial.aeval s).comp γ * q.comp r : G) = _
    rw [hl, hr, hmid]
    exact hs'
  have hNum' : z a = (Lp * qₛ * Rp) μ * z b ^ m := by
    rw [hz, ← hxl, ← hyr]
    exact hNum xl (Lp * qₛ * Rp) yr
  have hχ (t t' : Q →ₐ[k] k) : (t * t') μ = t μ * t' μ := by
    change tensorPoint t t' (Coalgebra.comul (R := k) μ) = _
    rw [show μ = _ from rfl, comul_monoidAlgebra_of, tensorPoint_tmul]
  have hParam : qₛ μ = s ^ n := by
    change (laurentEvalAlg s').comp (diagonalWeightCocharacter d ν)
      (MonoidAlgebra.of k _ (Multiplicative.ofAdd χ)) = _
    rw [diagonalWeightCocharacter_eval_of, hν, zpow_natCast, Units.val_pow_eq_pow_val]
    rfl
  have hCoeff : tensorPoint p q (c : T) = Lp μ * Rp μ := by
    rw [hCoeffValue, map_mul]
    change tensorPoint p q (lT μ ⊗ₜ[k] (1 : R)) * tensorPoint p q ((1 : L) ⊗ₜ[k] rT μ) = _
    simp only [tensorPoint_tmul, map_one, mul_one, one_mul]
    rfl
  have hEval' (x : H) : tensorPoint p q (Polynomial.aeval (algebraMap k T s) (f x)) = z x :=
    hEval s p q x
  have hConst : tensorPoint p q (algebraMap k T s) = s := (tensorPoint p q).commutes s
  have hPolyConst : Polynomial.aeval (algebraMap k T s) (Polynomial.C (c : T)) = (c : T) :=
    Polynomial.aeval_C _ _
  calc
    _ = z a := hEval' a
    _ = (Lp * qₛ * Rp) μ * z b ^ m := hNum'
    _ = tensorPoint p q (c : T) * s ^ n * z b ^ m := by
      rw [hχ, hχ, hParam, hCoeff]
      ring
    _ = _ := by
      symm
      change tensorPoint p q (Polynomial.aeval (algebraMap k T s)
        (Polynomial.C (c : T) * Polynomial.X ^ n * f b ^ m)) = _
      let E : T[X] →+* T := (Polynomial.aeval (R := T) (algebraMap k T s)).toRingHom
      let p₀ : T →+* k := (tensorPoint (k := k) (F := k) p q).toRingHom
      change p₀ (E (Polynomial.C (c : T) * Polynomial.X ^ n * f b ^ m)) = _
      rw [E.map_mul, E.map_mul, E.map_pow, E.map_pow, p₀.map_mul, p₀.map_mul, p₀.map_pow, p₀.map_pow]
      have hEx : E Polynomial.X = algebraMap k T s := Polynomial.aeval_X _
      rw [show E (Polynomial.C (c : T)) = (c : T) from hPolyConst, hEx,
        show p₀ (algebraMap k T s) = s from hConst, show p₀ (E (f b)) = z b from hEval' b] <;> rfl

end

end EValuesFactorization
