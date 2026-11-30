import EValuesFactorization.AnalyticKummerTorsor
import Mathlib.Algebra.Group.TypeTags.Hom
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-! The concrete coordinate Hopf algebra of the cyclic diagonalizable group. -/

noncomputable section

open scoped TensorProduct

namespace EValuesFactorization

/-- The group algebra of the character group of μₙ. -/
abbrev MuCoordinateAlgebra (k : Type*) [CommRing k] (n : ℕ) :=
  MonoidAlgebra k (Multiplicative (ZMod n))

private def cyclicGenerator (n : ℕ) : Multiplicative (ZMod n) :=
  Multiplicative.ofAdd (1 : ZMod n)

/-- The coordinate character of μₙ, realized by the generator of its character group. -/
def muCoordinate (k : Type*) [CommRing k] (n : ℕ) : (MuCoordinateAlgebra k n)ˣ :=
  Units.map (MonoidAlgebra.of k (Multiplicative (ZMod n))) (toUnits (cyclicGenerator n))

theorem muCoordinate_grouplike (k : Type*) [CommRing k] (n : ℕ) :
    Coalgebra.comul (R := k) (muCoordinate k n : MuCoordinateAlgebra k n) =
      (muCoordinate k n : MuCoordinateAlgebra k n) ⊗ₜ[k] (muCoordinate k n : MuCoordinateAlgebra k n) := by
  change Coalgebra.comul (R := k) (MonoidAlgebra.single (cyclicGenerator n) (1 : k)) =
    MonoidAlgebra.single (cyclicGenerator n) (1 : k) ⊗ₜ[k] MonoidAlgebra.single (cyclicGenerator n) (1 : k)
  rw [MonoidAlgebra.comul_single, Bialgebra.comul_one,
    Algebra.TensorProduct.one_def, TensorProduct.map_tmul]
  rfl

private theorem muCoordinate_pow (k : Type*) [CommRing k] (n : ℕ) :
    (muCoordinate k n : MuCoordinateAlgebra k n) ^ n = 1 := by
  change (MonoidAlgebra.of k (Multiplicative (ZMod n)) (cyclicGenerator n)) ^ n = 1
  rw [← map_pow]
  have h : cyclicGenerator n ^ n = 1 := by
    change (cyclicGenerator n ^ n).toAdd = (1 : Multiplicative (ZMod n)).toAdd
    rw [toAdd_pow]
    change n • (1 : ZMod n) = 0
    rw [nsmul_eq_mul, mul_one, ZMod.natCast_self]
  rw [h, map_one]

/-- The group-algebra model of μₙ has the usual equation Xⁿ = 1, with the
distinguished root equal to the grouplike coordinate. -/
theorem exists_muCoordinate_equiv_adjoinRoot (k : Type*) [CommRing k] {n : ℕ} (hn : 0 < n) :
    ∃ e : AdjoinRoot (kummerPolynomial n (1 : k)) ≃ₐ[k] MuCoordinateAlgebra k n,
      e (AdjoinRoot.root (kummerPolynomial n (1 : k))) = (muCoordinate k n : MuCoordinateAlgebra k n) := by
  letI : NeZero n := ⟨hn.ne'⟩
  let P := kummerPolynomial n (1 : k)
  let A := AdjoinRoot P
  let H := MuCoordinateAlgebra k n
  let t : A := AdjoinRoot.root P
  have ht : t ^ n = 1 := by
    change AdjoinRoot.root (kummerPolynomial n (1 : k)) ^ n = 1
    rw [kummerPolynomial_root_pow, map_one]
  have htUnit : IsUnit t := (isUnit_pow_iff hn.ne').mp (ht ▸ isUnit_one)
  let v := htUnit.unit
  have hv : v ^ n = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, htUnit.unit_spec, ht, Units.val_one]
  let w : ℤ →+ Additive Aˣ := {
    toFun j := j • Additive.ofMul v
    map_zero' := zero_zsmul _
    map_add' i j := add_zsmul _ _ _ }
  have hw : w n = 0 := by
    change Additive.ofMul (v ^ (n : ℤ)) = Additive.ofMul (1 : Aˣ)
    rw [zpow_natCast, hv]
  let z := ZMod.lift n ⟨w, hw⟩
  let ψ : Multiplicative (ZMod n) →* A :=
    (Units.coeHom A).comp z.toMultiplicative''
  have hψ : ψ (cyclicGenerator n) = t := by
    have hz : z (1 : ZMod n) = Additive.ofMul v := by
      simpa only [z, Int.cast_one, w, AddMonoidHom.coe_mk, ZeroHom.coe_mk, one_zsmul] using
        (ZMod.lift_coe n ⟨w, hw⟩ (1 : ℤ))
    change (Additive.toMul (z (1 : ZMod n)) : Aˣ).val = t
    rw [hz]
    exact htUnit.unit_spec
  have hRoot : Polynomial.aeval (muCoordinate k n : H) P = 0 := by
    simp [P, kummerPolynomial, muCoordinate_pow]
  let f : A →ₐ[k] H := AdjoinRoot.liftHom P (muCoordinate k n : H) hRoot
  let g : H →ₐ[k] A := MonoidAlgebra.lift k (Multiplicative (ZMod n)) A ψ
  have hf : f t = (muCoordinate k n : H) := AdjoinRoot.liftHom_root P hRoot
  have hg : g (muCoordinate k n : H) = t := by
    change (MonoidAlgebra.lift k (Multiplicative (ZMod n)) A ψ)
      (MonoidAlgebra.of k (Multiplicative (ZMod n)) (cyclicGenerator n)) = t
    rw [MonoidAlgebra.lift_of, hψ]
  have hfg : f.comp g = AlgHom.id k H := by
    apply MonoidAlgebra.algHom_ext
    intro x
    let j := x.toAdd.val
    have hx : cyclicGenerator n ^ j = x := by
      change (cyclicGenerator n ^ j).toAdd = x.toAdd
      rw [toAdd_pow]
      change j • (1 : ZMod n) = x.toAdd
      rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    let Of := MonoidAlgebra.of k (Multiplicative (ZMod n))
    have hc : Of (cyclicGenerator n) = (muCoordinate k n : H) := rfl
    change f (g (Of x)) = Of x
    rw [← hx, map_pow, hc, map_pow, map_pow, hg, hf]
  have hgf : g.comp f = AlgHom.id k A := by
    apply AdjoinRoot.algHom_ext
    change g (f t) = t
    rw [hf, hg]
  exact ⟨AlgEquiv.ofAlgHom f g hfg hgf, hf⟩

namespace TateDisk

open NNReal Polynomial WideE

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsAlgClosed K] {r : ℝ≥0} [Fact (0 < r)] {m : ℕ} [Fact (0 < r ^ m)]
  {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] K]

/-- A μₙ-torsor acquires a section under the exact fixed-radius tame power
cover of degree m whenever n divides m. -/
theorem exists_muTorsor_section_under_powerCover (L₀ L₁ : Type*) [CommRing L₀] [CommRing L₁]
    [Algebra (TateDisk K (r ^ m)) L₀] [Algebra (TateDisk K r) L₁]
    [IsLocalization.Away (coordinate (K := K) (r ^ m)) L₀]
    [IsLocalization.Away (coordinate (K := K) r) L₁]
    {S : Type*} [CommRing S] [Algebra K L₀[X]] [Algebra K S]
    [Algebra L₀[X] S] [IsScalarTower K L₀[X] S] {n : ℕ}
    (T : AffineHopfTorsor K L₀[X] S (MuCoordinateAlgebra K n))
    (hm : 0 < m) (htame : ¬ p ∣ m) (hn : n ∣ m) :
    ∃ s : S →+* L₁[X], s.comp (algebraMap L₀[X] S) =
      Polynomial.mapRingHom (laurentExpand (K := K) r m L₀ L₁ hm) := by
  obtain ⟨e, he⟩ := exists_muCoordinate_equiv_adjoinRoot K (Nat.pos_of_dvd_of_pos hn hm)
  exact exists_cyclicTorsor_section_under_powerCover L₀ L₁ T hm htame hn
    (muCoordinate K n) (muCoordinate_grouplike K n) e he

end TateDisk

end EValuesFactorization
