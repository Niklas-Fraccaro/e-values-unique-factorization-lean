import EValuesFactorization.QuotientFrameMarkedBase
import EValuesFactorization.CoverGroupCoordinates
import WideE.Kummer

/-! A marked Kummer coordinate descends along the exact quotient torsor. -/

open scoped TensorProduct

namespace EValuesFactorization

open WideE LaurentPolynomial

section Membership

variable {k B P J H : Type} [Field k]
  [CommRing B] [CommRing P] [CommRing J] [CommRing H]
  [Algebra k B] [Algebra k P] [Algebra B P] [IsScalarTower k B P]
  [HopfAlgebra k J] [HopfAlgebra k H]

set_option maxHeartbeats 850000 in
/-- The chart for the prescribed quotient detects whether an original
function already belongs to that quotient. -/
theorem mem_torsorQuotient_of_coaction_range (X : AffineHopfTorsor k B P H)
    (R : Subalgebra B P) (Y : AffineHopfTorsor k B R J)
    (j : J →ₐc[k] H)
    (hρ : ∀ a, Algebra.TensorProduct.map R.val (j : J →ₐ[k] H) (Y.coaction a) =
      X.coaction (R.val a)) (x : P)
    (hx : ∃ v : P ⊗[k] J, Algebra.TensorProduct.map (AlgHom.id P P) (j : J →ₐ[k] H) v =
      X.coaction x) : x ∈ R := by
  letI : Module.FaithfullyFlat B P := X.faithfullyFlat
  let r : R ⊗[B] R →ₐ[B] P ⊗[B] R := Algebra.TensorProduct.map R.val (AlgHom.id B R)
  let s : P ⊗[B] R →ₐ[P] P ⊗[B] P := Algebra.TensorProduct.map (AlgHom.id P P) R.val
  let F : P ⊗[B] R →ₐ[P] P ⊗[k] H := X.chart.symm.toAlgHom.comp s
  let G : P ⊗[k] J →ₐ[P] P ⊗[k] H := Algebra.TensorProduct.map (AlgHom.id P P) (j : J →ₐ[k] H)
  have hNat (a : J) : F (r (Y.chart ((1 : R) ⊗ₜ[k] a))) = (1 : P) ⊗ₜ[k] j a := by
    have h := coverTorsorChart_natural Y X R.val j (fun z => (hρ z).symm) a
    have hMap (z : R ⊗[B] R) : s (r z) = Algebra.TensorProduct.map R.val R.val z := by
      induction z using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul x y => rfl
    change X.chart.symm (s (r (Y.chart ((1 : R) ⊗ₜ[k] a)))) = _
    rw [hMap, h, X.chart.symm_apply_apply]
  have hAll (v : P ⊗[k] J) : ∃ z, F z = G v := by
    induction v using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp only [map_zero]⟩
    | add x y hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, by rw [map_add, ha, hb, map_add]⟩
    | tmul b a =>
      refine ⟨algebraMap P (P ⊗[B] R) b * r (Y.chart ((1 : R) ⊗ₜ[k] a)), ?_⟩
      rw [map_mul F, F.commutes, hNat]
      change (b ⊗ₜ[k] (1 : H)) * ((1 : P) ⊗ₜ[k] j a) =
        (Algebra.TensorProduct.map (AlgHom.id P P) (j : J →ₐ[k] H)) (b ⊗ₜ[k] a)
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, Algebra.TensorProduct.map_tmul,
        AlgHom.id_apply]
      rfl
  obtain ⟨v, hv⟩ := hx
  obtain ⟨z, hz⟩ := hAll v
  apply mem_subalgebra_of_one_tmul_mem_range R
  refine ⟨z, X.chart.symm.injective ?_⟩
  change F z = X.chart.symm ((1 : P) ⊗ₜ[B] x)
  calc
    _ = G v := hz
    _ = X.coaction x := hv
    _ = _ := by rw [X.chart_symm_apply, ← Algebra.TensorProduct.one_def, one_mul]

end Membership

section Kummer

variable {k P J H : Type} [Field k] [CommRing P] [CommRing J] [CommRing H]
  [Algebra k P] [Algebra (LaurentPolynomial k) P] [IsScalarTower k (LaurentPolynomial k) P]
  [HopfAlgebra k J] [HopfAlgebra k H] {q : ℕ}

local notation "B" => LaurentPolynomial k
local notation "Q" => KummerExtension k q

set_option maxHeartbeats 850000 in
/-- The original Kummer map factors through the actual prescribed torsor
quotient once the coaction of its marked generator uses quotient coordinates. -/
theorem exists_markedKummerMap_of_torsorQuotient (X : AffineHopfTorsor k B P H)
    (R : Subalgebra B P) (Y : AffineHopfTorsor k B R J)
    (j : J →ₐc[k] H)
    (hρ : ∀ a, Algebra.TensorProduct.map R.val (j : J →ₐ[k] H) (Y.coaction a) =
      X.coaction (R.val a))
    (f : Q →ₐ[B] P) (hq : 0 < q)
    (hβ : ∃ z : P ⊗[k] J, Algebra.TensorProduct.map (AlgHom.id P P) (j : J →ₐ[k] H) z =
      X.coaction (f (KummerExtension.power k q 1))) :
    ∃ g : Q →ₐ[B] R, R.val.comp g = f := by
  let A := R.comap f
  let c := KummerExtension.adjoinRootEquiv k q hq
  let z := KummerExtension.power k q 1
  have hImage : c.toAlgHom '' {AdjoinRoot.root (KummerExtension.polynomial k q)} = {z} := by
    rw [Set.image_singleton]
    exact congrArg (fun x : Q => ({x} : Set Q)) (KummerExtension.adjoinRootEquiv_root k q hq)
  have hGen : Algebra.adjoin B ({z} : Set Q) = ⊤ := by
    rw [← hImage, Algebra.adjoin_image, AdjoinRoot.adjoinRoot_eq_top, Algebra.map_top]
    exact (AlgHom.range_eq_top c.toAlgHom).mpr c.surjective
  have hA : Algebra.adjoin B ({z} : Set Q) ≤ A := by
    apply Algebra.adjoin_le
    intro a ha
    rw [Set.mem_singleton_iff.mp ha]
    exact mem_torsorQuotient_of_coaction_range X R Y j hρ (f z) hβ
  exact ⟨f.codRestrict R (fun a => hA (hGen.symm ▸ Algebra.mem_top)), AlgHom.ext fun _ => rfl⟩

end Kummer

end EValuesFactorization
