import EValuesFactorization.QuotientFrameCoaction
import WideE.ComponentFaithfulFlatness

/-! The quotient frame algebra is an affine torsor for the prescribed group. -/

open scoped TensorProduct Matrix

namespace EValuesFactorization

open StrictEUnit WideE

section Canonical

variable {k B R J ι : Type*}
  [CommRing k] [CommRing B] [CommRing R] [CommRing J]
  [Algebra k B] [Algebra k R] [Algebra B R] [IsScalarTower k B R] [Algebra k J]
  [Fintype ι] [DecidableEq ι]

local notation "lR" => (Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] J)
local notation "rJ" => (Algebra.TensorProduct.includeRight : J →ₐ[k] R ⊗[k] J)

set_option maxHeartbeats 850000 in
/-- Faithful representation coefficients are produced by multiplying a
universal pair of frame matrices. -/
theorem coverFrameCanonical_surjective (ρ : R →ₐ[B] R ⊗[k] J)
    (U : (Matrix ι ι J)ˣ) (Z : (Matrix ι ι R)ˣ)
    (hU : Algebra.adjoin k (Set.range fun ij : ι × ι => U.val ij.1 ij.2) = ⊤)
    (hZ : Z.val.map ρ.toRingHom =
      Z.val.map (lR).toRingHom * U.val.map (rJ).toRingHom) :
    Function.Surjective (relativeCandidateCanonical ρ) := by
  let F := relativeCandidateCanonical ρ
  have hleft (a : R) : (lR) a ∈ F.range := by
    refine ⟨a ⊗ₜ[B] (1 : R), ?_⟩
    change F (a ⊗ₜ[B] (1 : R)) = a ⊗ₜ[k] (1 : J)
    rw [relativeCandidateCanonical_tmul, map_one, mul_one]
  have hright (a : R) : ρ a ∈ F.range := by
    refine ⟨(1 : R) ⊗ₜ[B] a, ?_⟩
    change F ((1 : R) ⊗ₜ[B] a) = ρ a
    rw [relativeCandidateCanonical_tmul, ← Algebra.TensorProduct.one_def, one_mul]
  have hMatrix : U.val.map (rJ).toRingHom =
      (Z⁻¹).val.map (lR).toRingHom * Z.val.map ρ.toRingHom := by
    rw [hZ, ← Matrix.mul_assoc, ← Matrix.map_mul, Units.inv_mul,
      Matrix.map_one _ (map_zero (lR).toRingHom) (map_one (lR).toRingHom), Matrix.one_mul]
  have hAdjoin : Algebra.adjoin k (Set.range fun ij : ι × ι => U.val ij.1 ij.2) ≤
      (F.range.restrictScalars k).comap (rJ) := by
    apply Algebra.adjoin_le
    rintro a ⟨⟨i, m⟩, rfl⟩
    change (U.val.map (rJ).toRingHom) i m ∈ F.range
    rw [hMatrix, Matrix.mul_apply]
    exact Subalgebra.sum_mem _ fun v _ => F.range.mul_mem
      (hleft ((Z⁻¹).val i v)) (hright (Z.val v m))
  intro z
  apply F.mem_range.mp
  induction z using TensorProduct.induction_on with
  | zero => exact F.range.zero_mem
  | add x y hx hy => exact F.range.add_mem hx hy
  | tmul p a =>
      have ha : (rJ) a ∈ F.range := hAdjoin (by rw [hU]; exact Set.mem_univ a)
      have ht : p ⊗ₜ[k] a = (lR) p * (rJ) a := by
        change _ = (p ⊗ₜ[k] (1 : J)) * ((1 : R) ⊗ₜ[k] a)
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [ht]
      exact F.range.mul_mem (hleft p) ha

end Canonical

section Descent

variable {k B P J H ι : Type*}
  [Field k] [CommRing B] [CommRing P] [CommRing J] [CommRing H]
  [Algebra k B] [Algebra k P] [Algebra B P] [IsScalarTower k B P]
  [HopfAlgebra k J] [HopfAlgebra k H] [Algebra.FiniteType k J] [Fintype ι] [DecidableEq ι]

local notation "lP" => (Algebra.TensorProduct.includeLeft : P →ₐ[k] P ⊗[k] H)
local notation "rH" => (Algebra.TensorProduct.includeRight : H →ₐ[k] P ⊗[k] H)

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 85000 in
/-- An equivariant frame of a faithful quotient representation gives an
actual quotient torsor inside the original algebra, with its fixed coaction. -/
theorem exists_coverFrameSubalgebraTorsor (X : AffineHopfTorsor k B P H)
    (j : J →ₐc[k] H) (hj : Function.Injective j)
    (U : (Matrix ι ι J)ˣ) (Y : (Matrix ι ι P)ˣ)
    (hU : Algebra.adjoin k (Set.range fun ij : ι × ι => U.val ij.1 ij.2) = ⊤)
    (hY : Y.val.map X.coaction.toRingHom =
      Y.val.map (lP).toRingHom * U.val.map ((rH).comp (j : J →ₐ[k] H)).toRingHom) :
    let R := coverFrameSubalgebra B Y
    let Z := coverFrameSubalgebraUnit (B := B) Y
    let L : R →ₐ[k] R ⊗[k] J := Algebra.TensorProduct.includeLeft
    let M : J →ₐ[k] R ⊗[k] J := Algebra.TensorProduct.includeRight
    ∃ T : AffineHopfTorsor k B R J,
      (∀ a, Algebra.TensorProduct.map R.val (j : J →ₐ[k] H) (T.coaction a) =
        X.coaction (R.val a)) ∧
      Z.val.map T.coaction.toRingHom = Z.val.map L.toRingHom * U.val.map M.toRingHom := by
  intro R Z L M
  let u : J →ₐ[k] H := j
  obtain ⟨e, _⟩ := exists_coverFrameBaseChangeChart X u hj U Y hU hY
  letI : Module.FaithfullyFlat B P := X.faithfullyFlat
  letI : Nontrivial J := (Bialgebra.counitAlgHom k J).toRingHom.domain_nontrivial
  letI : Module.FaithfullyFlat k J := inferInstance
  letI : Module.FaithfullyFlat P (P ⊗[k] J) := inferInstance
  letI : Module.FaithfullyFlat P (P ⊗[B] R) :=
    Module.FaithfullyFlat.of_linearEquiv P (P ⊗[k] J) e.toLinearEquiv
  letI : Module.FaithfullyFlat B R := faithfullyFlat_of_faithfullyFlat_tensor B P R
  obtain ⟨ρ, hρ, hZ⟩ := exists_coverFrameSubalgebraCoaction X u hj U Y hY
  obtain ⟨hΔ, hε⟩ := coactionIdentities_of_injective X R.val Subtype.val_injective j hj ρ hρ
  let S : R ⊗[B] R →ₐ[B] P ⊗[B] P := Algebra.TensorProduct.map R.val R.val
  let F : R ⊗[k] J →ₐ[B] P ⊗[k] H := Algebra.TensorProduct.map R.val u
  have hS : Function.Injective S :=
    tensorAlgMap_injective (k := B) R.val R.val Subtype.val_injective Subtype.val_injective
  let C := relativeCandidateCanonical ρ
  have hNaturality (z : R ⊗[B] R) : F (C z) = X.chart.symm (S z) := by
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero C, map_zero F, map_zero S, map_zero X.chart.symm]
    | add z w hz hw => rw [map_add C, map_add F, map_add S, map_add X.chart.symm, hz, hw]
    | tmul a b =>
      change F (relativeCandidateCanonical ρ (a ⊗ₜ[B] b)) =
        X.chart.symm (R.val a ⊗ₜ[B] R.val b)
      rw [relativeCandidateCanonical_tmul, X.chart_symm_apply, map_mul F, hρ]
      have hOne : F (a ⊗ₜ[k] (1 : J)) = R.val a ⊗ₜ[k] (1 : H) := by
        rw [Algebra.TensorProduct.map_tmul, map_one]
      rw [hOne]
  have hC : Function.Injective C := by
    intro a b hab
    apply hS
    apply X.chart.symm.injective
    rw [← hNaturality, ← hNaturality, hab]
  have hSurj := coverFrameCanonical_surjective ρ U Z hU hZ
  let T : AffineHopfTorsor k B R J :=
    ⟨ρ, hΔ, hε, ⟨hC, hSurj⟩, inferInstance, inferInstance⟩
  exact ⟨T, hρ, hZ⟩

end Descent

end EValuesFactorization
