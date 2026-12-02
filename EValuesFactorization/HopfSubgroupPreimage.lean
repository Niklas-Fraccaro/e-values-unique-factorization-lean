import EValuesFactorization.BlockDiagonalCharacterDescent
import EValuesFactorization.CompatiblePoints

/-! The inverse image of a closed affine subgroup under a quotient group map. -/

namespace EValuesFactorization

noncomputable section

open WideE
open scoped TensorProduct

universe u

variable {k H A T : Type u} [Field k]
  [CommRing H] [HopfAlgebra k H] [CommRing A] [HopfAlgebra k A]
  [CommRing T] [HopfAlgebra k T]

/-- The ideal cutting out the inverse image of a closed subgroup. -/
def hopfSubgroupPreimageIdeal (i : H →ₐc[k] A) (f : H →ₐc[k] T) : Ideal A :=
  (RingHom.ker (f : H →ₐ[k] T).toRingHom).map (i : H →ₐ[k] A).toRingHom

/-- The coordinate ring of the inverse image. -/
abbrev HopfSubgroupPreimage (i : H →ₐc[k] A) (f : H →ₐc[k] T) :=
  A ⧸ hopfSubgroupPreimageIdeal i f

section Preimage

variable (i : H →ₐc[k] A) (f : H →ₐc[k] T) (hf : Function.Surjective f)

local notation "P" => HopfSubgroupPreimage i f
local notation "π" => Ideal.Quotient.mkₐ k (hopfSubgroupPreimageIdeal i f)

private theorem hopfSubgroupPreimageAlgHom_kills :
    RingHom.ker (f : H →ₐ[k] T).toRingHom ≤ RingHom.ker ((π).comp (i : H →ₐ[k] A)).toRingHom := by
  intro x hx
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem (i : H →ₐ[k] A).toRingHom hx)

/-- Restriction of the group map to the preimage lands in the specified subgroup. -/
def hopfSubgroupPreimageAlgHom : T →ₐ[k] P :=
  (Ideal.Quotient.liftₐ (RingHom.ker (f : H →ₐ[k] T).toRingHom)
    ((π).comp (i : H →ₐ[k] A)) (hopfSubgroupPreimageAlgHom_kills i f)).comp
    (Ideal.quotientKerAlgEquivOfSurjective (f := (f : H →ₐ[k] T)) hf).symm.toAlgHom

@[simp] theorem hopfSubgroupPreimageAlgHom_apply (x : H) :
    hopfSubgroupPreimageAlgHom i f hf (f x) = π (i x) := by
  let e := Ideal.quotientKerAlgEquivOfSurjective (f := (f : H →ₐ[k] T)) hf
  change (Ideal.Quotient.liftₐ (RingHom.ker (f : H →ₐ[k] T).toRingHom)
    ((π).comp (i : H →ₐ[k] A)) (hopfSubgroupPreimageAlgHom_kills i f))
    (e.symm (e (Ideal.Quotient.mk _ x))) = π (i x)
  rw [AlgEquiv.symm_apply_apply]
  rfl

include hf in
/-- The extended ideal is a Hopf ideal, so the closed inverse image is a subgroup. -/
theorem hopfSubgroupPreimageIdeal_isHopf : IsHopfIdeal k (hopfSubgroupPreimageIdeal i f) := by
  let a : H →ₐ[k] A := i
  let b : H →ₐ[k] T := f
  let c := hopfSubgroupPreimageAlgHom i f hf
  have hSquare : (π).comp a = c.comp b :=
    AlgHom.ext fun x => (hopfSubgroupPreimageAlgHom_apply i f hf x).symm
  refine ⟨?_, ?_, ?_⟩ <;> change Ideal.map a.toRingHom _ ≤ _ <;> rw [Ideal.map_le_iff_le_comap]
  · intro x hx
    change f x = 0 at hx
    change Algebra.TensorProduct.map π π (Coalgebra.comul (R := k) (i x)) = 0
    calc
      _ = Algebra.TensorProduct.map π π
          (Algebra.TensorProduct.map a a (Coalgebra.comul (R := k) x)) :=
        congrArg (Algebra.TensorProduct.map π π)
          (CoalgHomClass.map_comp_comul_apply (R := k) i x).symm
      _ = Algebra.TensorProduct.map c c
          (Algebra.TensorProduct.map b b (Coalgebra.comul (R := k) x)) := by
        change ((Algebra.TensorProduct.map π π).comp (Algebra.TensorProduct.map a a))
            (Coalgebra.comul (R := k) x) =
          ((Algebra.TensorProduct.map c c).comp (Algebra.TensorProduct.map b b))
            (Coalgebra.comul (R := k) x)
        rw [← Algebra.TensorProduct.map_comp, hSquare, Algebra.TensorProduct.map_comp]
      _ = 0 := by
        change Algebra.TensorProduct.map c c
          (TensorProduct.map b.toLinearMap b.toLinearMap (Coalgebra.comul (R := k) x)) = 0
        have hΔ : TensorProduct.map b.toLinearMap b.toLinearMap (Coalgebra.comul (R := k) x) =
            Coalgebra.comul (R := k) (f x) := CoalgHomClass.map_comp_comul_apply (R := k) f x
        rw [hΔ, hx, map_zero, map_zero]
  · intro x hx
    change f x = 0 at hx
    change Coalgebra.counit (R := k) (i x) = 0
    rw [CoalgHomClass.counit_comp_apply (R := k) i x,
      ← CoalgHomClass.counit_comp_apply (R := k) f x, hx, map_zero]
  · intro x hx
    change f x = 0 at hx
    letI := hopfPointGroup (k := k) (H := A) (A := P)
    letI := hopfPointGroup (k := k) (H := T) (A := P)
    letI := hopfPointGroup (k := k) (H := H) (A := P)
    have hpi := map_inv (hopfPointPrecompose (A := P) i) π
    have hpc := map_inv (hopfPointPrecompose (A := P) f) c
    have heq : hopfPointPrecompose (A := P) i π = hopfPointPrecompose (A := P) f c := hSquare
    rw [heq, ← hpc] at hpi
    have h := DFunLike.congr_fun hpi x
    change π (hopfAntipodeAlgHom k A (i x)) = c (hopfAntipodeAlgHom k T (f x)) at h
    rw [hx, map_zero, map_zero] at h
    exact h

/-- The coordinate map from the specified subgroup to the preimage. -/
def hopfSubgroupPreimageBialgHom :
    letI := (hopfSubgroupPreimageIdeal_isHopf i f hf).quotientHopf
    T →ₐc[k] P := by
  let h := hopfSubgroupPreimageIdeal_isHopf i f hf
  letI := h.quotientHopf
  let p := h.quotientBialgHom
  let a : H →ₐ[k] A := i
  let b : H →ₐ[k] T := f
  let c := hopfSubgroupPreimageAlgHom i f hf
  have hp (x : H) : c (f x) = p (i x) := hopfSubgroupPreimageAlgHom_apply i f hf x
  have hSquare : (π).comp a = c.comp b := AlgHom.ext fun x => (hp x).symm
  apply BialgHom.ofAlgHom c
  · apply LinearMap.ext
    intro z
    obtain ⟨x, rfl⟩ := hf z
    change Coalgebra.counit (R := k) (c (f x)) = Coalgebra.counit (R := k) (f x)
    rw [hp, CoalgHomClass.counit_comp_apply (R := k) p, CoalgHomClass.counit_comp_apply (R := k) i,
      CoalgHomClass.counit_comp_apply (R := k) f]
  · apply LinearMap.ext
    intro z
    obtain ⟨x, rfl⟩ := hf z
    change Algebra.TensorProduct.map c c (Coalgebra.comul (R := k) (f x)) =
      Coalgebra.comul (R := k) (c (f x))
    calc
      _ = Algebra.TensorProduct.map c c
          (Algebra.TensorProduct.map b b (Coalgebra.comul (R := k) x)) :=
        congrArg (Algebra.TensorProduct.map c c)
          (CoalgHomClass.map_comp_comul_apply (R := k) f x).symm
      _ = Algebra.TensorProduct.map π π
          (Algebra.TensorProduct.map a a (Coalgebra.comul (R := k) x)) := by
        change ((Algebra.TensorProduct.map c c).comp (Algebra.TensorProduct.map b b))
            (Coalgebra.comul (R := k) x) =
          ((Algebra.TensorProduct.map π π).comp (Algebra.TensorProduct.map a a))
            (Coalgebra.comul (R := k) x)
        rw [← Algebra.TensorProduct.map_comp, ← hSquare, Algebra.TensorProduct.map_comp]
      _ = Coalgebra.comul (R := k) (c (f x)) := by
        rw [hp]
        calc
          _ = Algebra.TensorProduct.map π π (Coalgebra.comul (R := k) (i x)) :=
            congrArg (Algebra.TensorProduct.map π π)
              (CoalgHomClass.map_comp_comul_apply (R := k) i x)
          _ = _ := CoalgHomClass.map_comp_comul_apply (R := k) p (i x)

include hf in
/-- The defining coordinate square commutes. -/
theorem hopfSubgroupPreimageBialgHom_comp :
    letI := (hopfSubgroupPreimageIdeal_isHopf i f hf).quotientHopf
    (hopfSubgroupPreimageBialgHom i f hf).comp f =
      ((hopfSubgroupPreimageIdeal_isHopf i f hf).quotientBialgHom).comp i := by
  letI := (hopfSubgroupPreimageIdeal_isHopf i f hf).quotientHopf
  exact BialgHom.ext fun x => hopfSubgroupPreimageAlgHom_apply i f hf x

end Preimage

theorem hopfSubgroupPreimage_finiteType [Algebra.FiniteType k A]
    (i : H →ₐc[k] A) (f : H →ₐc[k] T) : Algebra.FiniteType k (HopfSubgroupPreimage i f) :=
  Algebra.FiniteType.of_surjective inferInstance (Ideal.Quotient.mkₐ k (hopfSubgroupPreimageIdeal i f))
    (Ideal.Quotient.mkₐ_surjective k (hopfSubgroupPreimageIdeal i f))

section Points

variable [IsAlgClosed k] [Algebra.FiniteType k A]
  (i : H →ₐc[k] A) (f : H →ₐc[k] T) (hf : Function.Surjective f)
  (hFlat : letI : Algebra H A := (i : H →ₐ[k] A).toRingHom.toAlgebra; Module.FaithfullyFlat H A)

include hFlat in
/-- Each rational point of the specified subgroup lifts to the preimage. -/
theorem hopfSubgroupPreimage_point_surjective :
    Function.Surjective (fun p : HopfSubgroupPreimage i f →ₐ[k] k =>
      p.comp (hopfSubgroupPreimageAlgHom i f hf)) := by
  intro p
  let a : H →ₐ[k] A := i
  let b : H →ₐ[k] T := f
  letI : Algebra H A := a.toRingHom.toAlgebra
  letI : IsScalarTower k H A := IsScalarTower.of_algHom a
  letI : Module.FaithfullyFlat H A := hFlat
  obtain ⟨q, hq⟩ := exists_kPoint_lift_of_faithfullyFlat (R := H) (S := A) (p.comp b)
  change q.comp a = p.comp b at hq
  let I := hopfSubgroupPreimageIdeal i f
  have hI : I ≤ RingHom.ker q.toRingHom := by
    change Ideal.map a.toRingHom (RingHom.ker b.toRingHom) ≤ RingHom.ker q.toRingHom
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    change q (a x) = 0
    change b x = 0 at hx
    have h := DFunLike.congr_fun hq x
    change q (a x) = p (b x) at h
    rw [hx, map_zero] at h
    exact h
  refine ⟨Ideal.Quotient.liftₐ I q hI, AlgHom.ext fun y => ?_⟩
  obtain ⟨x, rfl⟩ := hf y
  change Ideal.Quotient.liftₐ I q hI (hopfSubgroupPreimageAlgHom i f hf (f x)) = p (f x)
  rw [hopfSubgroupPreimageAlgHom_apply]
  exact DFunLike.congr_fun hq x

include hFlat in
/-- Rational-point lifting makes the subgroup map injective when the subgroup is reduced. -/
theorem hopfSubgroupPreimageAlgHom_injective [IsReduced T] [Algebra.FiniteType k T] :
    Function.Injective (hopfSubgroupPreimageAlgHom i f hf) := by
  intro x y he
  apply sub_eq_zero.mp
  apply IsNilpotent.eq_zero
  apply isNilpotent_of_eq_zero_at_points (k := k)
  intro p
  obtain ⟨q, rfl⟩ := hopfSubgroupPreimage_point_surjective i f hf hFlat p
  rw [map_sub]
  exact sub_eq_zero.mpr (congrArg q he)

end Points

section Characters

variable [IsAlgClosed k] [Algebra.FiniteType k A] [IsReduced T] [Algebra.FiniteType k T]

local notation "Γ[" V "]" => normalizedGrouplikeUnits (k := k) (H := V)

/-- A subgroup detecting all characters downstairs has a preimage detecting
all characters upstairs. Triviality on the preimage gives triviality on the kernel. -/
theorem hopfCharacterRestriction_preimage_injective
    (i : H →ₐc[k] A) (hi : Function.Injective i)
    (hFlat : letI : Algebra H A := (i : H →ₐ[k] A).toRingHom.toAlgebra; Module.FaithfullyFlat H A)
    (f : H →ₐc[k] T) (hf : Function.Surjective f)
    (hChar : Function.Injective (hopfCharacterRestriction f)) :
    letI := (hopfSubgroupPreimageIdeal_isHopf i f hf).quotientHopf
    Function.Injective (hopfCharacterRestriction (hopfSubgroupPreimageIdeal_isHopf i f hf).quotientBialgHom) := by
  let P := HopfSubgroupPreimage i f
  let hp := hopfSubgroupPreimageIdeal_isHopf i f hf
  letI : HopfAlgebra k P := hp.quotientHopf
  let p := hp.quotientBialgHom
  apply (injective_iff_map_eq_one (hopfCharacterRestriction p)).mpr
  intro u hu
  have hPu : p (u.val : A) = 1 := congrArg (fun c : Γ[P] => (c.val : P)) hu
  have hI : (u.val : A) - 1 ∈ hopfSubgroupPreimageIdeal i f := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change p ((u.val : A) - 1) = 0
    rw [map_sub, hPu, map_one, sub_self]
  have hLe : hopfSubgroupPreimageIdeal i f ≤ hopfKernelIdeal i := by
    apply Ideal.map_mono
    intro a ha
    change f a = 0 at ha
    change Coalgebra.counit (R := k) a = 0
    rw [← CoalgHomClass.counit_comp_apply (R := k) f a, ha, map_zero]
  let K := A ⧸ hopfKernelIdeal i
  letI : HopfAlgebra k K := (hopfKernelIdeal_isHopf i).quotientHopf
  let q := (hopfKernelIdeal_isHopf i).quotientBialgHom
  have hKu : q (u.val : A) = 1 := by
    have h := Ideal.Quotient.eq_zero_iff_mem.mpr (hLe hI)
    change q ((u.val : A) - 1) = 0 at h
    rwa [map_sub, map_one, sub_eq_zero] at h
  obtain ⟨v, hv⟩ := exists_character_of_trivial_hopfKernel i hi hFlat u
    (Subtype.ext (Units.ext hKu))
  have hV : i (v.val : H) = (u.val : A) := congrArg (fun c : Γ[A] => (c.val : A)) hv
  have hTv : f (v.val : H) = 1 := by
    apply hopfSubgroupPreimageAlgHom_injective i f hf hFlat
    rw [hopfSubgroupPreimageAlgHom_apply, map_one]
    change p (i (v.val : H)) = 1
    rw [hV, hPu]
  have hv1 : v = 1 := by
    apply (injective_iff_map_eq_one (hopfCharacterRestriction f)).mp hChar
    exact Subtype.ext (Units.ext hTv)
  rwa [hv1, map_one, eq_comm] at hv

end Characters

end

end EValuesFactorization
