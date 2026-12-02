import EValuesFactorization.BlockDiagonalCharacterDescent
import EValuesFactorization.LatticeFlat
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! Distinct weights on the relative group kernel give injectivity of character base change. -/

namespace EValuesFactorization

noncomputable section

open Function WideE TensorProduct
open scoped TensorProduct QuotientAddGroup

universe u

section Multiplication

variable {k Q B H J : Type*} [CommRing k] [CommRing Q] [CommRing B]
  [CommRing H] [CommRing J] [Algebra k Q] [Algebra k B] [Algebra k H] [Algebra k J]
  (d : Q →ₐ[k] B) (b : Q →ₐ[k] H) (c : B →ₐ[k] J) (i : H →ₐ[k] J)
  (h : i.comp b = c.comp d)

/-- Multiply two coordinate maps agreeing over the base algebra. -/
def stageTensorMultiplication :
    letI : Algebra Q H := b.toRingHom.toAlgebra
    letI : Algebra Q B := d.toRingHom.toAlgebra
    B ⊗[Q] H →+* J := by
  letI : Algebra Q H := b.toRingHom.toAlgebra
  letI : Algebra Q B := d.toRingHom.toAlgebra
  letI : Algebra Q J := (c.comp d).toRingHom.toAlgebra
  let f : B →ₐ[Q] J := ⟨c.toRingHom, fun _ => rfl⟩
  let g : H →ₐ[Q] J := ⟨i.toRingHom, DFunLike.congr_fun h⟩
  exact (Algebra.TensorProduct.lift f g fun _ _ => Commute.all _ _).toRingHom

@[simp] theorem stageTensorMultiplication_tmul (x : B) (y : H) :
    letI : Algebra Q H := b.toRingHom.toAlgebra
    letI : Algebra Q B := d.toRingHom.toAlgebra
    stageTensorMultiplication d b c i h (x ⊗ₜ[Q] y) = c x * i y := rfl

/-- Changing the coefficient algebra by an isomorphism preserves injectivity
of stage multiplication. -/
theorem stageTensorMultiplication_injective_of_coeffEquiv
    {B' : Type*} [CommRing B'] [Algebra k B']
    (d' : Q →ₐ[k] B') (c' : B' →ₐ[k] J) (e : B' ≃ₐ[k] B)
    (hd : e.toAlgHom.comp d' = d) (hc : c.comp e.toAlgHom = c')
    (h' : i.comp b = c'.comp d')
    (hi : Injective (stageTensorMultiplication d b c i h)) :
    Injective (stageTensorMultiplication d' b c' i h') := by
  letI : Algebra Q H := b.toRingHom.toAlgebra
  letI : Algebra Q B := d.toRingHom.toAlgebra
  letI : Algebra Q B' := d'.toRingHom.toAlgebra
  let eQ : B' ≃ₐ[Q] B := AlgEquiv.ofRingEquiv (f := e.toRingEquiv) fun q =>
    DFunLike.congr_fun hd q
  let u := Algebra.TensorProduct.congr eQ (AlgEquiv.refl : H ≃ₐ[Q] H)
  let μ := stageTensorMultiplication d b c i h
  let μ' := stageTensorMultiplication d' b c' i h'
  have hcomp (t : B' ⊗[Q] H) : μ' t = μ (u t) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul z x =>
      change μ' (z ⊗ₜ[Q] x) = μ (e z ⊗ₜ[Q] x)
      simp only [μ, μ', stageTensorMultiplication_tmul]
      exact congrArg (· * i x) (DFunLike.congr_fun hc z).symm
    | add x y hx hy => simp only [map_add, hx, hy]
  intro x y he
  apply u.injective
  apply hi
  rw [← hcomp, ← hcomp]
  exact he

end Multiplication

variable {k G H J : Type u} [Field k] [AddCommGroup G]
  [CommRing H] [HopfAlgebra k H] [CommRing J] [HopfAlgebra k J]
  (V : AddSubgroup G) (b : AddMonoidAlgebra k V →ₐc[k] H)
  (c : AddMonoidAlgebra k G →ₐc[k] J) (i : H →ₐc[k] J)
  (h : i.comp b = c.comp (AddMonoidAlgebra.mapDomainBialgHom k V.subtype))

local notation "Q" => AddMonoidAlgebra k V
local notation "B" => AddMonoidAlgebra k G
local notation "D" => J ⧸ hopfKernelIdeal i
local notation "subgroupAlgebra" =>
  RingHom.toAlgebra (AlgHom.toRingHom (AddMonoidAlgebra.mapDomainAlgHom k k V.subtype))

/-- Multiply the enlarged phase algebra and an earlier stage in the later stage. -/
abbrev characterStageBaseChangeMap :
    letI : Algebra Q H := (b : Q →ₐ[k] H).toRingHom.toAlgebra
    letI : Algebra Q B := subgroupAlgebra
    B ⊗[Q] H →+* J :=
  stageTensorMultiplication (AddMonoidAlgebra.mapDomainAlgHom k k V.subtype)
    (b : Q →ₐ[k] H) (c : B →ₐ[k] J) (i : H →ₐ[k] J)
    (congrArg (fun f : Q →ₐc[k] J => (f : Q →ₐ[k] J)) h)

@[simp] theorem characterStageBaseChangeMap_tmul (x : B) (y : H) :
    letI : Algebra Q H := (b : Q →ₐ[k] H).toRingHom.toAlgebra
    letI : Algebra Q B := subgroupAlgebra
    characterStageBaseChangeMap V b c i h (x ⊗ₜ[Q] y) = c x * i y := rfl

private theorem hopfKernelCoaction_apply_source (x : H) :
    Algebra.TensorProduct.map (AlgHom.id k J) (Ideal.Quotient.mkₐ k (hopfKernelIdeal i))
      (Coalgebra.comul (R := k) (i x)) = i x ⊗ₜ[k] (1 : D) := by
  let i₀ : H →ₐ[k] J := i
  let π₀ : J →ₐ[k] D := Ideal.Quotient.mkₐ k (hopfKernelIdeal i)
  let ε := Bialgebra.counitAlgHom k H
  have hπ : π₀.comp i₀ = (Algebra.ofId k D).comp ε :=
    hopfKernel_mk_precompose i
  calc
    _ = Algebra.TensorProduct.map i₀ (π₀.comp i₀) (Coalgebra.comul (R := k) x) := by
      rw [← CoalgHomClass.map_comp_comul_apply (R := k) i]
      change (Algebra.TensorProduct.map (AlgHom.id k J) π₀).comp
        (Algebra.TensorProduct.map i₀ i₀) (Coalgebra.comul (R := k) x) = _
      rw [← Algebra.TensorProduct.map_comp, AlgHom.id_comp]
    _ = _ := by
      rw [hπ]
      have hFactor (z : H ⊗[k] H) :
          Algebra.TensorProduct.map i₀ ((Algebra.ofId k D).comp ε) z =
            Algebra.TensorProduct.map i₀ (Algebra.ofId k D) (ε.toLinearMap.lTensor H z) := by
        induction z using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => simp only [map_add, hx, hy]
        | tmul x a => rw [Algebra.TensorProduct.map_tmul, LinearMap.lTensor_tmul,
            Algebra.TensorProduct.map_tmul, AlgHom.comp_apply]; rfl
      rw [hFactor]
      change Algebra.TensorProduct.map i₀ (Algebra.ofId k D)
        ((Coalgebra.counit (R := k)).lTensor H (Coalgebra.comul (R := k) x)) = _
      rw [Coalgebra.lTensor_counit_comul, Algebra.TensorProduct.map_tmul, map_one]
      rfl

private theorem sum_tmul_eq_zero_of_independent
    {I M N : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (g : I → N) (hg : LinearIndependent k g) (a : I →₀ M)
    (ha : (a.sum fun q x => x ⊗ₜ[k] g q) = 0) : a = 0 := by
  classical
  let T := Submodule.span k (Set.range g)
  let e := Basis.span hg
  let f : M ⊗[k] T →ₗ[k] M ⊗[k] N := T.subtype.lTensor M
  have hf : Injective f := TensorProduct.map_injective_of_flat_flat _ _ injective_id T.subtype_injective
  have he (q : I) : (e q : N) = g q := Basis.span_apply hg q
  apply TensorProduct.sum_tmul_basis_right_eq_zero e a
  apply hf
  simpa only [f, Finsupp.sum, map_sum, LinearMap.lTensor_tmul, map_zero, Submodule.subtype_apply, he]
    using ha

private theorem characterMonomial_comul (g : G) :
    Coalgebra.comul (R := k) (c (AddMonoidAlgebra.single g 1)) =
      c (AddMonoidAlgebra.single g 1) ⊗ₜ[k] c (AddMonoidAlgebra.single g 1) := by
  rw [← CoalgHomClass.map_comp_comul_apply (R := k) c, AddMonoidAlgebra.comul_single,
    Bialgebra.comul_one, Algebra.TensorProduct.one_def, TensorProduct.map_tmul,
    TensorProduct.map_tmul]
  rfl

private theorem characterMonomial_counit (g : G) :
    Coalgebra.counit (R := k) (c (AddMonoidAlgebra.single g 1)) = 1 := by
  rw [CoalgHomClass.counit_comp_apply (R := k) c, AddMonoidAlgebra.counit_single,
    Bialgebra.counit_one]

set_option maxHeartbeats 1300000 in
/-- The phase base change embeds when different phase cosets restrict to
distinct characters of the kernel of the stage transition. -/
theorem characterStageBaseChangeMap_injective (hi : Injective i)
    (hWeight : Injective (fun q : G ⧸ V =>
      (Ideal.Quotient.mkₐ k (hopfKernelIdeal i)) (c (AddMonoidAlgebra.single q.out 1)))) :
    letI : Algebra Q H := (b : Q →ₐ[k] H).toRingHom.toAlgebra
    letI : Algebra Q B := subgroupAlgebra
    Injective (characterStageBaseChangeMap V b c i h) := by
  classical
  letI : Algebra Q H := (b : Q →ₐ[k] H).toRingHom.toAlgebra
  letI : Algebra Q B := subgroupAlgebra
  letI : HopfAlgebra k D := (hopfKernelIdeal_isHopf i).quotientHopf
  let π := (hopfKernelIdeal_isHopf i).quotientBialgHom
  let r : J →ₐ[k] J ⊗[k] D :=
    (Algebra.TensorProduct.map (AlgHom.id k J) (π : J →ₐ[k] D)).comp
      (Bialgebra.comulAlgHom k J)
  let u (q : G ⧸ V) : B := AddMonoidAlgebra.single q.out 1
  let w (q : G ⧸ V) : D := π (c (u q))
  let m := characterStageBaseChangeMap V b c i h
  have hwΔ (q : G ⧸ V) : Coalgebra.comul (R := k) (w q) = w q ⊗ₜ[k] w q := by
    change Coalgebra.comul (R := k) (π (c (u q))) = _
    rw [← CoalgHomClass.map_comp_comul_apply (R := k) π,
      characterMonomial_comul, TensorProduct.map_tmul]
    rfl
  have hwε (q : G ⧸ V) : Coalgebra.counit (R := k) (w q) = 1 := by
    change Coalgebra.counit (R := k) (π (c (u q))) = 1
    rw [CoalgHomClass.counit_comp_apply (R := k) π, characterMonomial_counit]
  have hLI : LinearIndependent k w := linearIndependent_of_distinct_grouplikes w hWeight hwΔ hwε
  refine (injective_iff_map_eq_zero m).mpr fun t ht => ?_
  obtain ⟨a, ha⟩ := TensorProduct.eq_repr_basis_left (addMonoidAlgebraCosetBasis (k := k) V) t
  simp only [addMonoidAlgebraCosetBasis_apply] at ha
  have hm (q : G ⧸ V) (x : H) : r (m (u q ⊗ₜ[Q] x)) = (c (u q) * i x) ⊗ₜ[k] w q := by
    rw [characterStageBaseChangeMap_tmul, map_mul]
    have hru : r (c (u q)) = c (u q) ⊗ₜ[k] w q := by
      change Algebra.TensorProduct.map (AlgHom.id k J) (π : J →ₐ[k] D)
        (Coalgebra.comul (R := k) (c (u q))) = _
      rw [characterMonomial_comul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
      rfl
    have hrx : r (i x) = i x ⊗ₜ[k] (1 : D) := hopfKernelCoaction_apply_source i x
    rw [hru, hrx, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  have hz : (a.sum fun q x => (c (u q) * i x) ⊗ₜ[k] w q) = 0 := by
    change (a.sum fun q x => u q ⊗ₜ[Q] x) = t at ha
    simp only [Finsupp.sum] at ha
    simp only [Finsupp.sum, ← hm, ← map_sum, ha, ht, map_zero]
  let μ (q : G ⧸ V) : H →+ J := (AddMonoidHom.mulLeft (c (u q))).comp (i : H →ₐ[k] J).toAddMonoidHom
  have hμ (q : G ⧸ V) : Injective (μ q) := by
    have hu : IsUnit (u q) := by
      refine isUnit_iff_exists_inv.mpr ⟨AddMonoidAlgebra.single (-q.out) 1, ?_⟩
      simp [u, AddMonoidAlgebra.single_mul_single, ← AddMonoidAlgebra.one_def]
    intro x y heq
    exact hi ((hu.map c).mul_right_inj.mp heq)
  let a' : (G ⧸ V) →₀ J := Finsupp.onFinset a.support (fun q => μ q (a q)) (fun q hne =>
    Finsupp.mem_support_iff.mpr (fun he => hne (by
      change μ q (a q) = 0
      rw [he, map_zero])))
  have ha' (q : G ⧸ V) : a' q = c (u q) * i (a q) := Finsupp.onFinset_apply
  have hs : a'.support = a.support := by
    ext q
    simp only [Finsupp.mem_support_iff, ha']
    exact not_congr (show μ q (a q) = 0 ↔ a q = 0 from
      ⟨fun h => hμ q (h.trans (map_zero (μ q)).symm), fun h => h ▸ map_zero (μ q)⟩)
  have ha'0 : a' = 0 := sum_tmul_eq_zero_of_independent w hLI a' (by
    simpa only [Finsupp.sum, hs, ha'] using hz)
  have ha0 : a = 0 := Finsupp.support_eq_empty.mp (hs.symm.trans (ha'0 ▸ Finsupp.support_zero))
  simpa only [ha0, Finsupp.sum_zero_index] using ha.symm

end

end EValuesFactorization
