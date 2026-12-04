import EValuesFactorization.DerivedAdjointSimpleFactors
import EValuesFactorization.DerivedAdjointLinearTangent
import EValuesFactorization.DerivedAdjointLieKernelEquality
import EValuesFactorization.HopfDominantDifferential

/-! The Lie algebra of a literal simple adjoint factor is the selected
simple ideal, through the differential of its actual coordinate map. -/

namespace EValuesFactorization.DerivedAdjointMatrixImage

noncomputable section

open Function LieAlgebra WideE
open scoped BigOperators Matrix TensorProduct

universe u w

variable {k H : Type u} {ι : Type} {η : Type w} [Field k]
  [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [IsAlgClosed k] [IsDomain H]
  [Fintype ι] [DecidableEq ι] [Fintype η] [DecidableEq η]

local notation "𝔤" => hopfInvariantDerivations k H
local notation "𝔰" => derivedSeries k 𝔤 1

omit [Fintype η] [DecidableEq η] in
set_option maxHeartbeats 650000 in
/-- For a tangent in the ambient first derived ideal, the tangent of
the chosen factor matrix is the bracket on that simple ideal. -/
theorem simpleFactorMatrix_tangent (M : DerivedAdjointMatrixImage k H ι)
    (I : LieIdeal k 𝔰) (b : Basis η k I) (x : 𝔰) (i j : η) :
    hopfLieMatrix (M.simpleFactorMatrix I b) x.val i j =
      b.coord i (⟨⁅x, (b j).val⁆, I.lie_mem (b j).property⟩ : I) := by
  obtain ⟨ℓ, hEq, hExt⟩ := M.simpleFactorMatrix_entry I b i j
  let Δ := fun z : H => Bialgebra.counitAlgHom k H (x.val.val z)
  let y : I := ⟨⁅x, (b j).val⁆, I.lie_mem (b j).property⟩
  change Δ (M.simpleFactorMatrix I b i j) = b.coord i y
  calc
    _ = Δ (M.linearCoefficient ℓ (b j).val) := congrArg Δ hEq
    _ = ℓ y.val := M.linearCoefficient_tangent ℓ (b j).val x.val
    _ = _ := hExt y

variable [IsSemisimple k (derivedSeries k (hopfInvariantDerivations k H) 1)]

set_option maxHeartbeats 850000 in
/-- A tangent commuting with a simple ideal vanishes on the
coordinate algebra of that factor. -/
theorem simpleFactorLieMap_eq_zero_of_bracket
    (M : DerivedAdjointMatrixImage k H ι) (I : LieIdeal k 𝔰) (hI : IsAtom I)
    (b : Basis η k I) (x : 𝔤) (hx : ∀ y : I, ⁅x, y.val.val⁆ = 0) :
    letI := (M.simpleFactorBase_isHopf I hI b).hopfAlgebra
    hopfInvariantDerivationsMap (M.simpleFactorBase_isHopf I hI b).bialgHom x = 0 := by
  let D := M.simpleFactorBase I b
  let hD := M.simpleFactorBase_isHopf I hI b
  letI : HopfAlgebra k D := hD.hopfAlgebra
  let W := M.simpleFactorMatrix I b
  let ε := Bialgebra.counitAlgHom k H
  have hPos (i j : η) : ε (x.val (W i j)) = 0 := by
    obtain ⟨ℓ, hEq, _⟩ := M.simpleFactorMatrix_entry I b i j
    change ε (x.val (M.simpleFactorMatrix I b i j)) = 0
    rw [hEq, M.linearCoefficient_tangent]
    have hZ : (⟨⁅x, (b j).val.val⁆, (𝔰).lie_mem (b j).val.property⟩ : 𝔰) = 0 :=
      Subtype.ext (hx (b j))
    rw [hZ, map_zero]
  have hNeg (i j : η) : ε (x.val (hopfAntipodeAlgHom k H (W i j))) = 0 := by
    rw [counit_invariantDerivation_antipode]
    exact neg_eq_zero.mpr (hPos i j)
  exact hopfLieRestriction_eq_zero_of_counit_on_generators D hD _ rfl x (by
    rintro a (⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩)
    · exact hPos i j
    · exact hNeg i j)

set_option maxHeartbeats 2100000 in
/-- The literal simple adjoint coordinate factor has Lie algebra
isomorphic to the selected simple ideal. The forward map is the
differential of its original coordinate inclusion. -/
def simpleFactorLieEquiv [CharZero k] (M : DerivedAdjointMatrixImage k H ι)
    (hSplit : IsCompl 𝔰 (center k 𝔤)) (I : LieIdeal k 𝔰) (hI : IsAtom I) (b : Basis η k I) :
    letI := (M.simpleFactorBase_isHopf I hI b).hopfAlgebra
    I ≃ₗ⁅k⁆ hopfInvariantDerivations k (M.simpleFactorBase I b) := by
  let D := M.simpleFactorBase I b
  let hD := M.simpleFactorBase_isHopf I hI b
  letI : HopfAlgebra k D := hD.hopfAlgebra
  let d := hopfInvariantDerivationsMap hD.bialgHom
  let g : I →ₗ⁅k⁆ hopfInvariantDerivations k D := d.comp ((𝔰).incl.comp I.incl)
  letI : IsSimple k I := IsSemisimple.isSimple_of_isAtom I hI
  letI : Algebra.FiniteType k D := (D.fg_iff_finiteType).mp
    (Subalgebra.fg_def.mpr ⟨_, (Set.finite_range _).union (Set.finite_range _), rfl⟩)
  have hSurj : Surjective g := by
    intro z
    obtain ⟨x, rfl⟩ := hopfInvariantDerivationsMap_surjective_of_injective
      hD.bialgHom Subtype.val_injective z
    have hx : x ∈ 𝔰 ⊔ center k 𝔤 := hSplit.sup_eq_top ▸ LieSubmodule.mem_top x
    obtain ⟨a, ha, c, hc, rfl⟩ := (LieSubmodule.mem_sup _ _ x).mp hx
    have hA : (⟨a, ha⟩ : 𝔰) ∈ I ⊔ Iᶜ := by
      rw [sup_compl_eq_top]
      exact LieSubmodule.mem_top _
    obtain ⟨u, hu, v, hv, hav⟩ := (LieSubmodule.mem_sup _ _ (⟨a, ha⟩ : 𝔰)).mp hA
    have hAV : u.val + v.val = a := congrArg (fun y : 𝔰 => y.val) hav
    have hc₀ : d c = 0 := simpleFactorLieMap_eq_zero_of_bracket M I hI b c (fun y => by
      rw [← lie_skew, (LieModule.mem_maxTrivSubmodule k 𝔤 𝔤 c).mp hc y.val.val, neg_zero])
    have hv₀ : d v.val = 0 := simpleFactorLieMap_eq_zero_of_bracket M I hI b v.val (fun y => by
      have h : ⁅v, y.val⁆ ∈ I ⊓ Iᶜ :=
        ⟨lie_mem_right k 𝔰 I v y.val y.property, lie_mem_left k 𝔰 Iᶜ v y.val hv⟩
      have hBot : I ⊓ Iᶜ = (⊥ : LieIdeal k 𝔰) := inf_compl_eq_bot
      have hZ : ⁅v, y.val⁆ = 0 := (LieSubmodule.mem_bot _).mp (hBot ▸ h)
      exact congrArg (fun z : 𝔰 => z.val) hZ)
    refine ⟨⟨u, hu⟩, ?_⟩
    change d u.val = d (a + c)
    rw [← hAV, LieHom.map_add, LieHom.map_add, hv₀, hc₀, add_zero, add_zero]
  have hKer : g.ker = ⊥ := by
    rcases IsSimple.eq_bot_or_eq_top g.ker with hBot | hTop
    · exact hBot
    · exfalso
      apply IsSimple.non_abelian k (L := I)
      constructor
      intro x y
      have hx : x ∈ g.ker := hTop.symm ▸ LieSubmodule.mem_top x
      have hX : d x.val.val = 0 := LieHom.mem_ker.mp hx
      let r := LieAlgebra.ad k I x
      have hBasis (j : η) : r (b j) = 0 := by
        apply b.repr.injective
        rw [map_zero]
        apply Finsupp.ext
        intro i
        change b.coord i ⁅x, b j⁆ = 0
        have h := M.simpleFactorMatrix_tangent I b x.val i j
        change hopfLieMatrix (M.simpleFactorMatrix I b) x.val.val i j = b.coord i ⁅x, b j⁆ at h
        rw [← h]
        let w : D := ⟨M.simpleFactorMatrix I b i j, Algebra.subset_adjoin (Or.inl ⟨(i, j), rfl⟩)⟩
        have he := hopfInvariantDerivationsMap_counit hD.bialgHom x.val.val w
        change Bialgebra.counitAlgHom k D ((d x.val.val).val w) =
          hopfLieMatrix (M.simpleFactorMatrix I b) x.val.val i j at he
        rw [← he, hX, ZeroMemClass.coe_zero, Derivation.zero_apply, map_zero]
      have h := congrArg r (b.sum_repr y)
      change r y = 0
      simpa only [map_sum, map_smul, hBasis, smul_zero, Finset.sum_const_zero] using h.symm
  exact LieEquiv.ofBijective g ⟨g.ker_eq_bot.mp hKer, hSurj⟩

@[simp]
theorem simpleFactorLieEquiv_apply [CharZero k] (M : DerivedAdjointMatrixImage k H ι)
    (hSplit : IsCompl 𝔰 (center k 𝔤)) (I : LieIdeal k 𝔰) (hI : IsAtom I)
    (b : Basis η k I) (x : I) :
    letI := (M.simpleFactorBase_isHopf I hI b).hopfAlgebra
    M.simpleFactorLieEquiv hSplit I hI b x =
      hopfInvariantDerivationsMap (M.simpleFactorBase_isHopf I hI b).bialgHom x.val.val := rfl

end
end EValuesFactorization.DerivedAdjointMatrixImage
