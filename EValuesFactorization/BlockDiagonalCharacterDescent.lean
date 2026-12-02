import EValuesFactorization.TorusCharacterRestriction
import Mathlib.Algebra.Polynomial.Degree.Units
import WideE.HopfKernelTorsor
import WideE.TorsorWeightDescent

/-! Characters descend along the diagonal-block quotient. -/

namespace EValuesFactorization

noncomputable section

open WideE
open scoped TensorProduct

universe u

section Unitriangular

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing H] [IsReduced H] [HopfAlgebra k H] {n : ℕ}

/-- Every regular unit on a reduced unitriangular group is constant.
The polynomial power curve joins each rational point to the counit. -/
theorem eq_one_of_unitriangular_normalized_unit
    (M : Matrix (Fin n) (Fin n) H)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (M i j) = ∑ l, M i l ⊗ₜ[k] M l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (M i j) = if i = j then 1 else 0)
    (hUpper : M.BlockTriangular id) (hDiag : ∀ i, M i i = 1)
    (hGen : Algebra.adjoin k (Set.range fun ij : Fin n × Fin n => M ij.1 ij.2) = ⊤)
    (u : Hˣ) (hu : Coalgebra.counit (R := k) (u : H) = 1) : u = 1 := by
  letI : Algebra.FiniteType k H := ⟨Subalgebra.fg_def.mpr ⟨_, Set.finite_range _, hGen⟩⟩
  letI := hopfPointGroup (k := k) (H := H) (A := k)
  apply Units.ext
  change (u : H) = 1
  apply sub_eq_zero.mp
  apply IsNilpotent.eq_zero
  apply isNilpotent_of_eq_zero_at_points (k := k)
  intro p
  obtain ⟨γ, hγ⟩ := exists_unitriangularPolynomialPower M hΔ hε hUpper hDiag hGen p
  obtain ⟨a, _, ha⟩ := Polynomial.isUnit_iff.mp (u.isUnit.map γ)
  have hzero : (Polynomial.aeval (0 : k)).comp γ = Bialgebra.counitAlgHom k H := by
    simpa only [Nat.cast_zero, pow_zero] using hγ 0
  have hone : (Polynomial.aeval (1 : k)).comp γ = p := by
    simpa only [Nat.cast_one, pow_one] using hγ 1
  have ha0 := DFunLike.congr_fun hzero (u : H)
  have ha1 := DFunLike.congr_fun hone (u : H)
  change (γ (u : H)).eval 0 = Coalgebra.counit (R := k) (u : H) at ha0
  change (γ (u : H)).eval 1 = p (u : H) at ha1
  rw [← ha, Polynomial.eval_C, hu] at ha0
  rw [← ha, Polynomial.eval_C, ha0] at ha1
  rw [map_sub, map_one, ← ha1, sub_self]

end Unitriangular

section Descent

variable {k Q H : Type u} [Field k] [CommRing Q] [CommRing H]
  [HopfAlgebra k Q] [HopfAlgebra k H] [Algebra.FiniteType k H]

local notation "Γ[" A "]" => normalizedGrouplikeUnits (k := k) (H := A)

/-- An injective faithfully flat coordinate map pulls back exactly the
characters whose restriction to its kernel is trivial. -/
theorem exists_character_of_trivial_hopfKernel (j : Q →ₐc[k] H) (hi : Function.Injective j)
    (hflat : letI : Algebra Q H := (j : Q →ₐ[k] H).toRingHom.toAlgebra
      Module.FaithfullyFlat Q H)
    (u : Γ[H])
    (hu : letI := (hopfKernelIdeal_isHopf j).quotientHopf
      hopfCharacterRestriction (hopfKernelIdeal_isHopf j).quotientBialgHom u = 1) :
    ∃ v : Γ[Q], hopfCharacterRestriction j v = u := by
  letI : Algebra Q H := (j : Q →ₐ[k] H).toRingHom.toAlgebra
  letI : IsScalarTower k Q H := IsScalarTower.of_algHom (j : Q →ₐ[k] H)
  let K := H ⧸ hopfKernelIdeal j
  letI : HopfAlgebra k K := (hopfKernelIdeal_isHopf j).quotientHopf
  let π := (hopfKernelIdeal_isHopf j).quotientBialgHom
  let T := regularKernelTorsor j hflat
  have descend (g : Γ[H]) (h : hopfCharacterRestriction π g = 1) :
      ∃ x : Q, j x = (g.val : H) := by
    have hπ : π (g.val : H) = 1 :=
      congrArg (fun z : Γ[K] => (z.val : K)) h
    obtain ⟨hΔ, _⟩ := (mem_normalizedGrouplikeUnits (k := k) g.val).mp g.property
    apply T.exists_baseScalar_of_invariant
    change Algebra.TensorProduct.map (AlgHom.id k H) (π : H →ₐ[k] K)
      (Coalgebra.comul (R := k) (g.val : H)) = (g.val : H) ⊗ₜ[k] (1 : K)
    rw [hΔ, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    change (g.val : H) ⊗ₜ[k] π (g.val : H) = _
    rw [hπ]
  obtain ⟨x, hx⟩ := descend u hu
  obtain ⟨y, hy⟩ := descend u⁻¹ (by rw [map_inv, hu, inv_one])
  have hxy : x * y = 1 := by
    apply hi
    rw [map_mul, map_one, hx, hy]
    exact u.val.mul_inv
  let v : Qˣ := ⟨x, y, hxy, (mul_comm y x).trans hxy⟩
  obtain ⟨hΔu, hεu⟩ := (mem_normalizedGrouplikeUnits (k := k) u.val).mp u.property
  let f : Q ⊗[k] Q →ₐ[k] H ⊗[k] H := Algebra.TensorProduct.map (j : Q →ₐ[k] H) j
  have hf : Function.Injective f :=
    TensorProduct.map_injective_of_flat_flat _ _ hi hi
  have hΔv : Coalgebra.comul (R := k) x = x ⊗ₜ[k] x := by
    apply hf
    calc
      f (Coalgebra.comul (R := k) x) = Coalgebra.comul (R := k) (j x) :=
        CoalgHomClass.map_comp_comul_apply (R := k) j x
      _ = f (x ⊗ₜ[k] x) := by
        change Coalgebra.comul (R := k) (j x) = j x ⊗ₜ[k] j x
        rw [hx, hΔu]
  have hεv : Coalgebra.counit (R := k) x = 1 := by
    rw [← CoalgHomClass.counit_comp_apply (R := k) j x, hx, hεu]
  exact ⟨⟨v, (mem_normalizedGrouplikeUnits (k := k) v).mpr ⟨hΔv, hεv⟩⟩,
    Subtype.ext (Units.ext hx)⟩

end Descent

section DiagonalBlocks

variable {k H : Type u} {β : Type*} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing H] [IsDomain H] [HopfAlgebra k H] [LinearOrder β] {n : ℕ}

/-- Pullback from the actual diagonal-block quotient preserves the entire
character group, since the kernel is unitriangular. -/
theorem blockDiagonalCharacterPullback_bijective
    (b : Fin n → β) (M : Matrix (Fin n) (Fin n) H)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (M i j) = ∑ l, M i l ⊗ₜ[k] M l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (M i j) = if i = j then 1 else 0)
    (hUpper : M.BlockTriangular b) (hb : Monotone b)
    (hGen : Algebra.adjoin k (Set.range fun ij : Fin n × Fin n => M ij.1 ij.2) = ⊤) :
    letI := (blockDiagonalAlgebra_isHopf b M hΔ hUpper).hopfAlgebra
    Function.Bijective (hopfCharacterRestriction (blockDiagonalQuotientMap b M hΔ hUpper)) := by
  letI : Algebra.FiniteType k H := ⟨Subalgebra.fg_def.mpr ⟨_, Set.finite_range _, hGen⟩⟩
  letI := (blockDiagonalAlgebra_isHopf b M hΔ hUpper).hopfAlgebra
  let j := blockDiagonalQuotientMap b M hΔ hUpper
  let K := H ⧸ blockDiagonalKernelIdeal b M hΔ hUpper
  letI : IsDomain K := blockDiagonalKernel_isDomain b M hΔ hε hUpper hb hGen
  letI : HopfAlgebra k K := (blockDiagonalKernelIdeal_isHopf b M hΔ hUpper).quotientHopf
  let π := (blockDiagonalKernelIdeal_isHopf b M hΔ hUpper).quotientBialgHom
  refine ⟨fun x y h => ?_, fun u => ?_⟩
  · apply Subtype.ext
    apply Units.ext
    apply Subtype.val_injective
    exact congrArg (fun z : normalizedGrouplikeUnits (k := k) (H := H) => (z.val : H)) h
  · apply exists_character_of_trivial_hopfKernel j Subtype.val_injective
      (blockDiagonalQuotient_faithfullyFlat b M hΔ hUpper) u
    let g := hopfCharacterRestriction π u
    change g = 1
    apply Subtype.ext
    obtain ⟨hD, he, hG⟩ := blockDiagonalKernelMatrix_relations b M hΔ hUpper hε hGen
    obtain ⟨ht, hd⟩ := blockDiagonalKernelMatrix_unitriangular b M hΔ hUpper hb hε
    exact eq_one_of_unitriangular_normalized_unit (blockDiagonalKernelMatrix b M hΔ hUpper)
      hD he ht hd hG g.val ((mem_normalizedGrouplikeUnits (k := k) g.val).mp g.property).2

end DiagonalBlocks

end

end EValuesFactorization
