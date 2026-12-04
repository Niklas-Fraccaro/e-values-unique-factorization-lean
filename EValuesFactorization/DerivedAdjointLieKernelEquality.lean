import EValuesFactorization.DerivedAdjointLieKernel
import EValuesFactorization.HopfAntipodeTangent

/-! The central Lie directions vanish on both sets of generators of the
actual adjoint coordinate image. -/

noncomputable section

open LieAlgebra WideE
open scoped BigOperators Matrix TensorProduct

namespace EValuesFactorization

universe u v

variable {k H : Type u} {ι μ : Type v} [Field k] [CommRing H] [HopfAlgebra k H]
  [Fintype ι] [DecidableEq ι]

local notation "𝔤" => hopfInvariantDerivations k H
local notation "𝔰" => derivedSeries k 𝔤 1

/-- The restriction of an invariant derivation to a Hopf subalgebra
vanishes if its counit tangent vanishes on the algebra generators. -/
theorem hopfLieRestriction_eq_zero_of_counit_on_generators
    (D : Subalgebra k H) (hD : IsHopfSubalgebra D)
    (s : Set H) (hSpan : Algebra.adjoin k s = D) (x : 𝔤)
    (hx : ∀ a ∈ s, Bialgebra.counitAlgHom k H (x.val a) = 0) :
    letI := hD.hopfAlgebra
    hopfInvariantDerivationsMap hD.bialgHom x = 0 := by
  letI : HopfAlgebra k D := hD.hopfAlgebra
  let ε := Bialgebra.counitAlgHom k H
  let δ : Derivation k H H := x.val
  let d : H →ₗ[k] k := ε.toLinearMap.comp δ.toLinearMap
  have hd (a b : H) : d (a * b) = ε a * d b + d a * ε b := by
    change ε (δ (a * b)) = ε a * ε (δ b) + ε (δ a) * ε b
    rw [δ.leibniz, map_add ε, smul_eq_mul, smul_eq_mul, map_mul ε, map_mul ε, mul_comm (ε b)]
  let B : Subalgebra k H :=
    { carrier := {a | d a = 0}
      mul_mem' := fun {a b} ha hb => by
        change d (a * b) = 0
        rw [hd, ha, hb, mul_zero, zero_mul, add_zero]
      add_mem' := fun {a b} ha hb => by
        change d (a + b) = 0
        rw [map_add, ha, hb, add_zero]
      zero_mem' := map_zero d
      one_mem' := by
        change ε (δ 1) = 0
        rw [δ.map_one_eq_zero, map_zero ε]
      algebraMap_mem' := fun t => by
        change ε (δ (algebraMap k H t)) = 0
        rw [δ.map_algebraMap, map_zero ε] }
  have hIncl : D ≤ B := hSpan ▸ (Algebra.adjoin_le hx : Algebra.adjoin k s ≤ B)
  apply hopfInvariantDerivations_ext
  intro y
  calc
    _ = d y.val := hopfInvariantDerivationsMap_counit hD.bialgHom x y
    _ = 0 := hIncl y.property
    _ = _ := (map_zero (Bialgebra.counitAlgHom k D)).symm

set_option maxHeartbeats 2500000 in
/-- The kernel of the actual derived adjoint Lie map is the whole center
in a reductive stage. -/
theorem derivedAdjointLieKernel_eq_center
    (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
    (hSplit : IsCompl 𝔰 (center k 𝔤))
    (s : Basis μ k 𝔰) (c : μ → Matrix ι ι k →ₗ[k] k)
    (hc : ∀ i (y : 𝔰), c i ((hopfLieMatrixHom U.val hΔ) y.val) = s.coord i y)
    (hHopf : IsHopfSubalgebra (matrixHopfCoordinateImage (k := k)
      (conjugationCoordinateMatrix c (fun j => (hopfLieMatrixHom U.val hΔ) (s j).val) U))) :
    letI := hHopf.hopfAlgebra
    (hopfInvariantDerivationsMap hHopf.bialgHom).ker = center k 𝔤 := by
  let M := hopfLieMatrixHom U.val hΔ
  let A := conjugationCoordinateMatrix c (fun j => M (s j).val) U
  let D := matrixHopfCoordinateImage (k := k) A
  letI : HopfAlgebra k D := hHopf.hopfAlgebra
  let f := hopfInvariantDerivationsMap hHopf.bialgHom
  change f.ker = center k 𝔤
  apply le_antisymm (derivedAdjointLieKernel_le_center U hΔ hε hSplit s c hc hHopf)
  intro x hx
  let ε := Bialgebra.counitAlgHom k H
  have hPos (i j : μ) : ε (x.val (A i j)) = 0 := by
    change hopfLieMatrix A x i j = 0
    rw [derivedAdjointCoordinateMatrix_tangent U hΔ hε s c hc]
    have hxj : ⁅x, (s j).val⁆ = 0 := by
      rw [← lie_skew, (LieModule.mem_maxTrivSubmodule k 𝔤 𝔤 x).mp hx (s j).val, neg_zero]
    have hZ : (⟨⁅x, (s j).val⁆, (derivedSeries k 𝔤 1).lie_mem (s j).property⟩ : 𝔰) = 0 :=
      Subtype.ext hxj
    rw [hZ, map_zero]
  have hNeg (i j : μ) : ε (x.val (hopfAntipodeAlgHom k H (A i j))) = 0 := by
    rw [counit_invariantDerivation_antipode]
    exact (neg_eq_zero.mpr (hPos i j))
  apply LieHom.mem_ker.mpr
  exact hopfLieRestriction_eq_zero_of_counit_on_generators D hHopf _ rfl x (by
    rintro y (⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩)
    · exact hPos i j
    · exact hNeg i j)

end EValuesFactorization
