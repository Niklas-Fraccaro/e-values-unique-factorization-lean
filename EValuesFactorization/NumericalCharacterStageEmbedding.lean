import EValuesFactorization.CharacterKernelIdealDescent
import EValuesFactorization.CharacterStageEmbedding
import EValuesFactorization.NumericalCharacterHopfSection

/-! Phase cosets stay independent after extending an actual numerical stage
to the full exponential algebra. -/

namespace EValuesFactorization

noncomputable section

open Function WideE
open scoped TensorProduct QuotientAddGroup

local notation "k₀" => WideE.AlgebraicComplex
local notation "K" => AddMonoidAlgebra k₀
local notation "M" => AddMonoidAlgebra.mapDomainBialgHom k₀

set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 4096

variable {A : Type} [CommRing A] [HopfAlgebra k₀ A]
  {H : ℕ → Type} [∀ n, CommRing (H n)] [∀ n, HopfAlgebra k₀ (H n)]
  [∀ n, IsDomain (H n)] [∀ n, Algebra.FiniteType k₀ (H n)]
  (ev : A →ₐ[k₀] ℂ) (hev : Injective ev)
  (i : ∀ n, H n →ₐc[k₀] H (n + 1))
  (j : ∀ n, H n →ₐc[k₀] A) (hj : ∀ n, Injective (j n))
  (hStep : ∀ n, (j (n + 1)).comp (i n) = j n)
  (hCover : ∀ a : A, ∃ n x, j n x = a)

local notation "j₀" => (fun n => ev.comp (j n : H n →ₐ[k₀] A))
variable (classify : ∀ (n : ℕ) (u : (H n)ˣ), IsAlgebraicScalarExp (ev (j n (u : H n))))
local notation "V" => (fun n => numericalCharacterLattice (j₀ n) (classify n))
local notation "βₙ" => (fun n => numericalCharacterGroupBialgHom (j₀ n)
  (classify n) (hev.comp (hj n)))
local notation "φ" => bialgHomTowerTransition i

include hev hj hStep hCover in
private theorem mem_numericalCharacterLattice_of_trivial_relative_monomial
    (coverV : ∀ a : k₀, ∃ n : ℕ, a ∈ V n)
    (f : K k₀ →ₐc[k₀] A) (hf : ∀ (n : ℕ), f.comp (M (V n).subtype) = (j n).comp (βₙ n))
    (n : ℕ) (a : k₀)
    (ha : (Ideal.Quotient.mkₐ k₀ (hopfKernelIdeal (j n))) (f (AddMonoidAlgebra.single a 1)) = 1) :
    a ∈ V n := by
  letI : IsAlgClosed k₀ := StrictEUnit.algebraicComplex_isAlgClosed
  have hStep₀ (n : ℕ) : (j₀ (n + 1)).comp (i n : H n →ₐ[k₀] H (n + 1)) = j₀ n :=
    AlgHom.ext fun x => congrArg ev (DFunLike.congr_fun (hStep n) x)
  have hV : Monotone V := numericalTowerCharacterLattice_monotone i j₀ hStep₀ classify
  obtain ⟨l, hl⟩ := coverV a
  let m := max n l
  let hnm : n ≤ m := le_max_left n l
  let a' : V m := ⟨a, hV (le_max_right n l) hl⟩
  let x := βₙ m (AddMonoidAlgebra.single a' 1)
  have hx : j m x = f (AddMonoidAlgebra.single a 1) := by
    have h := (DFunLike.congr_fun (hf m) (AddMonoidAlgebra.single a' 1)).symm
    change j m x = f (AddMonoidAlgebra.mapDomain (V m).subtype (AddMonoidAlgebra.single a' 1)) at h
    rw [AddMonoidAlgebra.mapDomain_single] at h
    exact h
  have hz : j m (x - 1) ∈ hopfKernelIdeal (j n) := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change (Ideal.Quotient.mkₐ k₀ (hopfKernelIdeal (j n))) (j m (x - 1)) = 0
    rw [map_sub, map_one, hx, map_sub, ha, map_one, sub_self]
  let g := φ n m hnm
  have hz' : x - 1 ∈ hopfKernelIdeal g :=
    mem_hopfKernelIdeal_of_mem_exhaustive i j hj hStep hCover n m hnm (x - 1) hz
  have hpoint : (Ideal.Quotient.mkₐ k₀ (hopfKernelIdeal g)) x = 1 := by
    have h := Ideal.Quotient.eq_zero_iff_mem.mpr hz'
    change (Ideal.Quotient.mkₐ k₀ (hopfKernelIdeal g)) (x - 1) = 0 at h
    rwa [map_sub, map_one, sub_eq_zero] at h
  let χ := Additive.toMul ((numericalCharacterPhaseEquiv (j₀ m) (classify m)
    (hev.comp (hj m))).symm a')
  have hχ : (χ.val : H m) = x := by
    simp only [x, numericalCharacterGroupBialgHom, characterGroupBialgHom_single, one_smul]
    rfl
  have hg (y : H n) : j₀ m (g y) = j₀ n y :=
    DFunLike.congr_fun (algHom_comp_bialgHomTowerTransition i j₀ hStep₀ hnm) y
  have hgInj : Injective g := fun y z hy => (hev.comp (hj n))
    ((hg y).symm.trans ((congrArg (j₀ m) hy).trans (hg z)))
  obtain ⟨u, hu⟩ := exists_character_of_trivial_hopfKernel g hgInj
    (affineGroupQuotient_faithfullyFlat g hgInj) χ
    (Subtype.ext (Units.ext (show (Ideal.Quotient.mkₐ k₀ (hopfKernelIdeal g)) (χ.val : H m) = 1 by
      rw [hχ, hpoint])))
  let gχ := (hopfCharacterRestriction g)
  have hphase : normalizedGrouplikePhase (j₀ m) (classify m) (Additive.ofMul (gχ u)) =
      normalizedGrouplikePhase (j₀ n) (classify n) (Additive.ofMul u) :=
    DFunLike.congr_fun (normalizedGrouplikePhase_comp_map (j₀ n) (j₀ m) (classify n) (classify m)
      (g : H n →ₐ[k₀] H m) (map_mem_normalizedGrouplikeUnits g) (AlgHom.ext hg)) (Additive.ofMul u)
  change gχ u = χ at hu
  rw [hu] at hphase
  have hχphase : normalizedGrouplikePhase (j₀ m) (classify m) (Additive.ofMul χ) = a :=
    congrArg Subtype.val ((numericalCharacterPhaseEquiv (j₀ m) (classify m)
      (hev.comp (hj m))).apply_symm_apply a')
  rw [hχphase] at hphase
  exact ⟨Additive.ofMul u, hphase.symm⟩

include hStep hCover in
/-- Multiplication embeds the base change of each numerical stage into the
full numerical value algebra. -/
theorem numericalCharacterStageBaseChangeMap_injective
    (coverV : ∀ a : k₀, ∃ n : ℕ, a ∈ V n)
    (f : K k₀ →ₐc[k₀] A) (hf : ∀ (n : ℕ), f.comp (M (V n).subtype) = (j n).comp (βₙ n))
    (n : ℕ) :
    Injective (characterStageBaseChangeMap (V n) (βₙ n) f (j n) (hf n).symm) := by
  apply characterStageBaseChangeMap_injective _ _ _ _ _ (hj n)
  intro q r hqr
  let π := Ideal.Quotient.mkₐ k₀ (hopfKernelIdeal (j n))
  have hmul (a b : k₀) :
      (AddMonoidAlgebra.single (a + b) 1 : K k₀) =
        AddMonoidAlgebra.single a 1 * AddMonoidAlgebra.single b 1 := by
    rw [AddMonoidAlgebra.single_mul_single, mul_one]
  have hz : π (f (AddMonoidAlgebra.single (-q.out + r.out) 1)) = 1 := by
    change π (f (AddMonoidAlgebra.single q.out 1)) = π (f (AddMonoidAlgebra.single r.out 1)) at hqr
    rw [hmul, map_mul, map_mul, ← hqr, ← map_mul, ← map_mul, ← hmul, neg_add_cancel,
      ← AddMonoidAlgebra.one_def, map_one, map_one]
  have hm := mem_numericalCharacterLattice_of_trivial_relative_monomial ev hev i j hj hStep hCover
    classify coverV f hf n _ hz
  exact (QuotientAddGroup.out_eq' q).symm.trans
    ((QuotientAddGroup.eq.mpr hm).trans (QuotientAddGroup.out_eq' r))

end

end EValuesFactorization
