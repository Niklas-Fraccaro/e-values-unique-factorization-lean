import EValuesFactorization.MarkedSemisimpleCoverTower
import EValuesFactorization.MarkedSemisimplePolynomialTower
import EValuesFactorization.NumericalCharacterKernelHopfData

/-! The semisimple covers and the polynomial factor use precisely the
character-kernel union from the numerical chart. -/

namespace EValuesFactorization

noncomputable section

open Function WideE
open scoped TensorProduct

local notation "k₀" => WideE.AlgebraicComplex
local notation "B" => exponentialAlgebra

local instance numericalSemisimpleTowerGroundClosed : IsAlgClosed k₀ :=
  StrictEUnit.stage17_algebraicTaylorField_isAlgClosed
local instance numericalSemisimpleTowerExponentialAlgebra : Algebra k₀ B := exponentialAlgebra.algebra

set_option synthInstance.maxHeartbeats 130000
set_option maxRecDepth 4096

variable {H : ℕ → Type} [∀ n, CommRing (H n)] [∀ n, HopfAlgebra k₀ (H n)]
  (ev : ∀ n, H n →ₐ[k₀] ℂ) (hev : ∀ n, Injective (ev n))
  (cl : ∀ n (u : (H n)ˣ), IsAlgebraicScalarExp (ev n (u : H n)))

local notation "T" => (fun n => AddMonoidAlgebra k₀ (numericalCharacterLattice (ev n) (cl n)))
local notation "b" => (fun n => numericalCharacterGroupBialgHom (ev n) (cl n) (hev n))
local notation "K" => (fun n => H n ⧸ hopfKernelIdeal (b n))

set_option maxHeartbeats 2300000 in
/-- The marked semisimple fibers, their universal covers, and the polynomial
coordinates all come from the same algebraic model of the numerical ring. -/
def HasNumericalCharacterSemisimplePolynomialTower
    (A : Type) [CommRing A] [Algebra B A] (j : ∀ n, H n → A) (n₀ : ℕ)
    (Marked : ∀ n m, n ≤ m → (H n →ₐc[k₀] H m) → Prop) : Prop :=
  letI : ∀ n, HopfAlgebra k₀ (K n) := fun n => (hopfKernelIdeal_isHopf (b n)).quotientHopf
  ∃ (C : Type) (ring : CommRing C),
    letI : CommRing C := ring
    ∃ (hopf : HopfAlgebra k₀ C),
      letI : HopfAlgebra k₀ C := hopf
      ∃ (e : ∀ n, K n →ₐc[k₀] C) (X : ∀ n, MarkedSemisimpleStageData b Marked n),
        IsDomain C ∧ (∀ n, Injective (e n)) ∧ (∀ x : C, ∃ n y, e n y = x) ∧
        ∃ chart : (B ⊗[k₀] C) ≃ₐ[B] A,
        (∀ n, (chart.toAlgHom.comp (Algebra.TensorProduct.map (AlgHom.id B B)
          (e n : K n →ₐ[k₀] C))).range = Algebra.adjoin B (Set.range (j n))) ∧
        letI : ∀ n, HopfAlgebra k₀ (X n).semisimple := fun n => (X n).semisimpleHopf
        letI : ∀ n, CommRing (X n).adjoint := fun n => (X n).adjointRing
        letI : ∀ n, HopfAlgebra k₀ (X n).adjoint := fun n => (X n).adjointHopf
        letI : ∀ n, CommRing (X n).cover := fun n => (X n).coverRing
        letI : ∀ n, HopfAlgebra k₀ (X n).cover := fun n => (X n).coverHopf
        let R := ⨆ n, ((e n).comp (X n).projection : (X n).semisimple →ₐ[k₀] C).range
        ∃ (hR : IsHopfSubalgebra R),
          letI : HopfAlgebra k₀ R := hR.hopfAlgebra
          ∃ (a : ∀ {n m : ℕ}, n ≤ m → (X n).semisimple →ₐc[k₀] (X m).semisimple)
            (t : ∀ {n m : ℕ}, n ≤ m → (X n).adjoint →ₐc[k₀] (X m).adjoint)
            (q : ∀ n, (X n).semisimple →ₐc[k₀] (X n).cover)
            (p : ∀ {n m : ℕ}, n ≤ m → (X n).cover →ₐc[k₀] (X m).cover)
            (f : ∀ n, (X n).cover →ₐc[k₀] R),
            (∀ n, IsUniversalFiniteHopfCover (q n) ∧ Injective (f n) ∧
              (q n).comp (X n).adjointToSemisimple = (X n).covering) ∧
            (∀ x : R, ∃ n y, f n y = x) ∧
            (∀ n, hR.bialgHom.comp ((f n).comp (q n)) = (e n).comp (X n).projection) ∧
            (∀ {n m : ℕ} (h : n ≤ m), Injective (t h) ∧ Injective (p h) ∧
              (a h).comp (X n).adjointToSemisimple = (X m).adjointToSemisimple.comp (t h) ∧
              (p h).comp (X n).covering = (X m).covering.comp (t h) ∧
              (p h).comp (q n) = (q m).comp (a h) ∧ (f m).comp (p h) = f n ∧
              (X n).HasAdjointTransition (X m) (t h)) ∧
            ∃ (d : ℕ) (J : Type) (E : (R ⊗[k₀] MvPolynomial (Fin d ⊕ J) k₀) ≃ₐ[k₀] C),
              (∀ x : R, E (x ⊗ₜ[k₀] (1 : MvPolynomial (Fin d ⊕ J) k₀)) = (x : C)) ∧
              (∀ x : Fin d, E ((1 : R) ⊗ₜ[k₀] MvPolynomial.X (.inl x)) ∈
                (e n₀ : K n₀ →ₐ[k₀] C).range) ∧
              (Surjective (algebraMap k₀ (X n₀).semisimple) → (e n₀ : K n₀ →ₐ[k₀] C).range =
                Algebra.adjoin k₀ (Set.range fun x : Fin d => E ((1 : R) ⊗ₜ[k₀] MvPolynomial.X (.inl x))))

set_option maxHeartbeats 3300000 in
theorem HasNumericalCharacterKernelHopfTower.semisimplePolynomialTower
    [∀ n, IsDomain (H n)] [∀ n, Algebra.FiniteType k₀ (H n)]
    {A : Type} [CommRing A] [Algebra B A] (n₀ : ℕ)
    (Marked : ∀ n m, n ≤ m → (H n →ₐc[k₀] H m) → Prop)
    {j : ∀ n, H n → A} (hTower : HasNumericalCharacterKernelHopfTower A j ev hev cl)
    (v : ∀ {n m : ℕ}, n ≤ m → H n →ₐc[k₀] H m)
    (hv : ∀ {n m : ℕ} (h : n ≤ m), (ev m).comp (v h : H n →ₐ[k₀] H m) = ev n)
    (hMarked : ∀ {n m : ℕ} (h : n ≤ m) (t : H n →ₐc[k₀] H m), Marked n m h t → t = v h)
    (hX : ∀ n, IsDomain (K n) → Nonempty (MarkedSemisimpleStageData b Marked n)) :
    HasNumericalCharacterSemisimplePolynomialTower ev hev cl A j n₀ Marked := by
  letI : ∀ n, HopfAlgebra k₀ (K n) := fun n => (hopfKernelIdeal_isHopf (b n)).quotientHopf
  obtain ⟨C, ring, hopf, e, _, hDom, he, hAll, _, hEval, chart, hImage⟩ := hTower
  letI : CommRing C := ring
  letI : HopfAlgebra k₀ C := hopf
  letI : IsDomain C := hDom
  letI (n : ℕ) : IsDomain (K n) := Function.Injective.isDomain (e n : K n →ₐ[k₀] C) (he n)
  let X (n : ℕ) := (hX n inferInstance).some
  let d {n m : ℕ} (h : n ≤ m) : T n →ₐc[k₀] T m :=
    AddMonoidAlgebra.mapDomainBialgHom k₀
      (AddSubgroup.inclusion (numericalCharacterLattice_le (ev n) (ev m) (cl n) (cl m) (v h) (hv h)))
  have hb {n m : ℕ} (h : n ≤ m) : (v h).comp (b n) = (b m).comp (d h) :=
    numericalCharacterGroupBialgHom_natural (ev n) (ev m) (cl n) (cl m) (hev n) (hev m) (v h) (hv h)
  have hinj {n m : ℕ} (h : n ≤ m) : Injective (v h) := fun _ _ heq =>
    hev n ((DFunLike.congr_fun (hv h) _).symm.trans
      ((congrArg (ev m) heq).trans (DFunLike.congr_fun (hv h) _)))
  have hComp {n m : ℕ} (h : n ≤ m) :
      (e m).comp (hopfKernelMap (b n) (b m) (v h) (d h) (hb h)) = e n := hEval n m (v h) (hv h)
  obtain ⟨hR, a, t, q, p, f, hKernel, hCovers, hAllR, hExact, hTransition⟩ :=
    exists_cofinalCovers_of_markedSemisimpleStages X @v @d @hinj @hb @hMarked e he @hComp
  have hPoly := exists_polynomialTensor_of_markedSemisimpleStages X n₀ e
    (fun n => hopfKernelMap (b n) (b (n + 1)) (v n.le_succ) (d n.le_succ) (hb n.le_succ))
    (fun n => a n.le_succ) he hAll (fun n => hComp n.le_succ) (fun n => hKernel n.le_succ)
  exact ⟨C, ring, hopf, e, X, hDom, he, hAll, chart, hImage, hR, @a, @t, q, @p, f,
    hCovers, hAllR, hExact, @hTransition, hPoly⟩

end

end EValuesFactorization
