import EValuesFactorization.CompatibleReductiveProducts
import EValuesFactorization.DesignatedProductStageCoordinates
import EValuesFactorization.TensorProductStageUnion
import EValuesFactorization.UnitriangularCoordinateTower

/-! The compatible unipotent kernels contribute a polynomial factor to the
coordinate algebra of the actual union. -/

namespace EValuesFactorization.UnitriangularKernelQuotient

noncomputable section

open Function LieAlgebra WideE
open scoped TensorProduct

universe u

variable {k C : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing C] [Algebra k C] {H : ℕ → Type u}
  [∀ n, CommRing (H n)] [∀ n, HopfAlgebra k (H n)]
  [∀ n, IsDomain (H n)] [∀ n, Algebra.FiniteType k (H n)]

set_option synthInstance.maxHeartbeats 130000 in
set_option maxHeartbeats 3100000 in
/-- Compatible product charts assemble the given unitriangular factors into
a polynomial algebra. The marked variables generate the chosen stage if its
reductive factor consists of scalars. -/
omit [∀ n, IsDomain (H n)] [∀ n, Algebra.FiniteType k (H n)] in
theorem exists_polynomialTensor_of_compatibleProductTower
    (D K : ℕ → Type u) [∀ n, CommRing (D n)] [∀ n, Algebra k (D n)]
    [∀ n, Nontrivial (D n)] [∀ n, CommRing (K n)] [∀ n, HopfAlgebra k (K n)]
    (i : ∀ n, H n →ₐ[k] H (n + 1)) (v : ∀ n, H n →ₐ[k] C)
    (hv : ∀ n, Injective (v n)) (hCover : ∀ x : C, ∃ n y, v n y = x)
    (hComp : ∀ n, (v (n + 1)).comp (i n) = v n)
    (q : ∀ n, D n →ₐ[k] H n) (hq : ∀ n, Injective (q n))
    (r : ∀ n, D n →ₐ[k] D (n + 1))
    (hSquare : ∀ n, (i n).comp (q n) = (q (n + 1)).comp (r n))
    (g : ∀ n, K n →ₐc[k] K (n + 1))
    (s : ℕ → ℕ) (P : ∀ n, UnitriangularHopfPresentation k (K n) (s n))
    (e : ∀ n, H n ≃ₐ[k] D n ⊗[k] K n)
    (he : ∀ n (x : D n), e n (q n x) = x ⊗ₜ[k] (1 : K n))
    (hProd : ∀ n, (Algebra.TensorProduct.map (r n) (g n : K n →ₐ[k] K (n + 1))).comp
      (e n).toAlgHom = (e (n + 1)).toAlgHom.comp (i n)) (n₀ : ℕ) :
    let R := ⨆ n, ((v n).comp (q n)).range
    ∃ (d : ℕ) (J : Type u) (E : (R ⊗[k] MvPolynomial (Fin d ⊕ J) k) ≃ₐ[k] C),
      (∀ a : R, E (a ⊗ₜ[k] (1 : MvPolynomial (Fin d ⊕ J) k)) = (a : C)) ∧
      (∀ a : Fin d, E ((1 : R) ⊗ₜ[k] MvPolynomial.X (.inl a)) ∈ (v n₀).range) ∧
      (Surjective (algebraMap k (D n₀)) → (v n₀).range =
        Algebra.adjoin k (Set.range fun a : Fin d => E ((1 : R) ⊗ₜ[k] MvPolynomial.X (.inl a)))) := by
  let l (n : ℕ) : D n →ₐ[k] C := (v n).comp (q n : D n →ₐ[k] H n)
  let u (n : ℕ) : K n →ₐ[k] C :=
    ((v n).comp (e n).symm.toAlgHom).comp Algebra.TensorProduct.includeRight
  have hl (n : ℕ) : Injective (l n) := (hv n).comp (hq n)
  have hu (n : ℕ) : Injective (u n) :=
    (hv n).comp ((e n).symm.injective.comp
      (Algebra.TensorProduct.includeRight_injective (algebraMap k (D n)).injective))
  have hL (n : ℕ) :
      (l (n + 1)).comp (r n : D n →ₐ[k] D (n + 1)) = l n := by
    apply AlgHom.ext
    intro a
    exact (congrArg (v (n + 1)) (DFunLike.congr_fun (hSquare n) a).symm).trans
      (DFunLike.congr_fun (hComp n) (q n a))
  have hU (n : ℕ) : (u (n + 1)).comp (g n : K n →ₐ[k] K (n + 1)) = u n := by
    apply AlgHom.ext
    intro a
    let x := (e n).symm ((1 : D n) ⊗ₜ[k] a)
    have hx : (e (n + 1)).symm ((1 : D (n + 1)) ⊗ₜ[k] g n a) = i n x := by
      apply (e (n + 1)).injective
      rw [AlgEquiv.apply_symm_apply]
      have h := DFunLike.congr_fun (hProd n) x
      change Algebra.TensorProduct.map _ _ ((e n) x) = (e (n + 1)) (i n x) at h
      rw [show (e n) x = (1 : D n) ⊗ₜ[k] a from (e n).apply_symm_apply _,
        Algebra.TensorProduct.map_tmul, map_one] at h
      exact h
    exact (congrArg (v (n + 1)) hx).trans (DFunLike.congr_fun (hComp n) x)
  let L (n : ℕ) := (l n).range
  let U (n : ℕ) := (u n).range
  let R : Subalgebra k C := ⨆ n, L n
  let W : Subalgebra k C := ⨆ n, U n
  have hMonoL : Monotone L := monotone_nat_of_le_succ fun n x hx => by
    obtain ⟨a, rfl⟩ := hx
    exact ⟨r n a, DFunLike.congr_fun (hL n) a⟩
  have hMonoU : Monotone U := monotone_nat_of_le_succ fun n x hx => by
    obtain ⟨a, rfl⟩ := hx
    exact ⟨g n a, DFunLike.congr_fun (hU n) a⟩
  let j (n : ℕ) : K n →ₐ[k] W := (u n).codRestrict W fun a => le_iSup U n ⟨a, rfl⟩
  have hj (n : ℕ) : Injective (j n) := fun _ _ h => hu n (congrArg Subtype.val h)
  have hStepJ (n : ℕ) : (j (n + 1)).comp (g n : K n →ₐ[k] K (n + 1)) = j n :=
    AlgHom.ext fun a => Subtype.ext (DFunLike.congr_fun (hU n) a)
  have hTop : (⨆ n, (j n).range) = ⊤ := by
    apply top_unique
    intro a _
    have ha := a.property
    change (a : C) ∈ (↑(⨆ n, U n) : Set C) at ha
    rw [Subalgebra.coe_iSup_of_directed hMonoU.directed_le] at ha
    obtain ⟨n, x, hx⟩ := Set.mem_iUnion.mp ha
    exact le_iSup (fun n => (j n).range) n ⟨x, Subtype.ext hx⟩
  let a (n : ℕ) : H n ≃ₐ[k] L n ⊗[k] U n :=
    (e n).trans (Algebra.TensorProduct.congr (AlgEquiv.ofInjective (l n) (hl n))
      (AlgEquiv.ofInjective (u n) (hu n)))
  have hStage (n : ℕ) :
      (Algebra.TensorProduct.productMap (L n).val (U n).val).comp (a n).toAlgHom = v n := by
    have hMul :
        (Algebra.TensorProduct.productMap (L n).val (U n).val).comp
          (Algebra.TensorProduct.congr (AlgEquiv.ofInjective (l n) (hl n))
            (AlgEquiv.ofInjective (u n) (hu n))).toAlgHom = (v n).comp (e n).symm.toAlgHom := by
      apply Algebra.TensorProduct.ext'
      intro x y
      change l n x * u n y = v n ((e n).symm (x ⊗ₜ[k] y))
      have hLeft : q n x = (e n).symm (x ⊗ₜ[k] (1 : K n)) :=
        (e n).injective ((he n x).trans ((e n).apply_symm_apply _).symm)
      change v n (q n x) * v n ((e n).symm ((1 : D n) ⊗ₜ[k] y)) = _
      rw [hLeft, ← map_mul, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    ext x
    exact (DFunLike.congr_fun hMul (e n x)).trans (congrArg (v n) ((e n).symm_apply_apply x))
  have hStageInj (n : ℕ) : Injective (Algebra.TensorProduct.productMap (L n).val (U n).val) := by
    intro x y h
    obtain ⟨x, rfl⟩ := (a n).surjective x
    obtain ⟨y, rfl⟩ := (a n).surjective y
    exact congrArg (a n) (hv n ((DFunLike.congr_fun (hStage n) x).symm.trans
      (h.trans (DFunLike.congr_fun (hStage n) y))))
  have hStageCover (x : C) : ∃ n y, Algebra.TensorProduct.productMap (L n).val (U n).val y = x := by
    obtain ⟨n, y, rfl⟩ := hCover x
    exact ⟨n, a n y, DFunLike.congr_fun (hStage n) y⟩
  let m : (R ⊗[k] W) ≃ₐ[k] C := AlgEquiv.ofBijective
    (Algebra.TensorProduct.productMap R.val W.val)
    (bijective_tensorProduct_of_stageProducts L U hMonoL hMonoU hStageInj hStageCover)
  letI (n : ℕ) : Algebra.FiniteType k (K n) := (P n).finiteType
  letI (n : ℕ) : FiniteDimensional k (HopfCotangent k (K n)) := hopfCotangent_finiteDimensional k (K n)
  letI (n : ℕ) : FiniteDimensional k (hopfInvariantDerivations k (K n)) :=
    FiniteDimensional.of_surjective (hopfLieVectorInvariantDerivations (k := k) (H := K n)).toLinearMap
      (hopfLieVectorInvariantDerivations (k := k) (H := K n)).surjective
  let B (n : ℕ) := Module.finBasis k (hopfInvariantDerivations k (K n))
  obtain ⟨J, ep, hep⟩ :=
    exists_polynomialAlgebra_of_unitriangularCoordinateTower K s _ P B g j hj hStepJ hTop n₀
  let E := (Algebra.TensorProduct.congr (AlgEquiv.refl : R ≃ₐ[k] R) ep).trans m
  have hNamed (b : Fin (Module.finrank k (hopfInvariantDerivations k (K n₀)))) :
      E ((1 : R) ⊗ₜ[k] MvPolynomial.X (.inl b)) =
        v n₀ ((e n₀).symm ((1 : D n₀) ⊗ₜ[k] (P n₀).logarithmCoordinates ((B n₀).coord b))) := by
    change (1 : C) * (ep (MvPolynomial.X (.inl b)) : C) = _
    rw [one_mul, hep]
    rfl
  refine ⟨_, J, E, ?_, fun b => ⟨_, (hNamed b).symm⟩, ?_⟩
  · intro x
    change (x : C) * (ep 1 : C) = _
    rw [map_one, Subalgebra.coe_one, mul_one]
  · intro hScalar
    exact (P n₀).range_eq_adjoin_markedLogarithmCoordinates_of_scalar (B n₀) (e n₀)
      (v n₀) _ hNamed hScalar

set_option synthInstance.maxHeartbeats 130000 in
set_option maxHeartbeats 3100000 in
/-- The union is the tensor product of its embedded reductive limit with a
polynomial ring. The variables contributed by a chosen unipotent stage have
their images in that same ambient stage. -/
theorem exists_polynomialTensor_of_dominant_reductive_tower
    (i : ∀ n, H n →ₐc[k] H (n + 1)) (v : ∀ n, H n →ₐ[k] C)
    (hv : ∀ n, Injective (v n)) (hCover : ∀ x : C, ∃ n y, v n y = x)
    (hComp : ∀ n, (v (n + 1)).comp (i n : H n →ₐ[k] H (n + 1)) = v n)
    (Q : ∀ n, UnitriangularKernelQuotient k (H n))
    (hDominant : ∀ n, (Q n).HasDominantKernelTransition (Q (n + 1)) (i n)) (n₀ : ℕ) :
    letI : ∀ n, HopfAlgebra k (Q n).base := fun n => (Q n).isHopf.hopfAlgebra
    let R := ⨆ n, ((v n).comp ((Q n).projection : (Q n).base →ₐ[k] H n)).range
    ∃ (d : ℕ) (J : Type u) (E : (R ⊗[k] MvPolynomial (Fin d ⊕ J) k) ≃ₐ[k] C),
      (∀ a : R, E (a ⊗ₜ[k] (1 : MvPolynomial (Fin d ⊕ J) k)) = (a : C)) ∧
      ∀ a : Fin d, E ((1 : R) ⊗ₜ[k] MvPolynomial.X (.inl a)) ∈ (v n₀).range := by
  letI : ∀ n, HopfAlgebra k (Q n).base := fun n => (Q n).isHopf.hopfAlgebra
  let q := fun n => (Q n).projection
  let K := fun n => H n ⧸ hopfKernelIdeal (q n)
  letI : ∀ n, HopfAlgebra k (K n) := fun n => (hopfKernelIdeal_isHopf (q n)).quotientHopf
  obtain ⟨r, hSquare, s, _, _, hP, e, he, hProd⟩ := exists_products_of_dominant_tower i Q hDominant
  let P (n : ℕ) := (hP n).some
  let g (n : ℕ) := hopfKernelMap (q n) (q (n + 1)) (i n) (r n) (hSquare n)
  obtain ⟨d, J, E, hLeft, hNamed, _⟩ := exists_polynomialTensor_of_compatibleProductTower (fun n => (Q n).base) K
    (fun n => (i n : H n →ₐ[k] H (n + 1))) v hv hCover hComp
    (fun n => (q n : (Q n).base →ₐ[k] H n)) (fun n => (Q n).projection_injective)
    (fun n => (r n : (Q n).base →ₐ[k] (Q (n + 1)).base))
    (fun n => congrArg (fun f : (Q n).base →ₐc[k] H (n + 1) =>
      (f : (Q n).base →ₐ[k] H (n + 1))) (hSquare n)) g s P e he hProd n₀
  exact ⟨d, J, E, hLeft, hNamed⟩

end

end EValuesFactorization.UnitriangularKernelQuotient
