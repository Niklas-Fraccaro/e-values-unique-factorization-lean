import EValuesFactorization.CoverNativeCoaction
import EValuesFactorization.CoverRefinementComposition
import EValuesFactorization.PVTransition

/-! Equivariant maps on the marked proper quotient survive common ramification. -/

open scoped TensorProduct

namespace EValuesFactorization

open StrictEUnit WideE

noncomputable section

set_option synthInstance.maxHeartbeats 85000

section BaseChange

variable {k B Q L P H J : Type*}
  [CommRing k] [CommRing B] [CommRing Q] [CommRing L] [CommRing P] [CommRing H] [CommRing J]
  [Algebra k B] [Algebra k Q] [Algebra k L] [Algebra k P] [Algebra k H] [Algebra k J]
  [Algebra B Q] [Algebra B L] [Algebra Q P] [IsScalarTower k B Q]
  [IsScalarTower k B L] [IsScalarTower k Q P]

set_option maxHeartbeats 850000 in
/-- To compare two coactions after changing the base, it suffices to check
the transported map on the original algebra in the right tensor factor. -/
theorem coactionBaseChange_equivariant_of_includeRight
    (ρ : L →ₐ[B] L ⊗[k] H) (σ : P →ₐ[Q] P ⊗[k] J)
    (f : Q ⊗[B] L →ₐ[Q] P) (j : H →ₐ[k] J)
    (h : ∀ a, σ (f ((1 : Q) ⊗ₜ[B] a)) =
      Algebra.TensorProduct.map (f.restrictScalars k) j
        (coactionBaseChange (A := Q) ρ ((1 : Q) ⊗ₜ[B] a))) :
    ∀ a, σ (f a) = Algebra.TensorProduct.map (f.restrictScalars k) j
      (coactionBaseChange (A := Q) ρ a) := by
  let g := Algebra.TensorProduct.map (f.restrictScalars k) j
  let c := coactionBaseChange (A := Q) ρ
  have hScal (b : Q) : g (c (algebraMap Q (Q ⊗[B] L) b)) = algebraMap Q (P ⊗[k] J) b := by
    rw [c.commutes]
    change g (algebraMap Q (Q ⊗[B] L) b ⊗ₜ[k] (1 : H)) =
      algebraMap Q P b ⊗ₜ[k] (1 : J)
    rw [Algebra.TensorProduct.map_tmul, AlgHom.restrictScalars_apply, f.commutes, map_one]
  intro z
  change σ (f z) = g (c z)
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b a =>
    have hMul : b ⊗ₜ[B] a = algebraMap Q (Q ⊗[B] L) b * ((1 : Q) ⊗ₜ[B] a) := by
      change _ = (b ⊗ₜ[B] (1 : L)) * ((1 : Q) ⊗ₜ[B] a)
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [hMul, map_mul f, map_mul σ, map_mul c, map_mul g, f.commutes, σ.commutes, hScal]
    exact congrArg (algebraMap Q (P ⊗[k] J) b * ·) (h a)

/-- Evaluating a base-changed coaction on the original right tensor factor
uses the original coaction followed by the same scalar-extension map. -/
theorem coactionBaseChange_map_includeRight
    (ρ : L →ₐ[B] L ⊗[k] H) (f : Q ⊗[B] L →ₐ[Q] P) (j : H →ₐ[k] J) (a : L) :
    Algebra.TensorProduct.map (f.restrictScalars k) j
        (coactionBaseChange (A := Q) ρ ((1 : Q) ⊗ₜ[B] a)) =
      Algebra.TensorProduct.map
        ((f.restrictScalars k).comp
          ((Algebra.TensorProduct.includeRight : L →ₐ[B] Q ⊗[B] L).restrictScalars k)) j (ρ a) := by
  let F := fiberMixedAssoc (k := k) (B := B) (A := Q) (R := L) (H := H)
  let c := (f.restrictScalars k).comp
    ((Algebra.TensorProduct.includeRight : L →ₐ[B] Q ⊗[B] L).restrictScalars k)
  change Algebra.TensorProduct.map (f.restrictScalars k) j (F.symm ((1 : Q) ⊗ₜ[B] ρ a)) =
    Algebra.TensorProduct.map c j (ρ a)
  generalize ρ a = z
  induction z using TensorProduct.induction_on with
  | zero => simp only [TensorProduct.tmul_zero, map_zero]
  | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
  | tmul x y => rfl

end BaseChange

section Native

universe u

variable {k S H J : Type u} [Field k] [CommRing S] [CommRing H] [CommRing J]
  [Algebra (LaurentPolynomial k) S] [Algebra k S] [IsScalarTower k (LaurentPolynomial k) S]
  [HopfAlgebra k H] [Algebra k J] {p q r : ℕ}

local notation "R" => LaurentPolynomial k
local notation "Q" => RamifiedLogBase k
local notation "P" => RamifiedRelativeStage k

attribute [local instance] Algebra.TensorProduct.rightAlgebra
  Algebra.TensorProduct.right_isScalarTower ramifiedRelativeGroundRightTower

private abbrev nativeCoactionTensorRing (n : ℕ) {C : Type*} [CommRing C] [Algebra k C] :
    CommRing (P n S ⊗[k] C) :=
  Algebra.TensorProduct.instCommRing («R» := k) (A := P n S) (B := C)

attribute [local instance 4000] nativeCoactionTensorRing

private abbrev nativeCoactionGroundSMul (n : ℕ) : SMul k (P n S) :=
  (inferInstance : Algebra k (P n S)).toSMul

private abbrev nativeCoactionBaseSMul (n : ℕ) : SMul (Q n) (P n S) :=
  (inferInstance : Algebra (Q n) (P n S)).toSMul

attribute [local instance 4500] nativeCoactionGroundSMul nativeCoactionBaseSMul

private abbrev nativeCoactionScalarCommutes (n : ℕ) : SMulCommClass k (Q n) (P n S) :=
  ⟨fun a b x => by
    simp only [Algebra.smul_def]
    ac_rfl⟩

attribute [local instance 4500] nativeCoactionScalarCommutes

private abbrev nativeCoactionTensorBase (n : ℕ) {C : Type*} [CommRing C] [Algebra k C] :
    Algebra (Q n) (P n S ⊗[k] C) :=
  Algebra.TensorProduct.leftAlgebra («R» := k) («S» := Q n) (A := P n S) (B := C)

attribute [local instance 4000] nativeCoactionTensorBase

/-- The native group coordinates on the old stage after degree refinement. -/
def ramifiedRelativeNativeCoaction (hpq : p ∣ q)
    (X : AffineHopfTorsor k (Q p) (P p S) H) : P q S →ₐ[Q q] P q S ⊗[k] H := by
  letI := ramifiedRefinementAlgebra k hpq
  letI := ramifiedRefinementGroundTower k hpq
  let e := ramifiedRelativeBaseChangeEquiv k hpq (S := S)
  exact (Algebra.TensorProduct.map e.toAlgHom (AlgHom.id k H)).comp
    ((X.baseChange (A := Q q)).coaction.comp e.symm.toAlgHom)

set_option maxHeartbeats 850000 in
/-- The refined coaction has the same native group coordinates on the original stage. -/
theorem ramifiedRelativeNativeCoaction_native (hpq : p ∣ q)
    (X : AffineHopfTorsor k (Q p) (P p S) H) (a : P p S) :
    let i := (ramifiedRelativeStageRefinement k hpq (AlgHom.id R S)).restrictScalars k
    ramifiedRelativeNativeCoaction hpq X (i a) =
      Algebra.TensorProduct.map i (AlgHom.id k H) (X.coaction a) := by
  intro i
  letI := ramifiedRefinementAlgebra k hpq
  letI := ramifiedRefinementGroundTower k hpq
  let e := ramifiedRelativeBaseChangeEquiv k hpq (S := S)
  exact affineCoaction_transport_baseChange X e (ramifiedRelativeNativeCoaction hpq X)
    (AlgHom.id k H) i (fun x => ramifiedRelativeBaseChangeEquiv_includeRight k hpq (S := S) x)
    (fun z => by
      change (Algebra.TensorProduct.map e.toAlgHom (AlgHom.id k H))
        ((X.baseChange (A := Q q)).coaction (e.symm (e z))) = _
      rw [e.symm_apply_apply]
      generalize (X.baseChange (A := Q q)).coaction z = w
      induction w using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul x y => rfl) a

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 85000 in
/-- The native group coaction and a chosen refined coaction agree after
the second ramification once they agree on the original stage. -/
theorem ramifiedRelativeNativeCoaction_baseChange (hp : 0 < p) (hpq : p ∣ q) (hqr : q ∣ r)
    (X : AffineHopfTorsor k (Q p) (P p S) H)
    (σ : P r S →ₐ[Q r] P r S ⊗[k] J) (j : H →ₐ[k] J)
    (hNative : ∀ a : P p S,
      let i := (ramifiedRelativeStageRefinement k (dvd_trans hpq hqr) (AlgHom.id R S)).restrictScalars k
      σ (i a) = Algebra.TensorProduct.map i j (X.coaction a)) :
    letI := ramifiedRefinementAlgebra k hqr
    letI := ramifiedRefinementGroundTower k hqr
    let e := ramifiedRelativeBaseChangeEquiv k hqr (S := S)
    ∀ z, σ (e z) = Algebra.TensorProduct.map (e.toAlgHom.restrictScalars k) j
      (coactionBaseChange (A := Q r) (ramifiedRelativeNativeCoaction hpq X) z) := by
  letI := ramifiedRefinementAlgebra k hqr
  letI := ramifiedRefinementGroundTower k hqr
  intro e
  let i := (ramifiedRelativeStageRefinement k hqr (AlgHom.id R S)).restrictScalars k
  let α := ramifiedRelativeNativeCoaction hpq X
  let j₀ := (ramifiedRelativeStageRefinement k hpq (AlgHom.id R S)).restrictScalars k
  let j₁ := (ramifiedRelativeStageRefinement k (dvd_trans hpq hqr) (AlgHom.id R S)).restrictScalars k
  have hComp (a : P p S) : i (j₀ a) = j₁ a :=
    DFunLike.congr_fun (ramifiedRelativeStageRefinement_comp k hp hpq hqr) a
  let F := Algebra.TensorProduct.map i j
  have hO (a : P p S) : σ (i (j₀ a)) = F (α (j₀ a)) := by
    have hG := ramifiedRelativeNativeCoaction_native hpq X a
    change α (j₀ a) = Algebra.TensorProduct.map j₀ (AlgHom.id k H) (X.coaction a) at hG
    rw [hComp, hG]
    have hMap : F.comp
        (Algebra.TensorProduct.map j₀ (AlgHom.id k H)) = Algebra.TensorProduct.map j₁ j := by
      change (Algebra.TensorProduct.map i j).comp _ = _
      rw [← Algebra.TensorProduct.map_comp, AlgHom.comp_id, show i.comp j₀ = j₁ from AlgHom.ext hComp]
    exact (hNative a).trans (DFunLike.congr_fun hMap (X.coaction a)).symm
  have hScalar (b : Q q) : i (algebraMap (Q q) (P q S) b) =
      algebraMap (Q r) (P r S) (ramifiedLogBaseRefinement k hqr b) := by
    change (Algebra.TensorProduct.map (AlgHom.id R S) (ramifiedLogBaseRefinement k hqr))
      ((1 : S) ⊗ₜ[R] b) = (1 : S) ⊗ₜ[R] ramifiedLogBaseRefinement k hqr b
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  have hQ (b : Q q) : σ (i (algebraMap (Q q) (P q S) b)) =
      F (α (algebraMap (Q q) (P q S) b)) := by
    rw [hScalar, σ.commutes, α.commutes]
    change algebraMap (Q r) (P r S) (ramifiedLogBaseRefinement k hqr b) ⊗ₜ[k] (1 : J) =
      (Algebra.TensorProduct.map i j) (algebraMap (Q q) (P q S) b ⊗ₜ[k] (1 : H))
    rw [Algebra.TensorProduct.map_tmul, map_one, hScalar]
  have hf (a : P q S) : σ (i a) = F (α a) := by
    induction a using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul s b =>
      have hLeft : σ (i (s ⊗ₜ[R] (1 : Q q))) = F (α (s ⊗ₜ[R] (1 : Q q))) := by
        have h := hO (s ⊗ₜ[R] (1 : Q p))
        simpa only [j₀, ramifiedRelativeStageRefinement, AlgHom.restrictScalars_apply,
          Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one] using h
      have hMul : s ⊗ₜ[R] b = (s ⊗ₜ[R] (1 : Q q)) * algebraMap (Q q) (P q S) b := by
        change _ = (s ⊗ₜ[R] (1 : Q q)) * ((1 : S) ⊗ₜ[R] b)
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [hMul, map_mul i, map_mul σ, map_mul α, map_mul F, hLeft, hQ]
  apply coactionBaseChange_equivariant_of_includeRight α σ e.toAlgHom j
  intro a
  rw [coactionBaseChange_map_includeRight]
  have hI : (e.toAlgHom.restrictScalars k).comp
      ((Algebra.TensorProduct.includeRight : P q S →ₐ[Q q] Q r ⊗[Q q] P q S).restrictScalars k) = i :=
    AlgHom.ext (fun x => ramifiedRelativeBaseChangeEquiv_includeRight k hqr (S := S) x)
  rw [hI]
  exact (congrArg σ (DFunLike.congr_fun hI a)).trans (hf a)

end Native

end

end EValuesFactorization
