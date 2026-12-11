import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Algebra.Ring.Subring.Basic

/-! Morphisms between scalar extensions descend through an increasing union. -/

noncomputable section

open scoped TensorProduct

namespace EValuesFactorization

/-- A map from a finite type algebra into a union of increasing subalgebras
factors through one of those subalgebras. -/
theorem exists_factor_of_finiteType_of_monotone
    {K A D : Type*} [CommRing K] [CommRing A] [CommRing D]
    [Algebra K A] [Algebra K D] [Algebra.FiniteType K A]
    {ι : Type*} [SemilatticeSup ι] [OrderBot ι]
    (S : ι → Subalgebra K D) (hS : Monotone S)
    (hUnion : ∀ x : D, ∃ i, x ∈ S i) (f : A →ₐ[K] D) :
    ∃ (i : ι) (g : A →ₐ[K] S i), (S i).val.comp g = f := by
  classical
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := K) (A := A)
  choose stage hStage using fun x : A => hUnion (f x)
  let n := s.sup stage
  have hAdjoin : Algebra.adjoin K (s : Set A) ≤ (S n).comap f := by
    apply Algebra.adjoin_le
    intro x hx
    exact hS (Finset.le_sup (f := stage) hx) (hStage x)
  rw [hs, top_le_iff] at hAdjoin
  refine ⟨n, f.codRestrict (S n) (fun x => ?_), rfl⟩
  change x ∈ (S n).comap f
  rw [hAdjoin]
  exact Algebra.mem_top

/-- A map from a finite type algebra into a countable increasing union factors
through one of its stages. -/
theorem exists_stage_factor_of_finiteType
    {K A D : Type*} [CommRing K] [CommRing A] [CommRing D]
    [Algebra K A] [Algebra K D] [Algebra.FiniteType K A]
    (S : ℕ → Subalgebra K D) (hS : Monotone S)
    (hUnion : ∀ x : D, ∃ n, x ∈ S n) (f : A →ₐ[K] D) :
    ∃ (n : ℕ) (g : A →ₐ[K] S n), (S n).val.comp g = f :=
  exists_factor_of_finiteType_of_monotone S hS hUnion f

section TensorStages

variable {R C : Type*} [CommRing R] [CommRing C]
variable {K : Subring R} [Algebra K C]

/-- The algebra inclusion induced by an inclusion of subrings over a common subring. -/
private def subringAlgInclusion {S T : Subring R} (hS : K ≤ S) (hT : K ≤ T) (h : S ≤ T) :
    letI := (Subring.inclusion hS).toAlgebra
    letI := (Subring.inclusion hT).toAlgebra
    S →ₐ[K] T := by
  letI := (Subring.inclusion hS).toAlgebra
  letI := (Subring.inclusion hT).toAlgebra
  exact { toRingHom := Subring.inclusion h, commutes' := fun _ => rfl }

/-- Scalar extension of a stage inclusion, viewed over the common base. -/
def subringTensorInclusion (S : Subring R) (hS : K ≤ S) :
    letI := (Subring.inclusion hS).toAlgebra
    (S ⊗[K] C) →ₐ[K] R ⊗[K] C := by
  letI := (Subring.inclusion hS).toAlgebra
  exact Algebra.TensorProduct.map
    { toRingHom := S.subtype, commutes' := fun _ => rfl } (AlgHom.id K C)

private theorem subringTensorInclusion_injective
    (S : Subring R) (hS : K ≤ S) [Module.FaithfullyFlat S R] :
    Function.Injective (subringTensorInclusion (C := C) S hS) := by
  letI := (Subring.inclusion hS).toAlgebra
  letI : IsScalarTower K S R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let e := Algebra.TensorProduct.cancelBaseChange K S S R C
  let f : (S ⊗[K] C) →ₐ[S] R ⊗[S] (S ⊗[K] C) := Algebra.TensorProduct.includeRight
  have hEq : (e.toAlgHom.comp f).restrictScalars K = subringTensorInclusion (C := C) S hS := by
    apply Algebra.TensorProduct.ext'
    intro s c
    change e ((1 : R) ⊗ₜ[S] (s ⊗ₜ[K] c)) = (s : R) ⊗ₜ[K] c
    rw [Algebra.TensorProduct.cancelBaseChange_tmul, Algebra.smul_def, mul_one]
    rfl
  rw [← hEq]
  exact e.injective.comp (Module.FaithfullyFlat.tensorProduct_mk_injective (A := S) (B := R) (S ⊗[K] C))

variable (B : ℕ → Subring R) (hK : ∀ n, K ≤ B n)

private def tensorStageRange (n : ℕ) : Subalgebra K (R ⊗[K] C) :=
  (subringTensorInclusion (C := C) (B n) (hK n)).range

private theorem tensorStageRange_monotone (hB : Monotone B) :
    Monotone (tensorStageRange (C := C) B hK) := by
  intro n m hnm
  letI := (Subring.inclusion (hK n)).toAlgebra
  letI := (Subring.inclusion (hK m)).toAlgebra
  let f : (B n ⊗[K] C) →ₐ[K] B m ⊗[K] C :=
    Algebra.TensorProduct.map (subringAlgInclusion (hK n) (hK m) (hB hnm)) (AlgHom.id K C)
  have hComp : (subringTensorInclusion (B m) (hK m)).comp f =
      subringTensorInclusion (B n) (hK n) := by
    apply Algebra.TensorProduct.ext'
    intro a c
    rfl
  rintro _ ⟨x, rfl⟩
  exact ⟨f x, AlgHom.congr_fun hComp x⟩

private theorem tensorStageRange_exhaustion (hB : Monotone B) (hUnion : (⨆ n, B n) = ⊤) :
    ∀ x, ∃ n, x ∈ tensorStageRange (C := C) B hK n := by
  have hMon := tensorStageRange_monotone (C := C) B hK hB
  intro x
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, (tensorStageRange B hK 0).zero_mem⟩
  | tmul a c =>
    have ha : a ∈ ⨆ n, B n := hUnion.symm ▸ Subring.mem_top a
    obtain ⟨n, hn⟩ := (Subring.mem_iSup_of_directed hB.directed_le).mp ha
    letI := (Subring.inclusion (hK n)).toAlgebra
    exact ⟨n, ⟨(⟨a, hn⟩ : B n) ⊗ₜ[K] c, rfl⟩⟩
  | add x y hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨m, hm⟩ := hy
    exact ⟨max n m, (tensorStageRange B hK _).add_mem
      (hMon (le_max_left _ _) hn) (hMon (le_max_right _ _) hm)⟩

/-- An algebra map from a finite type algebra into a scalar extension to the
union factors through one faithfully flat tensor stage. -/
theorem exists_subringTensorInclusion_factor
    {A : Type*} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    (hB : Monotone B) (hUnion : (⨆ n, B n) = ⊤) (hFlat : ∀ n, Module.FaithfullyFlat (B n) R)
    (f : A →ₐ[K] R ⊗[K] C) :
    ∃ n : ℕ, letI := (Subring.inclusion (hK n)).toAlgebra
      ∃ g : A →ₐ[K] B n ⊗[K] C, (subringTensorInclusion (B n) (hK n)).comp g = f := by
  obtain ⟨n, g, hg⟩ := exists_stage_factor_of_finiteType (tensorStageRange B hK)
    (tensorStageRange_monotone B hK hB) (tensorStageRange_exhaustion B hK hB hUnion) f
  letI := (Subring.inclusion (hK n)).toAlgebra
  letI := hFlat n
  let i := subringTensorInclusion (C := C) (B n) (hK n)
  let e := AlgEquiv.ofInjective i (subringTensorInclusion_injective (C := C) (B n) (hK n))
  refine ⟨n, e.symm.toAlgHom.comp g, ?_⟩
  ext a
  exact (congrArg Subtype.val (e.apply_symm_apply (g a))).trans (AlgHom.congr_fun hg a)

/-- A morphism between scalar extensions to the union is the extension of a
morphism between the corresponding scalar extensions at a single stage. -/
theorem exists_tensorStage_algebraHom
    {A : Type*} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    (hB : Monotone B) (hUnion : (⨆ n, B n) = ⊤) (hFlat : ∀ n, Module.FaithfullyFlat (B n) R)
    (f : (R ⊗[K] A) →ₐ[R] R ⊗[K] C) :
    ∃ n : ℕ, letI := (Subring.inclusion (hK n)).toAlgebra
      ∃ g : (B n ⊗[K] A) →ₐ[B n] B n ⊗[K] C,
        (subringTensorInclusion (B n) (hK n)).comp (g.restrictScalars K) =
          (f.restrictScalars K).comp (subringTensorInclusion (B n) (hK n)) := by
  obtain ⟨n, g₀, hg₀⟩ := exists_subringTensorInclusion_factor B hK hB hUnion hFlat
    ((f.restrictScalars K).comp Algebra.TensorProduct.includeRight)
  letI := (Subring.inclusion (hK n)).toAlgebra
  let g : (B n ⊗[K] A) →ₐ[B n] B n ⊗[K] C :=
    Algebra.TensorProduct.lift Algebra.TensorProduct.includeLeft g₀ (fun _ _ => Commute.all _ _)
  refine ⟨n, g, ?_⟩
  apply Algebra.TensorProduct.ext'
  intro b a
  let i := subringTensorInclusion (C := C) (B n) (hK n)
  change i (g (b ⊗ₜ[K] a)) = f ((b : R) ⊗ₜ[K] a)
  have hFactor : i (g₀ a) = f ((1 : R) ⊗ₜ[K] a) := AlgHom.congr_fun hg₀ a
  have hBase : f ((b : R) ⊗ₜ[K] (1 : A)) = (b : R) ⊗ₜ[K] (1 : C) := f.commutes (b : R)
  calc
    i (g (b ⊗ₜ[K] a)) = i ((b ⊗ₜ[K] (1 : C)) * g₀ a) := rfl
    _ = ((b : R) ⊗ₜ[K] (1 : C)) * f ((1 : R) ⊗ₜ[K] a) := by
      rw [map_mul, hFactor]
      rfl
    _ = f (((b : R) ⊗ₜ[K] (1 : A)) * ((1 : R) ⊗ₜ[K] a)) := by rw [map_mul, hBase]
    _ = f ((b : R) ⊗ₜ[K] a) := by rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

end TensorStages

/-- Scalar extension of algebras from any stage permits morphisms to descend
to one later stage, where the compatibility square holds over the original stage. -/
theorem exists_later_tensorStage_algebraHom
    {R A C : Type*} [CommRing R] [CommRing A] [CommRing C]
    (B : ℕ → Subring R) (hB : Monotone B) (hUnion : (⨆ j, B j) = ⊤)
    (hFlat : ∀ j, Module.FaithfullyFlat (B j) R) (n : ℕ)
    [Algebra (B n) A] [Algebra (B n) C] [Algebra.FiniteType (B n) A]
    (f : (R ⊗[B n] A) →ₐ[R] R ⊗[B n] C) :
    ∃ (m : ℕ) (hnm : n ≤ m), letI := (Subring.inclusion (hB hnm)).toAlgebra
      ∃ g : (B m ⊗[B n] A) →ₐ[B m] B m ⊗[B n] C,
        (subringTensorInclusion (B m) (hB hnm)).comp (g.restrictScalars (B n)) =
          (f.restrictScalars (B n)).comp (subringTensorInclusion (B m) (hB hnm)) := by
  let tail (j : ℕ) := B (n + j)
  have hTail : Monotone tail := fun _ _ hjk => hB (Nat.add_le_add_left hjk n)
  have hBase (j : ℕ) : B n ≤ tail j := hB (Nat.le_add_right n j)
  have hTailUnion : (⨆ j, tail j) = ⊤ := by
    apply top_unique
    intro x _
    apply (Subring.mem_iSup_of_directed hTail.directed_le).mpr
    have hx : x ∈ ⨆ j, B j := hUnion.symm ▸ Subring.mem_top x
    obtain ⟨j, hj⟩ := (Subring.mem_iSup_of_directed hB.directed_le).mp hx
    exact ⟨j, hB (Nat.le_add_left j n) hj⟩
  obtain ⟨j, g, hg⟩ := exists_tensorStage_algebraHom tail hBase hTail hTailUnion
    (fun j => hFlat (n + j)) f
  exact ⟨n + j, Nat.le_add_right n j, g, hg⟩

end EValuesFactorization
