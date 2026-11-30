import Mathlib.RingTheory.Presentation
import Mathlib.RingTheory.Flat.EquationalCriterion
import WideE.ComponentEtaleDescent
import WideE.FiniteDescent

/-! Finite presentations and finite étale algebras over increasing unions of subrings. -/

noncomputable section

open scoped TensorProduct
open MvPolynomial

namespace EValuesFactorization

universe u v

variable {R : Type u} [CommRing R]

private theorem exists_subring_stage_mem (B : ℕ → Subring R) (hB : Monotone B)
    (hUnion : (⨆ n, B n) = ⊤) (x : R) : ∃ n, x ∈ B n := by
  apply (Subring.mem_iSup_of_directed hB.directed_le).mp
  rw [hUnion]
  exact Subring.mem_top x

private theorem exists_stage_containing_finset (B : ℕ → Subring R) (hB : Monotone B)
    (hUnion : (⨆ n, B n) = ⊤) (b : ℕ) (s : Finset R) :
    ∃ n ≥ b, ∀ x ∈ s, x ∈ B n := by
  classical
  choose stage hStage using exists_subring_stage_mem B hB hUnion
  exact ⟨max b (s.sup stage), le_max_left _ _, fun x hx =>
    hB ((Finset.le_sup hx).trans (le_max_right _ _)) (hStage x)⟩

/-- A finite family of multivariate polynomials has all coefficients in one
subring in an increasing exhaustion. The lifts use that same subring. -/
theorem exists_stage_for_mvPolynomial_family {σ ι : Type*} [Fintype ι]
    (B : ℕ → Subring R) (hB : Monotone B) (hUnion : (⨆ n, B n) = ⊤)
    (f : ι → MvPolynomial σ R) :
    ∃ (n : ℕ) (g : ι → MvPolynomial σ (B n)),
      ∀ i, MvPolynomial.map (B n).subtype (g i) = f i := by
  classical
  let c := Finset.univ.biUnion (fun i => (f i).coeffs)
  obtain ⟨n, _, hStage⟩ := exists_stage_containing_finset B hB hUnion 0 c
  have hc (i : ι) (d : σ →₀ ℕ) (hd : d ∈ (f i).support) : (f i).coeff d ∈ B n := by
    have hcoeff : (f i).coeff d ∈ c :=
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, MvPolynomial.mem_coeffs_iff.mpr ⟨d, hd, rfl⟩⟩
    exact hStage _ hcoeff
  let g (i : ι) : MvPolynomial σ (B n) :=
    ∑ d ∈ (f i).support.attach, monomial d.val ⟨(f i).coeff d.val, hc i d.val d.property⟩
  refine ⟨n, g, ?_⟩
  intro i
  calc
    MvPolynomial.map (B n).subtype (g i) =
        ∑ d ∈ (f i).support.attach, monomial d.val ((f i).coeff d.val) := by
      simp only [g, map_sum, MvPolynomial.map_monomial, Subring.coe_subtype]
    _ = ∑ d ∈ (f i).support, monomial d ((f i).coeff d) :=
      Finset.sum_attach _ (fun d => monomial d ((f i).coeff d))
    _ = f i := MvPolynomial.support_sum_monomial_coeff (f i)

/-- The quotient of a multivariate polynomial algebra by a specified family of relations. -/
abbrev algebraOfPolynomialRelations {σ ι : Type*} (r : ι → MvPolynomial σ R) :=
  MvPolynomial σ R ⧸ Ideal.span (Set.range r)

private def presentationOfPolynomialRelations {σ ι : Type*} (r : ι → MvPolynomial σ R) :
    Algebra.Presentation R (algebraOfPolynomialRelations r) := by
  let I := Ideal.span (Set.range r)
  let f := Ideal.Quotient.mkₐ R I
  have hf : MvPolynomial.aeval (fun x => f (MvPolynomial.X x)) = f := by
    apply MvPolynomial.algHom_ext
    intro x
    exact MvPolynomial.aeval_X _ _
  let G := Algebra.Generators.ofSurjective (R := R) (fun x : σ => f (MvPolynomial.X x)) (by
    rw [hf]
    exact Ideal.Quotient.mk_surjective)
  refine { toGenerators := G, rels := ι, relation := r, span_range_relation_eq_ker := ?_ }
  change I = G.ker
  rw [G.ker_eq_ker_aeval_val]
  change I = RingHom.ker (MvPolynomial.aeval (fun x => f (MvPolynomial.X x)))
  rw [hf]
  exact (Ideal.mk_ker).symm

/-- Extending scalars on a polynomial presentation extends each relation's coefficients. -/
def algebraOfPolynomialRelations_baseChange {D : Type*} [CommRing D] [Algebra R D]
    {σ ι : Type*} (r : ι → MvPolynomial σ R) :
    algebraOfPolynomialRelations (fun i => MvPolynomial.map (algebraMap R D) (r i))
      ≃ₐ[D] D ⊗[R] algebraOfPolynomialRelations r := by
  let P := (presentationOfPolynomialRelations r).baseChange D
  let I : Ideal (MvPolynomial σ D) := P.ker
  have h : Ideal.span (Set.range fun i => MvPolynomial.map (algebraMap R D) (r i)) = I :=
    P.span_range_relation_eq_ker
  exact (Ideal.quotientEquivAlgOfEq D h).trans (P.quotientEquiv.restrictScalars D)

/-- A finitely presented algebra over the union is the scalar extension
of a quotient by finitely many relations over one of the subrings. -/
theorem exists_finitePresentation_algebra_stage
    (B : ℕ → Subring R) (hB : Monotone B) (hUnion : (⨆ n, B n) = ⊤)
    (A : Type v) [CommRing A] [Algebra R A] [Algebra.FinitePresentation R A] :
    ∃ (n d m : ℕ) (r : Fin m → MvPolynomial (Fin d) (B n)),
      Nonempty ((R ⊗[B n] algebraOfPolynomialRelations r) ≃ₐ[R] A) := by
  obtain ⟨d, f, hSurj, hFG⟩ := Algebra.FinitePresentation.out (R := R) (A := A)
  obtain ⟨m, rel, hRel⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hFG
  obtain ⟨n, r, hMap⟩ := exists_stage_for_mvPolynomial_family B hB hUnion rel
  have hEq : (fun i => MvPolynomial.map (algebraMap (B n) R) (r i)) = rel := funext hMap
  have e : algebraOfPolynomialRelations rel ≃ₐ[R] R ⊗[B n] algebraOfPolynomialRelations r :=
    hEq ▸ algebraOfPolynomialRelations_baseChange (D := R) r
  let eKan : algebraOfPolynomialRelations rel ≃ₐ[R] A :=
    (Ideal.quotientEquivAlgOfEq R hRel).trans (Ideal.quotientKerAlgEquivOfSurjective hSurj)
  exact ⟨n, d, m, r, ⟨e.symm.trans eKan⟩⟩

/-- A finite étale algebra descends to a finite étale algebra on an increasing
stage when the maps from the stages to the union are faithfully flat. -/
theorem exists_finiteEtale_algebra_stage
    (B : ℕ → Subring R) (hB : Monotone B) (hUnion : (⨆ n, B n) = ⊤)
    (hFlat : ∀ n, Module.FaithfullyFlat (B n) R)
    (A : Type u) [CommRing A] [Algebra R A] [Module.Finite R A] [Algebra.Etale R A] :
    ∃ (n d m : ℕ) (r : Fin m → MvPolynomial (Fin d) (B n)),
      Module.Finite (B n) (algebraOfPolynomialRelations r) ∧
      Algebra.Etale (B n) (algebraOfPolynomialRelations r) ∧
      Nonempty ((R ⊗[B n] algebraOfPolynomialRelations r) ≃ₐ[R] A) := by
  obtain ⟨n, d, m, r, ⟨e⟩⟩ := exists_finitePresentation_algebra_stage B hB hUnion A
  let C := algebraOfPolynomialRelations r
  letI : Module.FaithfullyFlat (B n) R := hFlat n
  letI : Module.Finite R (R ⊗[B n] C) :=
    Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
  letI : Algebra.FormallyEtale R (R ⊗[B n] C) := Algebra.FormallyEtale.of_equiv e.symm
  letI : Algebra.FinitePresentation (B n) C :=
    Algebra.FinitePresentation.quotient (Submodule.fg_span (Set.finite_range r))
  have hForm := WideE.formallyEtale_of_faithfullyFlat_tensor (R := B n) (A := C) R
  exact ⟨n, d, m, r, WideE.finite_of_faithfullyFlat_tensor (R := B n) (S := R) (M := C),
    ⟨hForm, inferInstance⟩, ⟨e⟩⟩

section StageTransition

variable (B : ℕ → Subring R) (hB : Monotone B) (hUnion : (⨆ n, B n) = ⊤)

include hUnion

private theorem ideal_mem_descends_stage (n : ℕ) (I : Ideal (B n)) {a : R}
    (ha : a ∈ I.map (B n).subtype) :
    ∃ (m : ℕ) (hnm : n ≤ m) (x : B m),
      x ∈ I.map (Subring.inclusion (hB hnm)) ∧ (x : R) = a := by
  have push {m j : ℕ} (hnm : n ≤ m) (hmj : m ≤ j) {x : B m}
      (hx : x ∈ I.map (Subring.inclusion (hB hnm))) :
      Subring.inclusion (hB hmj) x ∈ I.map (Subring.inclusion (hB (hnm.trans hmj))) := by
    have hcomp : (Subring.inclusion (hB hmj)).comp (Subring.inclusion (hB hnm)) =
        Subring.inclusion (hB (hnm.trans hmj)) := RingHom.ext fun _ => rfl
    rw [← hcomp, ← Ideal.map_map]
    exact Ideal.mem_map_of_mem _ hx
  change a ∈ Submodule.span R ((B n).subtype '' (I : Set (B n))) at ha
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨n, le_rfl, y, Ideal.mem_map_of_mem _ hy, rfl⟩
  | zero => exact ⟨n, le_rfl, 0, Ideal.zero_mem _, rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨m, hnm, a, ha, rfl⟩ := hx
    obtain ⟨j, hnj, b, hb, rfl⟩ := hy
    refine ⟨max m j, hnm.trans (le_max_left _ _),
      Subring.inclusion (hB (le_max_left m j)) a + Subring.inclusion (hB (le_max_right m j)) b, ?_, rfl⟩
    exact Ideal.add_mem _ (push hnm (le_max_left _ _) ha) (push hnj (le_max_right _ _) hb)
  | smul r x _ hx =>
    obtain ⟨m, hnm, a, ha, rfl⟩ := hx
    obtain ⟨j, hr⟩ := exists_subring_stage_mem B hB hUnion r
    let b : B j := ⟨r, hr⟩
    refine ⟨max m j, hnm.trans (le_max_left _ _),
      Subring.inclusion (hB (le_max_right m j)) b * Subring.inclusion (hB (le_max_left m j)) a, ?_, rfl⟩
    exact Ideal.mul_mem_left _ _ (push hnm (le_max_left _ _) ha)

omit hUnion in
private theorem isTrivialRelation_of_injective_linearMap
    {K M N : Type*} [CommRing K] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] [Module.Flat K M]
    (f : M →ₗ[K] N) (hf : Function.Injective f)
    {l : ℕ} (a : Fin l → K) (y : Fin l → M) (x : Fin l → N)
    (hxy : ∀ i, f (y i) = x i) (hx : ∑ i, a i • x i = 0) :
    Module.IsTrivialRelation a x := by
  have hRel : ∑ i, a i • y i = 0 := by
    apply hf
    simpa only [map_sum, map_smul, hxy, map_zero] using hx
  obtain ⟨q, c, z, hy, hzero⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hRel
  refine ⟨q, c, fun i => f (z i), ?_, hzero⟩
  intro i
  simpa only [map_sum, map_smul, hxy] using congrArg f (hy i)

/-- Flatness holds over a fixed stage if it holds on every subsequent stage. -/
theorem flat_of_subring_exhaustion (n : ℕ)
    (hFlat : ∀ (m : ℕ) (hnm : n ≤ m),
      letI := (Subring.inclusion (hB hnm)).toAlgebra
      Module.Flat (B n) (B m)) :
    Module.Flat (B n) R := by
  classical
  apply Module.Flat.of_forall_isTrivialRelation (R := B n) (M := R)
  intro l a x hx
  obtain ⟨m, hnm, hMem⟩ := exists_stage_containing_finset B hB hUnion n (Finset.univ.image x)
  letI := (Subring.inclusion (hB hnm)).toAlgebra
  letI : Module.Flat (B n) (B m) := hFlat m hnm
  let y (i : Fin l) : B m := ⟨x i, hMem _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)⟩
  let f : B m →ₗ[B n] R :=
    { toFun := (B m).subtype
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact isTrivialRelation_of_injective_linearMap f Subtype.val_injective a y x (fun _ => rfl) hx

/-- Faithful flatness holds over a fixed stage if it holds on every
subsequent stage. -/
theorem faithfullyFlat_of_subring_exhaustion (n : ℕ)
    (hFlat : ∀ (m : ℕ) (hnm : n ≤ m),
      letI := (Subring.inclusion (hB hnm)).toAlgebra
      Module.FaithfullyFlat (B n) (B m)) :
    Module.FaithfullyFlat (B n) R := by
  rw [Module.FaithfullyFlat.iff_flat_and_ideal_smul_eq_top]
  refine ⟨flat_of_subring_exhaustion B hB hUnion n (fun m h => (hFlat m h).toFlat), ?_⟩
  intro I hI
  rw [Ideal.smul_top_eq_map] at hI
  have hTop : I.map (B n).subtype = ⊤ :=
    (Submodule.restrictScalars_eq_top_iff _ _ _).mp hI
  obtain ⟨m, hnm, a, ha, haOne⟩ := ideal_mem_descends_stage B hB hUnion n I
    ((Ideal.eq_top_iff_one _).mp hTop)
  letI := (Subring.inclusion (hB hnm)).toAlgebra
  letI : Module.FaithfullyFlat (B n) (B m) := hFlat m hnm
  have ha' : a = 1 := Subtype.ext haOne
  have hm : I.map (algebraMap (B n) (B m)) = ⊤ := (Ideal.eq_top_iff_one _).mpr (ha' ▸ ha)
  have hComap := I.comap_map_eq_self_of_faithfullyFlat (B := B m)
  rw [hm, Ideal.comap_top] at hComap
  exact hComap.symm

end StageTransition

/-- Faithfully flat transitions suffice for finite étale descent to one stage. -/
theorem exists_finiteEtale_algebra_stage_of_transitions
    (B : ℕ → Subring R) (hB : Monotone B) (hUnion : (⨆ n, B n) = ⊤)
    (hFlat : ∀ (n m : ℕ) (hnm : n ≤ m),
      letI := (Subring.inclusion (hB hnm)).toAlgebra
      Module.FaithfullyFlat (B n) (B m))
    (A : Type u) [CommRing A] [Algebra R A] [Module.Finite R A] [Algebra.Etale R A] :
    ∃ (n d m : ℕ) (r : Fin m → MvPolynomial (Fin d) (B n)),
      Module.Finite (B n) (algebraOfPolynomialRelations r) ∧
      Algebra.Etale (B n) (algebraOfPolynomialRelations r) ∧
      Nonempty ((R ⊗[B n] algebraOfPolynomialRelations r) ≃ₐ[R] A) :=
  exists_finiteEtale_algebra_stage B hB hUnion
    (fun n => faithfullyFlat_of_subring_exhaustion B hB hUnion n (hFlat n)) A

/-- Algebra maps that agree after a faithfully flat scalar extension already agree. -/
theorem algebraHom_eq_of_faithfullyFlat_baseChange
    {B A C : Type*} [CommRing B] [CommRing A] [CommRing C]
    [Algebra B R] [Algebra B A] [Algebra B C] [Module.FaithfullyFlat B R]
    (f g : A →ₐ[B] C)
    (h : Algebra.TensorProduct.map (AlgHom.id R R) f =
      Algebra.TensorProduct.map (AlgHom.id R R) g) : f = g := by
  ext a
  apply Module.FaithfullyFlat.tensorProduct_mk_injective (A := B) (B := R) C
  have hPoint := AlgHom.congr_fun h ((1 : R) ⊗ₜ[B] a)
  simpa only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply] using hPoint

end EValuesFactorization
