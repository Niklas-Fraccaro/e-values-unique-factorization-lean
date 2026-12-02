import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Nakayama

/-! A quantitative generation bound for a derivative-stable lattice
whose residue space is finite-dimensional. -/

namespace EValuesFactorization

/-- The supremum norm on a finite power of an ultrametric group is ultrametric. -/
theorem isUltrametricDist_finite_pi {ι A : Type*} [Fintype ι] [SeminormedAddCommGroup A]
    [IsUltrametricDist A] : IsUltrametricDist (ι → A) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => by
    apply (pi_norm_le_iff_of_nonneg ((norm_nonneg x).trans (le_max_left _ _))).mpr
    intro i
    exact (IsUltrametricDist.norm_add_le_max (x i) (y i)).trans
      (max_le_max (norm_le_pi_norm x i) (norm_le_pi_norm y i))

section Iterates

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- Adjoin all derivatives to a submodule and take their linear span. -/
def derivativeSpanStep (D : M → M) (S : Submodule R M) : Submodule R M :=
  S ⊔ Submodule.span R (D '' (S : Set M))

/-- The sequence obtained by repeatedly adjoining derivatives. -/
def iteratedDerivativeSpan (D : M → M) (S : Submodule R M) : ℕ → Submodule R M
  | 0 => S
  | n + 1 => derivativeSpanStep D (iteratedDerivativeSpan D S n)

theorem iteratedDerivativeSpan_mono (D : M → M) (S : Submodule R M) :
    Monotone (iteratedDerivativeSpan D S) :=
  monotone_nat_of_le_succ (fun _ => le_sup_left)

/-- The derivative-stable span of a starting lattice. -/
def derivativeStableSpan (D : M → M) (S : Submodule R M) : Submodule R M :=
  ⨆ n, iteratedDerivativeSpan D S n

theorem mem_derivativeStableSpan_iff (D : M → M) (S : Submodule R M) (x : M) :
    x ∈ derivativeStableSpan D S ↔ ∃ n, x ∈ iteratedDerivativeSpan D S n := by
  have hDirected : Directed (· ≤ ·) (iteratedDerivativeSpan D S) := by
    intro i j
    exact ⟨max i j, iteratedDerivativeSpan_mono D S (le_max_left _ _),
      iteratedDerivativeSpan_mono D S (le_max_right _ _)⟩
  exact Submodule.mem_iSup_of_directed _ hDirected

theorem le_derivativeStableSpan (D : M → M) (S : Submodule R M) : S ≤ derivativeStableSpan D S :=
  le_iSup (iteratedDerivativeSpan D S) 0

theorem derivativeStableSpan_apply_mem (D : M → M) (S : Submodule R M) {x : M}
    (hx : x ∈ derivativeStableSpan D S) :
    D x ∈ derivativeStableSpan D S := by
  obtain ⟨n, hn⟩ := (mem_derivativeStableSpan_iff D S x).mp hx
  refine (mem_derivativeStableSpan_iff D S (D x)).mpr ⟨n + 1, ?_⟩
  have hLe : Submodule.span R (D '' (iteratedDerivativeSpan D S n : Set M)) ≤
      iteratedDerivativeSpan D S (n + 1) := le_sup_right
  exact hLe (Submodule.subset_span ⟨x, hn, rfl⟩)

/-- Every derivative-stable submodule containing the starting lattice
contains the full stable span. -/
theorem derivativeStableSpan_le (D : M → M) (S T : Submodule R M)
    (hS : S ≤ T) (hT : ∀ x ∈ T, D x ∈ T) : derivativeStableSpan D S ≤ T := by
  apply iSup_le
  intro n
  induction n with
  | zero => exact hS
  | succ n ih =>
    apply sup_le ih
    apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, rfl⟩
    exact hT x (ih hx)

private theorem derivativeSpanStep_mono (D : M → M) : Monotone
    (derivativeSpanStep (R := R) D) := by
  intro S T h
  exact sup_le_sup h (Submodule.span_mono (Set.image_mono h))

private theorem iteratedDerivativeSpan_eq_top_of_eq_succ (D : M → M) (S : Submodule R M)
    (hExhaustive : ∀ x : M, ∃ m, x ∈ iteratedDerivativeSpan D S m) {n : ℕ}
    (hEq : iteratedDerivativeSpan D S n = iteratedDerivativeSpan D S (n + 1)) :
    iteratedDerivativeSpan D S n = ⊤ := by
  have hLe (m : ℕ) : iteratedDerivativeSpan D S m ≤ iteratedDerivativeSpan D S n := by
    induction m with
    | zero => exact iteratedDerivativeSpan_mono D S (Nat.zero_le _)
    | succ m ih =>
      rw [hEq]
      exact derivativeSpanStep_mono D ih
  apply top_unique
  intro x _
  obtain ⟨m, hm⟩ := hExhaustive x
  exact hLe m hm

/-- An exhaustive iterated span over a field reaches the full space in at
most dimension minus one steps, starting from a nonzero subspace. -/
theorem iteratedDerivativeSpan_eq_top_at_finrank_sub_one {F V : Type*}
    [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (D : V → V) (S : Submodule F V) (hS : S ≠ ⊥)
    (hExhaustive : ∀ x : V, ∃ m, x ∈ iteratedDerivativeSpan D S m) :
    iteratedDerivativeSpan D S (Module.finrank F V - 1) = ⊤ := by
  classical
  let r := Module.finrank F V
  have hDimStart : 0 < Module.finrank F S := by
    haveI : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr hS
    exact Module.finrank_pos
  have hDimPos : 0 < r := hDimStart.trans_le (Submodule.finrank_le S)
  apply Classical.byContradiction
  intro hn
  have hGrowth (m : ℕ) (hm : m ≤ r - 1) :
      m + 1 ≤ Module.finrank F (iteratedDerivativeSpan D S m) := by
    induction m with
    | zero => exact hDimStart
    | succ m ih =>
      have hm' : m ≤ r - 1 := (Nat.le_succ m).trans hm
      have hNTop : iteratedDerivativeSpan D S m ≠ ⊤ := by
        intro he
        have hle := iteratedDerivativeSpan_mono D S hm'
        rw [he] at hle
        exact hn (top_unique hle)
      have hlt : iteratedDerivativeSpan D S m < iteratedDerivativeSpan D S (m + 1) :=
        lt_of_le_of_ne le_sup_left
          (fun he => hNTop (iteratedDerivativeSpan_eq_top_of_eq_succ D S hExhaustive he))
      exact (ih hm').trans_lt (Submodule.finrank_lt_finrank_of_lt hlt)
  have hLow := hGrowth (r - 1) le_rfl
  have hHigh := Submodule.finrank_lt hn
  change Module.finrank F (iteratedDerivativeSpan D S (r - 1)) < r at hHigh
  omega

end Iterates

section Reduction

variable {R M F V : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [CommRing F] [AddCommGroup V] [Module F V] {σ : R →+* F} [RingHomSurjective σ]

/-- Reduction of a derivative span agrees with taking the span of the
descended derivatives. -/
theorem map_iteratedDerivativeSpan (q : M →ₛₗ[σ] V) (D : M → M) (Dbar : V → V)
    (hD : ∀ x, q (D x) = Dbar (q x)) (S : Submodule R M) (n : ℕ) :
    (iteratedDerivativeSpan D S n).map q = iteratedDerivativeSpan Dbar (S.map q) n := by
  have hImage (T : Submodule R M) : q '' (D '' (T : Set M)) = Dbar '' (T.map q : Set V) := by
    ext y
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨q x, ⟨x, hx, rfl⟩, (hD x).symm⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨D x, ⟨x, hx, rfl⟩, hD x⟩
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [iteratedDerivativeSpan, derivativeSpanStep, Submodule.map_sup, Submodule.map_span,
      hImage, ih]

end Reduction

section Nakayama

variable {R M F V : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [Field F] [AddCommGroup V] [Module F V] {σ : R →+* F} [RingHomSurjective σ]

/-- If the full stable lattice is finite over a local coefficient ring,
its derivative spans already fill it in residue dimension minus one steps.
The map `q` can be the quotient by the uniformizer. -/
theorem iteratedDerivativeSpan_eq_top_of_residue
    [Module.Finite R M] [FiniteDimensional F V]
    (q : M →ₛₗ[σ] V) (hq : Function.Surjective q)
    (I : Ideal R) (hJac : I ≤ Ideal.jacobson ⊥) (hKer : LinearMap.ker q ≤ I • ⊤)
    (D : M → M) (Dbar : V → V) (hD : ∀ x, q (D x) = Dbar (q x))
    (S : Submodule R M) (hS : S.map q ≠ ⊥)
    (hExhaustive : ∀ x : M, ∃ m, x ∈ iteratedDerivativeSpan D S m) :
    iteratedDerivativeSpan D S (Module.finrank F V - 1) = ⊤ := by
  let n := Module.finrank F V - 1
  let T := iteratedDerivativeSpan D S n
  have hExhaustiveBar (y : V) : ∃ m, y ∈ iteratedDerivativeSpan Dbar (S.map q) m := by
    obtain ⟨x, rfl⟩ := hq y
    obtain ⟨m, hm⟩ := hExhaustive x
    refine ⟨m, ?_⟩
    rw [← map_iteratedDerivativeSpan q D Dbar hD S m]
    exact ⟨x, hm, rfl⟩
  have hTopBar : T.map q = ⊤ := by
    change (iteratedDerivativeSpan D S n).map q = ⊤
    rw [map_iteratedDerivativeSpan q D Dbar hD]
    exact iteratedDerivativeSpan_eq_top_at_finrank_sub_one Dbar _ hS hExhaustiveBar
  have hNak : (⊤ : Submodule R M) ≤ T ⊔ I • ⊤ := by
    intro x _
    have hx : x ∈ (T.map q).comap q := by
      change q x ∈ T.map q
      rw [hTopBar]
      exact Submodule.mem_top
    rw [Submodule.comap_map_eq] at hx
    exact (sup_le_sup_left hKer T) hx
  exact le_antisymm le_top
    (Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top hJac hNak)

end Nakayama

section Bounds

variable {R M : Type*} [Ring R] [SeminormedAddCommGroup M] [IsUltrametricDist M] [Module R M]

private def normBallSubmodule (hSmul : ∀ (a : R) (x : M), ‖a • x‖ ≤ ‖x‖)
    (B : ℝ) (hB : 0 ≤ B) : Submodule R M where
  carrier := {x | ‖x‖ ≤ B}
  zero_mem' := by simpa only [Set.mem_setOf_eq, norm_zero] using hB
  add_mem' ha hb := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
  smul_mem' a _ hx := (hSmul a _).trans hx

/-- A compatible map into a contractive derivative model bounds the
image of the entire derivative-stable span by the initial bound. -/
theorem norm_map_le_of_mem_derivativeStableSpan {N : Type*}
    [AddCommGroup N] [Module R N]
    (Q : N →ₗ[R] M) (D : N → N) (D' : M → M) (S : Submodule R N)
    (hSmul : ∀ (a : R) (x : M), ‖a • x‖ ≤ ‖x‖)
    {B : ℝ} (hB : 0 ≤ B) (hS : ∀ x ∈ S, ‖Q x‖ ≤ B)
    (hComp : ∀ x, Q (D x) = D' (Q x)) (hD : ∀ x, ‖D' x‖ ≤ ‖x‖)
    {x : N} (hx : x ∈ derivativeStableSpan D S) : ‖Q x‖ ≤ B := by
  let T := (normBallSubmodule hSmul B hB).comap Q
  have hSub : S ≤ T := hS
  have hStable (y : N) (hy : y ∈ T) : D y ∈ T := by
    change ‖Q (D y)‖ ≤ B
    rw [hComp]
    exact (hD _).trans hy
  exact derivativeStableSpan_le D S T hSub hStable hx

/-- The span reached in `n` steps costs at most the initial bound times
the bound for the derivative to the power `n`. -/
theorem norm_le_mul_pow_of_mem_iteratedDerivativeSpan
    (hSmul : ∀ (a : R) (x : M), ‖a • x‖ ≤ ‖x‖)
    (D : M → M) (S : Submodule R M) {B C : ℝ} (hB : 0 ≤ B) (hC : 1 ≤ C)
    (hS : ∀ x ∈ S, ‖x‖ ≤ B) (hD : ∀ x, ‖D x‖ ≤ C * ‖x‖)
    (n : ℕ) {x : M} (hx : x ∈ iteratedDerivativeSpan D S n) :
    ‖x‖ ≤ B * C ^ n := by
  have hNonneg (m : ℕ) : 0 ≤ B * C ^ m := mul_nonneg hB (pow_nonneg (zero_le_one.trans hC) _)
  have hLe (m : ℕ) : iteratedDerivativeSpan D S m ≤ normBallSubmodule hSmul _ (hNonneg m) := by
    induction m with
    | zero => intro y hy; simpa only [pow_zero, mul_one] using hS y hy
    | succ m ih =>
      apply sup_le
      · intro y hy
        exact (ih hy).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hC (Nat.le_succ _)) hB)
      · apply Submodule.span_le.mpr
        rintro _ ⟨y, hy, rfl⟩
        change ‖D y‖ ≤ B * C ^ (m + 1)
        calc
          _ ≤ C * ‖y‖ := hD y
          _ ≤ C * (B * C ^ m) := mul_le_mul_of_nonneg_left (ih hy) (zero_le_one.trans hC)
          _ = _ := by rw [pow_succ]; ring
  exact hLe n hx

end Bounds

end EValuesFactorization
