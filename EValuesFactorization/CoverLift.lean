import Mathlib.Algebra.Group.TypeTags.Hom
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Exponent
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Topology.Separation.Connected

/-! The cyclic correction in Proposition 8, after a lift of the multiplier
to a Kummer cover has been chosen. -/

namespace EValuesFactorization

section SkewStep

variable {X Y G D : Type*} [Group G] [Group D]

/-- One lifted cyclic step on a trivialized torsor. The automorphism `θ`
is the inverse of the automorphism coming from the cyclic generator. -/
def coverStep (ρ : Equiv.Perm X) (θ : MulAut G) (σ : X → G) : Equiv.Perm (X × G) where
  toFun p := (ρ p.1, σ p.1 * θ p.2)
  invFun p := (ρ.symm p.1, θ.symm ((σ (ρ.symm p.1))⁻¹ * p.2))
  left_inv p := by simp
  right_inv p := by simp

@[simp]
theorem coverStep_apply (ρ : Equiv.Perm X) (θ : MulAut G) (σ : X → G) (p : X × G) :
    coverStep ρ θ σ p = (ρ p.1, σ p.1 * θ p.2) := rfl

/-- The left multiplier of the `n`-fold cyclic step. -/
def coverMultiplier (ρ : Equiv.Perm X) (θ : MulAut G) (σ : X → G) (n : ℕ) (x : X) : G :=
  ((coverStep ρ θ σ ^ n) (x, 1)).2

theorem coverStep_pow_apply (ρ : Equiv.Perm X) (θ : MulAut G) (σ : X → G) (n : ℕ)
    (p : X × G) :
    (coverStep ρ θ σ ^ n) p = ((ρ ^ n) p.1, coverMultiplier ρ θ σ n p.1 * (θ ^ n) p.2) := by
  induction n generalizing p with
  | zero => simp [coverMultiplier]
  | succ n ih =>
      have hm : coverMultiplier ρ θ σ (n + 1) p.1 =
          σ ((ρ ^ n) p.1) * θ (coverMultiplier ρ θ σ n p.1) := by
        simp only [coverMultiplier, pow_succ', Equiv.Perm.mul_apply, coverStep_apply]
        rw [ih (p.1, 1)]
      rw [pow_succ' (coverStep ρ θ σ), Equiv.Perm.mul_apply, ih, coverStep_apply,
        pow_succ' ρ, Equiv.Perm.mul_apply, pow_succ' θ, MulAut.mul_apply, hm]
      simp [mul_assoc]

/-- Changing the base cover and the group commutes with a cyclic step. -/
theorem coverStep_semiconj (π : G →* D) (f : X → Y)
    {ρ : Equiv.Perm X} {ρ' : Equiv.Perm Y} {θ : MulAut G} {θ' : MulAut D}
    {σ : X → G} {σ' : Y → D} (hρ : Function.Semiconj f ρ ρ')
    (hθ : Function.Semiconj π θ θ') (hσ : ∀ x, π (σ x) = σ' (f x)) :
    Function.Semiconj (Prod.map f π) (coverStep ρ θ σ) (coverStep ρ' θ' σ') := by
  intro p
  exact Prod.ext (hρ p.1) (by simp [coverStep_apply, hθ p.2, hσ p.1])

theorem coverStep_pow_semiconj {A B : Type*} {f : A → B}
    {a : Equiv.Perm A} {b : Equiv.Perm B} (h : Function.Semiconj f a b) (n : ℕ) :
    Function.Semiconj f ⇑(a ^ n) ⇑(b ^ n) := by
  simpa only [Equiv.Perm.coe_pow] using h.iterate_right n

theorem coverMultiplier_map (π : G →* D) (f : X → Y)
    {ρ : Equiv.Perm X} {ρ' : Equiv.Perm Y} {θ : MulAut G} {θ' : MulAut D}
    {σ : X → G} {σ' : Y → D} (hρ : Function.Semiconj f ρ ρ')
    (hθ : Function.Semiconj π θ θ') (hσ : ∀ x, π (σ x) = σ' (f x)) (n : ℕ) (x : X) :
    π (coverMultiplier ρ θ σ n x) = coverMultiplier ρ' θ' σ' n (f x) := by
  simpa [coverMultiplier] using
    congrArg Prod.snd (coverStep_pow_semiconj (coverStep_semiconj π f hρ hθ hσ) n (x, 1))

end SkewStep

section Connected

variable {X Y G D : Type*} [Group G] [Group D] [TopologicalSpace X] [ConnectedSpace X]
  [TopologicalSpace G]

/-- Over a connected cover the residual multiplier of a block of cyclic
steps is a single element of the discrete kernel. -/
theorem exists_const_coverMultiplier (π : G →* D) [DiscreteTopology π.ker] (f : X → Y)
    {ρ : Equiv.Perm X} {ρ' : Equiv.Perm Y} {θ : MulAut G} {θ' : MulAut D}
    {σ : X → G} {σ' : Y → D} (hρ : Function.Semiconj f ρ ρ')
    (hθ : Function.Semiconj π θ θ') (hσ : ∀ x, π (σ x) = σ' (f x))
    {m : ℕ} (hperiod : coverStep ρ' θ' σ' ^ m = 1)
    (hcont : Continuous (coverMultiplier ρ θ σ m)) :
    ∃ z : π.ker, ∀ x, coverMultiplier ρ θ σ m x = z := by
  have hker (x : X) : coverMultiplier ρ θ σ m x ∈ π.ker := by
    rw [MonoidHom.mem_ker, coverMultiplier_map π f hρ hθ hσ]
    simp [coverMultiplier, hperiod]
  let z (x : X) : π.ker := ⟨coverMultiplier ρ θ σ m x, hker x⟩
  have hz : Continuous z := hcont.subtype_mk _
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  refine ⟨z x₀, fun x => ?_⟩
  have heq := (isPreconnected_range hz).subsingleton (Set.mem_range_self x)
    (Set.mem_range_self x₀)
  exact congrArg Subtype.val heq

end Connected

section Correction

variable {X G : Type*} [Group G]

/-- Once the lift has constant multiplier `z` and trivial automorphism in a
block of `m` steps, `e` such blocks multiply by `z ^ e`. -/
theorem coverStep_pow_mul_apply (ρ : Equiv.Perm X) (θ : MulAut G) (σ : X → G)
    {m : ℕ} {z : G} (hθ : θ ^ m = 1) (hσ : ∀ x, coverMultiplier ρ θ σ m x = z)
    (e : ℕ) (p : X × G) :
    (coverStep ρ θ σ ^ (m * e)) p = ((ρ ^ (m * e)) p.1, z ^ e * p.2) := by
  have hblock (p : X × G) : (coverStep ρ θ σ ^ m) p = ((ρ ^ m) p.1, z * p.2) := by
    simp [coverStep_pow_apply, hθ, hσ]
  simp only [pow_mul]
  induction e with
  | zero => simp
  | succ e ih =>
      rw [pow_succ' (coverStep ρ θ σ ^ m), Equiv.Perm.mul_apply, ih, hblock,
        pow_succ' (ρ ^ m), Equiv.Perm.mul_apply, pow_succ' z, mul_assoc]

end Correction

section CorrectionOnCover

variable {Xq Xm Xn G D : Type*} [Group G] [Group D]
  [TopologicalSpace Xm] [ConnectedSpace Xm] [TopologicalSpace G]

/-- The period becomes `m * exponent (ker π)` on the larger cover. The lift
on that cover is the pullback of the multiplier chosen on the degree `m` cover. -/
theorem coverStep_pow_eq_one_of_lift (π : G →* D) [DiscreteTopology π.ker]
    (f : Xm → Xq) (g : Xn → Xm)
    {ρq : Equiv.Perm Xq} {ρm : Equiv.Perm Xm} {ρn : Equiv.Perm Xn}
    {θ : MulAut G} {θq : MulAut D} {σ : Xm → G} {σq : Xq → D}
    {q m : ℕ} (hqm : q ∣ m) (hθq : θ ^ q = 1)
    (hperiod : coverStep ρq θq σq ^ q = 1)
    (hf : Function.Semiconj f ρm ρq) (hg : Function.Semiconj g ρn ρm)
    (hθ : Function.Semiconj π θ θq) (hσ : ∀ x, π (σ x) = σq (f x))
    (hcont : Continuous (coverMultiplier ρm θ σ m))
    (hρn : ρn ^ (m * Monoid.exponent π.ker) = 1) :
    coverStep ρn θ (σ ∘ g) ^ (m * Monoid.exponent π.ker) = 1 := by
  have hdown : coverStep ρq θq σq ^ m = 1 := by
    obtain ⟨k, rfl⟩ := hqm
    simp [pow_mul, hperiod]
  have hθm : θ ^ m = 1 := by
    obtain ⟨k, rfl⟩ := hqm
    simp [pow_mul, hθq]
  obtain ⟨z, hz⟩ := exists_const_coverMultiplier π f hf hθ hσ hdown hcont
  have hpull (x : Xn) : coverMultiplier ρn θ (σ ∘ g) m x = (z : G) := by
    have hm := coverMultiplier_map (MonoidHom.id G) g (θ := θ) (θ' := θ)
      (σ := σ ∘ g) (σ' := σ) hg (fun _ => rfl) (fun _ => rfl) m x
    exact hm.trans (hz (g x))
  apply Equiv.ext
  intro p
  simp [coverStep_pow_mul_apply ρn θ (σ ∘ g) hθm hpull, hρn,
    Subgroup.pow_exponent_eq_one z.property]

end CorrectionOnCover

/-- Factor the integer-power action of a permutation through `ZMod n`
when its `n`th power is the identity. -/
def coverCyclicAction {X : Type*} (n : ℕ) (s : Equiv.Perm X) (h : s ^ n = 1) :
    Multiplicative (ZMod n) →* Equiv.Perm X :=
  AddMonoidHom.toMultiplicative'' (ZMod.lift n
    ⟨zmultiplesHom (Additive (Equiv.Perm X)) (Additive.ofMul s), by
      change s ^ (n : ℤ) = 1
      simpa using h⟩)

theorem coverCyclicAction_intCast {X : Type*} (n : ℕ) (s : Equiv.Perm X) (h : s ^ n = 1)
    (k : ℤ) : coverCyclicAction n s h (Multiplicative.ofAdd (k : ZMod n)) = s ^ k := by
  unfold coverCyclicAction
  dsimp [AddMonoidHom.toMultiplicative'']
  rw [ZMod.lift_coe]
  rfl

@[simp]
theorem coverCyclicAction_generator {X : Type*} (n : ℕ) (s : Equiv.Perm X) (h : s ^ n = 1) :
    coverCyclicAction n s h (Multiplicative.ofAdd (1 : ZMod n)) = s := by
  simpa using coverCyclicAction_intCast n s h 1

/-- Intertwining the generators intertwines the cyclic actions after
reduction along a divisibility of the periods. -/
theorem coverCyclicAction_semiconj {X Y : Type*} {n m : ℕ} [NeZero n] (hmn : m ∣ n)
    {s : Equiv.Perm X} {t : Equiv.Perm Y} {f : X → Y} (h : Function.Semiconj f s t)
    (hs : s ^ n = 1) (ht : t ^ m = 1) (a : ZMod n) :
    Function.Semiconj f
      (coverCyclicAction n s hs (Multiplicative.ofAdd a))
      (coverCyclicAction m t ht (Multiplicative.ofAdd (ZMod.castHom hmn (ZMod m) a))) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, (k : ZMod n) = a := ⟨a.val, ZMod.natCast_zmod_val a⟩
  have hs' := coverCyclicAction_intCast n s hs (k : ℤ)
  have ht' := coverCyclicAction_intCast m t ht (k : ℤ)
  simp only [Int.cast_natCast, zpow_natCast] at hs' ht'
  rw [map_natCast (ZMod.castHom hmn (ZMod m)), hs', ht']
  exact coverStep_pow_semiconj h k

section SemidirectKernel

open SemidirectProduct

variable {G D C B : Type*} [Group G] [Group D] [Group C] [Group B]

/-- The kernel of the group map in Proposition 8 is a direct product:
the cyclic kernel acts trivially because the action factors through `B`. -/
def coverSemidirectKernelEquiv (π : G →* D) (v : C →* B)
    (θ : B →* MulAut G) (θ' : B →* MulAut D)
    (hθ : ∀ b : B, π.comp (θ b).toMonoidHom = (θ' b).toMonoidHom.comp π) :
    (SemidirectProduct.map (φ₁ := θ.comp v) (φ₂ := θ') π v (fun c => hθ (v c))).ker
      ≃* π.ker × v.ker := by
  let F := SemidirectProduct.map (φ₁ := θ.comp v) (φ₂ := θ') π v (fun c => hθ (v c))
  have hleft (x : F.ker) : π x.val.left = 1 :=
    congrArg SemidirectProduct.left (MonoidHom.mem_ker.mp x.property)
  have hright (x : F.ker) : v x.val.right = 1 :=
    congrArg SemidirectProduct.right (MonoidHom.mem_ker.mp x.property)
  change F.ker ≃* π.ker × v.ker
  refine
    { toFun := fun x => (⟨x.val.left, hleft x⟩, ⟨x.val.right, hright x⟩)
      invFun := fun x => ⟨⟨x.1.val, x.2.val⟩,
        MonoidHom.mem_ker.mpr (SemidirectProduct.ext x.1.property x.2.property)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := ?_ }
  intro x y
  apply Prod.ext
  · apply Subtype.ext
    change x.val.left * θ (v x.val.right) y.val.left = x.val.left * y.val.left
    simp [hright x]
  · rfl

end SemidirectKernel

end EValuesFactorization
