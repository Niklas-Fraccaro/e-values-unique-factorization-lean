import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.SemidirectProduct

/-! The passage from the absolute group of a joint stage to its relative
group at the end of Proposition 8. -/

namespace EValuesFactorization

section AbsoluteQuotient

variable {G D C A : Type*} [Group G] [Group D] [Group C] [Group A]

/-- If an automorphism commutes with an inner action on a centre-free group,
it fixes the element inducing that action. -/
theorem fixes_of_commutes_with_inner (θ : MulAut D) (a : D)
    (hCenter : Subgroup.center D = ⊥) (hComm : Commute θ (MulAut.conj a)) : θ a = a := by
  have hConj : MulAut.conj (θ a) = MulAut.conj a := by
    apply MulEquiv.ext
    intro x
    obtain ⟨y, rfl⟩ := θ.surjective x
    simpa only [MulAut.mul_apply, MulAut.conj_apply, map_mul, map_inv] using
      DFunLike.congr_fun hComm.eq y
  have hOne : MulAut.conj (a⁻¹ * θ a) = 1 := by
    rw [map_mul, map_inv, hConj, inv_mul_cancel]
  have hCentral : a⁻¹ * θ a ∈ Subgroup.center D := by
    apply Subgroup.mem_center_iff.mpr
    intro x
    have hh : (a⁻¹ * θ a) * x * (a⁻¹ * θ a)⁻¹ = x := DFunLike.congr_fun hOne x
    exact (mul_inv_eq_iff_eq_mul.mp hh).symm
  exact (eq_of_inv_mul_eq_one (Subgroup.mem_bot.mp (hCenter ▸ hCentral))).symm

/-- Replace the additive part of the split absolute action by its inner
multiplier. The cyclic part retains its action on the adjoint quotient. -/
def absoluteAdjointQuotient (φ : C × A →* MulAut G) (θ : C →* MulAut D)
    (π : G →* D) (d : A →* D)
    (hAct : ∀ c a g, π (φ (c, a) g) = d a * θ c (π g) * (d a)⁻¹)
    (hFixed : ∀ c a, θ c (d a) = d a) : (G ⋊[φ] (C × A)) →* (D ⋊[θ] C) where
  toFun x := ⟨π x.left * d x.right.2, x.right.1⟩
  map_one' := by
    apply SemidirectProduct.ext
    · change π 1 * d 1 = 1
      simp
    · rfl
  map_mul' x y := by
    rcases x with ⟨g, c, a⟩
    rcases y with ⟨g', c', a'⟩
    apply SemidirectProduct.ext
    · change π (g * φ (c, a) g') * d (a * a') = π g * d a * θ c (π g' * d a')
      simp only [map_mul, hAct, hFixed, mul_assoc, inv_mul_cancel_left]
    · rfl

theorem absoluteAdjointQuotient_surjective (φ : C × A →* MulAut G) (θ : C →* MulAut D)
    (π : G →* D) (d : A →* D)
    (hAct : ∀ c a g, π (φ (c, a) g) = d a * θ c (π g) * (d a)⁻¹)
    (hFixed : ∀ c a, θ c (d a) = d a) (hπ : Function.Surjective π) :
    Function.Surjective (absoluteAdjointQuotient φ θ π d hAct hFixed) := by
  rintro ⟨x, c⟩
  obtain ⟨g, hg⟩ := hπ x
  refine ⟨⟨g, (c, 1)⟩, SemidirectProduct.ext ?_ rfl⟩
  change π g * d 1 = x
  simp [hg]

end AbsoluteQuotient

variable {G H C D : Type*} [Group G] [Group H] [CommGroup C] [Group D]

/-- The image of the kernel of an abelian restriction contains every
perfect subgroup of a surjective image of the absolute group. -/
theorem perfect_subgroup_le_image_of_abelian_restriction
    (res : G →* C) (f : G →* H) (hf : Function.Surjective f)
    (P : Subgroup H) (hP : ⁅P, P⁆ = P) : P ≤ res.ker.map f := by
  have hKer : ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ ≤ res.ker := by
    apply Subgroup.commutator_le.mpr
    intro x _ y _
    rw [MonoidHom.mem_ker, map_commutatorElement]
    exact commutatorElement_eq_one_iff_commute.mpr (Commute.all _ _)
  have hTop : (⊤ : Subgroup G).map f = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨g, rfl⟩ := hf x
    exact Subgroup.mem_map_of_mem f (Subgroup.mem_top g)
  calc
    P = ⁅P, P⁆ := hP.symm
    _ ≤ ⁅(⊤ : Subgroup H), (⊤ : Subgroup H)⁆ := Subgroup.commutator_mono le_top le_top
    _ = (⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆).map f := by
      rw [Subgroup.map_commutator, hTop]
    _ ≤ res.ker.map f := Subgroup.map_mono hKer

/-- If the relative group of the joint stage lands in the simply connected
subgroup, it surjects onto that subgroup. The factorization commutes with
the projection to the original adjoint group. -/
theorem exists_stageCover_surjection_over_adjoint
    (res : G →* C) (f : G →* H) (hf : Function.Surjective f)
    (P : Subgroup H) (hP : ⁅P, P⁆ = P) (hlands : res.ker ≤ P.comap f)
    (adjoint : H →* D) (old : G →* D) (hOld : adjoint.comp f = old) :
    ∃ lift : res.ker →* P, Function.Surjective lift ∧
      P.subtype.comp lift = f.comp (res.ker).subtype ∧
      (adjoint.comp P.subtype).comp lift = old.comp (res.ker).subtype := by
  let lift : res.ker →* P := (f.comp (res.ker).subtype).codRestrict P
    (fun g => hlands g.property)
  have hPerfect := perfect_subgroup_le_image_of_abelian_restriction res f hf P hP
  refine ⟨lift, ?_, rfl, MonoidHom.ext fun g => ?_⟩
  · intro p
    obtain ⟨g, hg, hgp⟩ := Subgroup.mem_map.mp (hPerfect p.property)
    exact ⟨⟨g, hg⟩, Subtype.ext hgp⟩
  · exact DFunLike.congr_fun hOld g.val

end EValuesFactorization
