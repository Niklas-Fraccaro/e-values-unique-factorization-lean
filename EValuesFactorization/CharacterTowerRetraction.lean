import EValuesFactorization.CharacterSplitting
import Mathlib.Algebra.Colimit.Module

/-! A compatible injection of the finite character lattices in Proposition 5
admits compatible retractions to the full divisible character group. -/

namespace EValuesFactorization

noncomputable section

open Function

variable {G : Type*} [AddCommGroup G] [DivisibleBy G ℤ] {L : ℕ → Type*}
  [∀ n, AddCommGroup (L n)]
  (V : ℕ → AddSubgroup G) (hV : Monotone V)
  (f : ∀ n m, n ≤ m → L n →+ L m) [DirectedSystem L (fun n m h => f n m h)]
  (ι : ∀ n, V n →+ L n)

local notation "v" => (fun (n m : ℕ) (h : n ≤ m) => AddSubgroup.inclusion (hV h))

/-- The maps from compatible torus lattices to the full space of phases can
be chosen to retract every inclusion of the visible phase subgroup. -/
theorem exists_compatible_characterLatticeRetractions
    (cover : ∀ x : G, ∃ n, x ∈ V n)
    (hf : ∀ n m h, Injective (f n m h)) (hi : ∀ n, Injective (ι n))
    (compat : ∀ n m h, (ι m).comp (v n m h) = (f n m h).comp (ι n)) :
    ∃ r : ∀ n, L n →+ G, (∀ n, (r n).comp (ι n) = (V n).subtype) ∧
      ∀ n m h, (r m).comp (f n m h) = r n := by
  let A := AddCommGroup.DirectLimit (fun n => V n) v
  let B := AddCommGroup.DirectLimit L f
  let ofA := AddCommGroup.DirectLimit.of (fun n => V n) v
  let ofB := AddCommGroup.DirectLimit.of L f
  let s : A →+ G :=
    AddCommGroup.DirectLimit.lift (fun n => V n) v G (fun n => (V n).subtype)
      (fun _ _ _ _ => rfl)
  have hs (n : ℕ) (x : V n) : s (ofA n x) = (x : G) :=
    AddCommGroup.DirectLimit.lift_of G (fun n => (V n).subtype) (fun _ _ _ _ => rfl) n x
  have hsi : Injective s :=
    AddCommGroup.DirectLimit.lift_injective G (fun n => (V n).subtype) (fun _ _ _ _ => rfl)
      (fun _ => Subtype.val_injective)
  have hss : Surjective s := by
    intro x
    obtain ⟨n, hn⟩ := cover x
    exact ⟨ofA n ⟨x, hn⟩, hs n ⟨x, hn⟩⟩
  let e := AddEquiv.ofBijective s ⟨hsi, hss⟩
  let t (n : ℕ) := (ofB n).comp (ι n)
  have ht (n m : ℕ) (h : n ≤ m) (x : V n) : t m (v n m h x) = t n x := by
    change ofB m (ι m (v n m h x)) = ofB n (ι n x)
    have hc : ι m (v n m h x) = f n m h (ι n x) := DFunLike.congr_fun (compat n m h) x
    rw [hc]
    exact AddCommGroup.DirectLimit.of_f h (ι n x)
  have hof (n : ℕ) : Injective (ofB n) := by
    apply (injective_iff_map_eq_zero (ofB n)).mpr
    intro x hx
    obtain ⟨m, h, hh⟩ := AddCommGroup.DirectLimit.of.zero_exact n x hx
    exact hf n m h (hh.trans (map_zero _).symm)
  let u := AddCommGroup.DirectLimit.lift (fun n => V n) v B t ht
  have hui : Injective u := AddCommGroup.DirectLimit.lift_injective B t ht
    (fun n => (hof n).comp (hi n))
  let i : G →+ B := u.comp e.symm.toAddMonoidHom
  obtain ⟨r, hr⟩ := exists_characterRetraction i (hui.comp e.symm.injective)
  refine ⟨fun n => r.comp (ofB n), ?_, fun n m h => ?_⟩
  · intro n
    apply AddMonoidHom.ext
    intro x
    have he : e.symm (x : G) = ofA n x := e.symm_apply_eq.mpr (hs n x).symm
    have hu : u (ofA n x) = ofB n (ι n x) :=
      AddCommGroup.DirectLimit.lift_of B t ht n x
    have hix : i (x : G) = ofB n (ι n x) := (congrArg u he).trans hu
    change r (ofB n (ι n x)) = (x : G)
    rw [← hix]
    exact DFunLike.congr_fun hr (x : G)
  · apply AddMonoidHom.ext
    intro x
    exact congrArg r (AddCommGroup.DirectLimit.of_f h x)

end

end EValuesFactorization
