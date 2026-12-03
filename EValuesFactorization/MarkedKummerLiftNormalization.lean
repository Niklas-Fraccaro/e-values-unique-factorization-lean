import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.RingTheory.Derivation.Basic

/-! Normalize a lifted formal Kummer point by a deck step which fixes the
entire given lower quotient. -/

namespace EValuesFactorization

noncomputable section

open Function

variable {k A S L : Type*} [Field k]
  [CommRing A] [Algebra k A] [CommRing S] [Algebra k S] [Field L] [Algebra k L]

set_option maxHeartbeats 850000 in
/-- If the selected point takes a Kummer generator to an e-th root of the
marked value's e-th power, a compatible deck rotation sends it to the
marked value itself. The whole lower point is preserved. -/
theorem exists_normalized_markedKummerLift
    (f : A →ₐ[k] S) (p : S →ₐ[k] L) (β : S) (z : L) (hz : z ≠ 0)
    {e : ℕ} (he : 0 < e) (ζ : k) (hζ : IsPrimitiveRoot ζ e)
    (E : S ≃ₐ[k] S) (hE : E β = ζ • β) (hFix : ∀ a, E (f a) = f a)
    (hPow : p β ^ e = z ^ e) :
    ∃ n : ℕ, (p.comp (E ^ n).toAlgHom) β = z ∧
      (p.comp (E ^ n).toAlgHom).comp f = p.comp f := by
  have hp : p β ≠ 0 := by
    intro h
    rw [h, zero_pow he.ne'] at hPow
    exact pow_ne_zero e hz hPow.symm
  letI : NeZero e := ⟨he.ne'⟩
  have hζL : IsPrimitiveRoot (algebraMap k L ζ) e :=
    hζ.map_of_injective (algebraMap k L).injective
  have hRatio : (z / p β) ^ e = 1 := by
    rw [div_pow, ← hPow, div_self (pow_ne_zero _ hp)]
  obtain ⟨n, _, hn⟩ := hζL.eq_pow_of_pow_eq_one hRatio
  have hEβ (m : ℕ) : (E ^ m) β = ζ ^ m • β := by
    induction m with
    | zero => simp
    | succ m hm =>
      rw [pow_succ]
      change (E ^ m) (E β) = ζ ^ (m + 1) • β
      rw [hE, map_smul, hm, smul_smul, pow_succ, mul_comm ζ]
  have hEn (m : ℕ) (a : A) : (E ^ m) (f a) = f a := by
    induction m with
    | zero => rfl
    | succ m hm =>
      rw [pow_succ]
      change (E ^ m) (E (f a)) = f a
      rw [hFix, hm]
  refine ⟨n, ?_, AlgHom.ext fun a => congrArg p (hEn n a)⟩
  change p ((E ^ n) β) = z
  rw [hEβ, map_smul, Algebra.smul_def, map_pow, hn, div_mul_cancel₀ _ hp]

set_option maxHeartbeats 850000 in
/-- The marked correction can be made before taking fractions. It
preserves the injective horizontal polynomial evaluation and its
entire projection to the given lower algebra. -/
theorem exists_normalized_markedKummerLift_with_polynomial_point
    {V : Type*} [CommRing V] [Algebra k V] (ι : V →ₐ[k] L)
    (f : A →ₐ[k] S) (p : S →ₐ[k] V) (hp : Injective p) (β : S) (z : L) (hz : z ≠ 0)
    {e : ℕ} (he : 0 < e) (ζ : k) (hζ : IsPrimitiveRoot ζ e)
    (E : S ≃ₐ[k] S) (hE : E β = ζ • β) (hFix : ∀ a, E (f a) = f a)
    (hPow : ι (p β) ^ e = z ^ e)
    (D : Derivation k S S) (d : Derivation k V V)
    (hpD : ∀ a, d (p a) = p (D a)) (hED : ∀ a, D (E a) = E (D a)) :
    ∃ p' : S →ₐ[k] V, Injective p' ∧ ι (p' β) = z ∧ p'.comp f = p.comp f ∧
      ∀ a, d (p' a) = p' (D a) := by
  obtain ⟨n, hn, _⟩ :=
    exists_normalized_markedKummerLift f (ι.comp p) β z hz he ζ hζ E hE hFix hPow
  let g := E ^ n
  let p' := p.comp g.toAlgHom
  have hN (m : ℕ) (a : A) : (E ^ m) (f a) = f a := by
    induction m with
    | zero => rfl
    | succ m hm =>
      rw [pow_succ]
      change (E ^ m) (E (f a)) = _
      rw [hFix, hm]
  have hDN (m : ℕ) (a : S) : D ((E ^ m) a) = (E ^ m) (D a) := by
    induction m generalizing a with
    | zero => rfl
    | succ m hm =>
      rw [pow_succ]
      change D ((E ^ m) (E a)) = (E ^ m) (E (D a))
      rw [hm, hED]
  refine ⟨p', hp.comp g.injective, hn, AlgHom.ext fun a => congrArg p (hN n a), ?_⟩
  intro a
  change d (p (g a)) = p (g (D a))
  rw [hpD, hDN]

end

end EValuesFactorization
