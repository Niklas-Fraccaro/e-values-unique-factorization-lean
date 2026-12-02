import EValuesFactorization.Stages

/-! Factoriality from prime-preserving transitions between covering stages. -/

namespace EValuesFactorization

variable {R I : Type*} [CommRing R] [SemilatticeSup I]

/-- In a covering system, a prime that stays prime at all later stages stays
prime in the ambient ring. Each potential inverse or divisor is tested on a
common stage with the original prime. -/
theorem prime_of_primeStageTransitions (A : I → Subring R)
    (hMono : Monotone A) (cover : ∀ x : R, ∃ i, x ∈ A i)
    (primeTransition : ∀ {i j : I} (h : i ≤ j) (x : A i),
      Prime x → Prime (Subring.inclusion (hMono h) x))
    (i : I) (x : A i) (hx : Prime x) : Prime (x : R) := by
  refine ⟨fun h => hx.ne_zero (Subtype.ext h), ?_, ?_⟩
  · intro hUnit
    obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp hUnit
    obtain ⟨j, hj⟩ := cover y
    let k := i ⊔ j
    let p : A k := Subring.inclusion (hMono (le_sup_left : i ≤ k)) x
    let q : A k := ⟨y, hMono (le_sup_right : j ≤ k) hj⟩
    have hp : Prime p := primeTransition le_sup_left x hx
    exact hp.not_unit (isUnit_iff_exists_inv.mpr ⟨q, Subtype.ext hy⟩)
  · intro a b hab
    obtain ⟨c, hc⟩ := hab
    obtain ⟨j, hj⟩ := cover a
    obtain ⟨k, hk⟩ := cover b
    obtain ⟨l, hl⟩ := cover c
    let m := (i ⊔ j) ⊔ (k ⊔ l)
    have him : i ≤ m := le_sup_left.trans le_sup_left
    have hjm : j ≤ m := le_sup_right.trans le_sup_left
    have hkm : k ≤ m := le_sup_left.trans le_sup_right
    have hlm : l ≤ m := le_sup_right.trans le_sup_right
    let p : A m := Subring.inclusion (hMono him) x
    let a' : A m := ⟨a, hMono hjm hj⟩
    let b' : A m := ⟨b, hMono hkm hk⟩
    let c' : A m := ⟨c, hMono hlm hl⟩
    have hp : Prime p := primeTransition him x hx
    have hd : p ∣ a' * b' := ⟨c', Subtype.ext hc⟩
    exact (hp.dvd_mul.mp hd).imp (map_dvd (A m).subtype) (map_dvd (A m).subtype)

/-- Factoriality of the ambient domain follows from factoriality and
preservation of primes at finite transitions of a covering system. -/
theorem uniqueFactorizationMonoid_of_primeStageTransitions (A : I → Subring R)
    [IsDomain R]
    (hMono : Monotone A) (cover : ∀ x : R, ∃ i, x ∈ A i)
    (factorial : ∀ i, UniqueFactorizationMonoid (A i))
    (primeTransition : ∀ {i j : I} (h : i ≤ j) (x : A i),
      Prime x → Prime (Subring.inclusion (hMono h) x)) :
    UniqueFactorizationMonoid R :=
  uniqueFactorizationMonoid_of_primeStages A cover factorial
    (prime_of_primeStageTransitions A hMono cover primeTransition)

end EValuesFactorization
