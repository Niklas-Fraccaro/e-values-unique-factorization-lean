import EValuesFactorization.LaurentLattice
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.Invariant
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

/-! Character twists for Laurent factorization after substitution by powers. -/

namespace EValuesFactorization

noncomputable section

section Character

variable {K G : Type*} [CommRing K] [AddCommGroup G]

private def characterMonomial (χ : Multiplicative G →* Kˣ) :
    Multiplicative G →* AddMonoidAlgebra K G where
  toFun a := AddMonoidAlgebra.single a.toAdd (χ a : K)
  map_one' := by simp [AddMonoidAlgebra.one_def]
  map_mul' a b := by
    change AddMonoidAlgebra.single (a.toAdd + b.toAdd) (χ (a * b) : K) = _
    rw [map_mul, Units.val_mul, AddMonoidAlgebra.single_mul_single]

/-- Twist each Laurent coefficient by the character evaluated at its exponent. -/
def characterTwist (χ : Multiplicative G →* Kˣ) :
    AddMonoidAlgebra K G →ₐ[K] AddMonoidAlgebra K G :=
  AddMonoidAlgebra.lift K G _ (characterMonomial χ)

@[simp] theorem characterTwist_single (χ : Multiplicative G →* Kˣ) (a : G) (c : K) :
    characterTwist χ (AddMonoidAlgebra.single a c) =
      AddMonoidAlgebra.single a (c * (χ (.ofAdd a) : K)) := by
  rw [characterTwist, AddMonoidAlgebra.lift_single]
  exact Finsupp.smul_single' _ _ _ |>.trans (by rfl)

@[simp] theorem characterTwist_apply (χ : Multiplicative G →* Kˣ)
    (f : AddMonoidAlgebra K G) (a : G) :
    characterTwist χ f a = f a * (χ (.ofAdd a) : K) := by
  classical
  conv_lhs => rw [← Finsupp.sum_single f]
  simp only [Finsupp.sum, map_sum, characterTwist_single]
  change (∑ b ∈ f.support, Finsupp.single b (f b * (χ (.ofAdd b) : K))) a = _
  rw [Finsupp.finset_sum_apply]
  by_cases ha : a ∈ f.support
  · rw [Finset.sum_eq_single_of_mem a ha, Finsupp.single_eq_same]
    intro b _ hb
    exact Finsupp.single_eq_of_ne hb
  · rw [Finsupp.not_mem_support_iff.mp ha, zero_mul]
    exact Finset.sum_eq_zero fun b hb => Finsupp.single_eq_of_ne (ne_of_mem_of_not_mem hb ha)

@[simp] theorem characterTwist_support (χ : Multiplicative G →* Kˣ) (f : AddMonoidAlgebra K G) :
    (characterTwist χ f).support = f.support := by
  ext a
  simp only [Finsupp.mem_support_iff, characterTwist_apply]
  exact not_congr (Units.isUnit _).mul_left_eq_zero

/-- Twisting is an algebra automorphism, inverted by the inverse character. -/
def characterTwistEquiv (χ : Multiplicative G →* Kˣ) :
    AddMonoidAlgebra K G ≃ₐ[K] AddMonoidAlgebra K G := by
  refine AlgEquiv.ofAlgHom (characterTwist χ) (characterTwist χ⁻¹) ?_ ?_
  all_goals
    ext f a
    simp [mul_assoc, ← Units.val_mul]

@[simp] theorem characterTwistEquiv_apply (χ : Multiplicative G →* Kˣ)
    (f : AddMonoidAlgebra K G) : characterTwistEquiv χ f = characterTwist χ f := rfl

/-- A twist is a scalar multiple precisely when the character is trivial on all
differences of exponents from the chosen support point. -/
theorem characterTwist_eq_smul_iff [IsDomain K] (χ : Multiplicative G →* Kˣ)
    (f : AddMonoidAlgebra K G) (a : G) :
    characterTwist χ f = (χ (.ofAdd a) : K) • f ↔
      ∀ b ∈ f.support, χ (.ofAdd (b - a)) = 1 := by
  constructor
  · intro h b hb
    have h' := congrArg (fun p : AddMonoidAlgebra K G => p b) h
    change characterTwist χ f b = ((χ (.ofAdd a) : K) • f) b at h'
    rw [characterTwist_apply, Finsupp.smul_apply, smul_eq_mul, mul_comm (χ (.ofAdd a) : K)] at h'
    have he : χ (.ofAdd b) = χ (.ofAdd a) :=
      Units.ext (mul_left_cancel₀ (Finsupp.mem_support_iff.mp hb) h')
    rw [ofAdd_sub, map_div, he]
    exact div_self' _
  · intro h
    ext b
    rw [characterTwist_apply, Finsupp.smul_apply, smul_eq_mul]
    by_cases hb : b ∈ f.support
    · have he := h b hb
      rw [ofAdd_sub, map_div, div_eq_one] at he
      rw [he, mul_comm]
    · rw [Finsupp.not_mem_support_iff.mp hb, mul_zero, zero_mul]

end Character

section PowerSubstitution

variable {K ι : Type*} [CommRing K]

private def exponentScale (n : ℕ) : (ι →₀ ℤ) →+ (ι →₀ ℤ) where
  toFun a := n • a
  map_zero' := nsmul_zero _
  map_add' a b := nsmul_add a b n

private theorem exponentScale_injective {n : ℕ} (hn : n ≠ 0) :
    Function.Injective (exponentScale (ι := ι) n) := by
  intro a b hab
  ext i
  have h := congrArg (fun x : ι →₀ ℤ => x i) hab
  change (n • a) i = (n • b) i at h
  simp only [Finsupp.smul_apply, nsmul_eq_mul] at h
  exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr hn) h

/-- Simultaneous substitution of every Laurent variable by its nth power. -/
def laurentPowerSubstitution (n : ℕ) : LaurentLattice ι K →ₐ[K] LaurentLattice ι K :=
  AddMonoidAlgebra.mapDomainAlgHom K K (exponentScale n)

theorem laurentPowerSubstitution_injective {n : ℕ} (hn : n ≠ 0) :
    Function.Injective (laurentPowerSubstitution (ι := ι) (K := K) n) :=
  Finsupp.mapDomain_injective (exponentScale_injective hn)

/-- The character of one exponent coordinate determined by a unit. -/
def coordinateCharacter (i : ι) (ζ : Kˣ) : Multiplicative (ι →₀ ℤ) →* Kˣ where
  toFun a := ζ ^ (a.toAdd i)
  map_one' := zpow_zero _
  map_mul' a b := by
    change ζ ^ ((a.toAdd + b.toAdd) i) = ζ ^ a.toAdd i * ζ ^ b.toAdd i
    rw [Finsupp.add_apply, zpow_add]

/-- Fixing the coordinate twists by a primitive root characterizes the image of
power substitution. -/
theorem mem_range_laurentPowerSubstitution_iff {n : ℕ} (hn : n ≠ 0) {ζ : Kˣ}
    (hζ : IsPrimitiveRoot ζ n) (f : LaurentLattice ι K) [IsDomain K] :
    f ∈ (laurentPowerSubstitution (ι := ι) (K := K) n).range ↔
      ∀ i, characterTwist (coordinateCharacter i ζ) f = f := by
  classical
  constructor
  · rintro ⟨g, rfl⟩ i
    ext a
    rw [characterTwist_apply]
    by_cases ha : a ∈ (laurentPowerSubstitution n g).support
    · change a ∈ (Finsupp.mapDomain (exponentScale n) g).support at ha
      rw [Finsupp.mapDomain_support_of_injective (exponentScale_injective hn)] at ha
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ha
      have he : coordinateCharacter i ζ (.ofAdd (exponentScale n b)) = 1 := by
        apply (hζ.zpow_eq_one_iff_dvd _).mpr
        change (n : ℤ) ∣ (n • b) i
        simp only [Finsupp.smul_apply, nsmul_eq_mul]
        exact dvd_mul_right _ _
      rw [he, Units.val_one, mul_one]
    · change (laurentPowerSubstitution n g) a * _ = (laurentPowerSubstitution n g) a
      rw [Finsupp.not_mem_support_iff.mp ha, zero_mul]
  · intro h
    change ∃ g, Finsupp.mapDomain (exponentScale n) g = f
    refine ⟨Finsupp.comapDomain (exponentScale n) f (exponentScale_injective hn).injOn,
      Finsupp.mapDomain_comapDomain _ (exponentScale_injective hn) f ?_⟩
    intro a ha
    have hd (i : ι) : (n : ℤ) ∣ a i := by
      have he := congrArg (fun p : LaurentLattice ι K => p a) (h i)
      change characterTwist (coordinateCharacter i ζ) f a = f a at he
      rw [characterTwist_apply] at he
      apply (hζ.zpow_eq_one_iff_dvd _).mp
      exact Units.ext (mul_left_cancel₀ (Finsupp.mem_support_iff.mp ha) (he.trans (mul_one _).symm))
    refine ⟨a.mapRange (fun t => t / (n : ℤ)) (Int.zero_ediv _), ?_⟩
    ext i
    change (n • a.mapRange (fun t => t / (n : ℤ)) (Int.zero_ediv _)) i = a i
    rw [Finsupp.smul_apply, nsmul_eq_mul, Finsupp.mapRange_apply, mul_comm]
    exact Int.ediv_mul_cancel (hd i)

/-- The group of characters whose values are nth roots of unity. -/
def laurentPowerCharacters (ι K : Type*) [CommRing K] (n : ℕ) :
    Subgroup (Multiplicative (ι →₀ ℤ) →* Kˣ) where
  carrier := {χ | ∀ a, χ a ^ n = 1}
  one_mem' := by intro a; simp
  mul_mem' := by
    intro χ ψ hχ hψ a
    change (χ a * ψ a) ^ n = 1
    rw [mul_pow, hχ a, hψ a, one_mul]
  inv_mem' := by
    intro χ hχ a
    change (χ a)⁻¹ ^ n = 1
    rw [inv_pow, hχ a, inv_one]

private theorem character_eq_of_basis (χ ψ : Multiplicative (ι →₀ ℤ) →* Kˣ)
    (h : ∀ i, χ (.ofAdd (Finsupp.single i 1)) = ψ (.ofAdd (Finsupp.single i 1))) :
    χ = ψ := by
  apply MonoidHom.ext
  intro a
  change χ (.ofAdd a.toAdd) = ψ (.ofAdd a.toAdd)
  induction a.toAdd using Finsupp.induction with
  | zero => simp
  | single_add i z f _ _ ih =>
    have hs : (Multiplicative.ofAdd (Finsupp.single i z : ι →₀ ℤ)) =
        (Multiplicative.ofAdd (Finsupp.single i 1 : ι →₀ ℤ)) ^ z := by
      apply Multiplicative.toAdd.injective
      rw [toAdd_zpow]
      simp [Finsupp.smul_single, smul_eq_mul]
    rw [ofAdd_add, map_mul, map_mul, hs, map_zpow, map_zpow, h i, ih]

/-- A power character is determined by its values on the coordinate vectors. -/
theorem laurentPowerCharacters_finite (n : ℕ) [NeZero n] [Finite ι] [IsDomain K] :
    Finite (laurentPowerCharacters ι K n) := by
  let f (χ : laurentPowerCharacters ι K n) (i : ι) : rootsOfUnity n K :=
    ⟨χ.val (.ofAdd (Finsupp.single i 1)), (mem_rootsOfUnity n _).mpr
      (χ.property (.ofAdd (Finsupp.single i 1)))⟩
  apply Finite.of_injective f
  intro χ ψ h
  apply Subtype.ext
  apply character_eq_of_basis
  intro i
  exact congrArg (fun g : ι → rootsOfUnity n K => (g i).val) h

private theorem coordinateCharacter_mem_powerCharacters {n : ℕ} {ζ : Kˣ}
    (hζ : ζ ^ n = 1) (i : ι) :
    coordinateCharacter i ζ ∈ laurentPowerCharacters ι K n := by
  intro a
  change (ζ ^ a.toAdd i) ^ n = 1
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hζ, one_zpow]

/-- Every power character fixes the image of power substitution. -/
theorem characterTwist_laurentPowerSubstitution {n : ℕ} (hn : n ≠ 0)
    (χ : laurentPowerCharacters ι K n) (g : LaurentLattice ι K) :
    characterTwist χ.val (laurentPowerSubstitution n g) = laurentPowerSubstitution n g := by
  classical
  ext a
  rw [characterTwist_apply]
  by_cases ha : a ∈ (laurentPowerSubstitution n g).support
  · change a ∈ (Finsupp.mapDomain (exponentScale n) g).support at ha
    rw [Finsupp.mapDomain_support_of_injective (exponentScale_injective hn)] at ha
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ha
    have he : χ.val (.ofAdd (exponentScale n b)) = 1 := by
      change χ.val (.ofAdd (n • b)) = 1
      rw [ofAdd_nsmul, map_pow]
      exact χ.property (.ofAdd b)
    rw [he, Units.val_one, mul_one]
  · rw [Finsupp.not_mem_support_iff.mp ha, zero_mul]

/-- The action of power characters on Laurent polynomials. -/
def laurentPowerCharacterAction (n : ℕ) :
    MulSemiringAction (laurentPowerCharacters ι K n) (LaurentLattice ι K) where
  smul χ f := characterTwist χ.val f
  one_smul f := by
    apply Finsupp.ext
    intro a
    change characterTwist 1 f a = f a
    simp
  mul_smul χ ψ f := by
    apply Finsupp.ext
    intro a
    change characterTwist (χ.val * ψ.val) f a = characterTwist χ.val (characterTwist ψ.val f) a
    simp only [characterTwist_apply, MonoidHom.mul_apply, Units.val_mul]
    ring
  smul_zero χ := map_zero (characterTwist χ.val)
  smul_add χ := map_add (characterTwist χ.val)
  smul_one χ := map_one (characterTwist χ.val)
  smul_mul χ := map_mul (characterTwist χ.val)

/-- The invariant ring of the power-character action is the image of power substitution. -/
theorem laurentPowerCharacterAction_invariant {n : ℕ} (hn : n ≠ 0) {ζ : Kˣ}
    (hζ : IsPrimitiveRoot ζ n) [IsDomain K] :
    letI : Algebra (LaurentLattice ι K) (LaurentLattice ι K) :=
      (laurentPowerSubstitution n).toRingHom.toAlgebra
    letI : MulSemiringAction (laurentPowerCharacters ι K n) (LaurentLattice ι K) :=
      laurentPowerCharacterAction n
    Algebra.IsInvariant (LaurentLattice ι K) (LaurentLattice ι K)
      (laurentPowerCharacters ι K n) := by
  letI : Algebra (LaurentLattice ι K) (LaurentLattice ι K) :=
    (laurentPowerSubstitution n).toRingHom.toAlgebra
  letI : MulSemiringAction (laurentPowerCharacters ι K n) (LaurentLattice ι K) :=
    laurentPowerCharacterAction n
  refine ⟨fun f hf => ?_⟩
  change ∃ g, laurentPowerSubstitution n g = f
  apply (mem_range_laurentPowerSubstitution_iff hn hζ f).mpr
  intro i
  exact hf ⟨coordinateCharacter i ζ, coordinateCharacter_mem_powerCharacters hζ.pow_eq_one i⟩

/-- All irreducible divisors of a substituted Laurent irreducible are conjugate
under the power characters, up to Laurent units. -/
theorem laurentPowerSubstitution_associated_twist {n : ℕ} (hn : n ≠ 0) {ζ : Kˣ}
    (hζ : IsPrimitiveRoot ζ n) [IsDomain K] [Finite ι]
    [UniqueFactorizationMonoid (LaurentLattice ι K)]
    {f g g' : LaurentLattice ι K} (hf : Irreducible f) (hg : Irreducible g)
    (hg' : Irreducible g') (hgf : g ∣ laurentPowerSubstitution n f)
    (hg'f : g' ∣ laurentPowerSubstitution n f) :
    ∃ χ : laurentPowerCharacters ι K n, Associated g' (characterTwist χ.val g) := by
  classical
  letI : NeZero n := ⟨hn⟩
  letI : Finite (laurentPowerCharacters ι K n) := laurentPowerCharacters_finite n
  letI : Fintype (laurentPowerCharacters ι K n) := Fintype.ofFinite _
  letI : MulSemiringAction (laurentPowerCharacters ι K n) (LaurentLattice ι K) :=
    laurentPowerCharacterAction n
  let T := laurentPowerSubstitution n f
  let N : LaurentLattice ι K := ∏ χ : laurentPowerCharacters ι K n, χ • g
  let m := Fintype.card (laurentPowerCharacters ι K n)
  have hT : T ≠ 0 := fun h =>
    hf.ne_zero ((laurentPowerSubstitution_injective hn) (h.trans (map_zero _).symm))
  have hTfix (χ : laurentPowerCharacters ι K n) : χ • T = T :=
    characterTwist_laurentPowerSubstitution hn χ f
  have hNfix (χ : laurentPowerCharacters ι K n) : χ • N = N := Finset.smul_prod_perm g χ
  have hNdiv : N ∣ T ^ m := by
    unfold m
    rw [← Finset.card_univ, ← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro χ _
    exact (hTfix χ) ▸ map_dvd (characterTwist χ.val) hgf
  obtain ⟨q, hq⟩ := hNdiv
  have hN0 : N ≠ 0 := left_ne_zero_of_mul (hq ▸ pow_ne_zero m hT)
  have hqfix (χ : laurentPowerCharacters ι K n) : χ • q = q := by
    apply mul_left_cancel₀ hN0
    calc
      N * (χ • q) = χ • (N * q) := by rw [smul_mul', hNfix]
      _ = χ • T ^ m := congrArg (χ • ·) hq.symm
      _ = T ^ m := by rw [smul_pow', hTfix]
      _ = N * q := hq
  have desc (p : LaurentLattice ι K) (hp : ∀ χ : laurentPowerCharacters ι K n, χ • p = p) :
      ∃ r, laurentPowerSubstitution n r = p :=
    (mem_range_laurentPowerSubstitution_iff hn hζ p).mpr (fun i =>
      hp ⟨coordinateCharacter i ζ, coordinateCharacter_mem_powerCharacters hζ.pow_eq_one i⟩)
  obtain ⟨a, ha⟩ := desc N hNfix
  obtain ⟨b, hb⟩ := desc q hqfix
  have hadiv : a ∣ f ^ m := by
    refine ⟨b, (laurentPowerSubstitution_injective (K := K) hn) ?_⟩
    rw [map_pow, map_mul, ha, hb]
    exact hq
  have hgN : g ∣ N := by
    simpa only [N, one_smul] using
      (Finset.dvd_prod_of_mem (fun χ : laurentPowerCharacters ι K n => χ • g)
        (Finset.mem_univ (1 : laurentPowerCharacters ι K n)))
  have haUnit : ¬ IsUnit a := by
    intro hu
    apply hg.not_isUnit
    apply isUnit_of_dvd_unit hgN
    rw [← ha]
    exact hu.map (laurentPowerSubstitution n)
  obtain ⟨e, _, he⟩ := (dvd_prime_pow (UniqueFactorizationMonoid.irreducible_iff_prime.mp hf) m).mp hadiv
  have he0 : 0 < e := by
    apply Nat.pos_of_ne_zero
    intro h
    apply haUnit
    simpa only [h, pow_zero, associated_one_iff_isUnit] using he
  have hNeo : Associated N (T ^ e) := by
    simpa only [map_pow, ha, T] using he.map (laurentPowerSubstitution n)
  have hg'N : g' ∣ N :=
    hg'f.trans ((dvd_pow_self T he0.ne').trans hNeo.symm.dvd)
  have hg'Prime := UniqueFactorizationMonoid.irreducible_iff_prime.mp hg'
  obtain ⟨χ, _, hχ⟩ := (hg'Prime.dvd_finset_prod_iff _).mp hg'N
  have htwist : Irreducible (χ • g) :=
    (characterTwistEquiv χ.val).toMulEquiv.irreducible_iff.mpr hg
  exact ⟨χ, hg'Prime.associated_of_dvd
    (UniqueFactorizationMonoid.irreducible_iff_prime.mp htwist) hχ⟩

end PowerSubstitution

section Width

variable {K ι : Type*} [CommRing K]

private theorem exists_laurent_support_mul_of_max [IsDomain K]
    (d : (ι →₀ ℤ) →+ ℤ) {p q : LaurentLattice ι K} {i j : ℤ}
    (hp : ∀ a ∈ p.support, d a ≤ i) (hq : ∀ b ∈ q.support, d b ≤ j)
    (hpi : ∃ a ∈ p.support, d a = i) (hqj : ∃ b ∈ q.support, d b = j) :
    ∃ c ∈ (p * q).support, d c = i + j := by
  classical
  let p₀ : LaurentLattice ι K := p.filter (fun a => d a = i)
  let q₀ : LaurentLattice ι K := q.filter (fun b => d b = j)
  obtain ⟨a, ha, hai⟩ := hpi
  obtain ⟨b, hb, hbj⟩ := hqj
  have hpa : a ∈ p₀.support := Finset.mem_filter.mpr ⟨ha, hai⟩
  have hqb : b ∈ q₀.support := Finset.mem_filter.mpr ⟨hb, hbj⟩
  have hprod : p₀ * q₀ ≠ 0 :=
    mul_ne_zero (Finsupp.support_nonempty_iff.mp ⟨a, hpa⟩)
      (Finsupp.support_nonempty_iff.mp ⟨b, hqb⟩)
  obtain ⟨c, hc⟩ := Finsupp.support_nonempty_iff.mpr hprod
  obtain ⟨u, hu, v, hv, huv⟩ :=
    Finset.mem_add.mp (AddMonoidAlgebra.support_mul p₀ q₀ hc)
  have hdc : d c = i + j := by
    rw [← huv, map_add, (Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp hv).2]
  have htop (x : ι →₀ ℤ) (hx : x ∈ p.support) (y : ι →₀ ℤ) (hy : y ∈ q.support)
      (hxy : x + y = c) : d x = i ∧ d y = j := by
    have hdxy := congrArg d hxy
    rw [map_add, hdc] at hdxy
    exact ⟨by linarith [hp x hx, hq y hy], by linarith [hp x hx, hq y hy]⟩
  have hcoeff : (p * q) c = (p₀ * q₀) c := by
    simp only [AddMonoidAlgebra.mul_apply, Finsupp.sum, p₀, q₀, Finsupp.support_filter,
      Finset.sum_filter, Finsupp.filter_apply]
    apply Finset.sum_congr rfl
    intro x hx
    by_cases hxi : d x = i
    · rw [if_pos hxi]
      apply Finset.sum_congr rfl
      intro y hy
      by_cases hyj : d y = j
      · simp only [hxi, hyj, if_true]
      · rw [if_neg hyj, if_neg (fun hxy => hyj (htop x hx y hy hxy).2)]
    · rw [if_neg hxi]
      exact Finset.sum_eq_zero fun y hy => if_neg (fun hxy => hxi (htop x hx y hy hxy).1)
  refine ⟨c, Finsupp.mem_support_iff.mpr ?_, hdc⟩
  rw [hcoeff]
  exact Finsupp.mem_support_iff.mp hc

private def supportMaximum (d : (ι →₀ ℤ) →+ ℤ) (p : LaurentLattice ι K) : ℤ := by
  classical
  exact if h : p.support.Nonempty then (p.support.image d).max' (h.image d) else 0

private theorem le_supportMaximum (d : (ι →₀ ℤ) →+ ℤ) {p : LaurentLattice ι K}
    {a : ι →₀ ℤ} (ha : a ∈ p.support) : d a ≤ supportMaximum d p := by
  classical
  rw [supportMaximum, dif_pos (show p.support.Nonempty from ⟨a, ha⟩)]
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem d ha)

private theorem exists_eq_supportMaximum (d : (ι →₀ ℤ) →+ ℤ) {p : LaurentLattice ι K}
    (hp : p ≠ 0) : ∃ a ∈ p.support, d a = supportMaximum d p := by
  classical
  have hn := Finsupp.support_nonempty_iff.mpr hp
  rw [supportMaximum, dif_pos hn]
  exact Finset.mem_image.mp (Finset.max'_mem _ (hn.image d))

private theorem supportMaximum_eq_of_bounds (d : (ι →₀ ℤ) →+ ℤ) {p : LaurentLattice ι K}
    {a : ι →₀ ℤ} (ha : a ∈ p.support) (h : ∀ b ∈ p.support, d b ≤ d a) :
    supportMaximum d p = d a := by
  obtain ⟨b, hb, hba⟩ := exists_eq_supportMaximum d
    (Finsupp.support_nonempty_iff.mp ⟨a, ha⟩)
  exact le_antisymm (hba ▸ h b hb) (le_supportMaximum d ha)

private theorem supportMaximum_mul [IsDomain K] (d : (ι →₀ ℤ) →+ ℤ) {p q : LaurentLattice ι K}
    (hp : p ≠ 0) (hq : q ≠ 0) :
    supportMaximum d (p * q) = supportMaximum d p + supportMaximum d q := by
  classical
  obtain ⟨c, hc, hdc⟩ := exists_laurent_support_mul_of_max d
    (fun _ ha => le_supportMaximum d ha) (fun _ hb => le_supportMaximum d hb)
    (exists_eq_supportMaximum d hp) (exists_eq_supportMaximum d hq)
  rw [← hdc]
  apply supportMaximum_eq_of_bounds d hc
  intro z hz
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (AddMonoidAlgebra.support_mul p q hz)
  rw [map_add, hdc]
  exact add_le_add (le_supportMaximum d ha) (le_supportMaximum d hb)

private def exponentCoordinate (i : ι) : (ι →₀ ℤ) →+ ℤ where
  toFun e := e i
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The maximum minus the minimum exponent in a Laurent polynomial's coordinate. -/
def laurentWidth (i : ι) (p : LaurentLattice ι K) : ℤ :=
  supportMaximum (exponentCoordinate i) p + supportMaximum (-exponentCoordinate i) p

theorem laurentWidth_nonneg (i : ι) (p : LaurentLattice ι K) : 0 ≤ laurentWidth i p := by
  by_cases hp : p = 0
  · simp [hp, laurentWidth, supportMaximum]
  · obtain ⟨a, ha⟩ := Finsupp.support_nonempty_iff.mpr hp
    have h₁ := le_supportMaximum (exponentCoordinate i) ha
    have h₂ := le_supportMaximum (-exponentCoordinate i) ha
    change -(exponentCoordinate i) a ≤ _ at h₂
    unfold laurentWidth
    linarith

/-- Every difference between exponents in the support is bounded by the width. -/
theorem le_laurentWidth_of_mem_support (i : ι) {p : LaurentLattice ι K}
    {a b : ι →₀ ℤ} (ha : a ∈ p.support) (hb : b ∈ p.support) :
    a i - b i ≤ laurentWidth i p := by
  have h₁ := le_supportMaximum (exponentCoordinate i) ha
  have h₂ := le_supportMaximum (-exponentCoordinate i) hb
  change a i ≤ _ at h₁
  change -(b i) ≤ _ at h₂
  unfold laurentWidth
  linarith

/-- Nonzero factors have additive coordinate widths. -/
theorem laurentWidth_mul [IsDomain K] (i : ι) {p q : LaurentLattice ι K} (hp : p ≠ 0) (hq : q ≠ 0) :
    laurentWidth i (p * q) = laurentWidth i p + laurentWidth i q := by
  simp only [laurentWidth, supportMaximum_mul _ hp hq]
  ring

@[simp] theorem laurentWidth_characterTwist (i : ι)
    (χ : Multiplicative (ι →₀ ℤ) →* Kˣ) (p : LaurentLattice ι K) :
    laurentWidth i (characterTwist χ p) = laurentWidth i p := by
  simp [laurentWidth, supportMaximum]

@[simp] theorem laurentWidth_one [Nontrivial K] (i : ι) : laurentWidth i (1 : LaurentLattice ι K) = 0 := by
  have h (d : (ι →₀ ℤ) →+ ℤ) : supportMaximum d (1 : LaurentLattice ι K) = 0 := by
    rw [← map_zero d]
    refine supportMaximum_eq_of_bounds d ?_ ?_
    · simp [AddMonoidAlgebra.support_one]
    · intro b hb
      have : b = 0 := by simpa [AddMonoidAlgebra.support_one] using hb
      rw [this]
  simp only [laurentWidth, h, add_zero]

theorem laurentWidth_eq_zero_of_isUnit [IsDomain K] (i : ι) {p : LaurentLattice ι K} (hp : IsUnit p) :
    laurentWidth i p = 0 := by
  obtain ⟨u, rfl⟩ := hp
  have h := laurentWidth_mul i u.ne_zero (u⁻¹).ne_zero
  rw [← Units.val_mul, mul_inv_cancel, Units.val_one, laurentWidth_one] at h
  exact le_antisymm (by linarith [laurentWidth_nonneg i ((u⁻¹ : (LaurentLattice ι K)ˣ) : LaurentLattice ι K)])
    (laurentWidth_nonneg i (u : LaurentLattice ι K))

theorem laurentWidth_associated [IsDomain K] (i : ι) {p q : LaurentLattice ι K} (hp : p ≠ 0)
    (h : Associated p q) : laurentWidth i p = laurentWidth i q := by
  obtain ⟨u, hu⟩ := h
  rw [← hu, laurentWidth_mul i hp u.ne_zero, laurentWidth_eq_zero_of_isUnit i u.isUnit, add_zero]

private theorem supportMaximum_laurentPowerSubstitution (d : (ι →₀ ℤ) →+ ℤ)
    {n : ℕ} (hn : n ≠ 0) {p : LaurentLattice ι K} (hp : p ≠ 0) :
    supportMaximum d (laurentPowerSubstitution n p) = (n : ℤ) * supportMaximum d p := by
  classical
  obtain ⟨a, ha, hda⟩ := exists_eq_supportMaximum d hp
  have hs : (laurentPowerSubstitution n p).support = p.support.image (exponentScale n) :=
    Finsupp.mapDomain_support_of_injective (exponentScale_injective hn) p
  have hscale (a : ι →₀ ℤ) : d (exponentScale n a) = (n : ℤ) * d a := by
    change d (n • a) = _
    rw [map_nsmul, nsmul_eq_mul]
  rw [← hda, ← hscale]
  refine supportMaximum_eq_of_bounds d (hs.symm ▸ Finset.mem_image_of_mem _ ha) ?_
  intro b hb
  rw [hs] at hb
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hb
  rw [hscale, hscale]
  exact mul_le_mul_of_nonneg_left ((le_supportMaximum d hc).trans_eq hda.symm) (by positivity)

/-- Taking nth powers of all Laurent variables scales each coordinate width by n. -/
theorem laurentWidth_laurentPowerSubstitution (i : ι)
    {n : ℕ} (hn : n ≠ 0) {p : LaurentLattice ι K} (hp : p ≠ 0) :
    laurentWidth i (laurentPowerSubstitution n p) = (n : ℤ) * laurentWidth i p := by
  simp only [laurentWidth, supportMaximum_laurentPowerSubstitution _ hn hp, mul_add]


/-- The stabilizer on associate classes consists of the characters that kill
the support differences. -/
theorem characterTwist_associated_iff {p : LaurentLattice ι K} {a : ι →₀ ℤ}
    [IsDomain K] (ha : a ∈ p.support) (χ : Multiplicative (ι →₀ ℤ) →* Kˣ) :
    Associated p (characterTwist χ p) ↔ ∀ b ∈ p.support, χ (.ofAdd (b - a)) = 1 := by
  classical
  constructor
  · rintro ⟨u, hu⟩
    have hp := Finsupp.support_nonempty_iff.mp ⟨a, ha⟩
    have hmax (d : (ι →₀ ℤ) →+ ℤ) : supportMaximum d (u : LaurentLattice ι K) = 0 := by
      have h := supportMaximum_mul d hp u.ne_zero
      rw [hu] at h
      have he : supportMaximum d (characterTwist χ p) = supportMaximum d p := by
        simp [supportMaximum]
      rw [he] at h
      omega
    have hzero (b : ι →₀ ℤ) (hb : b ∈ (u : LaurentLattice ι K).support) : b = 0 := by
      ext i
      have hle := le_supportMaximum (exponentCoordinate i) hb
      have hge := le_supportMaximum (-exponentCoordinate i) hb
      rw [hmax] at hle hge
      change b i ≤ 0 at hle
      change -(b i) ≤ 0 at hge
      change b i = 0
      omega
    have hmono : (u : LaurentLattice ι K) =
        AddMonoidAlgebra.single 0 ((u : LaurentLattice ι K) 0) :=
      Finsupp.eq_single_iff.mpr ⟨fun b hb => Finset.mem_singleton.mpr (hzero b hb), rfl⟩
    have hscalar : characterTwist χ p = ((u : LaurentLattice ι K) 0) • p := by
      calc
        characterTwist χ p = p * AddMonoidAlgebra.single 0 ((u : LaurentLattice ι K) 0) := by
          rw [← hu, ← hmono]
        _ = _ := by
          ext b
          rw [AddMonoidAlgebra.mul_single_apply, sub_zero, Finsupp.smul_apply, smul_eq_mul, mul_comm]
    have hv := congrArg (fun q : LaurentLattice ι K => q a) hscalar
    change characterTwist χ p a = (((u : LaurentLattice ι K) 0) • p) a at hv
    rw [characterTwist_apply, Finsupp.smul_apply, smul_eq_mul, mul_comm ((u : LaurentLattice ι K) 0)] at hv
    have hc := mul_left_cancel₀ (Finsupp.mem_support_iff.mp ha) hv
    apply (characterTwist_eq_smul_iff χ p a).mp
    rw [hc]
    exact hscalar
  · intro h
    have hscalar := (characterTwist_eq_smul_iff χ p a).mpr h
    refine ⟨Units.map (algebraMap K (LaurentLattice ι K)) (χ (.ofAdd a)), ?_⟩
    change p * algebraMap K (LaurentLattice ι K) (χ (.ofAdd a) : K) = characterTwist χ p
    rw [hscalar, Algebra.smul_def, mul_comm]

end Width

section Cardinality

variable {ι K : Type*}

/-- In finite rank the group of power characters has exactly n^rank elements. -/
theorem natCard_laurentPowerCharacters [CommRing K] [IsDomain K] [Finite ι]
    (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity K n] :
    Nat.card (laurentPowerCharacters ι K n) = n ^ Nat.card ι := by
  let ev (χ : laurentPowerCharacters ι K n) (i : ι) : rootsOfUnity n K :=
    ⟨χ.val (.ofAdd (Finsupp.single i 1)), (mem_rootsOfUnity n _).mpr
      (χ.property (.ofAdd (Finsupp.single i 1)))⟩
  have hin : Function.Injective ev := by
    intro χ ψ h
    apply Subtype.ext
    apply character_eq_of_basis
    intro i
    exact congrArg (fun g : ι → rootsOfUnity n K => (g i).val) h
  have hsurj : Function.Surjective ev := by
    intro v
    let q : (ι →₀ ℤ) →+ Additive (rootsOfUnity n K) :=
      Finsupp.liftAddHom fun i => zmultiplesHom _ (Additive.ofMul (v i))
    let χ : Multiplicative (ι →₀ ℤ) →* rootsOfUnity n K := q.toMultiplicative''
    have hχ (a : Multiplicative (ι →₀ ℤ)) : (((χ a).val : Kˣ) ^ n) = 1 :=
      (mem_rootsOfUnity n _).mp (χ a).property
    refine ⟨⟨(rootsOfUnity n K).subtype.comp χ, hχ⟩, funext fun i => ?_⟩
    apply Subtype.ext
    change (χ (.ofAdd (Finsupp.single i 1))).val = (v i).val
    congr 1
    change (q (Finsupp.single i 1)).toMul = v i
    rw [Finsupp.liftAddHom_apply_single]
    change v i ^ (1 : ℤ) = v i
    exact zpow_one _
  rw [Nat.card_congr (Equiv.ofBijective ev ⟨hin, hsurj⟩), Nat.card_fun,
    HasEnoughRootsOfUnity.natCard_rootsOfUnity]

/-- An associate-class stabilizer embeds into the character group of the quotient
by any subgroup generated by differences of support exponents. -/
theorem natCard_laurentPowerStabilizer_le [Field K] [IsAlgClosed K] [CharZero K]
    {n : ℕ} {p : LaurentLattice ι K} {a : ι →₀ ℤ} (ha : a ∈ p.support)
    (D : Set (ι →₀ ℤ)) (hD : ∀ d ∈ D, ∃ b ∈ p.support, d = b - a)
    [Finite ((ι →₀ ℤ) ⧸ AddSubgroup.closure D)] :
    Nat.card {χ : laurentPowerCharacters ι K n //
      Associated p (characterTwist χ.val p)} ≤ Nat.card ((ι →₀ ℤ) ⧸ AddSubgroup.closure D) := by
  let H := AddSubgroup.closure D
  let Q := (ι →₀ ℤ) ⧸ H
  let C := {χ : laurentPowerCharacters ι K n // Associated p (characterTwist χ.val p)}
  have hker (χ : C) : H ≤ χ.val.val.toAdditive''.ker := by
    apply (AddSubgroup.closure_le _).mpr
    intro d hd
    obtain ⟨b, hb, rfl⟩ := hD d hd
    exact (characterTwist_associated_iff ha χ.val.val).mp χ.property b hb
  let lift (χ : C) : Multiplicative Q →* Kˣ :=
    (QuotientAddGroup.lift H χ.val.val.toAdditive'' (hker χ)).toMultiplicative''
  have hin : Function.Injective lift := by
    intro χ ψ h
    apply Subtype.ext
    apply Subtype.ext
    apply MonoidHom.ext
    intro b
    exact congrArg (fun φ : Multiplicative Q →* Kˣ => φ (.ofAdd (b.toAdd : Q))) h
  letI : NeZero ((Monoid.exponent (Multiplicative Q) : ℕ) : K) :=
    ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
  obtain ⟨e⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity (Multiplicative Q) K
  letI : Finite (Multiplicative Q →* Kˣ) := Finite.of_injective e e.injective
  exact (Nat.card_le_card_of_injective lift hin).trans_eq (Nat.card_congr e.toEquiv)

end Cardinality

section Determinant

/-- Leibniz's formula bounds an integer determinant by the product of row bounds
times the number of permutations. -/
theorem natAbs_det_le_factorial_mul_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℤ) (w : ι → ℕ) (h : ∀ i j, (M i j).natAbs ≤ w i) :
    M.det.natAbs ≤ (Fintype.card ι).factorial * ∏ i, w i := by
  have hInt : |M.det| ≤ ((Fintype.card ι).factorial : ℤ) * ∏ i, (w i : ℤ) := by
    rw [Matrix.det_apply']
    calc
      |∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℤ) * ∏ i, M (σ i) i| ≤
          ∑ σ : Equiv.Perm ι, |(Equiv.Perm.sign σ : ℤ) * ∏ i, M (σ i) i| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _σ : Equiv.Perm ι, ∏ i, (w i : ℤ) := by
        apply Finset.sum_le_sum
        intro σ _
        rw [abs_mul, Int.abs_eq_natAbs (Equiv.Perm.sign σ : ℤ), Int.units_natAbs,
          Nat.cast_one, one_mul, Finset.abs_prod]
        calc
          ∏ i, |M (σ i) i| ≤ ∏ i, (w (σ i) : ℤ) := by
            apply Finset.prod_le_prod (fun _ _ => abs_nonneg _)
            intro i _
            rw [Int.abs_eq_natAbs]
            exact_mod_cast h (σ i) i
          _ = ∏ i, (w i : ℤ) := Equiv.prod_comp σ (fun i => (w i : ℤ))
      _ = ((Fintype.card ι).factorial : ℤ) * ∏ i, (w i : ℤ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]
  rw [Int.abs_eq_natAbs] at hInt
  exact_mod_cast hInt

/-- The orbit-size and degree identities force a bound which is independent of
the exponent used in the substitution. -/
theorem factorCount_le_of_width_identities {ι : Type*} [Fintype ι]
    (hrank : 2 ≤ Fintype.card ι) {n m : ℕ} (hn : n ≠ 0) (wf wg : ι → ℕ)
    (horbit : n ^ Fintype.card ι ≤ m * ((Fintype.card ι).factorial * ∏ i, wg i))
    (hwidth : ∀ i, m * wg i = n * wf i) :
    m ≤ (Fintype.card ι).factorial * ∏ i, wf i := by
  let r := Fintype.card ι
  by_cases hm : m = 0
  · simp [hm]
  have hprod : m ^ r * (∏ i, wg i) = n ^ r * ∏ i, wf i := by
    change m ^ (Finset.univ : Finset ι).card * (∏ i, wg i) = n ^ r * ∏ i, wf i
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    calc
      (∏ i, m * wg i) = ∏ i, n * wf i := Finset.prod_congr rfl (fun i _ => hwidth i)
      _ = n ^ r * ∏ i, wf i := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  have hpow : m ^ r ≤ m * (r.factorial * ∏ i, wf i) := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos (Nat.pos_of_ne_zero hn) r)
    calc
      n ^ r * m ^ r ≤ (m * (r.factorial * ∏ i, wg i)) * m ^ r :=
        Nat.mul_le_mul_right _ horbit
      _ = (m * r.factorial) * (m ^ r * ∏ i, wg i) := by ac_rfl
      _ = n ^ r * (m * (r.factorial * ∏ i, wf i)) := by rw [hprod]; ac_rfl
  have he : r = (r - 1) + 1 := by
    have : 2 ≤ r := hrank
    omega
  have hcancel : m ^ (r - 1) ≤ r.factorial * ∏ i, wf i := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero hm)
    rw [← pow_succ, ← he]
    exact hpow.trans_eq (mul_comm _ _)
  have hone : 1 ≤ r - 1 := by
    have : 2 ≤ r := hrank
    omega
  have hself : m ≤ m ^ (r - 1) := by
    simpa only [pow_one] using pow_le_pow_right' (Nat.one_le_iff_ne_zero.mpr hm) hone
  exact hself.trans hcancel

end Determinant

section Differences

variable {ι K : Type*} [CommRing K]

/-- The additive lattice generated by all differences of support exponents. -/
def laurentSupportDifferences (p : LaurentLattice ι K) : AddSubgroup (ι →₀ ℤ) :=
  AddSubgroup.closure {c | ∃ a ∈ p.support, ∃ b ∈ p.support, c = a - b}

theorem laurentSupportDifferences_le_iff (p : LaurentLattice ι K) (H : AddSubgroup (ι →₀ ℤ)) :
    laurentSupportDifferences p ≤ H ↔ ∀ a ∈ p.support, ∀ b ∈ p.support, a - b ∈ H := by
  rw [laurentSupportDifferences, AddSubgroup.closure_le]
  constructor
  · exact fun h a ha b hb => h ⟨a, ha, b, hb, rfl⟩
  · rintro h _ ⟨a, ha, b, hb, rfl⟩
    exact h a ha b hb

theorem laurentSupportDifferences_mul_le (p q : LaurentLattice ι K) :
    laurentSupportDifferences (p * q) ≤ laurentSupportDifferences p ⊔ laurentSupportDifferences q := by
  classical
  apply (laurentSupportDifferences_le_iff _ _).mpr
  intro a ha b hb
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp (AddMonoidAlgebra.support_mul p q ha)
  obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (AddMonoidAlgebra.support_mul p q hb)
  rw [add_sub_add_comm]
  have h₁ : x - u ∈ laurentSupportDifferences p :=
    (laurentSupportDifferences_le_iff _ _).mp le_rfl x hx u hu
  have h₂ : y - v ∈ laurentSupportDifferences q :=
    (laurentSupportDifferences_le_iff _ _).mp le_rfl y hy v hv
  have h₃ : laurentSupportDifferences p ≤ laurentSupportDifferences p ⊔ laurentSupportDifferences q :=
    le_sup_left
  have h₄ : laurentSupportDifferences q ≤ laurentSupportDifferences p ⊔ laurentSupportDifferences q :=
    le_sup_right
  exact AddSubgroup.add_mem _ (h₃ h₁) (h₄ h₂)

@[simp] theorem laurentSupportDifferences_twist (χ : Multiplicative (ι →₀ ℤ) →* Kˣ)
    (p : LaurentLattice ι K) :
    laurentSupportDifferences (characterTwist χ p) = laurentSupportDifferences p := by
  simp [laurentSupportDifferences]

theorem laurentSupportDifferences_eq_bot_of_isUnit [IsDomain K]
    {p : LaurentLattice ι K} (hp : IsUnit p) : laurentSupportDifferences p = ⊥ := by
  apply le_bot_iff.mp
  apply (laurentSupportDifferences_le_iff _ _).mpr
  intro a ha b hb
  have he : a = b := by
    ext i
    have h₁ := le_laurentWidth_of_mem_support i ha hb
    have h₂ := le_laurentWidth_of_mem_support i hb ha
    rw [laurentWidth_eq_zero_of_isUnit i hp] at h₁ h₂
    omega
  rw [he, sub_self]
  exact AddSubgroup.zero_mem _

theorem laurentSupportDifferences_associated [IsDomain K] {p q : LaurentLattice ι K}
    (h : Associated p q) : laurentSupportDifferences p = laurentSupportDifferences q := by
  have aux {a b : LaurentLattice ι K} (h : Associated a b) :
      laurentSupportDifferences b ≤ laurentSupportDifferences a := by
    obtain ⟨u, hu⟩ := h
    rw [← hu]
    exact (laurentSupportDifferences_mul_le a _).trans <| by
      rw [laurentSupportDifferences_eq_bot_of_isUnit u.isUnit, sup_bot_eq]
  exact le_antisymm (aux h.symm) (aux h)

theorem laurentSupportDifferences_prod_le [Nontrivial K] {s : Multiset (LaurentLattice ι K)}
    {H : AddSubgroup (ι →₀ ℤ)} (h : ∀ p ∈ s, laurentSupportDifferences p ≤ H) :
    laurentSupportDifferences s.prod ≤ H := by
  induction s using Multiset.induction_on with
  | empty =>
    apply (laurentSupportDifferences_le_iff _ _).mpr
    simp only [Multiset.prod_zero, AddMonoidAlgebra.support_one, Finset.mem_zero]
    intro a ha b hb
    rw [ha, hb, sub_self]
    exact H.zero_mem
  | cons p s ih =>
    rw [Multiset.prod_cons]
    exact (laurentSupportDifferences_mul_le p s.prod).trans
      (sup_le (h p (Multiset.mem_cons_self _ _)) (ih fun q hq => h q (Multiset.mem_cons_of_mem hq)))

/-- If the support generates the base lattice and contains zero, the differences
after power substitution contain the entire scaled lattice. -/
theorem nsmul_mem_laurentSupportDifferences_powerSubstitution {n : ℕ} (hn : n ≠ 0)
    {p : LaurentLattice ι K} (hp : (0 : ι →₀ ℤ) ∈ p.support)
    (hgen : AddSubgroup.closure (p.support : Set (ι →₀ ℤ)) = ⊤) (a : ι →₀ ℤ) :
    n • a ∈ laurentSupportDifferences (laurentPowerSubstitution n p) := by
  classical
  let H := laurentSupportDifferences (laurentPowerSubstitution n p)
  have hsupp : (laurentPowerSubstitution n p).support = p.support.image (exponentScale n) :=
    Finsupp.mapDomain_support_of_injective (exponentScale_injective hn) p
  have hspan : AddSubgroup.closure (p.support : Set (ι →₀ ℤ)) ≤ H.comap (exponentScale n) := by
    apply (AddSubgroup.closure_le _).mpr
    intro b hb
    have hb' : exponentScale n b ∈ (laurentPowerSubstitution n p).support :=
      hsupp.symm ▸ Finset.mem_image_of_mem _ hb
    have h0 : (0 : ι →₀ ℤ) ∈ (laurentPowerSubstitution n p).support := by
      rw [hsupp, ← map_zero (exponentScale n)]
      exact Finset.mem_image_of_mem _ hp
    simpa only [AddSubgroup.mem_comap, sub_zero] using
      ((laurentSupportDifferences_le_iff _ _).mp le_rfl _ hb' _ h0)
  apply hspan
  rw [hgen]
  trivial

private def rationalizeExponent (ι : Type*) : (ι →₀ ℤ) →+ (ι →₀ ℚ) :=
  Finsupp.mapRange.addMonoidHom (Int.castAddHom ℚ)

private theorem supportDifference_span_top {p : LaurentLattice ι K} {a : ι →₀ ℤ}
    {n : ℕ} (hn : n ≠ 0)
    (hd : ∀ e : ι →₀ ℤ, n • e ∈ laurentSupportDifferences p) :
    Submodule.span ℚ {d : ι →₀ ℚ | ∃ b ∈ p.support, d = rationalizeExponent ι (b - a)} = ⊤ := by
  classical
  let W := Submodule.span ℚ {d : ι →₀ ℚ | ∃ b ∈ p.support, d = rationalizeExponent ι (b - a)}
  have hle : laurentSupportDifferences p ≤ W.toAddSubgroup.comap (rationalizeExponent ι) := by
    apply (laurentSupportDifferences_le_iff _ _).mpr
    intro u hu v hv
    have h₁ : rationalizeExponent ι (u - a) ∈ W := Submodule.subset_span ⟨u, hu, rfl⟩
    have h₂ : rationalizeExponent ι (v - a) ∈ W := Submodule.subset_span ⟨v, hv, rfl⟩
    change rationalizeExponent ι (u - v) ∈ W
    rw [show u - v = (u - a) - (v - a) by abel, map_sub]
    exact W.sub_mem h₁ h₂
  apply top_le_iff.mp
  rw [← (Finsupp.basisSingleOne : Basis ι ℚ (ι →₀ ℚ)).span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  let e : ι →₀ ℤ := Finsupp.single i 1
  have hne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have he : rationalizeExponent ι (n • e) ∈ W := hle (hd e)
  rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ] at he
  have he' := W.smul_mem (n : ℚ)⁻¹ he
  rwa [smul_smul, inv_mul_cancel₀ hne, one_smul,
    show rationalizeExponent ι e = Finsupp.basisSingleOne i by
      simp [rationalizeExponent, e, Finsupp.basisSingleOne]] at he'

end Differences

/-- A full-rank support difference lattice bounds the stabilizer in terms of
coordinate widths alone. -/
theorem natCard_laurentPowerStabilizer_le_width {ι K : Type*} [Fintype ι]
    [Field K] [IsAlgClosed K] [CharZero K]
    {n : ℕ} (hn : n ≠ 0) {p : LaurentLattice ι K} {a : ι →₀ ℤ} (ha : a ∈ p.support)
    (hd : ∀ e : ι →₀ ℤ, n • e ∈ laurentSupportDifferences p) :
    Nat.card {χ : laurentPowerCharacters ι K n //
      Associated p (characterTwist χ.val p)} ≤
        (Fintype.card ι).factorial * ∏ i, (laurentWidth i p).toNat := by
  classical
  let bQ : Basis ι ℚ (ι →₀ ℚ) := Finsupp.basisSingleOne
  let b₀ := Basis.ofSpan (supportDifference_span_top (a := a) hn hd).ge
  let b := b₀.reindex (b₀.indexEquiv bQ)
  have hb (i : ι) : ∃ e ∈ p.support, b i = rationalizeExponent ι (e - a) := by
    apply Basis.ofSpan_subset (supportDifference_span_top (a := a) hn hd).ge
    exact ⟨(b₀.indexEquiv bQ).symm i, by simp [b, b₀]⟩
  choose e hem he using hb
  let v (i : ι) := e i - a
  have hbv : (fun i => rationalizeExponent ι (v i)) = b := funext fun i => (he i).symm
  have hv : LinearIndependent ℤ v := by
    apply LinearIndependent.of_comp (rationalizeExponent ι).toIntLinearMap
    change LinearIndependent ℤ (fun i => rationalizeExponent ι (v i))
    rw [hbv]
    exact b.linearIndependent.restrict_scalars' ℤ
  let D := Set.range v
  let W := Submodule.span ℤ D
  let bW : Basis ι ℤ W := Basis.span hv
  let bZ : Basis ι ℤ (ι →₀ ℤ) := Finsupp.basisSingleOne
  let M : Matrix ι ι ℤ := fun i j => v j i
  have hW : W.toAddSubgroup = AddSubgroup.closure D := Submodule.span_int_eq_addSubgroup_closure D
  have hdetZ : bZ.det (fun i => (bW i : ι →₀ ℤ)) = M.det := by
    rw [Basis.det_apply]
    congr 1
    ext i j
    exact congrArg (fun x : ι →₀ ℤ => x i) (Basis.span_apply hv j)
  have hcard : Nat.card ((ι →₀ ℤ) ⧸ AddSubgroup.closure D) = M.det.natAbs := by
    rw [← hW, ← AddSubgroup.index_eq_card, AddSubgroup.index_eq_natAbs_det bZ W.toAddSubgroup bW]
    change (bZ.det (fun i => (bW i : ι →₀ ℤ))).natAbs = _
    rw [hdetZ]
  have hdetQ : (Int.castRingHom ℚ) M.det = bQ.det b := by
    rw [RingHom.map_det, Basis.det_apply]
    congr 1
    ext i j
    change (v j i : ℚ) = b j i
    exact congrArg (fun x : ι →₀ ℚ => x i) (congrFun hbv j)
  have hm : M.det ≠ 0 := by
    intro h
    apply (bQ.isUnit_det b).ne_zero
    rw [← hdetQ, h, map_zero]
  letI : Finite ((ι →₀ ℤ) ⧸ AddSubgroup.closure D) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact Int.natAbs_ne_zero.mpr hm)
  have hd' (d : ι →₀ ℤ) (hd : d ∈ D) : ∃ z ∈ p.support, d = z - a := by
    obtain ⟨i, rfl⟩ := hd
    exact ⟨e i, hem i, rfl⟩
  apply (natCard_laurentPowerStabilizer_le ha D hd').trans
  rw [hcard]
  apply natAbs_det_le_factorial_mul_prod
  intro i j
  have h₁ := le_laurentWidth_of_mem_support i (hem j) ha
  have h₂ := le_laurentWidth_of_mem_support i ha (hem j)
  have hx : |M i j| ≤ laurentWidth i p := by
    apply abs_le.mpr
    change -(laurentWidth i p) ≤ e j i - a i ∧ e j i - a i ≤ laurentWidth i p
    omega
  rw [Int.abs_eq_natAbs, ← Int.toNat_of_nonneg (laurentWidth_nonneg i p)] at hx
  exact_mod_cast hx







section OrbitCount

variable {ι K : Type*} [CommRing K]

private def laurentPowerAssociatesAction (n : ℕ) :
    MulAction (laurentPowerCharacters ι K n) (Associates (LaurentLattice ι K)) := by
  letI : MulSemiringAction (laurentPowerCharacters ι K n) (LaurentLattice ι K) :=
    laurentPowerCharacterAction n
  let act (χ : laurentPowerCharacters ι K n) :
      Associates (LaurentLattice ι K) → Associates (LaurentLattice ι K) :=
    Quotient.map (χ • ·) (fun _ _ h =>
      (show Associated _ _ from h).map (characterTwist χ.val))
  refine { smul := act, one_smul := ?_, mul_smul := ?_ }
  · intro x
    refine Quotient.inductionOn x (fun p => ?_)
    change Associates.mk (1 • p) = Associates.mk p
    rw [one_smul]
  · intro χ ψ x
    refine Quotient.inductionOn x (fun p => ?_)
    change Associates.mk ((χ * ψ) • p) = Associates.mk (χ • (ψ • p))
    rw [mul_smul]

/-- The orbit of an irreducible divisor is contained in the associated classes
appearing in any irreducible factorization of the substituted polynomial. -/
theorem power_le_factorCount_mul_stabilizer [IsDomain K] [Fintype ι]
    [UniqueFactorizationMonoid (LaurentLattice ι K)] {n : ℕ} [NeZero n]
    [HasEnoughRootsOfUnity K n] {p g : LaurentLattice ι K} (s : Multiset (LaurentLattice ι K))
    (hs : ∀ f ∈ s, Irreducible f) (hprod : Associated s.prod (laurentPowerSubstitution n p))
    (hg : g ∈ s) :
    n ^ Fintype.card ι ≤ s.card * Nat.card {χ : laurentPowerCharacters ι K n //
      Associated g (characterTwist χ.val g)} := by
  classical
  let A := laurentPowerCharacters ι K n
  letI : Finite A := laurentPowerCharacters_finite n
  letI : MulAction A (Associates (LaurentLattice ι K)) := laurentPowerAssociatesAction n
  let a := Associates.mk g
  let S := MulAction.stabilizer A a
  let C := {χ : A // Associated g (characterTwist χ.val g)}
  have hstab : Nat.card S = Nat.card C := by
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro χ
    change Associates.mk (characterTwist χ.val g) = Associates.mk g ↔
      Associated g (characterTwist χ.val g)
    exact Associates.mk_eq_mk_iff_associated.trans ⟨Associated.symm, Associated.symm⟩
  let T := s.toFinset.image Associates.mk
  have horbit : MulAction.orbit A a ⊆ (T : Set _) := by
    rintro _ ⟨χ, rfl⟩
    let t := characterTwist χ.val g
    have ht : Prime t := UniqueFactorizationMonoid.irreducible_iff_prime.mp
      ((characterTwistEquiv χ.val).toMulEquiv.irreducible_iff.mpr (hs g hg))
    have hdiv : t ∣ laurentPowerSubstitution n p :=
      (characterTwist_laurentPowerSubstitution (NeZero.ne _) χ p) ▸
        map_dvd (characterTwist χ.val) ((Multiset.dvd_prod hg).trans hprod.dvd)
    obtain ⟨q, hq, htq⟩ := ht.exists_mem_multiset_dvd (hdiv.trans hprod.symm.dvd)
    change Associates.mk t ∈ T
    exact Finset.mem_image.mpr ⟨q, Multiset.mem_toFinset.mpr hq,
      Associates.mk_eq_mk_iff_associated.mpr
        (ht.associated_of_dvd (UniqueFactorizationMonoid.irreducible_iff_prime.mp (hs q hq)) htq).symm⟩
  have hcard : S.index ≤ s.card := by
    rw [MulAction.index_stabilizer]
    calc
      (MulAction.orbit A a).ncard ≤ (T : Set _).ncard :=
        Set.ncard_le_ncard horbit (Finset.finite_toSet T)
      _ = T.card := Set.ncard_coe_Finset _
      _ ≤ s.toFinset.card := Finset.card_image_le
      _ ≤ s.card := s.toFinset_card_le
  rw [← Nat.card_eq_fintype_card, ← natCard_laurentPowerCharacters (K := K),
    ← S.index_mul_card, hstab]
  exact Nat.mul_le_mul_right _ hcard

end OrbitCount


section FactorCount

variable {ι K : Type*} [Field K] [IsAlgClosed K] [CharZero K] [Fintype ι]
  [UniqueFactorizationMonoid (LaurentLattice ι K)]

omit [IsAlgClosed K] [CharZero K] [Fintype ι] [UniqueFactorizationMonoid (LaurentLattice ι K)] in
private theorem laurentWidth_prod_eq_card_mul (i : ι) {s : Multiset (LaurentLattice ι K)} {w : ℤ}
    (hn : ∀ p ∈ s, p ≠ 0) (hw : ∀ p ∈ s, laurentWidth i p = w) :
    laurentWidth i s.prod = (s.card : ℤ) * w := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons p s ih =>
    have htail : ∀ q ∈ s, q ≠ 0 := fun q hq => hn q (Multiset.mem_cons_of_mem hq)
    have hprod : s.prod ≠ 0 := Multiset.prod_ne_zero fun hz => htail 0 hz rfl
    rw [Multiset.prod_cons, laurentWidth_mul i (hn p (Multiset.mem_cons_self _ _)) hprod,
      hw p (Multiset.mem_cons_self _ _), ih htail (fun q hq => hw q (Multiset.mem_cons_of_mem hq)),
      Multiset.card_cons, Nat.cast_add, Nat.cast_one]
    ring

/-- The number of irreducible factors, counted with multiplicity, is bounded
independently of the power substitution. -/
theorem laurentPowerSubstitution_irreducibleFactorCount_le (hrank : 2 ≤ Fintype.card ι)
    {p : LaurentLattice ι K} (hp : Irreducible p) (hp0 : (0 : ι →₀ ℤ) ∈ p.support)
    (hgen : AddSubgroup.closure (p.support : Set (ι →₀ ℤ)) = ⊤)
    {n : ℕ} (hn : n ≠ 0) (s : Multiset (LaurentLattice ι K))
    (hs : ∀ g ∈ s, Irreducible g) (hprod : Associated s.prod (laurentPowerSubstitution n p)) :
    s.card ≤ (Fintype.card ι).factorial * ∏ i, (laurentWidth i p).toNat := by
  classical
  by_cases hs0 : s = 0
  · simp [hs0]
  obtain ⟨g, hg⟩ := Multiset.exists_mem_of_ne_zero hs0
  letI : NeZero n := ⟨hn⟩
  letI : NeZero (n : K) := ⟨Nat.cast_ne_zero.mpr hn⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K n
  have hassoc (q : LaurentLattice ι K) (hq : q ∈ s) :
      ∃ χ : laurentPowerCharacters ι K n, Associated q (characterTwist χ.val g) :=
    laurentPowerSubstitution_associated_twist hn (hζ.isUnit_unit (Nat.pos_of_ne_zero hn)) hp
      (hs g hg) (hs q hq) ((Multiset.dvd_prod hg).trans hprod.dvd)
      ((Multiset.dvd_prod hq).trans hprod.dvd)
  have hD : laurentSupportDifferences (laurentPowerSubstitution n p) ≤ laurentSupportDifferences g := by
    rw [← laurentSupportDifferences_associated hprod]
    apply laurentSupportDifferences_prod_le
    intro q hq
    obtain ⟨χ, hχ⟩ := hassoc q hq
    rw [laurentSupportDifferences_associated hχ, laurentSupportDifferences_twist]
  have hfull (e : ι →₀ ℤ) : n • e ∈ laurentSupportDifferences g :=
    hD (nsmul_mem_laurentSupportDifferences_powerSubstitution hn hp0 hgen e)
  obtain ⟨a, ha⟩ := Finsupp.support_nonempty_iff.mpr (hs g hg).ne_zero
  have hbound := natCard_laurentPowerStabilizer_le_width hn ha hfull
  have horbit := (power_le_factorCount_mul_stabilizer s hs hprod hg).trans (Nat.mul_le_mul_left _ hbound)
  apply factorCount_le_of_width_identities hrank hn _ _ horbit
  intro i
  have hwidth_q (q : LaurentLattice ι K) (hq : q ∈ s) : laurentWidth i q = laurentWidth i g := by
    obtain ⟨χ, hχ⟩ := hassoc q hq
    rw [laurentWidth_associated i (hs q hq).ne_zero hχ, laurentWidth_characterTwist]
  have hs_prod : s.prod ≠ 0 := Multiset.prod_ne_zero fun hz => (hs 0 hz).ne_zero rfl
  have hi : (s.card : ℤ) * laurentWidth i g = (n : ℤ) * laurentWidth i p := by
    rw [← laurentWidth_prod_eq_card_mul i (fun q hq => (hs q hq).ne_zero) hwidth_q,
      laurentWidth_associated i hs_prod hprod, laurentWidth_laurentPowerSubstitution i hn hp.ne_zero]
  rw [← Int.toNat_of_nonneg (laurentWidth_nonneg i g),
    ← Int.toNat_of_nonneg (laurentWidth_nonneg i p)] at hi
  exact_mod_cast hi

omit [IsAlgClosed K] [CharZero K] [Fintype ι] in
private theorem exists_irreducible_refinement
    (s : Multiset (LaurentLattice ι K)) (hn : ∀ p ∈ s, p ≠ 0) (hu : ∀ p ∈ s, ¬IsUnit p) :
    ∃ t : Multiset (LaurentLattice ι K),
      (∀ p ∈ t, Irreducible p) ∧ Associated t.prod s.prod ∧ s.card ≤ t.card := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | cons p s ih =>
    obtain ⟨sp, hsp, hsp_prod⟩ := UniqueFactorizationMonoid.exists_prime_factors p
      (hn p (Multiset.mem_cons_self _ _))
    obtain ⟨ss, hss, hss_prod, hss_card⟩ := ih
      (fun q hq => hn q (Multiset.mem_cons_of_mem hq))
      (fun q hq => hu q (Multiset.mem_cons_of_mem hq))
    have hsp_card : 0 < sp.card := by
      apply Nat.pos_of_ne_zero
      intro h
      have hs0 : sp = 0 := Multiset.card_eq_zero.mp h
      apply hu p (Multiset.mem_cons_self _ _)
      exact associated_one_iff_isUnit.mp (by simpa only [hs0, Multiset.prod_zero] using hsp_prod.symm)
    refine ⟨sp + ss, ?_, ?_, ?_⟩
    · intro q hq
      exact (Multiset.mem_add.mp hq).elim (fun h => (hsp q h).irreducible) (hss q)
    · rw [Multiset.prod_add, Multiset.prod_cons]
      exact hsp_prod.mul_mul hss_prod
    · simp only [Multiset.card_add, Multiset.card_cons]
      omega

/-- Uniform boundedness of factorization lengths after substituting any
positive power into every variable of a full-rank Laurent irreducible. -/
theorem laurentPowerSubstitution_factorCount_le (hrank : 2 ≤ Fintype.card ι)
    {p : LaurentLattice ι K} (hp : Irreducible p) (hp0 : (0 : ι →₀ ℤ) ∈ p.support)
    (hgen : AddSubgroup.closure (p.support : Set (ι →₀ ℤ)) = ⊤)
    {n : ℕ} (hn : n ≠ 0) (s : Multiset (LaurentLattice ι K))
    (hs : ∀ g ∈ s, ¬IsUnit g) (hprod : Associated s.prod (laurentPowerSubstitution n p)) :
    s.card ≤ (Fintype.card ι).factorial * ∏ i, (laurentWidth i p).toNat := by
  have hp' : laurentPowerSubstitution n p ≠ 0 := fun h =>
    hp.ne_zero ((laurentPowerSubstitution_injective hn) (h.trans (map_zero _).symm))
  have hs' : ∀ g ∈ s, g ≠ 0 := by
    intro g hg h
    have hz := (Multiset.dvd_prod hg).trans hprod.dvd
    apply hp'
    simpa only [h, zero_dvd_iff] using hz
  obtain ⟨t, ht, ht_prod, hle⟩ := exists_irreducible_refinement s hs' hs
  exact hle.trans (laurentPowerSubstitution_irreducibleFactorCount_le hrank hp hp0 hgen hn t ht
    (ht_prod.trans hprod))

end FactorCount

end

end EValuesFactorization
