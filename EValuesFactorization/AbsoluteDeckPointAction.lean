import EValuesFactorization.AbsolutePolynomialDeckTorsor
import WideE.GaloisTorsor
import WideE.HopfPointGroup

/-! Points of the absolute torsor chart and their action on the original ring. -/

noncomputable section

open WideE
open scoped TensorProduct Polynomial BigOperators

namespace EValuesFactorization

variable {k H ι : Type*} [Field k] [CommRing H] [Algebra k H]
  [Fintype ι] [DecidableEq ι]

local notation "M" => ι → H[X]

/-- Choose a cyclic branch, a logarithmic shift and a relative group point. -/
def polynomialDeckPoint (i : ι) (x : k) (p : H →ₐ[k] k) : M →ₐ[k] k :=
  (Polynomial.eval₂AlgHom' p x fun _ => Commute.all _ _).comp (Pi.evalAlgHom k (fun _ : ι => H[X]) i)

/-- The branches, together with the relative point and the additive scalar,
exhaust all rational points of the absolute coordinate chart. -/
theorem exists_polynomialDeckPoint (r : M →ₐ[k] k) :
    ∃ (i : ι) (x : k) (p : H →ₐ[k] k), r = polynomialDeckPoint i x p := by
  let e (i : ι) : M := Pi.single i 1
  have hSum : ∑ i, e i = 1 := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp [e]
    · intro i _ hi
      simp [e, Pi.single_apply, Ne.symm hi]
    · simp
  have hSome : ∃ i, r (e i) ≠ 0 := by
    by_contra! h
    have h₁ := congrArg r hSum
    simp only [map_sum, h, Finset.sum_const_zero, map_one, zero_ne_one] at h₁
  obtain ⟨i, hi⟩ := hSome
  have hIdem : IsIdempotentElem (e i) := by
    funext j
    by_cases h : j = i <;> simp [e, Pi.single_apply, h]
  have hi₁ : r (e i) = 1 := (IsIdempotentElem.iff_eq_zero_or_one.mp (hIdem.map r)).resolve_left hi
  let c : H[X] →ₐ[k] M := Pi.algHom k (fun _ : ι => H[X]) (fun _ => AlgHom.id k H[X])
  let u := r.comp c
  let p := u.comp (IsScalarTower.toAlgHom k H H[X])
  let x := u (Polynomial.X : H[X])
  have hr : r = u.comp (Pi.evalAlgHom k (fun _ : ι => H[X]) i) := by
    apply AlgHom.ext
    intro f
    have h : f * e i = c (f i) * e i := by
      funext j
      by_cases hj : j = i
      · subst j
        rfl
      · change f j * e i j = f i * e i j
        simp [e, Pi.single_apply, hj]
    have h' := congrArg r h
    rw [map_mul, map_mul, hi₁, mul_one, mul_one] at h'
    exact h'
  have hu : u = Polynomial.eval₂AlgHom' p x (fun _ => Commute.all _ _) := by
    apply AlgHom.coe_ringHom_injective
    apply Polynomial.ringHom_ext
    · intro a
      change u (Polynomial.C a) = Polynomial.eval₂ p.toRingHom x (Polynomial.C a)
      rw [Polynomial.eval₂_C]
      rfl
    · change u Polynomial.X = Polynomial.eval₂ p.toRingHom x Polynomial.X
      rw [Polynomial.eval₂_X]
  exact ⟨i, x, p, hr.trans (congrArg (fun u' => u'.comp (Pi.evalAlgHom k (fun _ : ι => H[X]) i)) hu)⟩

/-- The branch and the two points in the polynomial chart are uniquely
determined by their joint evaluation. -/
def polynomialDeckPointEquiv : ((H →ₐ[k] k) × (ι × k)) ≃ (M →ₐ[k] k) := by
  let f (z : (H →ₐ[k] k) × (ι × k)) := polynomialDeckPoint z.2.1 z.2.2 z.1
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨p, i, x⟩ ⟨r, j, y⟩ h
    have hij : i = j := by
      by_contra hn
      let a : M := Pi.single i 1
      have he := AlgHom.congr_fun h a
      change (Polynomial.eval₂AlgHom' p x (fun _ => Commute.all _ _)) (a i) =
        (Polynomial.eval₂AlgHom' r y (fun _ => Commute.all _ _)) (a j) at he
      simpa only [a, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hn), map_one, map_zero, one_ne_zero] using he
    subst j
    have hxy : x = y := by
      have he := AlgHom.congr_fun h (fun _ => (Polynomial.X : H[X]))
      change Polynomial.eval₂ p.toRingHom x Polynomial.X = Polynomial.eval₂ r.toRingHom y Polynomial.X at he
      simpa only [Polynomial.eval₂_X] using he
    subst y
    have hpr : p = r := by
      apply AlgHom.ext
      intro a
      have he := AlgHom.congr_fun h (fun _ => Polynomial.C a)
      change Polynomial.eval₂ p.toRingHom x (Polynomial.C a) = Polynomial.eval₂ r.toRingHom x (Polynomial.C a) at he
      rw [Polynomial.eval₂_C, Polynomial.eval₂_C] at he
      exact he
    rw [hpr]
  · intro r
    obtain ⟨i, x, p, h⟩ := exists_polynomialDeckPoint r
    exact ⟨⟨p, i, x⟩, h.symm⟩

section Action

variable {B S G : Type*} [CommRing B] [CommRing S] [CommRing G]
  [Algebra k B] [Algebra k S] [Algebra B S] [IsScalarTower k B S] [HopfAlgebra k G]

local notation "J" => S ⊗[k] H

set_option maxHeartbeats 950000 in
/-- The selected absolute group point acts by the corresponding deck step
followed on coordinates by the old relative coaction. -/
theorem polynomialDeckPoint_action
    (T : AffineHopfTorsor k B S G) (j : M ≃ₐ[k] G)
    (E : (S ⊗[B] S) ≃ₐ[S] (ι → J[X]))
    (hMark : ∀ h : M, E (T.chart ((1 : S) ⊗ₜ[k] j h)) = polynomialDeckScalarExtension ((1 : S) ⊗ₜ[k] h))
    (g : ι → k → S →ₐ[k] S) (ρ : S →ₐ[k] J)
    (hE : ∀ (a b : S) (i : ι) (x : k),
      (E (a ⊗ₜ[B] b) i).eval (algebraMap k J x) = (a ⊗ₜ[k] (1 : H)) * ρ (g i x b))
    (i : ι) (x : k) (p : H →ₐ[k] k) (s : S) :
    T.actPoint (AlgHom.id B S)
      ((Algebra.ofId k S).comp ((polynomialDeckPoint i x p).comp j.symm.toAlgHom)) s =
      tensorPoint (AlgHom.id k S) ((Algebra.ofId k S).comp p) (ρ (g i x s)) := by
  let v : M →ₐ[k] H := ((Polynomial.aeval (algebraMap k H x) : H[X] →ₐ[H] H).restrictScalars k).comp
    (Pi.evalAlgHom k (fun _ : ι => H[X]) i)
  let F : S ⊗[k] G →ₐ[S] (ι → J[X]) :=
    polynomialDeckScalarExtension.toAlgHom.comp (Algebra.TensorProduct.map (AlgHom.id S S) j.symm.toAlgHom)
  have hFull : (T.chart.trans E).toAlgHom = F := by
    apply Algebra.TensorProduct.ext
    · apply AlgHom.ext
      intro a
      exact ((T.chart.trans E).commutes a).trans (F.commutes a).symm
    · apply AlgHom.ext
      intro b
      change E (T.chart ((1 : S) ⊗ₜ[k] b)) = polynomialDeckScalarExtension ((1 : S) ⊗ₜ[k] j.symm b)
      simpa only [AlgEquiv.apply_symm_apply] using hMark (j.symm b)
  let f : G →ₐ[k] H := v.comp j.symm.toAlgHom
  have hF (z : S ⊗[k] G) :
      (E (T.chart z) i).eval (algebraMap k J x) = Algebra.TensorProduct.map (AlgHom.id k S) f z := by
    rw [show E (T.chart z) = F z from AlgHom.congr_fun hFull z]
    change (polynomialDeckScalarExtension (Algebra.TensorProduct.map (AlgHom.id k S) j.symm.toAlgHom z) i).eval
      (algebraMap k J x) = _
    rw [polynomialDeckScalarExtension_eval]
    change ((Algebra.TensorProduct.map (AlgHom.id k S) v).comp
      (Algebra.TensorProduct.map (AlgHom.id k S) j.symm.toAlgHom)) z = _
    rw [← Algebra.TensorProduct.map_comp, AlgHom.id_comp]
  have hCoact : T.chart (T.coaction s) = (1 : S) ⊗ₜ[B] s := by
    apply T.chart.symm.injective
    rw [AlgEquiv.symm_apply_apply, T.chart_symm_apply, ← Algebra.TensorProduct.one_def, one_mul]
  have hv : p.comp v = polynomialDeckPoint i x p := by
    apply AlgHom.ext
    intro z
    change p.toRingHom ((z i).eval (algebraMap k H x)) = (z i).eval₂ p.toRingHom x
    rw [← Polynomial.eval₂_hom, show p.toRingHom (algebraMap k H x) = x from p.commutes x]
  have hP : (tensorPoint (AlgHom.id k S) ((Algebra.ofId k S).comp p)).comp
      (Algebra.TensorProduct.map (AlgHom.id k S) f) =
      tensorPoint (AlgHom.id k S) ((Algebra.ofId k S).comp ((polynomialDeckPoint i x p).comp j.symm.toAlgHom)) := by
    apply Algebra.TensorProduct.ext'
    intro a b
    simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, tensorPoint_tmul]
    exact congrArg (fun y : k => a * algebraMap k S y) (AlgHom.congr_fun hv (j.symm b))
  have hs := hF (T.coaction s)
  rw [hCoact, hE, ← Algebra.TensorProduct.one_def, one_mul] at hs
  change tensorPoint (AlgHom.id k S) ((Algebra.ofId k S).comp ((polynomialDeckPoint i x p).comp j.symm.toAlgHom))
    (T.coaction s) = _
  exact (AlgHom.congr_fun hP (T.coaction s)).symm.trans
    (congrArg (tensorPoint (AlgHom.id k S) ((Algebra.ofId k S).comp p)) hs.symm)

end Action

section Endomorphisms

variable {B S G : Type*} [CommRing B] [CommRing S] [CommRing G]
  [Algebra k B] [Algebra k S] [Algebra B S] [IsScalarTower k B S] [HopfAlgebra k G]

local instance absoluteDeckEndomorphismPointGroup : Group (G →ₐ[k] k) := hopfPointGroup

/-- Evaluating the coaction at a constant point acts on the torsor algebra,
with composition equal to the Hopf point product. -/
def affineTorsorPointEndomorphism (T : AffineHopfTorsor k B S G) :
    (G →ₐ[k] k) →* (S →ₐ[B] S) where
  toFun p := T.actPoint (AlgHom.id B S) ((Algebra.ofId k S).comp p)
  map_one' := by
    change T.actPoint (AlgHom.id B S) ((Algebra.ofId k S).comp (Bialgebra.counitAlgHom k G)) = AlgHom.id B S
    exact T.actPoint_one (AlgHom.id B S)
  map_mul' p q := by
    let c := Algebra.ofId k S
    let a := T.actPoint (AlgHom.id B S) (c.comp p)
    let b := T.actPoint (AlgHom.id B S) (c.comp q)
    change T.actPoint (AlgHom.id B S) (c.comp (hopfPointMul p q)) = a.comp b
    rw [hopfPointMul_postcompose, ← T.actPoint_mul]
    have h : (a.restrictScalars k).comp (c.comp q) = c.comp q := by
      apply AlgHom.ext
      intro t
      exact (a.restrictScalars k).commutes (q t)
    have he := T.postcompose_actPoint a (AlgHom.id B S) (c.comp q)
    change a.comp b = T.actPoint (a.comp (AlgHom.id B S)) ((a.restrictScalars k).comp (c.comp q)) at he
    rw [AlgHom.comp_id, h] at he
    exact he.symm

theorem affineTorsorPointEndomorphism_injective [Nontrivial S]
    (T : AffineHopfTorsor k B S G) : Function.Injective (affineTorsorPointEndomorphism T) := by
  intro p q hpq
  have h := T.actPoint_injective (AlgHom.id B S) hpq
  apply AlgHom.ext
  intro t
  exact (algebraMap k S).injective (AlgHom.congr_fun h t)

end Endomorphisms

end EValuesFactorization
