import Mathlib.RingTheory.Bialgebra.Hom

/-! Consecutive maps of a countable Hopf tower determine all its transitions. -/

namespace EValuesFactorization

noncomputable section

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
  {H : ℕ → Type*} [∀ n, CommRing (H n)] [∀ n, Bialgebra k (H n)]
  (f : ∀ n, H n →ₐc[k] H (n + 1))

/-- Compose the successor maps up to the requested later stage. -/
def bialgHomTowerTransition (n m : ℕ) (h : n ≤ m) : H n →ₐc[k] H m :=
  Nat.leRecOn h (@fun i u => (f i).comp u) (BialgHom.id k (H n))

@[simp] theorem bialgHomTowerTransition_self (n : ℕ) :
    bialgHomTowerTransition f n n le_rfl = BialgHom.id k (H n) := by
  rw [bialgHomTowerTransition, Nat.leRecOn_self]

theorem bialgHomTowerTransition_succ {n m : ℕ} (h : n ≤ m) :
    bialgHomTowerTransition f n (m + 1) (Nat.le_succ_of_le h) =
      (f m).comp (bialgHomTowerTransition f n m h) := by
  simp [bialgHomTowerTransition, Nat.leRecOn_succ h]

theorem bialgHomTowerTransition_comp {n m l : ℕ} (hnm : n ≤ m) (hml : m ≤ l) :
    (bialgHomTowerTransition f m l hml).comp (bialgHomTowerTransition f n m hnm) =
      bialgHomTowerTransition f n l (hnm.trans hml) := by
  induction l, hml using Nat.le_induction with
  | base => rw [bialgHomTowerTransition_self, BialgHom.id_comp]
  | succ l hl ih => rw [bialgHomTowerTransition_succ f hl, BialgHom.comp_assoc, ih,
      ← bialgHomTowerTransition_succ f (hnm.trans hl)]

/-- To compare embeddings on every transition it is enough to compare the
embeddings at consecutive stages. -/
theorem algHom_comp_bialgHomTowerTransition
    (j : ∀ n, H n →ₐ[k] A)
    (h : ∀ n, (j (n + 1)).comp (f n : H n →ₐ[k] H (n + 1)) = j n)
    {n m : ℕ} (hnm : n ≤ m) :
    (j m).comp (bialgHomTowerTransition f n m hnm : H n →ₐ[k] H m) = j n := by
  induction m, hnm using Nat.le_induction with
  | base => rw [bialgHomTowerTransition_self, BialgHom.id_toAlgHom, AlgHom.comp_id]
  | succ m hm ih =>
    rw [bialgHomTowerTransition_succ f hm, BialgHom.comp_toAlgHom, ← AlgHom.comp_assoc, h, ih]

end

end EValuesFactorization
