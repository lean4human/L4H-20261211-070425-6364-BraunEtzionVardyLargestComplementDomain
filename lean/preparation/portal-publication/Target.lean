import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (F : Type) [Field F] [Finite F] (n : ℕ),
    let ProjectiveSpace := Submodule F (Fin n → F)
    let rank : ProjectiveSpace → ℕ := fun X => Module.finrank F ↥X
    let distance : ProjectiveSpace → ProjectiveSpace → ℤ := fun X Y =>
      (rank X : ℤ) + (rank Y : ℤ) - 2 * (rank (X ⊓ Y) : ℤ)
    let orthogonalDomain : Set ProjectiveSpace :=
      {X | ∀ y : Fin n → F, y ∈ X →
        (∀ x : Fin n → F, x ∈ X → Finset.sum Finset.univ (fun i : Fin n => x i * y i) = 0) →
        y = 0}
    let isComplement : (U : Set ProjectiveSpace) → (↥U → ↥U) → Prop :=
      fun U f =>
        (∀ X : ↥U, X.val ⊓ (f X).val = ⊥ ∧ X.val ⊔ (f X).val = ⊤) ∧
        (∀ k : ℕ, k ≤ n →
          Set.BijOn f {X : ↥U | rank X.val = k} {X : ↥U | rank X.val = n - k}) ∧
        (∀ X : ↥U, f (f X) = X) ∧
        (∀ X Y : ↥U, distance X.val Y.val = distance (f X).val (f Y).val)
    (∃ f : ↥orthogonalDomain → ↥orthogonalDomain, isComplement orthogonalDomain f) ∧
      (∀ (U : Set ProjectiveSpace) (f : ↥U → ↥U),
        isComplement U f → Nat.card ↥U ≤ Nat.card ↥orthogonalDomain)
