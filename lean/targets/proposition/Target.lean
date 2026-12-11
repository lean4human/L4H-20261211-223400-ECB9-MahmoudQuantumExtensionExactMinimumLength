import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (p : ℕ) (prime : Nat.Prime p) (degree : ℕ), 0 < degree →
    letI : Fact (Nat.Prime p) := ⟨prime⟩
    let F := GaloisField p degree
    let Label := F × F
    let Word := fun n : ℕ => Fin n → Label
    let traceToPrimeField := fun x : F =>
      Finset.sum (Finset.range degree) (fun j => x ^ (p ^ j))
    let selfOrthogonal := fun {n : ℕ} (C : AddSubgroup (Word n)) =>
      ∀ u v : C,
        traceToPrimeField (Finset.sum (Finset.univ : Finset (Fin n)) (fun i =>
          (u.val i).1 * (v.val i).2 - (v.val i).1 * (u.val i).2)) = 0
    let weight := fun {n : ℕ} (u : Word n) =>
      Nat.card {i : Fin n // u i ≠ 0}
    let monomialExtension :=
      fun {n : ℕ} {C D : AddSubgroup (Word n)} (f : C ≃+ D) =>
        ∃ (π : Equiv.Perm (Fin n)) (a b c d : Fin n → F),
          (∀ i, a i * d i - b i * c i = 1) ∧
          ∀ (u : C) (i : Fin n),
            let v := u.val (π.symm i)
            (f u).val i = (a i * v.1 + b i * v.2, c i * v.1 + d i * v.2)
    let qep := fun n : ℕ =>
      ∀ (C D : AddSubgroup (Word n)), selfOrthogonal C → selfOrthogonal D →
        ∀ f : C ≃+ D,
          (∀ u : C, weight (f u).val = weight u.val) → monomialExtension f
    let minimumLength := if degree = 1 then (if p ≤ 3 then 3 else 2) else 1
    IsLeast {n : ℕ | 0 < n ∧ ¬ qep n} minimumLength
