import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Field.ZMod
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.RingTheory.Polynomial.GaussLemma

open Finset Polynomial

noncomputable def AyyerSinglaSquarefree.transition {m : ℕ} [NeZero m]
    (α : ℝ) (y x : ZMod m) : ℝ :=
  α * ((univ.filter fun r : ZMod m => y + r = x).card : ℝ) / Fintype.card (ZMod m) +
    (1 - α) * ((univ.filter fun r : ZMod m => y * r = x).card : ℝ) /
      Fintype.card (ZMod m)

def AyyerSinglaSquarefree.Stationary {m : ℕ} [NeZero m]
    (α : ℝ) (π : ZMod m → ℝ) : Prop :=
  (∀ x, 0 ≤ π x) ∧ (∑ x, π x) = 1 ∧
    ∀ x, π x = ∑ y, π y * AyyerSinglaSquarefree.transition α y x

def AyyerSinglaSquarefree.Clears {m : ℕ} [NeZero m] {A : Type*} [CommRing A]
    (f : A →+* ℝ) (D : A[X]) : Prop :=
  ∀ x : ZMod m, ∃ N : A[X], ∀ (α : ℝ) (π : ZMod m → ℝ),
    0 < α → α ≤ 1 → AyyerSinglaSquarefree.Stationary α π →
      eval₂ f α D * π x = eval₂ f α N

def AyyerSinglaSquarefree.primeProduct {m : ℕ}
    (S : Finset m.primeFactors) : ℕ :=
  ∏ p ∈ S, (p : ℕ)

def AyyerSinglaSquarefree.predecessorProduct {m : ℕ}
    (S : Finset m.primeFactors) : ℕ :=
  ∏ p ∈ S, ((p : ℕ) - 1)

def AyyerSinglaSquarefree.nonemptySubsets (m : ℕ) : Finset (Finset m.primeFactors) :=
  (univ : Finset m.primeFactors).powerset.erase ∅

noncomputable def AyyerSinglaSquarefree.rationalDenominator (m : ℕ) : ℚ[X] :=
  ∏ S ∈ AyyerSinglaSquarefree.nonemptySubsets m,
    (X - C (1 - (AyyerSinglaSquarefree.primeProduct S : ℚ) /
      (AyyerSinglaSquarefree.predecessorProduct S : ℚ)))

noncomputable def AyyerSinglaSquarefree.linear {m : ℕ}
    (S : Finset m.primeFactors) : ℤ[X] :=
  C ((AyyerSinglaSquarefree.primeProduct S : ℤ) -
      (AyyerSinglaSquarefree.predecessorProduct S : ℤ)) +
    C (AyyerSinglaSquarefree.predecessorProduct S : ℤ) * X

noncomputable def AyyerSinglaSquarefree.integralDenominator (m : ℕ) : ℤ[X] :=
  C ((AyyerSinglaSquarefree.linear (univ : Finset m.primeFactors)).content) *
    ∏ S ∈ AyyerSinglaSquarefree.nonemptySubsets m,
      (AyyerSinglaSquarefree.linear S).primPart

def wishpool_target_prop : Prop :=
  ∀ (m : ℕ) (hm : Squarefree m),
    letI : NeZero m := ⟨hm.ne_zero⟩
    let Dq := AyyerSinglaSquarefree.rationalDenominator m
    let Dz := AyyerSinglaSquarefree.integralDenominator m
    (∀ α : ℝ, 0 < α → α ≤ 1 →
      ∃! π : ZMod m → ℝ, AyyerSinglaSquarefree.Stationary α π) ∧
    Dq.Monic ∧
    AyyerSinglaSquarefree.Clears (m := m) (Rat.castHom ℝ) Dq ∧
    (∀ D : ℚ[X], AyyerSinglaSquarefree.Clears (m := m) (Rat.castHom ℝ) D → Dq ∣ D) ∧
    0 < Dz.leadingCoeff ∧
    AyyerSinglaSquarefree.Clears (m := m) (Int.castRingHom ℝ) Dz ∧
    (∀ D : ℤ[X], AyyerSinglaSquarefree.Clears (m := m) (Int.castRingHom ℝ) D → Dz ∣ D)
