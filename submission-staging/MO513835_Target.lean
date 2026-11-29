import Mathlib

/-!
# MO513835 — candidate formal target, not yet checked by Lean
Source: https://mathoverflow.net/questions/513835/conjecture-on-finite-medial-entropic-magmas
Authorship of candidate disproof: Cornelius Lytollis (@con123-gif), assisted by ChatGPT/Codex.
This file is staged for review, not a proof submission. The conjecture is expressed
on Fin n (every finite carrier can be relabelled this way). The zero threshold
disjunct accounts for the supremum-of-empty-set convention at n = 1.
The intended disproof target is `¬ Conjecture`.
-/

namespace MO513835

def CommutativeOp {n : ℕ} (op : Fin n → Fin n → Fin n) : Prop :=
  ∀ a b, op a b = op b a

def MedialOp {n : ℕ} (op : Fin n → Fin n → Fin n) : Prop :=
  ∀ a b c d, op (op a b) (op c d) = op (op a c) (op b d)

def HasMatching {n : ℕ} (op : Fin n → Fin n → Fin n) (k : ℕ) : Prop :=
  k = 0 ∨
    ∃ a b : Fin n, a ≠ b ∧
      ∃ x y : Fin k → Fin n,
        Function.Injective x ∧ Function.Injective y ∧
        ∀ i, x i ≠ b ∧ y i ≠ a ∧ op a (x i) = op b (y i)

def Conjecture : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
    ∀ op : Fin n → Fin n → Fin n,
      CommutativeOp op → MedialOp op → HasMatching op ((n - 1) / 2)

def DisproofTarget : Prop := ¬ Conjecture

/- A structural lemma used by both archived counterexample constructions.
   This candidate proof has not been compiled in this environment. -/
theorem medial_of_zero_block {n : ℕ} (op : Fin n → Fin n → Fin n)
    (Z : Set (Fin n)) (z : Fin n)
    (hrange : ∀ a b, op a b ∈ Z)
    (hzero : ∀ a b, a ∈ Z → b ∈ Z → op a b = z) :
    MedialOp op := by
  intro a b c d
  calc
    op (op a b) (op c d) = z :=
      hzero _ _ (hrange _ _) (hrange _ _)
    _ = op (op a c) (op b d) :=
      (hzero _ _ (hrange _ _) (hrange _ _)).symm

end MO513835
