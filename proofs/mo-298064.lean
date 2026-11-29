import OMAStatements.S_mo_298064
import Mathlib

-- Cornelius Lytollis (@con123-gif), assisted by ChatGPT.
-- Singh's question (MO 298064); independent compression of our archived
-- size-one, rank-one disproof. First-solver and existing contributions retained.
open OMA.S_mo_298064

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_298064.main) := by
  intro h
  letI : IsEmpty (traceRankFamily (ZMod 2) 1 1 0) := by
    constructor
    rintro ⟨M, _, hr, ht⟩
    have he : M 0 0 = 0 := by
      simpa only [Matrix.trace_fin_one] using ht
    have hz : M = 0 := by
      ext i j
      fin_cases i
      fin_cases j
      exact he
    rw [hz, Matrix.rank_zero] at hr
    exact Nat.zero_ne_one hr
  letI : Nonempty (traceRankFamily (ZMod 2) 1 1 1) :=
    ⟨⟨1, Matrix.isSymm_one, by simp, by simp [Matrix.trace_fin_one]⟩⟩
  letI : Finite (traceRankFamily (ZMod 2) 1 1 1) := by
    unfold traceRankFamily
    infer_instance
  have hh := h (ZMod 2) 1 1 1 (by decide)
  rw [Nat.card_of_isEmpty] at hh
  have hp : 0 < Nat.card (traceRankFamily (ZMod 2) 1 1 1) := Nat.card_pos
  omega
