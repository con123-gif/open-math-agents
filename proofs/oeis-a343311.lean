import OMAStatements.S_oeis_a343311
import Mathlib

-- UNVERIFIED candidate; requires exact imported-target Lean kernel check.
-- Cornelius Lytollis (@con123-gif), assisted by ChatGPT.
-- Robert Israel's source Maple program already tests the unequal-factor
-- triple (a,b,ab-a-b). This proof completes it universally, treats equal
-- factors, and proves all required exclusions.

namespace A343311Certificate
open OMA.S_oeis_a343311

lemma composite_of_represented (n : ℕ) (h : represented n) :
    1 < n ∧ ¬ Nat.Prime n := by
  obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz, hs, hd⟩ := h
  refine ⟨by omega, ?_⟩
  intro hp
  have h' : n ∣ x ∨ n ∣ y ∨ n ∣ z := by
    rcases hp.dvd_mul.mp hd with h' | h'
    · rcases hp.dvd_mul.mp h' with h' | h' <;> tauto
    · tauto
  rcases h' with hh | hh | hh <;>
    exact (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)) hh

set_option maxHeartbeats 2000000 in
lemma exceptions (n : ℕ) (hn : n = 4 ∨ n = 8 ∨ n = 9 ∨ n = 25) :
    ¬ represented n := by
  rcases hn with rfl | rfl | rfl | rfl
  all_goals
    rintro ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz, hs, hd⟩
    have hxb : x ≤ 24 := by omega
    have hyb : y ≤ 24 := by omega
    interval_cases x <;> interval_cases y <;> omega

lemma unequal_aux (u v : ℕ) (hne : u ≠ v)
    (h8 : (u + 2) * (v + 2) ≠ 8) :
    u + 2 ≠ u * v + u + v := by
  intro h
  have hv : v ≤ 2 := by nlinarith [Nat.zero_le (u * v)]
  interval_cases v
  · nlinarith
  · exact hne (by nlinarith)
  · have hu : u = 0 := by nlinarith
    subst u
    norm_num at h8

lemma unequal_factors (u v : ℕ) (hne : u ≠ v)
    (h8 : (u + 2) * (v + 2) ≠ 8) :
    represented ((u + 2) * (v + 2)) := by
  refine ⟨u + 2, v + 2, u * v + u + v, by omega, by omega, by omega,
    by omega, unequal_aux u v hne h8, ?_, by ring, ⟨u * v + u + v, by ring⟩⟩
  simpa [mul_comm, add_assoc, add_left_comm, add_comm] using
    unequal_aux v u (Ne.symm hne) (by simpa [mul_comm] using h8)

lemma large_square (t : ℕ) : represented ((t + 6) * (t + 6)) := by
  refine ⟨t + 6, 2 * (t + 6), (t + 6) * (t + 3),
    by omega, by omega, by positivity, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · nlinarith
  · nlinarith
  · ring
  · refine ⟨2 * (t + 6) * (t + 3), ?_⟩
    ring

lemma sixteen : represented 16 := by
  refine ⟨2, 6, 8, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

lemma complete (n : ℕ) (hn : 1 < n) (hp : ¬ Nat.Prime n)
    (h4 : n ≠ 4) (h8 : n ≠ 8) (h9 : n ≠ 9) (h25 : n ≠ 25) :
    represented n := by
  obtain ⟨a, b, han, hbn, hab⟩ :=
    (Nat.not_prime_iff_exists_mul_eq (by omega : 2 ≤ n)).mp hp
  have ha : 2 ≤ a := by
    by_contra h
    interval_cases a <;> simp at hab <;> omega
  have hb : 2 ≤ b := by
    by_contra h
    interval_cases b <;> simp at hab <;> omega
  by_cases heq : a = b
  · subst b
    by_cases ha6 : 6 ≤ a
    · rw [← hab]
      obtain ⟨t, rfl⟩ : ∃ t : ℕ, a = t + 6 := ⟨a - 6, by omega⟩
      exact large_square t
    · have ha4 : a = 4 := by
        interval_cases a <;> norm_num at hab <;> omega
      rw [ha4] at hab
      norm_num at hab
      simpa [← hab] using sixteen
  · rw [← hab] at h8 ⊢
    obtain ⟨u, rfl⟩ : ∃ u : ℕ, a = u + 2 := ⟨a - 2, by omega⟩
    obtain ⟨v, rfl⟩ : ∃ v : ℕ, b = v + 2 := ⟨b - 2, by omega⟩
    exact unequal_factors u v (by omega) h8

end A343311Certificate
open A343311Certificate

theorem OMA.solution : type_of% @OMA.S_oeis_a343311.main := by
  intro n
  constructor
  · intro h
    obtain ⟨hn, hp⟩ := composite_of_represented n h
    have he : ¬ (n = 4 ∨ n = 8 ∨ n = 9 ∨ n = 25) :=
      fun he => exceptions n he h
    exact ⟨hn, hp, by omega, by omega, by omega, by omega⟩
  · rintro ⟨hn, hp, h4, h8, h9, h25⟩
    exact complete n hn hp h4 h8 h9 h25
