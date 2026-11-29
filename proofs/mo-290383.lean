import OMAStatements.S_mo_290383

-- Independent compression of our archived identity-matrix counterexample.
-- Source: Turbo, MathOverflow question 290383.
-- Cornelius Lytollis (@con123-gif), assisted by ChatGPT.
-- Candidate: fresh Lean kernel verification is outstanding.

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_290383.main) := by
  intro h
  obtain ⟨P, Q, hP, hQ, hPr, hQr, hEq⟩ :=
    h 2 1 (1 : Matrix (Fin 2) (Fin 2) ℚ)
      (by intro i j; fin_cases i <;> fin_cases j <;> norm_num) (by simp)
  have dz (A : Matrix (Fin 2) (Fin 2) ℚ) (ha : A.rank ≤ 1) : A.det = 0 := by
    by_contra hn
    have hr := Matrix.rank_of_det_ne_zero hn
    norm_num at hr
    omega
  have hp := dz P hPr
  have hq := dz Q hQr
  rw [← (eq_sub_iff_add_eq.mp hEq)] at hp
  norm_num [Matrix.det_fin_two, Matrix.add_apply, Matrix.one_apply] at hp hq
  nlinarith [hQ 0 0, hQ 1 1]
