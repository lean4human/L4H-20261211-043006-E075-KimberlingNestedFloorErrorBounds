import Target

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn
  let s := Real.sqrt 2
  let m := Int.floor (s * (n : ℝ))
  let a := Int.floor ((1 + s) * (m : ℝ))
  change 1 < (1 + s) * s * (n : ℝ) - (a : ℝ) ∧
    (1 + s) * s * (n : ℝ) - (a : ℝ) < 3
  have hs : 0 < s := Real.sqrt_pos.2 (by norm_num)
  have hsSq : s * s = 2 := Real.mul_self_sqrt (by norm_num)
  have hsUpper : s < 2 := by nlinarith
  have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hmLower : (m : ℝ) ≤ s * (n : ℝ) := Int.floor_le _
  have hmUpper : s * (n : ℝ) < (m : ℝ) + 1 := Int.lt_floor_add_one _
  have hmStrict : (m : ℝ) < s * (n : ℝ) := by
    refine lt_of_le_of_ne hmLower ?_
    intro h
    apply irrational_sqrt_two.ne_rational m (n : ℤ)
    rw [Int.cast_natCast, eq_div_iff hnPos.ne']
    exact h.symm
  let u := s * (n : ℝ) - (m : ℝ)
  have hu : 0 < u := sub_pos.mpr hmStrict
  have huUpper : u < 1 := by dsimp [u]; linarith
  have hsu : 0 < s * u := mul_pos hs hu
  have hsuUpper : s * u < 2 :=
    (mul_lt_mul_of_pos_left huUpper hs).trans_le (by simpa using hsUpper.le)
  have hinner : (1 + s) * (m : ℝ) = (m : ℝ) + 2 * (n : ℝ) - s * u := by
    dsimp [u]
    calc
      _ = (m : ℝ) + (s * s) * (n : ℝ) - s * (s * (n : ℝ) - (m : ℝ)) := by ring
      _ = _ := by rw [hsSq]
  have haLower : m + 2 * (n : ℤ) - 2 ≤ a := by
    apply Int.le_floor.mpr
    push_cast
    linarith
  have haUpper : a < m + 2 * (n : ℤ) := by
    exact_mod_cast (show (a : ℝ) < ((m + 2 * (n : ℤ) : ℤ) : ℝ) from by
      push_cast
      have h := Int.floor_le ((1 + s) * (m : ℝ))
      change (a : ℝ) ≤ _ at h
      linarith)
  have hlo : (m : ℝ) + 2 * (n : ℝ) - 2 ≤ (a : ℝ) := by exact_mod_cast haLower
  have hhi : (a : ℝ) ≤ (m : ℝ) + 2 * (n : ℝ) - 1 := by
    exact_mod_cast (show a ≤ m + 2 * (n : ℤ) - 1 by omega)
  have hout : (1 + s) * s * (n : ℝ) = (m : ℝ) + 2 * (n : ℝ) + u := by
    dsimp [u]
    calc
      _ = (m : ℝ) + (s * s) * (n : ℝ) + (s * (n : ℝ) - (m : ℝ)) := by ring
      _ = _ := by rw [hsSq]
  rw [hout]
  exact ⟨by linarith, by linarith⟩
