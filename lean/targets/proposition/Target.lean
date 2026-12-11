import Mathlib

def wishpool_target_prop : Prop :=
  let s : ℝ := Real.sqrt 2
  let r : ℝ := 1 + s
  ∀ n : ℕ, 1 ≤ n →
    let a : ℤ := Int.floor (r * (Int.floor (s * (n : ℝ)) : ℝ))
    let error : ℝ := r * s * (n : ℝ) - (a : ℝ)
    1 < error ∧ error < 3
