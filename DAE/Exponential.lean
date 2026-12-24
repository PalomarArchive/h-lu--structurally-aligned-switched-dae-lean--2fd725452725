module
public import DAE.Rates

/-!
# Exponential remainders

Bounds on the normed exponential series supply the quadratic one-step error and a
uniform growth bound for a finite family of generators.
-/

public section
noncomputable section
open Filter Topology NormedSpace
open scoped ENNReal

namespace SwitchedDAE

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : Modes ι E} {X Y : Op E} {ε s t : ℝ}

/-- Absolute majorant of the real exponential series. -/
lemma exp_scalar_series (x : ℝ) :
    HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ * x ^ n) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact exp_series_hasSum_exp' (𝕂 := ℝ) x

section Estimate
variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [NormOneClass R] [CompleteSpace R]

lemma norm_exp_le (x : R) : ‖exp x‖ ≤ Real.exp ‖x‖ := by
  refine (exp_series_hasSum_exp' (𝕂 := ℝ) x).norm_le_of_bounded (exp_scalar_series _) fun n => ?_
  rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (n.factorial : ℝ)⁻¹)]
  exact mul_le_mul_of_nonneg_left (norm_pow_le x n) (by positivity)

/-- The estimate works for reals and operators with exactly the same proof. -/
lemma exp_tail_le (x : R) (k : ℕ) :
    ‖exp x - ∑ i ∈ Finset.range k, (i.factorial : ℝ)⁻¹ • x ^ i‖ ≤
      ‖x‖ ^ k * Real.exp ‖x‖ := by
  let f := fun i : ℕ => (i.factorial : ℝ)⁻¹ • x ^ i
  have ht : HasSum (fun n => f (n + k)) (exp x - ∑ i ∈ Finset.range k, f i) :=
    (hasSum_nat_add_iff k).mpr (by
      rw [sub_add_cancel]
      exact exp_series_hasSum_exp' (𝕂 := ℝ) x)
  refine ht.norm_le_of_bounded ((exp_scalar_series ‖x‖).mul_left (‖x‖ ^ k)) fun n => ?_
  dsimp [f]
  rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ ((n + k).factorial : ℝ)⁻¹)]
  have hn : (n.factorial : ℝ) ≤ (n + k).factorial := by
    exact_mod_cast Nat.factorial_le (Nat.le_add_right n k)
  calc
    _ ≤ (n.factorial : ℝ)⁻¹ * ‖x‖ ^ (n + k) :=
      mul_le_mul (inv_anti₀ (by positivity) hn) (norm_pow_le _ _) (norm_nonneg _) (by positivity)
    _ = _ := by rw [pow_add]; ring

lemma norm_exp_sub_linear (x : R) :
    ‖exp x - (1 + x)‖ ≤ ‖x‖ ^ 2 * Real.exp ‖x‖ := by
  simpa [Finset.sum_range_succ] using exp_tail_le x 2

lemma norm_time_exp_le (x : R) (ht : 0 ≤ t) {d : ℝ} (hd : ‖x‖ ≤ d) :
    ‖exp (t • x)‖ ≤ Real.exp (d * t) := by
  refine (norm_exp_le _).trans (Real.exp_le_exp.mpr ?_)
  rw [norm_smul, Real.norm_of_nonneg ht, mul_comm]
  exact mul_le_mul_of_nonneg_right hd ht

lemma norm_euler_error (x : R) (he : 0 ≤ ε) (he' : ε ≤ 1) :
    ‖exp (ε • x) - (1 + ε • x)‖ ≤
      (‖x‖ ^ 2 * Real.exp ‖x‖) * ε ^ 2 := by
  refine (norm_exp_sub_linear _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg he, mul_pow]
  calc
    _ ≤ (ε ^ 2 * ‖x‖ ^ 2) * Real.exp ‖x‖ := by
      gcongr
      exact mul_le_of_le_one_left (norm_nonneg x) he'
    _ = _ := by ring

end Estimate

lemma exp_linear_upper (b : ℝ) (he : 0 ≤ ε) (he' : ε ≤ 1) :
    Real.exp (b * ε) ≤ 1 + b * ε + (‖b‖ ^ 2 * Real.exp ‖b‖) * ε ^ 2 := by
  have hh := norm_euler_error b he he'
  rw [← Real.exp_eq_exp_ℝ, smul_eq_mul, mul_comm ε b, Real.norm_eq_abs] at hh
  linarith [(le_abs_self _).trans hh]

/-- One bound valid for every mode, without ordering the mode type. -/
lemma uniform_bound {α : Type} [Finite α] (f : α → ℝ) :
    ∃ d : ℝ, 1 ≤ d ∧ ∀ i, f i ≤ d := by
  obtain ⟨d, hd⟩ := (Set.finite_range f).bddAbove
  exact ⟨max 1 d, le_max_left _ _, fun i => (hd (Set.mem_range_self i)).trans
    (le_max_right _ _)⟩

lemma finite_uniform {α : Type} [Finite α] {P : α → ℝ → Prop}
    (mono : ∀ i c d, c ≤ d → P i c → P i d) (h : ∀ i, ∃ c, P i c) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i, P i C := by
  choose c hc using h
  obtain ⟨C, hC, hC'⟩ := uniform_bound c
  exact ⟨C, hC, fun i => mono i _ _ (hC' i) (hc i)⟩

variable [CompleteSpace E] [Nontrivial E]

lemma Aligned.euler_error (h : Aligned A) (p : ι) (he : 0 ≤ ε) (he' : ε ≤ 1) :
    ‖(A.P p + ε • A.D p) - flow A 0 p ε‖ ≤
      (‖A.D p‖ ^ 2 * Real.exp ‖A.D p‖ * ‖A.P p‖) * ε ^ 2 := by
  rw [norm_sub_rev, dae_flow,
    show exp (ε • A.D p) * A.P p - (A.P p + ε • A.D p) =
      (exp (ε • A.D p) - (1 + ε • A.D p)) * A.P p by
        simp [sub_mul, add_mul, (h p).2.1]]
  refine (norm_mul_le _ _).trans ?_
  exact (mul_le_mul_of_nonneg_right (norm_euler_error _ he he') (norm_nonneg _)).trans_eq
    (by ring)

lemma Word.norm_exp_bound (w : Word A ε t X) (he : ε ≠ 0) {d : ℝ}
    (hd : ∀ p, ‖generator A ε p‖ ≤ d) : ‖X‖ ≤ Real.exp (d * t) := by
  induction w with
  | empty => simp
  | step p s hs w ih =>
    rw [mul_add, Real.exp_add, ode_flow A he]
    exact (norm_mul_le _ _).trans (mul_le_mul (norm_time_exp_le _ hs.le (hd p)) ih
      (norm_nonneg _) (Real.exp_pos _).le)

lemma worst_ne_top [Finite ι] (A : Modes ι E) (he : ε ≠ 0) (t : ℝ) :
    worst A ε t ≠ ⊤ := by
  obtain ⟨d, _, hd⟩ := uniform_bound fun p => ‖generator A ε p‖
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((worst_le_real (Real.exp_pos (d * t)).le).mpr fun _ w => w.norm_exp_bound he hd)

end SwitchedDAE
