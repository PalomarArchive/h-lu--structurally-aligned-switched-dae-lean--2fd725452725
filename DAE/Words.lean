module
public import DAE.Definitions

/-!
# Transition words

Concatenate, repeat or split positive-duration words. The support identities give
an exact formula for one perturbed flow and convergence for each fixed word.
-/

public section
noncomputable section
open Filter Topology NormedSpace
open scoped ENNReal

namespace SwitchedDAE

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : Modes ι E} {X Y : Op E} {ε s t : ℝ}

lemma Word.nonneg (w : Word A ε t X) : 0 ≤ t := by
  induction w with
  | empty => exact le_rfl
  | step _ _ hs _ ih => exact add_nonneg hs.le ih

lemma Word.zero (w : Word A ε 0 X) : X = 1 := by
  generalize h : (0 : ℝ) = t at w
  cases w with
  | empty => rfl
  | step p s hs w => exact False.elim ((add_pos_of_pos_of_nonneg hs w.nonneg).ne h)

lemma Word.single (A : Modes ι E) (ε : ℝ) (p : ι) (hs : 0 < s) :
    Word A ε s (flow A ε p s) := by
  simpa using Word.step p s hs (Word.empty (A := A) (ε := ε))

lemma Word.mul (w : Word A ε s X) (v : Word A ε t Y) :
    Word A ε (s + t) (X * Y) := by
  induction w with
  | empty => simpa
  | step p u hu _ ih => simpa [mul_assoc, add_assoc] using Word.step p u hu ih

lemma Word.pow (w : Word A ε t X) (n : ℕ) :
    Word A ε (n * t) (X ^ n) := by
  induction n with
  | zero => simpa using (Word.empty (A := A) (ε := ε))
  | succ n ih => simpa [pow_succ, add_mul] using ih.mul w

@[simp] lemma dae_flow (A : Modes ι E) (p : ι) (s : ℝ) :
    flow A 0 p s = exp (s • A.D p) * A.P p := by simp [flow]

lemma ode_flow (A : Modes ι E) (he : ε ≠ 0) (p : ι) (s : ℝ) :
    flow A ε p s = exp (s • generator A ε p) := ite_eq_right he

variable [CompleteSpace E]

lemma exp_same_add (D : Op E) (s t : ℝ) :
    exp ((s + t) • D) = exp (s • D) * exp (t • D) := by
  let := NormedAlgebra.restrictScalars ℚ ℝ (Op E)
  rw [add_smul, exp_add_of_commute (((Commute.refl D).smul_left s).smul_right t)]

lemma exp_inverse_left (D : Op E) (s : ℝ) :
    exp ((-s) • D) * exp (s • D) = 1 := by rw [← exp_same_add]; simp

omit [CompleteSpace E] in
lemma exp_scalar (s : ℝ) : exp (s • (1 : Op E)) = Real.exp s • (1 : Op E) := by
  rw [Real.exp_eq_exp_ℝ, ← Algebra.algebraMap_eq_smul_one,
    ← Algebra.algebraMap_eq_smul_one, algebraMap_exp_comm]

omit [CompleteSpace E] in
lemma Aligned.commute (h : Aligned A) (p : ι) : Commute (A.P p) (A.D p) :=
  (h p).2.2.trans (h p).2.1.symm

lemma Aligned.merge (h : Aligned A) (ε : ℝ) (p : ι) (s t : ℝ) :
    flow A ε p (s + t) = flow A ε p s * flow A ε p t := by
  by_cases he : ε = 0
  · subst ε
    let := NormedAlgebra.restrictScalars ℚ ℝ (Op E)
    have hp := ((h.commute p).smul_right t).exp_right.eq
    simp only [dae_flow, exp_same_add, mul_assoc]
    rw [← mul_assoc (A.P p), hp, mul_assoc, (h p).1]
  · simp only [ode_flow A he, exp_same_add]

/-- Cut at any time, including a point inside a single interval. -/
lemma Word.split (h : Aligned A) {u : ℝ} (w : Word A ε u X)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : u = s + t) :
    ∃ Y Z, Word A ε s Y ∧ Word A ε t Z ∧ X = Y * Z := by
  induction w generalizing s with
  | empty =>
    obtain ⟨rfl, rfl⟩ : s = 0 ∧ t = 0 := by constructor <;> linarith
    exact ⟨1, 1, .empty, .empty, (one_mul _).symm⟩
  | @step v M p a ha w ih =>
    rcases eq_or_lt_of_le hs with rfl | hs'
    · rw [zero_add] at hu
      subst t
      exact ⟨1, _, .empty, .step p a ha w, (one_mul _).symm⟩
    rcases lt_or_ge s a with hsa | hsa
    · have et : t = (a - s) + v := by linarith
      rw [et]
      refine ⟨_, _, .single A ε p hs', .step p (a - s) (sub_pos.mpr hsa) w, ?_⟩
      rw [← mul_assoc, ← h.merge, add_sub_cancel]
    · obtain ⟨Y, Z, u, v', rfl⟩ := ih (sub_nonneg.mpr hsa) (by linarith)
      refine ⟨_, _, ?_, v', (mul_assoc _ _ _).symm⟩
      simpa using Word.step p a ha u

/-- The complementary subspace decays at exactly the relaxation rate. -/
lemma Aligned.exact_flow (h : Aligned A) (he : ε ≠ 0) (p : ι) (s : ℝ) :
    flow A ε p s = flow A 0 p s + Real.exp (-(s * ε⁻¹)) • (1 - A.P p) := by
  let := NormedAlgebra.restrictScalars ℚ ℝ (Op E)
  have hp : SemiconjBy (A.P p) (s • A.D p) (s • generator A ε p) := by
    simp [SemiconjBy, generator, add_mul, sub_mul,
      (h p).1, (h p).2.1, (h p).2.2]
  have hq : SemiconjBy (1 - A.P p) ((-(s * ε⁻¹)) • (1 : Op E)) (s • generator A ε p) := by
    have a : generator A ε p * (1 - A.P p) = ε⁻¹ • (A.P p - 1) := by
      simp [generator, mul_sub, add_mul, sub_mul, (h p).1, (h p).2.1]
    rw [SemiconjBy, smul_mul_assoc, a, mul_smul_comm, mul_one,
      smul_smul, neg_smul, ← smul_neg, neg_sub]
  rw [ode_flow A he, dae_flow, ← ((h.commute p).smul_right s).exp_right.eq,
      hp.exp_right.eq]
  have e := hq.exp_right.eq
  rw [exp_scalar, mul_smul_comm, mul_one] at e
  rw [e, ← mul_add, add_sub_cancel, mul_one]

lemma Aligned.flow_limit (h : Aligned A) (p : ι) (hs : 0 < s) :
    Tendsto (fun e => flow A e p s) (𝓝[>] 0) (𝓝 (flow A 0 p s)) := by
  have hh := Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp (tendsto_inv_nhdsGT_zero.const_mul_atTop hs))
  have hh' := (tendsto_const_nhds (x := flow A 0 p s)).add
    (hh.smul (tendsto_const_nhds (x := (1 - A.P p))))
  simp only [zero_smul, add_zero] at hh'
  refine hh'.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with e he
  exact (h.exact_flow (ne_of_gt he) p s).symm

lemma Word.approx (h : Aligned A) (w : Word A 0 t X) :
    ∃ f : ℝ → Op E, (∀ e, Word A e t (f e)) ∧ Tendsto f (𝓝[>] 0) (𝓝 X) := by
  induction w with
  | empty => exact ⟨fun _ => 1, fun _ => .empty, tendsto_const_nhds⟩
  | step p s hs _ ih =>
    obtain ⟨f, hf, lim⟩ := ih
    exact ⟨fun e => flow A e p s * f e, fun e => .step p s hs (hf e),
      (h.flow_limit p hs).mul lim⟩

end SwitchedDAE
