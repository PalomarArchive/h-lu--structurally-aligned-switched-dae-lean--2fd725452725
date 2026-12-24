module
public import DAE

public section
noncomputable section
open Filter Topology
open scoped ENNReal

namespace SwitchedDAE

/-- Theorem 1.2. The singular limit is the largest DAE exponent of the
real irreducible quotients, for every such flag. The tests for infinite
growth and for failure of equality include both infinite endpoints. -/
theorem theorem_1_2 {ι E : Type} [Finite ι] [Nonempty ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] [FiniteDimensional ℝ E]
    (A : Modes ι E) (h : Aligned A) :
    Nonempty (Flag A) ∧
    Tendsto (exponent A) (𝓝[>] 0) (𝓝 (beta A)) ∧
    (exponent A 0 = ⊤ ↔ ¬ PB A) ∧
    (PB A → beta A = exponent A 0) ∧
    (beta A = ⊥ ↔ ∀ p, A.P p = 0) ∧
    ((∀ p, A.P p = 0) → exponent A 0 = ⊥ ∧ Tendsto (exponent A) (𝓝[>] 0) (𝓝 ⊥)) ∧
    ∀ F : Flag A,
      (∀ i : Fin F.r, Nontrivial (F.Factor i) ∧ Aligned (F.quotient i)) ∧
      IsGreatest (Set.range fun i : Fin F.r => exponent (F.quotient i) 0) (beta A) ∧
      (beta A = ⊤ ↔ ∃ i : Fin F.r, ¬ PB (F.quotient i)) ∧
      ((¬ Tendsto (exponent A) (𝓝[>] 0) (𝓝 (exponent A 0))) ↔
        ¬ PB A ∧ ∀ i : Fin F.r, PB (F.quotient i)) ∧
      ((∀ p, A.P p = 0) → ∀ i : Fin F.r, exponent (F.quotient i) 0 = ⊥) := by
  obtain ⟨G⟩ := flag_exists A
  refine ⟨⟨G⟩, singular_limit G h, full_criterion h, fun hp => hp.beta_eq G h,
    beta_eq_bot_iff h, ?_, ?_⟩
  · intro hz
    obtain ⟨_, he, _, hl⟩ := zero_conclusion G h hz
    exact ⟨he, hl⟩
  intro F
  refine ⟨fun i => ⟨F.factor_nontrivial i, F.quotient_aligned i h⟩,
    F.maximum h, ?_, ?_, ?_⟩
  · simpa only [F.quotient_pb _ h] using F.block_criterion h
  · simpa only [← F.quotient_pb _ h] using failure_criterion F h
  · intro hz i
    rw [← F.quotient_exponent]
    exact (zero_conclusion F h hz).2.2.1 i

/-- Theorem 1.3. Finite β gives the uniform polynomial estimate and
exponent bound with one constant for all flags. Fixed-time convergence and
the interval of joint limits hold for every family and every prescribed
vanishing positive sequence. -/
theorem theorem_1_3 {ι E : Type} [Finite ι] [Nonempty ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] [FiniteDimensional ℝ E]
    (A : Modes ι E) (h : Aligned A) :
    (∀ b : ℝ, beta A = b → ∃ C : ℝ, 1 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      (∀ F : Flag A, ∀ t : ℝ, 0 < t → worst A ε t ≤ ENNReal.ofReal
        (C * (1 + scale A ε * t) ^ (F.r - 1) * Real.exp ((b + C * ε) * t))) ∧
      exponent A ε ≤ ((b + C * ε : ℝ) : EReal)) ∧
    (∀ t : ℝ, 0 < t → Tendsto (fun ε => worst A ε t) (𝓝[>] 0) (𝓝 (worst A 0 t))) ∧
    (∀ ε : ℕ → ℝ, Tendsto ε atTop (𝓝[>] 0) →
      jointLimits A ε = Set.Icc (beta A) (exponent A 0)) := by
  obtain ⟨G⟩ := flag_exists A
  exact ⟨fun _ hb => uniform_polynomial h hb.le, fun _ ht => fixed_time h ht,
    fun _ he => joint_interval G h he⟩

end SwitchedDAE
