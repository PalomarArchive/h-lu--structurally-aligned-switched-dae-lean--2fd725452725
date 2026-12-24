module
public import DAE.Growth

/-!
# Equality, discrepancy and the lower endpoint

The two boundedness tests locate the precise obstruction to equality. Traces at
times tending to zero characterize the case of zero projectors.
-/

public section
noncomputable section
open Filter Topology NormedSpace
open scoped ENNReal

namespace SwitchedDAE

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : Modes ι E} {X Y : Op E} {ε s t : ℝ}

lemma zero_word (hz : ∀ p, A.P p = 0) (w : Word A 0 t X) (ht : 0 < t) : X = 0 := by
  cases w with
  | empty => exact (lt_irrefl _ ht).elim
  | step p s hs w => simp [hz p]

lemma zero_exponent (hz : ∀ p, A.P p = 0) : exponent A 0 = ⊥ := by
  apply Tendsto.limsup_eq
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have hw : worst A 0 t = 0 := bot_unique (worst_le.mpr fun X w => by
    simp [zero_word hz w ht])
  rw [rate, hw, ENNReal.log_zero,
    EReal.bot_div_of_pos_ne_top (EReal.coe_pos.mpr ht) (EReal.coe_ne_top t)]

/-- The lower endpoint is degenerate exactly for zero projectors. If β is
minus infinity, every positive-time transition has spectral radius zero.
Passing to the limit in the trace detects each idempotent at time zero. -/
lemma beta_eq_bot_iff [FiniteDimensional ℝ E] (h : Aligned A) :
    beta A = ⊥ ↔ ∀ p, A.P p = 0 := by
  refine ⟨fun hb p => idempotent_trace_zero (h p).1 ?_,
    fun hz => bot_unique ((beta_le_exponent A).trans (zero_exponent hz).le)⟩
  have hz (s : ℝ) (hs : 0 < s) : tr E (flow A 0 p s) = 0 := by
    have hr : gelfandRadius (flow A 0 p s) ≤ 0 := by
      refine ge_of_tendsto (Real.tendsto_exp_atBot.comp (tendsto_id.atBot_mul_const hs)) ?_
      exact Eventually.of_forall fun b =>
        beta_le.mp (hb.le.trans (EReal.bot_lt_coe b).le) _ hs _ (.single A 0 p hs)
    apply norm_le_zero_iff.mp
    exact (trace_bound _).trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hr)
  have lim := ((tr E).continuous_of_finiteDimensional.comp (continuous_dae_flow A p)).tendsto 0
  have lim' : Tendsto (fun s => tr E (flow A 0 p s)) (𝓝[>] 0) (𝓝 (tr E (A.P p))) := by
    simpa only [Function.comp_def, show flow A 0 p 0 = A.P p by simp] using
      lim.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  refine tendsto_nhds_unique lim' (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (hz s hs).symm

variable [Finite ι] [CompleteSpace E] [Nontrivial E] [FiniteDimensional ℝ E]

lemma failure_criterion (F : Flag A) (h : Aligned A) :
    (¬ Tendsto (exponent A) (𝓝[>] 0) (𝓝 (exponent A 0))) ↔
      ¬ PB A ∧ ∀ i : Fin F.r, PB (block A F i) := by
  have hs := singular_limit F h
  constructor
  · intro hn
    have hne : beta A ≠ exponent A 0 := fun he => hn (he ▸ hs)
    have hp : ¬ PB A := fun hp => hne (hp.beta_eq F h)
    refine ⟨hp, fun i => ?_⟩
    by_contra hi
    exact hne (((F.block_criterion h).mpr ⟨i, hi⟩).trans
      ((full_criterion h).mpr hp).symm)
  · rintro ⟨hp, hb⟩ he
    obtain ⟨i, hi⟩ := (F.block_criterion h).mp
      ((tendsto_nhds_unique hs he).trans ((full_criterion h).mpr hp))
    exact hi (hb i)

lemma zero_conclusion (F : Flag A) (h : Aligned A) (hz : ∀ p, A.P p = 0) :
    beta A = ⊥ ∧ exponent A 0 = ⊥ ∧
      (∀ i : Fin F.r, exponent (block A F i) 0 = ⊥) ∧
      Tendsto (exponent A) (𝓝[>] 0) (𝓝 ⊥) := by
  have he := zero_exponent hz
  have hb := (beta_eq_bot_iff h).mpr hz
  exact ⟨hb, he, fun i => bot_unique ((F.diagonal_le_beta h i).trans hb.le),
    hb ▸ singular_limit F h⟩

end SwitchedDAE
