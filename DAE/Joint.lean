module
public import DAE.Selection

/-!
# The interval of simultaneous limits

Bound all possible limits and combine the inequalities with the full-sequence
construction in `DAE.Selection`.
-/

public section
noncomputable section
open Filter Topology NormedSpace
open scoped ENNReal

namespace SwitchedDAE

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : Modes ι E} {X Y : Op E} {ε s t : ℝ}

variable [Finite ι] [CompleteSpace E] [Nontrivial E] [FiniteDimensional ℝ E]
  {e u : ℕ → ℝ} {a : EReal}

/-- All simultaneous limits dominate the singular limit. -/
lemma joint_lower (F : Flag A) (ha : Aligned A) (he : Tendsto e atTop (𝓝[>] 0))
    (hu : ∀ n, 0 < u n) (h : Tendsto (fun n => rate A (e n) (u n)) atTop (𝓝 a)) :
    beta A ≤ a := by
  refine le_of_tendsto_of_tendsto ((singular_limit F ha).comp he) h ?_
  filter_upwards [he.eventually_mem self_mem_nhdsWithin] with n hn
  exact exponent_le_rate ha (ne_of_gt hn) (hu n)

/-- When the full exponent is below a real b, product boundedness makes
the polynomial prefactor independent of the perturbation. -/
lemma joint_upper (F : Flag A) (ha : Aligned A) (he : Tendsto e atTop (𝓝[>] 0))
    (hu : Tendsto u atTop atTop) (h : Tendsto (fun n => rate A (e n) (u n)) atTop (𝓝 a)) :
    a ≤ exponent A 0 := by
  by_contra! hn
  have hp : PB A := by
    by_contra hp
    exact (ne_top_of_lt hn) ((full_criterion ha).mpr hp)
  obtain ⟨b, hb, hba⟩ := EReal.exists_between_coe_real hn
  obtain ⟨c, hbc, hca⟩ := EReal.exists_between_coe_real hba
  obtain ⟨d, hcd, hda⟩ := EReal.exists_between_coe_real hca
  obtain ⟨C, hC, H⟩ := poly_upper F ha ((beta_le_exponent A).trans hb.le)
  have h₁ : ∀ᶠ n in atTop, b + C * e n ≤ c := by
    have hc : Continuous (fun x : ℝ => b + C * x) := by fun_prop
    have he' : Tendsto e atTop (𝓝 0) := he.mono_right nhdsWithin_le_nhds
    have ht : Tendsto (fun n => b + C * e n) atTop (𝓝 b) := by
      simpa [Function.comp_def] using (hc.tendsto 0).comp he'
    exact ht.eventually_le_const (EReal.coe_lt_coe_iff.mp hbc)
  have h₂ := hu.eventually (poly_eventually (zero_le_one.trans hC) zero_le_one
    (F.r - 1) (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hcd)))
  apply hda.not_ge
  refine le_of_tendsto h ?_
  filter_upwards [h₁, h₂, he.eventually_mem self_mem_nhdsWithin,
    he.eventually_mem (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)),
    hu.eventually (eventually_gt_atTop 0)] with n h₁' h₂' he₀ he₁ ht
  refine (rate_le ht).mpr fun X w => ?_
  have h' := H _ (le_of_lt he₀) (le_of_lt he₁) (.inl hp) _ _ w
  rw [scale_one hp] at h'
  refine h'.trans ((mul_le_mul h₂' (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h₁' ht.le))
    (Real.exp_pos _).le (Real.exp_pos _).le).trans_eq ?_)
  rw [← Real.exp_add, sub_mul, sub_add_cancel]

/-- Every prescribed vanishing sequence has the full closed interval as
its set of joint limits. -/
theorem joint_interval [Nonempty ι] (F : Flag A) (ha : Aligned A)
    (he : Tendsto e atTop (𝓝[>] 0)) :
    jointLimits A e = Set.Icc (beta A) (exponent A 0) := by
  ext a
  constructor
  · rintro ⟨t, hp, ht, h⟩
    exact ⟨joint_lower F ha he hp h, joint_upper F ha he ht h⟩
  · exact fun h => realize F ha he h.1 h.2

end SwitchedDAE
