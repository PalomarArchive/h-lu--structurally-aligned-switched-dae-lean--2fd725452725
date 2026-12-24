module
public import DAE.FixedTime
public import DAE.MainLimit

/-!
# Dependence on the horizon

A repeated-interval estimate bounds the exponent by each positive-time rate.
Extending or splitting a word controls changes in its worst norm and yields the
intermediate value argument.
-/

public section
noncomputable section
open Filter Topology NormedSpace
open scoped ENNReal

namespace SwitchedDAE

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : Modes ι E} {X Y : Op E} {ε s t : ℝ}

variable [CompleteSpace E] [Nontrivial E] [Finite ι]

omit [Finite ι] in
/-- A fixed interval can be repeated as a *bound*, leaving a remainder of
bounded duration. This works at any strictly positive horizon. -/
lemma bound_by_interval (ha : Aligned A) (he : ε ≠ 0) (ht : 0 < t)
    {b d : ℝ} (hd : ∀ p, ‖generator A ε p‖ ≤ d)
    (hb : ∀ Y, Word A ε t Y → ‖Y‖ ≤ Real.exp (b * t)) :
    exponent A ε ≤ b := by
  let C := Real.exp (|d - b| * t)
  have h (n : ℕ) : ∀ u X, Word A ε u X → u ≤ n * t → ‖X‖ ≤ C * Real.exp (b * u) := by
    induction n with
    | zero =>
      intro u X w hu
      have hz : u = 0 := le_antisymm (by simpa using hu) w.nonneg
      subst u
      rw [w.zero, norm_one, mul_zero, Real.exp_zero, mul_one]
      exact Real.one_le_exp (by positivity)
    | succ n ih =>
      intro u X w hu
      rcases le_total u t with hus | hsu
      · refine (w.norm_exp_bound he hd).trans ?_
        unfold C
        rw [← Real.exp_add, Real.exp_le_exp, ← sub_le_iff_le_add, ← sub_mul]
        exact mul_le_mul (le_abs_self _) hus w.nonneg (abs_nonneg _)
      obtain ⟨Y, Z, wy, wz, rfl⟩ :=
        w.split ha ht.le (sub_nonneg.mpr hsu) (add_sub_cancel t u).symm
      have hh := ih _ _ wz (by push_cast at hu; linarith)
      refine (norm_mul_le _ _).trans ((mul_le_mul (hb Y wy) hh (norm_nonneg _)
        (Real.exp_pos _).le).trans_eq ?_)
      rw [mul_left_comm, ← Real.exp_add, ← mul_add, add_sub_cancel]
  apply exponent_le_const (K := C)
  intro u _ Y w
  obtain ⟨n, hn⟩ := exists_nat_gt (u / t)
  exact h _ _ _ w (le_of_lt ((div_lt_iff₀ ht).mp hn))

lemma exponent_le_rate (ha : Aligned A) (he : ε ≠ 0) (ht : 0 < t) :
    exponent A ε ≤ rate A ε t := by
  by_contra! hn
  obtain ⟨b, hb, hb'⟩ := EReal.exists_between_coe_real hn
  obtain ⟨d, _, hd⟩ := uniform_bound fun p => ‖generator A ε p‖
  exact hb'.not_ge (bound_by_interval ha he ht hd ((rate_le ht).mp hb.le))

lemma rate_tendsto (ha : Aligned A) (he : ε ≠ 0) :
    Tendsto (rate A ε) atTop (𝓝 (exponent A ε)) := by
  refine tendsto_order.mpr ⟨fun a ha' => ?_, fun _ hh => eventually_lt_of_limsup_lt hh⟩
  filter_upwards [eventually_gt_atTop 0] with t ht
  exact ha'.trans_le (exponent_le_rate ha he ht)

variable [Nonempty ι]

/-- Extending or trimming the time horizon by Δ changes the ODE worst norm
by a factor of at most exp(d |Δ|), in either direction. -/
lemma horizon_bound (ha : Aligned A) (he : ε ≠ 0)
    {d : ℝ} (hd : ∀ p, ‖generator A ε p‖ ≤ d) (ht : 0 < t) :
    (worst A ε s).toReal ≤ (worst A ε t).toReal * Real.exp (d * |s - t|) := by
  have hs' := worst_ne_top A he s
  have ht' := worst_ne_top A he t
  rw [← ENNReal.le_ofReal_iff_toReal_le hs' (by positivity), worst_le_real (by positivity)]
  intro Y w
  rcases lt_or_ge s t with h | h
  · let p : ι := Classical.arbitrary ι
    have u := (Word.single A ε p (sub_pos.mpr h)).mul w
    rw [sub_add_cancel] at u
    have hu := u.norm_le ht'
    have hi : exp ((-(t - s)) • generator A ε p) * (flow A ε p (t - s) * Y) = Y := by
      rw [ode_flow A he, ← mul_assoc, exp_inverse_left, one_mul]
    have hbound : ‖exp ((-(t - s)) • generator A ε p)‖ ≤ Real.exp (d * |s - t|) := by
      rw [neg_smul, ← smul_neg, abs_sub_comm, abs_of_pos (sub_pos.mpr h)]
      exact norm_time_exp_le (-generator A ε p) (sub_nonneg.mpr h.le) (d := d)
        (by rw [norm_neg]; apply hd)
    exact (congrArg norm hi).symm.le.trans ((norm_mul_le _ _).trans
      ((mul_le_mul hbound hu (norm_nonneg _) (Real.exp_pos _).le).trans_eq (mul_comm _ _)))
  · obtain ⟨U, V, wu, wv, rfl⟩ := w.split ha ht.le (sub_nonneg.mpr h) (add_sub_cancel t s).symm
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact (norm_mul_le _ _).trans (mul_le_mul (wu.norm_le ht') (wv.norm_exp_bound he hd)
      (norm_nonneg _) ENNReal.toReal_nonneg)

lemma continuous_worst (ha : Aligned A) (he : ε ≠ 0) :
    ContinuousOn (fun t => (worst A ε t).toReal) (Set.Ioi 0) := by
  obtain ⟨d, _, hd⟩ := uniform_bound fun p => ‖generator A ε p‖
  intro t ht
  let N := (worst A ε t).toReal
  have hlow : Tendsto (fun s => N * Real.exp (-(d * |t - s|))) (𝓝[Set.Ioi 0] t) (𝓝 N) := by
    have hc : Continuous (fun s => N * Real.exp (-(d * |t - s|))) := by fun_prop
    simpa using ((hc.tendsto t).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
  have hhigh : Tendsto (fun s => N * Real.exp (d * |s - t|)) (𝓝[Set.Ioi 0] t) (𝓝 N) := by
    have hc : Continuous (fun s => N * Real.exp (d * |s - t|)) := by fun_prop
    simpa using ((hc.tendsto t).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    exact horizon_bound ha he hd hs
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact horizon_bound ha he hd ht

/-- Intermediate rates are realized without selecting maximizers of the
matrix norm. Apply the intermediate value theorem to M(u) - exp(a u). -/
lemma crossing (ha : Aligned A) (he : ε ≠ 0) (hs : 0 < s) (hst : s ≤ t)
    {a : ℝ} (h₁ : (a : EReal) ≤ rate A ε s) (h₂ : rate A ε t ≤ (a : EReal)) :
    ∃ u ∈ Set.Icc s t, rate A ε u = (a : EReal) := by
  let f := fun u => (worst A ε u).toReal - Real.exp (a * u)
  have hc : ContinuousOn f (Set.Icc s t) :=
    ((continuous_worst ha he).mono (show Set.Icc s t ⊆ Set.Ioi 0 from fun _ hx => hs.trans_le hx.1)).sub
      (by fun_prop)
  have hlo : f t ≤ 0 := sub_nonpos.mpr
    ((ENNReal.le_ofReal_iff_toReal_le (worst_ne_top A he t) (Real.exp_pos _).le).mp
      ((log_rate_le (hs.trans_le hst)).mp h₂))
  have hhi : 0 ≤ f s := sub_nonneg.mpr
    ((ENNReal.ofReal_le_iff_le_toReal (worst_ne_top A he s)).mp ((le_log_rate hs).mp h₁))
  obtain ⟨u, hu, hz⟩ := intermediate_value_Icc' hst hc (Set.mem_Icc.mpr ⟨hlo, hhi⟩)
  have hu' := hs.trans_le hu.1
  have hu'' : worst A ε u = ENNReal.ofReal (Real.exp (a * u)) := by
    rw [← sub_eq_zero.mp hz, ENNReal.ofReal_toReal (worst_ne_top _ he _)]
  exact ⟨u, hu, le_antisymm ((log_rate_le hu').mpr hu''.le)
    ((le_log_rate hu').mpr hu''.ge)⟩

end SwitchedDAE
