module
public import DAE.Words
public import DAE.Spectral

/-!
# Extended growth rates

Real exponential bounds express inequalities for the logarithms even at zero and
infinity. Repetition and positive-duration approximation give the periodic lower
bound.
-/

public section
noncomputable section
open Filter Topology NormedSpace
open scoped ENNReal

namespace SwitchedDAE

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : Modes ι E} {X Y : Op E} {ε s t : ℝ}

variable {b c : ℝ}

lemma Word.le_worst (w : Word A ε t X) :
    ENNReal.ofReal ‖X‖ ≤ worst A ε t :=
  le_iSup_of_le X (le_iSup_of_le w le_rfl)

lemma worst_le {m : ℝ≥0∞} :
    worst A ε t ≤ m ↔ ∀ X, Word A ε t X → ENNReal.ofReal ‖X‖ ≤ m := by
  simp only [worst, iSup_le_iff]

lemma worst_le_real (hc : 0 ≤ c) :
    worst A ε t ≤ ENNReal.ofReal c ↔ ∀ X, Word A ε t X → ‖X‖ ≤ c := by
  simp only [worst_le, ENNReal.ofReal_le_ofReal_iff hc]

lemma Word.norm_le (w : Word A ε t X) (h : worst A ε t ≠ ⊤) :
    ‖X‖ ≤ (worst A ε t).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal h).mp w.le_worst

lemma log_rate_le {m : ℝ≥0∞} (ht : 0 < t) :
    m.log / (t : EReal) ≤ (b : EReal) ↔ m ≤ ENNReal.ofReal (Real.exp (b * t)) := by
  rw [EReal.div_le_iff_le_mul (EReal.coe_pos.mpr ht) (EReal.coe_ne_top t),
    mul_comm, ← EReal.coe_mul, ← EReal.exp_le_exp_iff, ENNReal.exp_log, EReal.exp_coe]

lemma le_log_rate {m : ℝ≥0∞} (ht : 0 < t) :
    (b : EReal) ≤ m.log / (t : EReal) ↔ ENNReal.ofReal (Real.exp (b * t)) ≤ m := by
  rw [EReal.le_div_iff_mul_le (EReal.coe_pos.mpr ht) (EReal.coe_ne_top t),
    ← EReal.coe_mul, ← EReal.exp_le_exp_iff, ENNReal.exp_log, EReal.exp_coe]

lemma rate_le (ht : 0 < t) :
    rate A ε t ≤ (b : EReal) ↔ ∀ X, Word A ε t X → ‖X‖ ≤ Real.exp (b * t) :=
  (log_rate_le ht).trans (worst_le_real (Real.exp_pos _).le)

lemma beta_le [FiniteDimensional ℝ E] :
    beta A ≤ (b : EReal) ↔
      ∀ t : ℝ, 0 < t → ∀ X, Word A 0 t X → gelfandRadius X ≤ Real.exp (b * t) := by
  simp only [beta, iSup_le_iff, radius_formula]
  exact forall_congr' fun _ => forall_congr' fun ht => forall_congr' fun _ =>
    forall_congr' fun _ => (log_rate_le ht).trans
      (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le)

lemma exponent_le_iff {a : EReal} :
    exponent A ε ≤ a ↔ ∀ b : ℝ, a < b →
      ∀ᶠ t in atTop, ∀ X, Word A ε t X → ‖X‖ ≤ Real.exp (b * t) := by
  rw [exponent, limsup_le_iff]
  constructor
  · intro H b hb
    filter_upwards [H b hb, eventually_gt_atTop 0] with t h ht
    exact (rate_le ht).mp h.le
  · intro H z hz
    obtain ⟨b, hb, hz'⟩ := EReal.exists_between_coe_real hz
    filter_upwards [H b hb, eventually_gt_atTop 0] with t h ht
    exact lt_of_le_of_lt ((rate_le ht).mpr h) hz'

lemma log_period_le_exponent (w : Word A ε t X) (ht : 0 < t) :
    (ENNReal.ofReal (gelfandRadius X)).log / (t : EReal) ≤ exponent A ε := by
  by_contra! hn
  obtain ⟨b, hb, hb'⟩ := EReal.exists_between_coe_real hn
  have h := (exponent_le_iff.mp (le_refl (exponent A ε))) b hb
  have lm : Tendsto (fun n : ℕ => (n : ℝ) * t) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const ht
  obtain ⟨n, hn', he⟩ := ((eventually_gt_atTop (0 : ℕ)).and (lm.eventually h)).exists
  have he' := (gelfandRadius_pow_le_norm_pow X hn'.ne').trans (he _ (w.pow n))
  rw [show b * (n * t) = n * (b * t) by ring, Real.exp_nat_mul] at he'
  have hle : gelfandRadius X ≤ Real.exp (b * t) :=
    le_of_pow_le_pow_left₀ hn'.ne' (Real.exp_pos _).le he'
  exact hb'.not_ge ((log_rate_le ht).mpr (ENNReal.ofReal_le_ofReal hle))

lemma beta_le_exponent [FiniteDimensional ℝ E] (A : Modes ι E) : beta A ≤ exponent A 0 := by
  simp only [beta, radius_formula]
  exact iSup_le fun _ => iSup_le fun ht => iSup_le fun _ =>
    iSup_le fun w => log_period_le_exponent w ht

lemma tendsto_ereal_of_bounds {α : Type*} {l : Filter α} {f : α → EReal} {x : EReal}
    (lo : ∀ b : ℝ, ↑b < x → ∀ᶠ u in l, ↑b ≤ f u)
    (hi : ∀ b : ℝ, x < ↑b → ∀ᶠ u in l, f u ≤ ↑b) :
    Tendsto f l (𝓝 x) := by
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨b, hb, hx⟩ := EReal.exists_between_coe_real ha
    exact (lo b hx).mono fun _ h => hb.trans_le h
  · obtain ⟨b, hx, hb⟩ := EReal.exists_between_coe_real ha
    exact (hi b hx).mono fun _ h => h.trans_lt hb

lemma rate_eq_top (ht : 0 < t) (h : worst A ε t = ⊤) : rate A ε t = ⊤ := by
  rw [rate, h, ENNReal.log_top, EReal.top_div_of_pos_ne_top (EReal.coe_pos.mpr ht)
    (EReal.coe_ne_top t)]

lemma periodic_lower [FiniteDimensional ℝ E] [Nontrivial E] [CompleteSpace E] (h : Aligned A)
    {b : ℝ} (hb : (b : EReal) < beta A) :
    ∀ᶠ e in 𝓝[>] 0, (b : EReal) ≤ exponent A e := by
  have hn := mt beta_le.mpr hb.not_ge
  push Not at hn
  obtain ⟨t, ht, X, w, hx⟩ := hn
  obtain ⟨f, hf, lim⟩ := w.approx h
  filter_upwards [lim.eventually (radius_lower hx)] with e he
  exact le_trans ((le_log_rate ht).mpr (ENNReal.ofReal_le_ofReal he.le))
    (log_period_le_exponent (hf e) ht)

end SwitchedDAE
