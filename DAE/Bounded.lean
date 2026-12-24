module
public import DAE.Poisson

/-!
# Projection products and fixed-time boundedness

A bound for projection words gives uniform short-time estimates for both dynamics.
Conversely, a bound at a single positive DAE horizon controls every projection word
by shortening all but its last interval.
-/

public section
noncomputable section
open Filter Topology NormedSpace
open scoped ENNReal

namespace SwitchedDAE

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : Modes ι E} {X Y : Op E} {ε s t : ℝ}

lemma exponent_le_const {K b : ℝ} (hb : ∀ t, 0 < t → ∀ X, Word A ε t X →
    ‖X‖ ≤ K * Real.exp (b * t)) : exponent A ε ≤ b := by
  refine exponent_le_iff.mpr fun c hc => ?_
  have hbc : 0 < c - b := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hc)
  have lim : Tendsto (fun t => Real.exp ((c - b) * t)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hbc)
  filter_upwards [lim.eventually (eventually_ge_atTop K), eventually_gt_atTop 0] with t hk ht
  intro Y w
  refine (hb t ht Y w).trans ((mul_le_mul_of_nonneg_right hk (Real.exp_pos _).le).trans_eq ?_)
  rw [← Real.exp_add, sub_mul, sub_add_cancel]

lemma equidistant (A : Modes ι E) (ε : ℝ) (hs : 0 < s) (w : List ι) :
    Word A ε (w.length * s) (w.map fun p => flow A ε p s).prod := by
  induction w with
  | nil => simpa using (Word.empty (A := A) (ε := ε))
  | cons p w ih => simpa [add_mul, add_comm] using Word.step p s hs ih

lemma PB.euler [Finite ι] (h : PB A) :
    ∃ K d : ℝ, 1 ≤ K ∧ 1 ≤ d ∧ ∀ e : ℝ, 0 < e → ∀ w : List ι,
    ‖(w.map (SwitchedDAE.euler A e)).prod‖ ≤ K * (1 + d * e) ^ w.length := by
  obtain ⟨C, hC⟩ := h
  let K := max 1 C
  have hk : 1 ≤ K := le_max_left _ _
  obtain ⟨d, hd, hd'⟩ := uniform_bound fun p => ‖A.D p‖
  refine ⟨K, K * d, hk, one_le_mul_of_one_le_of_one_le hk hd, ?_⟩
  intro e he w
  rw [mul_assoc K d e]
  refine perturb_products A.P _ (le_trans zero_le_one hk) zero_le_one
    (mul_nonneg (le_trans zero_le_one hd) he.le) ?_ ?_ w
  · intro v
    simpa [K] using (hC v).trans (le_max_right 1 C)
  · intro p
    rw [SwitchedDAE.euler, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg he.le, mul_comm]
    exact mul_le_mul_of_nonneg_right (hd' p) he.le

variable [CompleteSpace E]

lemma continuous_dae_flow (A : Modes ι E) (p : ι) :
    Continuous (flow A 0 p) := by
  let := NormedAlgebra.restrictScalars ℚ ℝ (Op E)
  simp only [funext (dae_flow A p)]
  exact (exp_continuous.comp (continuous_id.smul continuous_const)).mul continuous_const

lemma projections_limit (A : Modes ι E) (w : List ι) :
    Tendsto (fun s => (w.map fun p => flow A 0 p s).prod) (𝓝[>] 0)
      (𝓝 (w.map A.P).prod) := by
  induction w with
  | nil => simp
  | cons p w ih =>
    have hp : Tendsto (flow A 0 p) (𝓝[>] 0) (𝓝 (A.P p)) := by
      simpa only [show flow A 0 p 0 = A.P p by simp] using
        (((continuous_dae_flow A p).tendsto 0).mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi 0)))
    simp only [List.map_cons, List.prod_cons]
    exact hp.mul ih

/-- Uniform local control, for every positive perturbation and the DAE. -/
lemma PB.local_bound [Finite ι] (h : PB A) (ha : Aligned A) :
    ∃ K d : ℝ, 1 ≤ K ∧ 1 ≤ d ∧ ∀ e : ℝ, 0 ≤ e → ∀ t X, Word A e t X →
    ‖X‖ ≤ K * Real.exp (d * t) := by
  obtain ⟨K, d, hK, hd, H⟩ := h.euler
  have hp {e : ℝ} (he : 0 < e) {t X} (w : Word A e t X) : ‖X‖ ≤ K * Real.exp (d * t) := by
    simpa only [add_sub_cancel_left, mul_inv_cancel_right₀ he.ne'] using w.poisson_one he (H e he)
  refine ⟨K, d, hK, hd, fun e he t X w => ?_⟩
  rcases eq_or_lt_of_le he with rfl | he
  · obtain ⟨f, hf, lim⟩ := w.approx ha
    refine le_of_tendsto lim.norm ?_
    filter_upwards [self_mem_nhdsWithin] with e he
    exact hp he (hf e)
  · exact hp he w

lemma PB.of_finite_worst [Finite ι] (ht : 0 < t) (hm : worst A 0 t ≠ ⊤) : PB A := by
  obtain ⟨K, hK, H⟩ := uniform_bound fun p => ‖exp ((-t) • A.D p)‖
  refine ⟨max ‖(1 : Op E)‖ (K * (worst A 0 t).toReal), ?_⟩
  rintro (_ | ⟨p, w⟩)
  · simp
  · simp only [List.map_cons, List.prod_cons]
    apply le_max_of_le_right
    have lim : Tendsto (fun s : ℝ => t - w.length * s) (𝓝[>] 0) (𝓝 t) := by
      have hc : Continuous (fun s : ℝ => t - w.length * s) := by fun_prop
      simpa only [mul_zero, sub_zero] using (hc.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))
    have Hf := (((continuous_dae_flow A p).tendsto t).comp lim).mul (projections_limit A w)
    have hn : ‖flow A 0 p t * (w.map A.P).prod‖ ≤ (worst A 0 t).toReal := by
      refine le_of_tendsto Hf.norm ?_
      filter_upwards [self_mem_nhdsWithin, lim.eventually (lt_mem_nhds ht)] with s hs hp
      have hw := Word.step p _ hp (equidistant A 0 hs w)
      rw [sub_add_cancel] at hw
      exact hw.norm_le hm
    have hle := (norm_mul_le (exp ((-t) • A.D p)) (flow A 0 p t * (w.map A.P).prod)).trans
      (mul_le_mul (H p) hn (norm_nonneg _) (zero_le_one.trans hK))
    rwa [dae_flow, ← mul_assoc, ← mul_assoc, exp_inverse_left, one_mul] at hle

lemma unbounded_worst [Finite ι] (h : ¬ PB A) (ht : 0 < t) :
    worst A 0 t = ⊤ := by
  by_contra hn
  exact h (PB.of_finite_worst ht hn)

lemma full_criterion [Finite ι] (ha : Aligned A) :
    exponent A 0 = ⊤ ↔ ¬ PB A := by
  constructor
  · intro he hp
    obtain ⟨K, d, _, _, H⟩ := hp.local_bound ha
    have := exponent_le_const (A := A) (ε := 0) (K := K) (b := d)
      fun t _ X w => H 0 le_rfl t X w
    exact (EReal.coe_ne_top d) (top_unique (he ▸ this))
  · intro hp
    apply Tendsto.limsup_eq
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    exact (rate_eq_top ht (unbounded_worst hp ht)).symm

end SwitchedDAE
