module
public import DAE.Rescale
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Fixed positive horizons

Bound the Euler products by a constant near the prescribed horizon and a pair of
tilted exponentials outside the window. The transform of each tilt converges to
one. Lower bounds follow from fixed words.
-/

@[expose] public section
noncomputable section
open Filter Topology NormedSpace
open scoped ENNReal

namespace SwitchedDAE

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : Modes ι E} {X Y : Op E} {ε s t : ℝ}

/-- The two tails can be dominated by exponentials which are both tiny at t.
The slopes depend on the accuracy and window, never on the switching law. -/
lemma tail_tilts (K d t : ℝ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ a b : ℝ, ∀ s : ℝ, δ ≤ |s - t| →
      K * Real.exp (d * s) ≤ η * Real.exp (a * (s - t)) + η * Real.exp (b * (s - t)) := by
  have lim : Tendsto (fun u : ℝ => η * Real.exp (u * δ)) atTop atTop :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const hδ)).const_mul_atTop hη
  obtain ⟨u, hu, h⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (lim.eventually (eventually_ge_atTop (K * Real.exp (d * t))))).exists
  refine ⟨d + u, d - u, fun s hs => ?_⟩
  have hz : K * Real.exp (d * t) ≤ η * Real.exp (u * |s - t|) :=
    h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hs hu)) hη.le)
  calc
    K * Real.exp (d * s) = K * Real.exp (d * t) * Real.exp (d * (s - t)) := by
      rw [mul_assoc, ← Real.exp_add, show d * t + d * (s - t) = d * s by ring]
    _ ≤ η * Real.exp (u * |s - t|) * Real.exp (d * (s - t)) :=
      mul_le_mul_of_nonneg_right hz (Real.exp_pos _).le
    _ ≤ _ := by
      rw [mul_assoc, ← Real.exp_add]
      rcases le_total 0 (s - t) with hst | hst
      · rw [abs_of_nonneg hst, show u * (s - t) + d * (s - t) = (d + u) * (s - t) by ring]
        exact le_add_of_nonneg_right (by positivity)
      · rw [abs_of_nonpos hst, show u * -(s - t) + d * (s - t) = (d - u) * (s - t) by ring]
        exact le_add_of_nonneg_left (by positivity)

/-- Poisson transform of one tilted exponential of the sampled duration. -/
def tilt (t a e : ℝ) : ℝ :=
  Real.exp (-(a * t)) * Real.exp (((Real.exp (a * e) - 1) * e⁻¹) * t)

lemma tilt_tendsto (t a : ℝ) : Tendsto (tilt t a) (𝓝[>] 0) (𝓝 1) := by
  have hx : HasDerivAt (fun e : ℝ => Real.exp (a * e)) a 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul a).exp
  have hl : Tendsto (fun e : ℝ => (Real.exp (a * e) - 1) * e⁻¹) (𝓝[>] 0) (𝓝 a) := by
    simpa [smul_eq_mul, mul_comm] using hx.tendsto_slope_zero_right
  have hh := ((hl.mul_const t).rexp).const_mul (Real.exp (-(a * t)))
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hh
  exact hh

variable [CompleteSpace E]

lemma Word.tilt_bound (w : Word A ε t X) (he : 0 < ε) (m η a b : ℝ)
    (h : ∀ v : List ι, ‖(v.map (euler A ε)).prod‖ ≤ m +
      (η * Real.exp (a * (v.length * ε - t)) + η * Real.exp (b * (v.length * ε - t)))) :
    ‖X‖ ≤ m + (η * tilt t a ε + η * tilt t b ε) := by
  let c : Fin 3 → ℝ := ![m, η * Real.exp (-(a * t)), η * Real.exp (-(b * t))]
  let r : Fin 3 → ℝ := ![1, Real.exp (a * ε), Real.exp (b * ε)]
  have H (v : List ι) :
      ‖(v.map (euler A ε)).prod‖ ≤ ∑ i, c i * r i ^ v.length := by
    refine (h v).trans_eq ?_
    simp only [Fin.sum_univ_three, c, r, Matrix.cons_val_zero, Matrix.cons_val_one,
      one_pow, mul_one]
    change _ = m + η * Real.exp (-(a * t)) * Real.exp (a * ε) ^ v.length +
        η * Real.exp (-(b * t)) * Real.exp (b * ε) ^ v.length
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_assoc η, mul_assoc η,
      ← Real.exp_add, ← Real.exp_add,
      show -(a * t)+ v.length * (a * ε) = a * (v.length * ε - t) by ring,
      show -(b * t)+ v.length * (b * ε) = b * (v.length * ε - t) by ring, add_assoc]
  refine (w.poisson he c r H).trans_eq ?_
  rw [Fin.sum_univ_three]
  change m * Real.exp (((1 - 1) * ε⁻¹) * t) +
      η * Real.exp (-(a * t)) * Real.exp (((Real.exp (a * ε) - 1) * ε⁻¹) * t) +
      η * Real.exp (-(b * t)) * Real.exp (((Real.exp (b * ε) - 1) * ε⁻¹) * t) = _
  simp [tilt, mul_assoc, add_assoc]

variable [Nontrivial E] [Finite ι]

/-- An upper bound at a fixed DAE horizon transfers with arbitrarily small
loss. The central window and both tails include the zero-count term. -/
lemma PB.fixed_upper (hp : PB A) (ha : Aligned A) (ht : 0 < t)
    {m d : ℝ} (hm : 0 ≤ m) (hd : m < d) (H : ∀ X, Word A 0 t X → ‖X‖ ≤ m) :
    ∀ᶠ e in 𝓝[>] 0, worst A e t ≤ ENNReal.ofReal d := by
  let η := (d - m) / 4
  have hη : 0 < η := by unfold η; linarith
  obtain ⟨δ, hδ, hnear⟩ := hp.near_time ha ht H hη
  obtain ⟨K, D, _, _, hg⟩ := hp.euler_growth
  obtain ⟨a, b, hfar⟩ := tail_tilts K D t hδ hη
  have hlim := (((tilt_tendsto t a).const_mul η).add
    ((tilt_tendsto t b).const_mul η)).const_add (m + η)
  have hd' : m + η + (η * 1 + η * 1) < d := by unfold η; linarith
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ),
    hlim.eventually_le_const hd'] with e he he' he''
  rw [worst_le_real (hm.trans hd.le)]
  intro Y w
  refine (w.tilt_bound he (m + η) η a b ?_).trans he''
  intro v
  rcases lt_or_ge |v.length * e - t| δ with hv | hv
  · exact (hnear e he he' v hv).trans (le_add_of_nonneg_right (by positivity))
  · exact ((hg e he v).trans (hfar _ hv)).trans (le_add_of_nonneg_left (by positivity))

omit [Nontrivial E] [Finite ι] in
lemma fixed_lower (ha : Aligned A) {m : ℝ≥0∞} (h : m < worst A 0 t) :
    ∀ᶠ e in 𝓝[>] 0, m < worst A e t := by
  rw [worst, lt_iSup_iff] at h
  obtain ⟨X, hX⟩ := h
  obtain ⟨w, hw⟩ := lt_iSup_iff.mp hX
  obtain ⟨f, hf, hl⟩ := w.approx ha
  filter_upwards [(ENNReal.tendsto_ofReal hl.norm).eventually (lt_mem_nhds hw)] with e he
  exact lt_of_lt_of_le he (hf e).le_worst

/-- Fixed-time convergence, including infinite or zero DAE worst norm. -/
theorem fixed_time (ha : Aligned A) (ht : 0 < t) :
    Tendsto (fun e => worst A e t) (𝓝[>] 0) (𝓝 (worst A 0 t)) := by
  refine tendsto_order.mpr ⟨fun _ h => fixed_lower ha h, fun m hm => ?_⟩
  have hne := ne_top_of_lt hm
  obtain ⟨d, _, hd, hd'⟩ := ENNReal.lt_iff_exists_real_btwn.mp hm
  have hp := PB.of_finite_worst ht hne
  filter_upwards [hp.fixed_upper ha ht ENNReal.toReal_nonneg
    ((ENNReal.lt_ofReal_iff_toReal_lt hne).mp hd) (fun _ w => w.norm_le hne)] with e he
  exact he.trans_lt hd'

end SwitchedDAE
