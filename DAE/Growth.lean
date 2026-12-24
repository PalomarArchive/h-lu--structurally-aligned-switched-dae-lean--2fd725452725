module
public import DAE.Transfer
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Polynomial estimates and the singular limit

A polynomial prefactor has vanishing exponential rate at fixed ε. Real cuts on both
sides of β handle finite and infinite values uniformly.
-/

@[expose] public section
noncomputable section
open Filter Topology NormedSpace
open scoped ENNReal

namespace SwitchedDAE

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : Modes ι E} {X Y : Op E} {ε s t : ℝ}

variable {b c C L K : ℝ}

lemma poly_eventually (hC : 0 ≤ C) (hL : 0 ≤ L) (n : ℕ) (hc : 0 < c) :
    ∀ᶠ t : ℝ in atTop, C * (1 + L * t) ^ n ≤ Real.exp (c * t) := by
  have hh := ((isLittleO_pow_exp_pos_mul_atTop n hc).const_mul_left
    (C * (1 + L) ^ n)).def zero_lt_one
  filter_upwards [hh, eventually_ge_atTop (1 : ℝ)] with t h ht
  have ht0 := zero_le_one.trans ht
  calc
    _ ≤ C * ((1 + L) * t) ^ n := by
      gcongr
      rw [add_mul, one_mul]
      exact add_le_add ht le_rfl
    _ = C * (1 + L) ^ n * t ^ n := by rw [mul_pow, mul_assoc]
    _ ≤ _ := by
      simpa only [one_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.norm_of_nonneg (by positivity : 0 ≤ C * (1 + L) ^ n * t ^ n)] using h

lemma poly_exponent (hC : 0 ≤ C) (hL : 0 ≤ L) (n : ℕ)
    (h : ∀ t X, Word A ε t X → ‖X‖ ≤ C * (1 + L * t) ^ n * Real.exp (b * t)) :
    exponent A ε ≤ b := by
  refine exponent_le_iff.mpr fun d hd => ?_
  have hbd := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hd)
  filter_upwards [poly_eventually hC hL n hbd] with t ht
  intro Y w
  refine (h t Y w).trans ((mul_le_mul_of_nonneg_right ht (Real.exp_pos _).le).trans_eq ?_)
  rw [← Real.exp_add, sub_mul, sub_add_cancel]

variable [FiniteDimensional ℝ E] [CompleteSpace E] [Nontrivial E] [Finite ι]
  {F : Flag A}

/-- Uniform estimate of Theorem 1.3. A real upper bound b for β suffices. -/
lemma poly_upper (F : Flag A) (ha : Aligned A) (hb : beta A ≤ b) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 → (PB A ∨ 0 < ε) →
      ∀ t X, Word A ε t X →
        ‖X‖ ≤ C * (1 + scale A ε * t) ^ (F.r - 1) * Real.exp ((b + C * ε) * t) := by
  obtain ⟨K, hk, H⟩ := F.diagonal_dae ha hb
  exact Diagonal.poly (F := F) H ha hk

lemma poly_conclusion (F : Flag A) (ha : Aligned A) (hb : beta A ≤ b) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      (∀ t : ℝ, 0 < t → worst A ε t ≤ ENNReal.ofReal
        (C * (1 + scale A ε * t) ^ (F.r - 1) * Real.exp ((b + C * ε) * t))) ∧
      exponent A ε ≤ ((b + C * ε : ℝ) : EReal) := by
  obtain ⟨C, hC, H⟩ := poly_upper F ha hb
  refine ⟨C, hC, fun e he he' => ?_⟩
  have hl := zero_le_one.trans (scale_ge_one (A := A) he he')
  have hc := zero_le_one.trans hC
  have h := H e he.le he' (Or.inr he)
  refine ⟨fun t ht => (worst_le_real (by positivity)).mpr (h t), ?_⟩
  exact poly_exponent hc hl _ h

lemma PB.beta_eq (hp : PB A) (F : Flag A) (ha : Aligned A) :
    beta A = exponent A 0 := by
  apply le_antisymm (beta_le_exponent A)
  by_contra! hn
  obtain ⟨b, hb, hb'⟩ := EReal.exists_between_coe_real hn
  obtain ⟨C, hC, H⟩ := poly_upper F ha hb.le
  have h := H 0 le_rfl zero_le_one (Or.inl hp)
  simp only [mul_zero, add_zero, scale_one hp] at h
  exact hb'.not_ge (poly_exponent (zero_le_one.trans hC) zero_le_one _ h)

lemma upper_near {f : ℝ → EReal}
    (h : ∃ C : ℝ, ∀ e : ℝ, 0 < e → e ≤ 1 → f e ≤ ((b + C * e : ℝ) : EReal))
    (hc : b < c) : ∀ᶠ e in 𝓝[>] 0, f e ≤ (c : EReal) := by
  obtain ⟨C, H⟩ := h
  have lim : Tendsto (fun e : ℝ => b + C * e) (𝓝[>] 0) (𝓝 b) := by
    have ht : Continuous (fun e : ℝ => b + C * e) := by fun_prop
    simpa using (ht.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1)),
    lim.eventually_le_const hc] with e he he' hce
  exact (H e he (le_of_lt he')).trans (EReal.coe_le_coe_iff.mpr hce)

lemma singular_limit (F : Flag A) (ha : Aligned A) :
    Tendsto (exponent A) (𝓝[>] 0) (𝓝 (beta A)) := by
  refine tendsto_ereal_of_bounds (fun _ hb => periodic_lower ha hb) (fun c hc => ?_)
  obtain ⟨b, hb, hbc⟩ := EReal.exists_between_coe_real hc
  obtain ⟨C, _, H⟩ := poly_conclusion F ha hb.le
  exact upper_near ⟨C, fun e he he' => (H e he he').2⟩ (EReal.coe_lt_coe_iff.mp hbc)

omit [FiniteDimensional ℝ E] [Nontrivial E] in
/-- Below a strict real upper rate all DAE transitions satisfy a single
exponential estimate. This uses product boundedness on the same space. -/
lemma global_bound (ha : Aligned A) (hb : exponent A 0 < (b : EReal)) :
    ∃ K : ℝ, ∀ t X, Word A 0 t X → ‖X‖ ≤ K * Real.exp (b * t) := by
  have hp : PB A := by
    by_contra hn
    exact (ne_top_of_lt hb) ((full_criterion ha).mpr hn)
  obtain ⟨K, d, hK, _, H⟩ := hp.local_bound ha
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    ((exponent_le_iff.mp (le_refl (exponent A 0))) b hb)
  let R := K * Real.exp (|d - b| * max T 0)
  have hr : 1 ≤ R := one_le_mul_of_one_le_of_one_le hK (Real.one_le_exp (by positivity))
  refine ⟨R, fun t X w => ?_⟩
  rcases le_total T t with ht | ht
  · exact (hT t ht X w).trans (le_mul_of_one_le_left (Real.exp_pos _).le hr)
  refine (H 0 le_rfl t X w).trans ?_
  unfold R
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (zero_le_one.trans hK)
  rw [← sub_le_iff_le_add, ← sub_mul]
  exact mul_le_mul (le_abs_self _) (ht.trans (le_max_left _ _)) w.nonneg (abs_nonneg _)

/-- For the reverse inequality we can transfer a common upper rate first
and then use the periodic lower bound. No separate triangular-spectrum
theorem is required. -/
lemma Flag.beta_eq_max (F : Flag A) (ha : Aligned A) :
    beta A = ⨆ i : Fin F.r, exponent (F.part i) 0 := by
  apply le_antisymm _ (iSup_le (F.diagonal_le_beta ha))
  by_contra! hn
  obtain ⟨b, hb, hb'⟩ := EReal.exists_between_coe_real hn
  obtain ⟨c, hbc, hc⟩ := EReal.exists_between_coe_real hb'
  obtain ⟨d, hcd, hd⟩ := EReal.exists_between_coe_real hc
  obtain ⟨K, hK, H⟩ := finite_uniform (P := fun i : Fin F.r => fun K =>
    ∀ t X, Word (F.part i) 0 t X → ‖X‖ ≤ K * Real.exp (b * t))
    (fun _ _ _ hle h t X w => (h t X w).trans
      (mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le))
    (fun i => global_bound (F.aligned i ha) (lt_of_le_of_lt (le_iSup (fun j => exponent (F.part j) 0) i) hb))
  obtain ⟨C, hC, h⟩ := Diagonal.poly (F := F) H ha hK
  have hu : ∀ᶠ e in 𝓝[>] 0, exponent A e ≤ (c : EReal) := by
    apply upper_near _ (EReal.coe_lt_coe_iff.mp hbc)
    refine ⟨C, fun e he he' => ?_⟩
    exact poly_exponent (zero_le_one.trans hC)
      (zero_le_one.trans (scale_ge_one he he')) _ (h e he.le he' (Or.inr he))
  obtain ⟨_, le₁, le₂⟩ := ((periodic_lower ha hd).and hu).exists
  exact hcd.not_ge (le₁.trans le₂)

lemma Flag.block_criterion (F : Flag A) (ha : Aligned A) :
    beta A = ⊤ ↔ ∃ i : Fin F.r, ¬ PB (F.part i) := by
  rw [F.beta_eq_max ha]
  constructor
  · intro he
    let _ : Nonempty (Fin F.r) := ⟨⟨0, F.positive⟩⟩
    obtain ⟨i, hi⟩ := Finite.exists_max fun i => exponent (F.part i) 0
    exact ⟨i, (full_criterion (F.aligned i ha)).mp (top_unique (he ▸ iSup_le hi))⟩
  · rintro ⟨i, hi⟩
    exact top_unique (((full_criterion (F.aligned i ha)).mpr hi).symm.le.trans (le_iSup (fun j => exponent (F.part j) 0) i))

end SwitchedDAE
