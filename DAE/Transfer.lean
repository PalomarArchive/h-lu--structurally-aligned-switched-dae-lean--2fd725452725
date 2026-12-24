module
public import DAE.Normalize

/-!
# A common rate on all diagonal blocks

Use a product perturbation estimate and the exponential series to transfer a DAE
bound to the perturbed family. Choose the local time scale according to product
boundedness.
-/

@[expose] public section
noncomputable section
open Filter Topology NormedSpace
open scoped ENNReal

namespace SwitchedDAE

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : Modes ι E} {X Y : Op E} {ε s t : ℝ}

variable [CompleteSpace E] [Nontrivial E] [Finite ι]
variable {b K : ℝ}

/-- Lemma 2.1 in a form allowing a common multiplicative constant.
The product perturbation estimate is applied before summing the series,
so K occurs once in the result. -/
lemma transfer (h : Aligned A) (hk : 1 ≤ K)
    (hb : ∀ t X, Word A 0 t X → ‖X‖ ≤ K * Real.exp (b * t)) :
    ∃ c : ℝ, ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 → ∀ t X, Word A ε t X →
      ‖X‖ ≤ K * Real.exp ((b + c * ε) * t) := by
  have hK := zero_le_one.trans hk
  obtain ⟨D, hD, hd⟩ := uniform_bound fun p => ‖A.D p‖ ^ 2 * Real.exp ‖A.D p‖ * ‖A.P p‖
  let B := ‖b‖ ^ 2 * Real.exp ‖b‖
  refine ⟨B + K * D, fun e he he' t X w => ?_⟩
  rcases eq_or_lt_of_le he with rfl | he
  · simpa using hb t X w
  let V := fun p => flow A 0 p e
  have hV (v : List ι) : ‖(v.map V).prod‖ ≤ K * Real.exp (b * e) ^ v.length := by
    rw [← Real.exp_nat_mul, mul_left_comm]
    exact hb _ _ (equidistant A 0 he v)
  have herr (p : ι) : ‖euler A e p - V p‖ ≤ D * e ^ 2 :=
    (h.euler_error p he.le he').trans (mul_le_mul_of_nonneg_right (hd p) (sq_nonneg _))
  have hn := w.poisson_one he
    (perturb_products V (euler A e) hK (Real.exp_pos _).le
      (mul_nonneg (zero_le_one.trans hD) (sq_nonneg _)) hV herr)
  refine hn.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right ?_ w.nonneg)) hK)
  rw [← div_eq_mul_inv, div_le_iff₀ he]
  unfold B
  linarith only [exp_linear_upper b he.le he']

variable [FiniteDimensional ℝ E] {F : Flag A}

lemma Diagonal.transfer (h : Diagonal F 0 b K) (ha : Aligned A) (hk : 1 ≤ K) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 → Diagonal F ε (b + c * ε) K := by
  choose d hd using fun i => SwitchedDAE.transfer (F.aligned i ha) hk (h i)
  obtain ⟨c, hc, H⟩ := uniform_bound d
  refine ⟨c, hc, fun e he he' i t X w => ?_⟩
  refine (hd i e he he' t X w).trans ?_
  have ht := w.nonneg
  have hK := zero_le_one.trans hk
  gcongr
  exact H i

omit [Nontrivial E] [CompleteSpace E] [FiniteDimensional ℝ E] [Finite ι] in
lemma scale_one (hp : PB A) (e : ℝ) : scale A e = 1 := by
  classical
  simp [scale, hp]

omit [Nontrivial E] [CompleteSpace E] [FiniteDimensional ℝ E] [Finite ι] in
lemma scale_inv (hp : ¬ PB A) (e : ℝ) : scale A e = e⁻¹ := by
  classical
  simp [scale, hp]

omit [Nontrivial E] [CompleteSpace E] [FiniteDimensional ℝ E] [Finite ι] in
lemma scale_ge_one (he : 0 < ε) (he' : ε ≤ 1) : 1 ≤ scale A ε := by
  by_cases hp : PB A
  · exact (scale_one hp _).ge
  · rw [scale_inv hp]
    exact one_le_inv₀ he |>.mpr he'

omit [FiniteDimensional ℝ E] [CompleteSpace E] [Nontrivial E] in
lemma generator_bound (A : Modes ι E) :
    ∃ d : ℝ, 1 ≤ d ∧ ∀ e : ℝ, 0 < e → e ≤ 1 → ∀ p,
      ‖generator A e p‖ ≤ d * e⁻¹ := by
  obtain ⟨d, hd, H⟩ := uniform_bound fun p => ‖A.D p‖ + ‖A.P p - 1‖
  refine ⟨d, hd, fun e he he' p => (norm_add_le _ _).trans ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr he.le), mul_comm e⁻¹]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (H p) (inv_nonneg.mpr he.le))
  rw [add_mul]
  exact add_le_add (le_mul_of_one_le_right (norm_nonneg _) ((one_le_inv₀ he).mpr he')) le_rfl

omit [FiniteDimensional ℝ E] in
/-- Uniform estimate on normalized short intervals. In the bounded case
the DAE is included at ε = 0. -/
lemma local_pieces (ha : Aligned A) (b : ℝ) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ e : ℝ, 0 ≤ e → e ≤ 1 → (PB A ∨ 0 < e) →
      0 < scale A e ∧ ∀ a : ℝ, b ≤ a → ∀ s Y, Word A e s Y → scale A e * s ≤ 1 →
        ‖Real.exp (-(a * s)) • Y‖ ≤ H := by
  by_cases hp : PB A
  · obtain ⟨K, d, hK, hd, h⟩ := hp.local_bound ha
    have hk := zero_le_one.trans hK
    have hd0 := zero_le_one.trans hd
    refine ⟨K * Real.exp (d + |b|), one_le_mul_of_one_le_of_one_le hK
      (Real.one_le_exp (by positivity)), fun e he _ _ => ?_⟩
    rw [scale_one hp]
    refine ⟨zero_lt_one, fun a ha' s Y w hs => ?_⟩
    rw [one_mul] at hs
    rw [normalize_le_iff, mul_assoc, ← Real.exp_add]
    have hs0 := w.nonneg
    refine (h e he s Y w).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hk)
    nlinarith [neg_le_abs b, mul_le_mul_of_nonneg_right ha' hs0,
      mul_le_of_le_one_right (abs_nonneg b) hs]
  · obtain ⟨d, hd, H⟩ := generator_bound A
    have hd0 := zero_le_one.trans hd
    refine ⟨Real.exp (d + |b|), Real.one_le_exp (by positivity), fun e _ he' h => ?_⟩
    have he := h.resolve_left hp
    rw [scale_inv hp]
    refine ⟨inv_pos.mpr he, fun a ha' s Y w hs => ?_⟩
    have hs0 := w.nonneg
    have hs1 : s ≤ 1 :=
      (le_mul_of_one_le_left hs0 ((one_le_inv₀ he).mpr he')).trans hs
    rw [normalize_le_iff, ← Real.exp_add]
    refine (w.norm_exp_bound he.ne' (H e he he')).trans (Real.exp_le_exp.mpr ?_)
    rw [mul_assoc]
    nlinarith [mul_le_of_le_one_right hd0 hs,
      mul_le_mul_of_nonneg_right ((neg_le_abs b).trans' (neg_le_neg ha')) hs0,
      mul_le_of_le_one_right (abs_nonneg b) hs1]

/-- A common diagonal DAE estimate alone suffices. The very same constant
works for all perturbations and, when PB holds, also at zero. -/
lemma Diagonal.poly (h : Diagonal F 0 b K) (ha : Aligned A) (hk : 1 ≤ K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 → (PB A ∨ 0 < ε) →
      ∀ t X, Word A ε t X →
        ‖X‖ ≤ C * (1 + scale A ε * t) ^ (F.r - 1) * Real.exp ((b + C * ε) * t) := by
  obtain ⟨c, hc, hc'⟩ := h.transfer ha hk
  obtain ⟨H, hH, hl⟩ := local_pieces ha b
  obtain ⟨D, hD, hd⟩ := F.polynomial ha hk hH
  refine ⟨max D c, hD.trans (le_max_left _ _), fun e he he' hp t X w => ?_⟩
  have hc0 := zero_le_one.trans hc
  obtain ⟨hL, H'⟩ := hl e he he' hp
  refine (hd e (b + c * e) _ hL (hc' e he he')
    (H' _ (le_add_of_nonneg_right (by positivity))) _ _ w).trans ?_
  have ht := w.nonneg
  have hd0 := zero_le_one.trans hD
  gcongr <;> first | exact le_max_left _ _ | exact le_max_right _ _

end SwitchedDAE
