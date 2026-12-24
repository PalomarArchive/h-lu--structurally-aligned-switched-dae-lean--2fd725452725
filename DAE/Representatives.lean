module
public import DAE.Quotient

/-!
# Equivalence with the normed quotient

The quotient maps are represented by compression followed by extension by zero.
Compare positive-duration words in both directions and absorb the resulting fixed
norm factors in exponential rates.
-/

@[expose] public section
noncomputable section
open Filter Topology NormedSpace
open scoped ENNReal

namespace SwitchedDAE

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : Modes ι E} {X Y : Op E} {ε s t : ℝ}

section
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  (e : W →L[ℝ] E) (q : E →L[ℝ] W)

/-- Extend an operator on W to E by using representatives in the range of e.
If q ∘ e = id this respects multiplication but need not preserve the unit. -/
def extendOp : Op W →L[ℝ] Op E :=
  (ContinuousLinearMap.compL ℝ E W E e).comp
    ((ContinuousLinearMap.compL ℝ E W W).flip q)

variable (he : ∀ x, q (e x) = x)
include he

lemma restrict_extend (Z : Op W) : extendOp q e (extendOp e q Z) = Z := by
  ext x
  change q (e (Z (q (e x)))) = _
  rw [he, he]

lemma extend_mul (Z R : Op W) :
    extendOp e q (Z * R) = extendOp e q Z * extendOp e q R := by
  ext x
  change e (Z (R (q x))) = e (Z (q (e (R (q x)))))
  rw [he]

lemma extend_dae [CompleteSpace E] [CompleteSpace W] (Z P : Op W) :
    exp (extendOp e q Z) * extendOp e q P = extendOp e q (exp Z * P) := by
  have hp (n : ℕ) : extendOp e q (Z ^ n * P) = (extendOp e q Z) ^ n * extendOp e q P := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', pow_succ', mul_assoc, extend_mul e q he, ih, mul_assoc]
  refine ((exp_series_hasSum_exp' (𝕂 := ℝ) (extendOp e q Z)).mul_right _).unique
    (((extendOp e q).hasSum ((exp_series_hasSum_exp' (𝕂 := ℝ) Z).mul_right P)).congr_fun ?_)
  intro n
  simp only [smul_mul_assoc, map_smul, hp]

variable {B : Modes ι W}
  (hf : ∀ p s, flow A 0 p s = extendOp e q (flow B 0 p s))

include hf

lemma word_restrict (w : Word A 0 t X) (ht : 0 < t) :
    ∃ Z, Word B 0 t Z ∧ X = extendOp e q Z := by
  induction w with
  | empty => exact (lt_irrefl _ ht).elim
  | @step u Y p s hs w ih =>
    rcases eq_or_lt_of_le w.nonneg with hu | hu
    · subst u
      exact ⟨_, .step p s hs .empty, by rw [w.zero, mul_one, mul_one, hf]⟩
    obtain ⟨Z, hZ, hY⟩ := ih hu
    exact ⟨_, .step p s hs hZ, by rw [hY, hf, extend_mul e q he]⟩

lemma word_extend {Z : Op W} (w : Word B 0 t Z) (ht : 0 < t) :
    Word A 0 t (extendOp e q Z) := by
  induction w with
  | empty => exact (lt_irrefl _ ht).elim
  | @step u Y p s hs w ih =>
    rcases eq_or_lt_of_le w.nonneg with hu | hu
    · subst u
      rw [w.zero, mul_one, ← hf]
      simpa using (Word.step (A := A) (ε := 0) p s hs .empty)
    rw [extend_mul e q he, ← hf]
    exact .step p s hs (ih hu)

omit he hf in
lemma exponent_comparison (K : ℝ) (hK : 0 ≤ K)
    (hb : ∀ t, 0 < t → ∀ X, Word A 0 t X → ∃ Z, Word B 0 t Z ∧ ‖X‖ ≤ K * ‖Z‖) :
    exponent A 0 ≤ exponent B 0 := by
  refine exponent_le_iff.mpr fun b h => ?_
  obtain ⟨c, hc, hcb⟩ := EReal.exists_between_coe_real h
  have H := exponent_le_iff.mp (le_refl (exponent B 0)) c hc
  have hbc : 0 < b - c := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hcb)
  have lim : Tendsto (fun t => Real.exp ((b - c) * t)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hbc)
  filter_upwards [H, lim.eventually (eventually_ge_atTop K), eventually_gt_atTop 0]
    with t ht hk hp
  intro Y w
  obtain ⟨Z, hZ, hY⟩ := hb _ hp _ w
  refine hY.trans ((mul_le_mul_of_nonneg_left (ht _ hZ) hK).trans
    ((mul_le_mul_of_nonneg_right hk (Real.exp_pos _).le).trans_eq ?_))
  rw [← Real.exp_add, sub_mul, sub_add_cancel]

lemma exponent_extend : exponent A 0 = exponent B 0 := by
  apply le_antisymm
  · refine exponent_comparison ‖extendOp e q‖ (norm_nonneg (extendOp e q)) fun t ht X w => ?_
    obtain ⟨Z, hZ, rfl⟩ := word_restrict e q he hf w ht
    exact ⟨Z, hZ, (extendOp e q).le_opNorm Z⟩
  · refine exponent_comparison ‖extendOp q e‖ (norm_nonneg (extendOp q e)) fun t ht Z w => ?_
    refine ⟨_, word_extend e q he hf w ht, ?_⟩
    simpa only [restrict_extend e q he] using (extendOp q e).le_opNorm (extendOp e q Z)

end

namespace Flag

variable [FiniteDimensional ℝ E] (F : Flag A) (i : Fin F.r)

/-- Include each coset by taking its chosen representative. -/
def representative : F.Factor i →L[ℝ] E :=
  ((F.lower i).liftQ ((F.proj i).toLinearMap.comp (F.V (i.val + 1)).subtype)
    (fun {_} hx => F.proj_kill i hx)).toContinuousLinearMap

/-- Project the ambient space into the numerator and take a coset. -/
def coordinates : E →L[ℝ] F.Factor i :=
  ((F.lower i).mkQ.comp
    ((F.proj i).toLinearMap.codRestrict _ (F.proj_mem i))).toContinuousLinearMap

lemma coordinates_representative (z : F.Factor i) :
    F.coordinates i (F.representative i z) = z := by
  obtain ⟨x, rfl⟩ := (F.lower i).mkQ_surjective z
  symm
  apply (Submodule.Quotient.eq (F.lower i)).mpr
  change x.val - F.proj i (F.proj i x.val) ∈ F.V i
  rw [proj_idem]
  exact F.proj_diff i x.property

lemma extended_P (p : ι) :
    (F.part i).P p = extendOp (F.representative i) (F.coordinates i) ((F.quotient i).P p) := by
  ext x
  rfl

lemma extended_D (p : ι) :
    (F.part i).D p = extendOp (F.representative i) (F.coordinates i) ((F.quotient i).D p) := by
  ext x
  rfl

lemma quotient_aligned (ha : Aligned A) : Aligned (F.quotient i) := by
  have inj := Function.LeftInverse.injective
    (restrict_extend _ _ (F.coordinates_representative i))
  intro p
  obtain ⟨hp, hd, hpd⟩ := F.aligned i ha p
  rw [F.extended_P] at hp
  rw [F.extended_P, F.extended_D] at hd hpd
  exact ⟨inj (by rw [extend_mul _ _ (F.coordinates_representative i), hp]),
    inj (by rw [extend_mul _ _ (F.coordinates_representative i), hd]),
    inj (by rw [extend_mul _ _ (F.coordinates_representative i), hpd])⟩

/-- Changing to the actual quotient and its quotient norm preserves the rate,
even when the rate is infinite. -/
lemma quotient_exponent :
    exponent (F.part i) 0 = exponent (F.quotient i) 0 := by
  refine exponent_extend _ _ (F.coordinates_representative i) ?_
  intro p s
  rw [dae_flow, dae_flow, F.extended_P, F.extended_D, ← map_smul]
  exact extend_dae _ _ (F.coordinates_representative i) _ _

lemma quotient_pb [Finite ι] (ha : Aligned A) :
    PB (F.part i) ↔ PB (F.quotient i) := by
  apply not_iff_not.mp
  rw [← full_criterion (F.aligned i ha), ← full_criterion (F.quotient_aligned i ha),
    F.quotient_exponent]

end Flag
end SwitchedDAE
