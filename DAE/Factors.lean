module
public import DAE.Representatives
public import DAE.Existence
public import DAE.MainLimit

/-!
# Statements on the actual quotients

The intrinsic irreducibility and maximum statements use the quotient norm. A flag
of shortest possible length gives a constant that works for every flag.
-/

public section
noncomputable section
open Filter Topology NormedSpace
open scoped ENNReal

namespace SwitchedDAE

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : Modes ι E} {X Y : Op E} {ε s t : ℝ}

namespace Flag
variable [FiniteDimensional ℝ E] (F : Flag A) (i : Fin F.r)

lemma factor_nontrivial : Nontrivial (F.Factor i) := by
  obtain ⟨x, hx, hx'⟩ := IsConcreteLE.exists_of_lt (F.strict _ i.isLt)
  exact ⟨(F.lower i).mkQ ⟨x, hx⟩, 0, fun h => hx' ((Submodule.Quotient.mk_eq_zero
    (F.lower i)).mp h)⟩

variable [Finite ι] [Nontrivial E]

lemma maximum (ha : Aligned A) :
    IsGreatest (Set.range fun j : Fin F.r => exponent (F.quotient j) 0) (beta A) := by
  let _ : Nonempty (Fin F.r) := ⟨⟨0, F.positive⟩⟩
  obtain ⟨j, hj⟩ := Finite.exists_max fun j => exponent (F.part j) 0
  constructor
  · refine ⟨j, ?_⟩
    simp only [← F.quotient_exponent]
    exact le_antisymm (F.diagonal_le_beta ha j) ((F.beta_eq_max ha).le.trans (iSup_le hj))
  · rintro _ ⟨k, rfl⟩
    simp only [← F.quotient_exponent]
    exact F.diagonal_le_beta ha k

end Flag

/-- Choosing a flag of minimal length makes the constant independent of
the flag as well as of the horizons, perturbations and switching words. -/
lemma uniform_polynomial [FiniteDimensional ℝ E] [Finite ι] [Nontrivial E]
    (ha : Aligned A) {b : ℝ} (hb : beta A ≤ b) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      (∀ F : Flag A, ∀ t : ℝ, 0 < t → worst A ε t ≤ ENNReal.ofReal
        (C * (1 + scale A ε * t) ^ (F.r - 1) * Real.exp ((b + C * ε) * t))) ∧
      exponent A ε ≤ ((b + C * ε : ℝ) : EReal) := by
  classical
  have hex : ∃ r, ∃ F : Flag A, F.r = r := by
    obtain ⟨F⟩ := flag_exists A
    exact ⟨F.r, F, rfl⟩
  obtain ⟨G, hG⟩ := Nat.find_spec hex
  obtain ⟨C, hC, H⟩ := poly_conclusion G ha hb
  refine ⟨C, hC, fun e he he' => ⟨fun F t ht => ?_, (H e he he').2⟩⟩
  have hlen : G.r ≤ F.r := hG.le.trans (Nat.find_min' hex ⟨F, rfl⟩)
  have hs := zero_le_one.trans (scale_ge_one (A := A) he he')
  have hc := zero_le_one.trans hC
  refine ((H e he he').1 t ht).trans (ENNReal.ofReal_le_ofReal ?_)
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hc) (Real.exp_pos _).le
  exact pow_le_pow_right₀ (le_add_of_nonneg_right (mul_nonneg hs ht.le))
    (Nat.sub_le_sub_right hlen 1)

end SwitchedDAE
