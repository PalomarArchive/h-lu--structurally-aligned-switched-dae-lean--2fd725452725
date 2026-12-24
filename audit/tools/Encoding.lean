module
public import Solution

/-!
# Conventions used at the boundary of the two statements

These checks give the block-form specialization, an explicit list view of
the transition set, and the equivalence for eventually positive horizons.
They import the completed solution and add no hypotheses to its targets.
-/

public section
noncomputable section
open Filter Topology SwitchedDAE

namespace Encoding

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (A : Modes ι E)

/-- A mode-dependent quasi-Weierstrass splitting of the form displayed
before (1.1) gives all three support identities. Either summand may be zero. -/
theorem from_splitting (U V : ι → Type)
    [∀ p, AddCommGroup (U p)] [∀ p, Module ℝ (U p)]
    [∀ p, AddCommGroup (V p)] [∀ p, Module ℝ (V p)]
    (T : ∀ p, (U p × V p) ≃ₗ[ℝ] E) (J : ∀ p, U p →ₗ[ℝ] U p)
    (hp : ∀ p u v, A.P p (T p (u, v)) = T p (u, 0))
    (hd : ∀ p u v, A.D p (T p (u, v)) = T p (J p u, 0)) : Aligned A := by
  intro p
  refine ⟨?_, ?_, ?_⟩ <;> apply ContinuousLinearMap.ext <;> intro x <;>
    obtain ⟨⟨u, v⟩, rfl⟩ := (T p).surjective x <;>
    simp only [mul_apply_eq_comp, hp, hd]

/-- The sum and product of a list in matrix order are precisely (1.3).
Positivity excludes the empty list automatically at a positive horizon. -/
theorem word_iff_list (ε t : ℝ) (X : Op E) :
    Word A ε t X ↔ ∃ w : List (ι × ℝ),
      (∀ a ∈ w, 0 < a.2) ∧ (w.map Prod.snd).sum = t ∧
      (w.map fun a => flow A ε a.1 a.2).prod = X := by
  constructor
  · intro h
    induction h with
    | empty => exact ⟨[], by simp⟩
    | step p s hs _ ih =>
      obtain ⟨w, hw, rfl, rfl⟩ := ih
      exact ⟨(p, s) :: w, List.forall_mem_cons.mpr ⟨hs, hw⟩, by simp, by simp⟩
  · rintro ⟨w, hw, rfl, rfl⟩
    induction w with
    | nil => exact .empty
    | cons a w ih =>
      rw [List.forall_mem_cons] at hw
      exact .step a.1 a.2 hw.1 (ih hw.2)

/-- Allowing arbitrary finite initial horizons leaves the set unchanged.
Only eventually positive times matter to a sequence tending to infinity. -/
theorem horizons (ε : ℕ → ℝ) :
    jointLimits A ε = {a | ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧
      Tendsto (fun n => rate A (ε n) (t n)) atTop (𝓝 a)} := by
  ext a
  constructor
  · rintro ⟨t, _, ht, ha⟩
    exact ⟨t, ht, ha⟩
  · rintro ⟨t, ht, ha⟩
    have he : ∀ᶠ n in atTop, t n = max 1 (t n) :=
      (ht.eventually (eventually_ge_atTop 1)).mono fun _ hn => (max_eq_right hn).symm
    refine ⟨fun n => max 1 (t n), fun _ => lt_of_lt_of_le zero_lt_one (le_max_left _ _),
      ht.congr' he, ha.congr' ?_⟩
    filter_upwards [he] with n hn
    exact congrArg (rate A (ε n)) hn

end Encoding

#print axioms Encoding.from_splitting
#print axioms Encoding.word_iff_list
#print axioms Encoding.horizons
