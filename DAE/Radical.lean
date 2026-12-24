module
public import DAE.Spectral
public import DAE.Quotient
public import Mathlib.RingTheory.Artinian.Module

/-!
# Nilpotence in the trace radical

Fitting decomposition for right multiplication by Z produces an idempotent in the
left ideal RZ. If the trace vanishes on that ideal, the idempotent is zero and Z is
nilpotent.
-/

@[expose] public section
noncomputable section
open Filter Topology NormedSpace
open scoped ENNReal

namespace SwitchedDAE

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : Modes ι E} {X Y : Op E} {ε s t : ℝ}

lemma nilpotent_of_no_idempotent {R : Type} [Ring R] [Algebra ℝ R]
    [FiniteDimensional ℝ R] (z : R)
    (h : ∀ e : R, e * e = e → (∃ b, e = b * z) → e = 0) : IsNilpotent z := by
  let L := LinearMap.mulRight ℝ z
  have pow (n : ℕ) (b : R) : (L ^ n) b = b * z ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, pow_succ, ← mul_assoc]; rfl
  obtain ⟨n, hc, hn⟩ :=
    (L.eventually_isCompl_ker_pow_range_pow.and (eventually_gt_atTop 0)).exists
  obtain ⟨x, hx, y, hy, he⟩ := Submodule.mem_sup.mp
    (show (1 : R) ∈ LinearMap.ker (L ^ n) ⊔ LinearMap.range (L ^ n) by
      rw [hc.sup_eq_top]; trivial)
  rw [LinearMap.mem_ker, pow] at hx
  obtain ⟨b, hb⟩ := hy
  rw [pow] at hb
  have hxy : x * y = 0 := by
    refine Submodule.disjoint_def.mp hc.disjoint _ ?_ ?_
    · rw [LinearMap.mem_ker, pow, show x * y = x - x * x by
          calc x * y = x * (x + y) - x * x := by rw [mul_add, add_sub_cancel_left]
               _ = _ := by rw [he, mul_one]]
      rw [sub_mul, mul_assoc, hx, mul_zero, sub_zero]
    · exact ⟨x * b, by rw [pow, mul_assoc, hb]⟩
  have hid : y * y = y := by
    simpa [add_mul, hxy] using congrArg (fun a => a * y) he
  have hz : y = 0 := by
    apply h y hid
    refine ⟨b * z ^ (n - 1), ?_⟩
    rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hn, hb]
  rw [hz, add_zero] at he
  exact ⟨n, by rwa [he, one_mul] at hx⟩

variable [FiniteDimensional ℝ E]

lemma trace_radical_nilpotent (S : Subalgebra ℝ (Op E)) (x y : S)
    (hx : ∀ b : S, tr E (b.val * x.val) = 0) : IsNilpotent (y.val * x.val) := by
  have hh : IsNilpotent (y * x) := by
    apply nilpotent_of_no_idempotent
    rintro e hid ⟨b, hb⟩
    apply Subtype.ext
    apply idempotent_trace_zero (congrArg Subtype.val hid)
    rw [hb, ← mul_assoc]
    exact hx (b * y)
  exact hh.map S.val

/-- All transitions, at arbitrary total nonnegative times, including I. -/
def transitions (A : Modes ι E) : Set (Op E) := {X | ∃ t, Word A 0 t X}

omit [FiniteDimensional ℝ E] in
lemma span_mul (hx : X ∈ Submodule.span ℝ (transitions A))
    (hy : Y ∈ Submodule.span ℝ (transitions A)) :
    X * Y ∈ Submodule.span ℝ (transitions A) := by
  let S := Submodule.span ℝ (transitions A)
  induction hx using Submodule.span_induction with
  | mem X hx =>
    obtain ⟨s, w⟩ := hx
    induction hy using Submodule.span_induction with
    | mem Y hy =>
      obtain ⟨t, v⟩ := hy
      exact Submodule.subset_span (show X * Y ∈ transitions A from ⟨_, w.mul v⟩)
    | zero => rw [mul_zero]; exact S.zero_mem
    | add Y Z _ _ hY hZ => rw [mul_add]; exact S.add_mem hY hZ
    | smul r Y _ hY => rw [mul_smul_comm]; exact S.smul_mem r hY
  | zero => rw [zero_mul]; exact S.zero_mem
  | add X Z _ _ hX hZ => rw [add_mul]; exact S.add_mem hX hZ
  | smul r X _ hX => rw [smul_mul_assoc]; exact S.smul_mem r hX

/-- The full real linear span. No hypothesis about absolute irreducibility
is used, and this need not be the full matrix algebra. -/
def algebra (A : Modes ι E) : Subalgebra ℝ (Op E) where
  carrier := ↑(Submodule.span ℝ (transitions A))
  add_mem' := fun hx hy => (Submodule.span ℝ (transitions A)).add_mem hx hy
  mul_mem' := fun hx hy => span_mul hx hy
  algebraMap_mem' r := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (Submodule.span ℝ (transitions A)).smul_mem r
      (Submodule.subset_span (show (1 : Op E) ∈ transitions A from ⟨0, .empty⟩))

omit [FiniteDimensional ℝ E] in
lemma Word.mem_algebra (w : Word A 0 t X) : X ∈ algebra A :=
  Submodule.subset_span (R := ℝ) (show X ∈ transitions A from ⟨t, w⟩)

lemma algebra_preserves [CompleteSpace E] (hx : X ∈ algebra A)
    {V : Submodule ℝ E} (hv : Invariant A V) {x : E} (h : x ∈ V) : X x ∈ V := by
  change X ∈ Submodule.span ℝ (transitions A) at hx
  induction hx using Submodule.span_induction with
  | mem X hw => obtain ⟨_, w⟩ := hw; exact w.preserves hv h
  | zero => exact V.zero_mem
  | add _ _ _ _ ih ig => exact V.add_mem ih ig
  | smul r _ _ ih => exact V.smul_mem r ih

end SwitchedDAE
