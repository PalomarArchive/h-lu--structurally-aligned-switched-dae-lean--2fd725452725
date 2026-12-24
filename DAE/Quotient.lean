module
public import DAE.Bounded
public import Mathlib.LinearAlgebra.Projection

/-!
# Computing with representatives of the factors

The coordinate projections select complements to adjacent levels of the flag. The
predicate `Acts` propagates the quotient action through products and exponential
series.
-/

@[expose] public section
noncomputable section
open Filter Topology NormedSpace
open scoped ENNReal

namespace SwitchedDAE

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : Modes ι E} {X Y : Op E} {ε s t : ℝ}

/-- Y acts on the coordinates Q of vectors in V just as X acts on V. -/
def Acts (V : Submodule ℝ E) (Q X Y : Op E) : Prop :=
  ∀ x ∈ V, X x ∈ V ∧ Q (X x) = Y (Q x)

namespace Acts

variable {V : Submodule ℝ E} {Q X' Y' : Op E}

lemma one : Acts V Q 1 1 := fun _ hx => ⟨hx, rfl⟩

lemma mul (h : Acts V Q X Y) (h' : Acts V Q X' Y') : Acts V Q (X * X') (Y * Y') := by
  intro x hx
  obtain ⟨hm, he⟩ := h' x hx
  exact ⟨(h _ hm).1, ((h _ hm).2.trans (congrArg Y he))⟩

lemma pow (h : Acts V Q X Y) (n : ℕ) : Acts V Q (X ^ n) (Y ^ n) := by
  induction n with
  | zero => simpa using (one (V := V) (Q := Q))
  | succ n ih => simpa [pow_succ] using ih.mul h

lemma add (h : Acts V Q X Y) (h' : Acts V Q X' Y') : Acts V Q (X + X') (Y + Y') := by
  intro x hx
  exact ⟨V.add_mem (h x hx).1 (h' x hx).1, by simp [(h x hx).2, (h' x hx).2]⟩

lemma sub (h : Acts V Q X Y) (h' : Acts V Q X' Y') : Acts V Q (X - X') (Y - Y') := by
  intro x hx
  exact ⟨V.sub_mem (h x hx).1 (h' x hx).1, by simp [(h x hx).2, (h' x hx).2]⟩

lemma smul (h : Acts V Q X Y) (s : ℝ) : Acts V Q (s • X) (s • Y) := by
  intro x hx
  exact ⟨V.smul_mem s (h x hx).1, by simp [(h x hx).2]⟩

lemma exp [CompleteSpace E] [FiniteDimensional ℝ E] (h : Acts V Q X Y) :
    Acts V Q (exp X) (exp Y) := by
  intro x hx
  have ha := (ContinuousLinearMap.apply ℝ E x).hasSum (exp_series_hasSum_exp' (𝕂 := ℝ) X)
  have hb := (ContinuousLinearMap.apply ℝ E (Q x)).hasSum (exp_series_hasSum_exp' (𝕂 := ℝ) Y)
  constructor
  · refine V.isClosed_of_finiteDimensional.mem_of_tendsto ha ?_
    exact Eventually.of_forall fun s => V.sum_mem fun n _ =>
      (((h.pow n).smul (n.factorial : ℝ)⁻¹) x hx).1
  · refine (Q.hasSum ha).unique (hb.congr_fun ?_)
    exact fun n => (((h.pow n).smul (n.factorial : ℝ)⁻¹) x hx).2

end Acts

variable [FiniteDimensional ℝ E]

section
variable (A)

/-- A choice of projection onto U along a linear complement. -/
def retract (U : Submodule ℝ E) : Op E :=
  (U.projection _ U.exists_isCompl.choose_spec).toContinuousLinearMap

/-- Representatives of V(i+1)/V(i) in V(i+1), obtained by first projecting
onto V(i+1) and then removing the component in V(i). -/
def sectionOp (F : Flag A) (i : ℕ) : Op E :=
  (1 - retract (F.V i)) * retract (F.V (i + 1))

/-- Diagonal block on the chosen representatives, extended by zero on
the complementary kernel. Only the DAE exponent and PB use this block. -/
def block (F : Flag A) (i : ℕ) : Modes ι E :=
  let Q := sectionOp A F i
  ⟨fun p => Q * A.P p * Q, fun p => Q * A.D p * Q⟩

end

lemma retract_mem (U : Submodule ℝ E) (x : E) : retract U x ∈ U :=
  Submodule.projection_apply_mem _ x

lemma retract_fix {U : Submodule ℝ E} {x : E} (h : x ∈ U) : retract U x = x :=
  Submodule.projection_apply_of_mem_left _ h

namespace Flag

variable (F : Flag A) (i : Fin F.r)

/-- The i-th coordinate projection, acting on the ambient state space. -/
abbrev proj := sectionOp A F i

/-- The system on the i-th irreducible quotient. -/
abbrev part := block A F i

lemma proj_apply (x : E) :
    F.proj i x = retract (F.V (i.val + 1)) x -
        retract (F.V i) (retract (F.V (i.val + 1)) x) := rfl

lemma proj_mem (x : E) : F.proj i x ∈ F.V (i.val + 1) := by
  rw [F.proj_apply]
  exact Submodule.sub_mem _ (retract_mem _ _) ((F.strict _ i.isLt).le (retract_mem _ _))

lemma proj_diff {x : E} (hx : x ∈ F.V (i.val + 1)) : x - F.proj i x ∈ F.V i := by
  rw [F.proj_apply, retract_fix hx, sub_sub_cancel]
  exact retract_mem _ _

lemma proj_kill {x : E} (hx : x ∈ F.V i) : F.proj i x = 0 := by
  rw [F.proj_apply, retract_fix ((F.strict _ i.isLt).le hx), retract_fix hx, sub_self]

lemma proj_idem (x : E) : F.proj i (F.proj i x) = F.proj i x := by
  have h : retract (F.V i) (F.proj i x) = 0 := by
    rw [proj_apply, map_sub, retract_fix (retract_mem _ _), sub_self]
  rw [F.proj_apply i (F.proj i x), retract_fix (F.proj_mem i x), h, sub_zero]

lemma proj_squared : F.proj i * F.proj i = F.proj i := by
  ext x
  exact F.proj_idem i x

lemma proj_acts {Z : Op E}
    (h₁ : ∀ x ∈ F.V i, Z x ∈ F.V i)
    (h₂ : ∀ x ∈ F.V (i.val + 1), Z x ∈ F.V (i.val + 1)) :
    Acts (F.V (i.val + 1)) (F.proj i) Z (F.proj i * Z * F.proj i) := by
  intro x hx
  refine ⟨h₂ _ hx, ?_⟩
  have eq := F.proj_kill i (h₁ _ (F.proj_diff i hx))
  rw [map_sub, map_sub, sub_eq_zero] at eq
  simpa only [mul_apply_eq_comp, proj_idem] using eq

lemma actsP (p : ι) :
    Acts (F.V (i.val + 1)) (F.proj i) (A.P p) ((F.part i).P p) :=
  F.proj_acts i (fun _ hx => (F.invariant _ i.isLt.le p _ hx).1)
    (fun _ hx => (F.invariant _ i.isLt p _ hx).1)

lemma actsD (p : ι) :
    Acts (F.V (i.val + 1)) (F.proj i) (A.D p) ((F.part i).D p) :=
  F.proj_acts i (fun _ hx => (F.invariant _ i.isLt.le p _ hx).2)
    (fun _ hx => (F.invariant _ i.isLt p _ hx).2)

lemma compress {Z R : Op E} (h : Acts (F.V (i.val + 1)) (F.proj i) Z R)
    (hR : R * F.proj i = R) : F.proj i * Z * F.proj i = R := by
  ext x
  exact ((h _ (F.proj_mem i x)).2.trans
    ((congrArg R (F.proj_idem i x)).trans (DFunLike.congr_fun hR x)))

lemma partP_right (p : ι) : (F.part i).P p * F.proj i = (F.part i).P p := by
  change (F.proj i * A.P p * F.proj i) * _ = _
  rw [mul_assoc, proj_squared]
  rfl

lemma partD_right (p : ι) : (F.part i).D p * F.proj i = (F.part i).D p := by
  change (F.proj i * A.D p * F.proj i) * _ = _
  rw [mul_assoc, proj_squared]
  rfl

lemma aligned (h : Aligned A) : Aligned (F.part i) := by
  intro p
  have hp := F.actsP i p
  have hd := F.actsD i p
  refine ⟨?_, ?_, ?_⟩
  · have he := F.compress i (hp.mul hp) (by rw [mul_assoc, partP_right])
    rw [(h p).1] at he
    exact he.symm
  · have he := F.compress i (hd.mul hp) (by rw [mul_assoc, partP_right])
    rw [(h p).2.1] at he
    exact he.symm
  · have he := F.compress i (hp.mul hd) (by rw [mul_assoc, partD_right])
    rw [(h p).2.2] at he
    exact he.symm

variable [CompleteSpace E]

lemma acts_flow (ε : ℝ) (p : ι) (s : ℝ) :
    Acts (F.V (i.val + 1)) (F.proj i) (flow A ε p s) (flow (F.part i) ε p s) := by
  by_cases he : ε = 0
  · subst ε
    rw [dae_flow, dae_flow]
    exact ((F.actsD i p).smul s).exp.mul (F.actsP i p)
  · rw [ode_flow A he, ode_flow _ he]
    exact (((F.actsD i p).add (((F.actsP i p).sub .one).smul ε⁻¹)).smul s).exp

lemma on_word (w : Word A ε t X) :
    ∃ Y, Word (F.part i) ε t Y ∧ Acts (F.V (i.val + 1)) (F.proj i) X Y := by
  induction w with
  | empty => exact ⟨1, .empty, .one⟩
  | step p s hs w ih =>
    obtain ⟨Y, hy, ha⟩ := ih
    exact ⟨_, .step p s hs hy, (F.acts_flow _ _ _ _).mul ha⟩

lemma lift_word (w : Word (F.part i) 0 t Y) :
    ∃ X, Word A 0 t X ∧ Acts (F.V (i.val + 1)) (F.proj i) X Y ∧
      (0 < t → Y * F.proj i = Y) := by
  induction w with
  | empty => exact ⟨1, .empty, .one, fun h => False.elim ((lt_irrefl _) h)⟩
  | @step v Z p s hs w ih =>
    obtain ⟨X, hx, ha, hz⟩ := ih
    refine ⟨_, .step p s hs hx, (F.acts_flow _ _ _ _).mul ha, fun _ => ?_⟩
    rcases eq_or_lt_of_le w.nonneg with he | he
    · subst v
      rw [w.zero, mul_one, dae_flow, mul_assoc, partP_right]
    · rw [mul_assoc, hz he]

end Flag

lemma Word.preserves [CompleteSpace E] (w : Word A ε t X)
    {V : Submodule ℝ E} (hv : Invariant A V) {x : E} (hx : x ∈ V) : X x ∈ V := by
  have h : Acts V 1 X X := by
    induction w with
    | empty => exact .one
    | step p s hs w ih =>
      have hp : Acts V 1 (A.P p) (A.P p) := fun _ hy => ⟨(hv p _ hy).1, rfl⟩
      have hd : Acts V 1 (A.D p) (A.D p) := fun _ hy => ⟨(hv p _ hy).2, rfl⟩
      refine Acts.mul ?_ ih
      by_cases he : ε = 0
      · subst ε
        rw [dae_flow]
        exact (hd.smul s).exp.mul hp
      · rw [ode_flow A he]
        exact ((hd.add ((hp.sub .one).smul ε⁻¹)).smul s).exp
  exact (h _ hx).1

end SwitchedDAE
