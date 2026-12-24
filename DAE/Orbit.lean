module
public import DAE.Radical
public import DAE.Existence

/-!
# Irreducible action of the transition algebra

Limits and derivatives place the projectors and flow matrices in the algebra. A
nonzero class generates its quotient, so a trace-annihilated element acts by zero
on each factor.
-/

@[expose] public section
noncomputable section
open Filter Topology NormedSpace
open scoped ENNReal

namespace SwitchedDAE

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : Modes ι E} {X Y : Op E} {ε s t : ℝ}

variable [FiniteDimensional ℝ E] [CompleteSpace E]

lemma projector_mem (A : Modes ι E) (p : ι) : A.P p ∈ algebra A := by
  have ht : Tendsto (flow A 0 p) (𝓝[>] 0) (𝓝 (A.P p)) := by
    simpa only [show flow A 0 p 0 = A.P p by simp] using
      (((continuous_dae_flow A p).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0)))
  refine (algebra A).toSubmodule.isClosed_of_finiteDimensional.mem_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (Word.single A 0 p hs).mem_algebra

lemma differential_mem (h : Aligned A) (p : ι) : A.D p ∈ algebra A := by
  have hd : HasDerivAt (flow A 0 p) (A.D p) 0 := by
    rw [funext (dae_flow A p)]
    simpa [(h p).2.1] using
      (hasDerivAt_exp_smul_const (A.D p) (0 : ℝ)).mul_const (A.P p)
  refine (algebra A).toSubmodule.isClosed_of_finiteDimensional.mem_of_tendsto
    hd.tendsto_slope_zero_right ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [zero_add, show flow A 0 p 0 = A.P p by simp]
  exact (algebra A).smul_mem ((algebra A).sub_mem
    (Word.single A 0 p hs).mem_algebra (projector_mem _ _)) _

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
/-- The orbit under the entire linear span is already a subspace. -/
def orbit (A : Modes ι E) (v : E) : Submodule ℝ E where
  carrier := {x | ∃ Y ∈ algebra A, Y v = x}
  zero_mem' := ⟨0, zero_mem _, rfl⟩
  add_mem' := by
    rintro _ _ ⟨Y, hY, rfl⟩ ⟨Z, hZ, rfl⟩
    exact ⟨Y + Z, add_mem hY hZ, rfl⟩
  smul_mem' := by
    rintro r _ ⟨Y, hY, rfl⟩
    exact ⟨r • Y, (algebra A).smul_mem hY r, rfl⟩

lemma orbit_invariant (h : Aligned A) {U : Submodule ℝ E} (hu : Invariant A U) (v : E) :
    Invariant A (U ⊔ orbit A v) := by
  intro p x hx
  obtain ⟨u, hu', y, ⟨Y, hY, hy⟩, he⟩ := Submodule.mem_sup.mp hx
  subst x
  subst y
  rw [map_add, map_add]
  constructor
  · exact Submodule.add_mem_sup (hu p u hu').1
      (show A.P p (Y v) ∈ orbit A v from
        ⟨A.P p * Y, (algebra A).mul_mem (projector_mem A p) hY, rfl⟩)
  · exact Submodule.add_mem_sup (hu p u hu').2
      (show A.D p (Y v) ∈ orbit A v from
        ⟨A.D p * Y, (algebra A).mul_mem (differential_mem h p) hY, rfl⟩)

lemma Flag.orbit_full (F : Flag A) (i : Fin F.r) (h : Aligned A)
    {v : E} (hv : v ∈ F.V (i.val + 1)) (hn : v ∉ F.V i) :
    F.V i ⊔ orbit A v = F.V (i.val + 1) := by
  have hz : orbit A v ≤ F.V (i.val + 1) := by
    rintro _ ⟨Y, hY, rfl⟩
    exact algebra_preserves hY (F.invariant _ i.isLt) hv
  have hi := orbit_invariant h (F.invariant _ i.isLt.le) v
  have hstep := (F.toCommonFlag.irreducible_iff i).mp (F.irreducible i)
  apply (hstep _ hi le_sup_left (sup_le (F.strict _ i.isLt).le hz)).resolve_left
  intro he
  exact hn (he ▸ (Submodule.mem_sup_right
    (show v ∈ orbit A v from ⟨1, one_mem _, rfl⟩) : v ∈ F.V i ⊔ orbit A v))

lemma nilpotent_fixed_mod {U : Submodule ℝ E} (hu : Invariant A U)
    (hx : X ∈ algebra A) (hn : IsNilpotent X) {x : E} (h : x - X x ∈ U) : x ∈ U := by
  have hp (n : ℕ) : x - (X ^ n) x ∈ U := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hs := U.add_mem h (algebra_preserves hx hu ih)
      rwa [map_sub, sub_add_sub_cancel, ← mul_apply_eq_comp, ← pow_succ'] at hs
  obtain ⟨n, hn'⟩ := hn
  simpa [hn'] using hp n

/-- Kernel inclusion in Lemma 2.2. One trace pairing on the full space
controls every irreducible factor of every common composition series. -/
lemma Flag.trace_kernel (F : Flag A) (i : Fin F.r) (h : Aligned A)
    (hx : X ∈ algebra A) (ht : ∀ Y ∈ algebra A, tr E (Y * X) = 0) :
    F.proj i * X * F.proj i = 0 := by
  have H (x : E) (hx' : x ∈ F.V (i.val + 1)) : X x ∈ F.V i := by
    by_contra hn
    have hv := algebra_preserves hx (F.invariant _ i.isLt) hx'
    have he := F.orbit_full i h hv hn
    obtain ⟨u, hu, y, ⟨Y, hy, hy'⟩, hu'⟩ := Submodule.mem_sup.mp (he.symm ▸ hx')
    have hnil : IsNilpotent (Y * X) := trace_radical_nilpotent (algebra A)
      ⟨X, hx⟩ ⟨Y, hy⟩ (fun b => ht b b.property)
    have hm : x - (Y * X) x ∈ F.V i := by
      rw [mul_apply_eq_comp, hy', ← hu', add_sub_cancel_right]
      exact hu
    exact hn (algebra_preserves hx (F.invariant _ i.isLt.le) (nilpotent_fixed_mod
      (F.invariant _ i.isLt.le) ((algebra A).mul_mem hy hx) hnil hm))
  ext x
  exact F.proj_kill i (H _ (F.proj_mem i x))

end SwitchedDAE
