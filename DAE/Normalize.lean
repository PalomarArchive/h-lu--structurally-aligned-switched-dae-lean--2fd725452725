module
public import DAE.Triangular
public import DAE.TraceBound

/-!
# Cutting a transition into short pieces

Normalize by the common diagonal rate and cut a word at deterministic times. The
number of pieces depends on total duration and the scale L, independently of the
number of switches.
-/

@[expose] public section
noncomputable section
open Filter Topology NormedSpace
open scoped ENNReal

namespace SwitchedDAE

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : Modes ι E} {X Y : Op E} {ε s t : ℝ}

variable [FiniteDimensional ℝ E]

/-- The diagonal estimate in the original norm. -/
def Diagonal (F : Flag A) (ε a K : ℝ) : Prop :=
  ∀ i : Fin F.r, ∀ t X, Word (F.part i) ε t X → ‖X‖ ≤ K * Real.exp (a * t)

/-- A real rate subtracted from all transitions. -/
def normalized (A : Modes ι E) (ε a : ℝ) : Set (Op E) :=
  {Z | ∃ t X, Word A ε t X ∧ Z = Real.exp (-(a * t)) • X}

variable {F : Flag A} {a K H L : ℝ}

omit [FiniteDimensional ℝ E] in
lemma normalize_mul (a s t : ℝ) (X Y : Op E) :
    Real.exp (-(a * (s + t))) • (X * Y) =
      (Real.exp (-(a * s)) • X) * (Real.exp (-(a * t)) • Y) := by
  rw [mul_add, neg_add, Real.exp_add, smul_mul_assoc, mul_smul_comm, smul_smul]

omit [FiniteDimensional ℝ E] in
lemma normalize_le_iff {B : ℝ} :
    ‖Real.exp (-(a * t)) • X‖ ≤ B ↔ ‖X‖ ≤ B * Real.exp (a * t) := by
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_neg, mul_comm,
    ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]

variable [CompleteSpace E]

/-- The bound on coordinate changes must be uniform in ε. -/
lemma Flag.uniform_control (F : Flag A) (hK : 1 ≤ K) :
    ∃ K' : ℝ, 1 ≤ K' ∧ ∀ ε a, Diagonal F ε a K →
      Controlled F (normalized A ε a) K' := by
  obtain ⟨R, hR, hr⟩ := uniform_bound fun i => ‖F.proj i‖
  refine ⟨K * R, one_le_mul_of_one_le_of_one_le hK hR, fun ε a h => ?_⟩
  constructor
  · exact ⟨0, 1, .empty, by simp⟩
  · rintro _ _ ⟨u, X, w, rfl⟩ ⟨v, Y, vw, rfl⟩
    exact ⟨_, _, w.mul vw, (normalize_mul _ _ _ _ _).symm⟩
  · rintro _ ⟨u, X, w, rfl⟩ i hi x hx
    exact (F.V i).smul_mem _ (w.preserves (F.invariant _ hi) hx)
  · rintro _ ⟨u, X, w, rfl⟩ i x hx
    obtain ⟨Y, hy, ha⟩ := F.on_word i w
    have hn := normalize_le_iff.mpr (h i u Y hy)
    rw [smul_apply, map_smul, (ha x hx).2, ← smul_apply, mul_assoc]
    exact ((Real.exp (-(a * u)) • Y).le_of_opNorm_le hn _).trans
      (mul_le_mul_of_nonneg_left ((F.proj i).le_of_opNorm_le (hr i) _) (zero_le_one.trans hK))

omit [FiniteDimensional ℝ E] in
/-- Split into at most n pieces with scaled duration at most one. -/
lemma Word.pieces (ha : Aligned A) (hL : 0 < L)
    (localBound : ∀ s Y, Word A ε s Y → L * s ≤ 1 → ‖Real.exp (-(a * s)) • Y‖ ≤ H)
    (w : Word A ε t X) (n : ℕ) (ht : L * t ≤ n) :
    ∃ l : List (Op E), l.length ≤ n ∧ l.prod = Real.exp (-(a * t)) • X ∧
      ∀ M ∈ l, M ∈ normalized A ε a ∧ ‖M‖ ≤ H := by
  induction n generalizing t X with
  | zero =>
    rw [Nat.cast_zero] at ht
    obtain rfl : t = 0 := le_antisymm (nonpos_of_mul_nonpos_right ht hL) w.nonneg
    exact ⟨[], by simp [w.zero]⟩
  | succ n ih =>
    by_cases hs : L * t ≤ 1
    · refine ⟨[_], by simp, List.prod_singleton, ?_⟩
      simpa only [List.forall_mem_singleton] using
        (show Real.exp (-(a * t)) • X ∈ normalized A ε a ∧
          ‖Real.exp (-(a * t)) • X‖ ≤ H from ⟨⟨_, _, w, rfl⟩, localBound t X w hs⟩)
    have hle : L⁻¹ ≤ t := by
      rw [← mul_le_mul_iff_right₀ hL, mul_inv_cancel₀ hL.ne']
      exact (lt_of_not_ge hs).le
    obtain ⟨Y, Z, wy, wz, rfl⟩ :=
      w.split ha (inv_nonneg.mpr hL.le) (sub_nonneg.mpr hle) (add_sub_cancel _ _).symm
    have hlt : L * (t - L⁻¹) ≤ n := by
      rw [mul_sub, mul_inv_cancel₀ hL.ne']
      push_cast at ht
      linarith
    obtain ⟨l, hl, hprod, hmem⟩ := ih wz hlt
    refine ⟨(Real.exp (-(a * L⁻¹)) • Y)::l, Nat.succ_le_succ hl, ?_, ?_⟩
    · rw [List.prod_cons, hprod, ← normalize_mul, add_sub_cancel]
    · rw [List.forall_mem_cons]
      exact ⟨⟨⟨_, _, wy, rfl⟩, localBound _ _ wy (mul_inv_cancel₀ hL.ne').le⟩, hmem⟩

lemma Flag.polynomial [Nontrivial E] (F : Flag A) (ha : Aligned A)
    (hK : 1 ≤ K) (hH : 1 ≤ H) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ ε a L : ℝ, 0 < L → Diagonal F ε a K →
      (∀ s Y, Word A ε s Y → L * s ≤ 1 → ‖Real.exp (-(a * s)) • Y‖ ≤ H) →
      ∀ t X, Word A ε t X → ‖X‖ ≤ C * (1 + L * t) ^ (F.r - 1) * Real.exp (a * t) := by
  obtain ⟨R, hR, hr⟩ := F.uniform_control hK
  obtain ⟨C, hC, hc⟩ := F.product_bound hR hH
  refine ⟨C * 2 ^ (F.r - 1), one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (by norm_num)),
    fun ε a L hL diag hloc t X w => ?_⟩
  obtain ⟨l, hl, he, hm⟩ := w.pieces ha hL hloc ⌈L * t⌉₊ (Nat.le_ceil _)
  rw [← normalize_le_iff, ← he]
  have hlt : 0 ≤ L * t := mul_nonneg hL.le w.nonneg
  have hl' : 1 + (l.length : ℝ) ≤ 2 * (1 + L * t) := by
    have hh : (l.length : ℝ) ≤ ⌈L * t⌉₊ := Nat.cast_le.mpr hl
    linarith [Nat.ceil_lt_add_one hlt]
  refine (hc _ (hr ε a diag) l hm).trans ?_
  rw [mul_assoc, ← mul_pow]
  have := zero_le_one.trans hC
  gcongr

end SwitchedDAE
