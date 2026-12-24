module
public import DAE.Orbit

/-!
# Finite trace measurements

A spanning set of transitions gives finitely many trace tests. A linear section of
their joint range controls the norm of every diagonal compression.
-/

@[expose] public section
noncomputable section
open Filter Topology NormedSpace
open scoped ENNReal

namespace SwitchedDAE

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : Modes ι E} {X Y : Op E} {ε s t : ℝ}

variable [FiniteDimensional ℝ E] [CompleteSpace E]

/-- The observations of Lemma 2.2, indexed by a finite set of words. -/
def tests (A : Modes ι E) (s : Finset (Op E)) : algebra A →ₗ[ℝ] (s → ℝ) where
  toFun x Y := tr E (Y.val * x.val)
  map_add' x y := by ext Y; simp [mul_add]
  map_smul' r x := by ext Y; simp

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
lemma tests_zero {s : Finset (Op E)}
    (hs : Submodule.span ℝ (↑s : Set (Op E)) = Submodule.span ℝ (transitions A))
    {x : algebra A} (hx : tests A s x = 0) :
    ∀ Y ∈ algebra A, tr E (Y * x.val) = 0 := by
  intro Y hy
  change Y ∈ Submodule.span ℝ (transitions A) at hy
  rw [← hs] at hy
  induction hy using Submodule.span_induction with
  | mem Y hY => exact congrFun hx ⟨Y, hY⟩
  | zero => simp
  | add Y Z _ _ i j => simp [add_mul, i, j]
  | smul r Y _ i => simp [i]

/-- Choose a linear section over the range of the measurements. It is
bounded by finite dimensionality. Subtracting it leaves zero compression. -/
lemma Flag.trace_control (F : Flag A) (i : Fin F.r) (h : Aligned A)
    {s : Finset (Op E)}
    (hs : Submodule.span ℝ (↑s : Set (Op E)) = Submodule.span ℝ (transitions A)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : algebra A, ‖F.proj i * x.val * F.proj i‖ ≤ K * ‖tests A s x‖ := by
  let T := tests A s
  obtain ⟨g, hg⟩ := T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict
  let S := g.toContinuousLinearMap
  refine ⟨‖F.proj i‖ * ‖S‖ * ‖F.proj i‖, by positivity, fun x => ?_⟩
  let y := g (T.rangeRestrict x)
  have he : T y = T x := congrArg Subtype.val (DFunLike.congr_fun hg (T.rangeRestrict x))
  have h0 : tests A s (x - y) = 0 := sub_eq_zero.mpr he.symm ▸
    (show T (x - y) = T x - T y from map_sub T x y)
  have eq := F.trace_kernel i h (x - y).property (tests_zero hs h0)
  rw [Subalgebra.coe_sub, mul_sub, sub_mul, sub_eq_zero] at eq
  have hy : ‖y.val‖ ≤ ‖S‖ * ‖tests A s x‖ := S.le_opNorm (T.rangeRestrict x)
  rw [eq]
  refine (norm_mul_le _ _).trans ?_
  calc
    _ ≤ (‖F.proj i‖ * (‖S‖ * ‖tests A s x‖)) * ‖F.proj i‖ := by
      gcongr
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
    _ = _ := by ring

omit [CompleteSpace E] in
lemma tests_bound {b : ℝ} (hb : beta A ≤ (b : EReal))
    {s : Finset (Op E)} (hs : (↑s : Set (Op E)) ⊆ transitions A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, 0 < t → ∀ X, ∀ w : Word A 0 t X,
      ‖tests A s ⟨X, w.mem_algebra⟩‖ ≤ C * Real.exp (b * t) := by
  have hword : ∀ Y : s, ∃ u, Word A 0 u Y.val := fun Y => hs Y.property
  choose u hu using hword
  obtain ⟨C, hC, H⟩ := uniform_bound fun Y => (Module.finrank ℝ E : ℝ) * Real.exp (b * u Y)
  have hc := zero_le_one.trans hC
  refine ⟨C, hc, fun t ht X w => (pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_⟩
  intro Y
  change ‖tr E (Y.val * X)‖ ≤ _
  refine (trace_bound _).trans ?_
  have hh := beta_le.mp hb _ (add_pos_of_nonneg_of_pos (hu Y).nonneg ht) _ ((hu Y).mul w)
  refine (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)).trans ?_
  rw [mul_add, Real.exp_add, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (H Y) (Real.exp_pos _).le

/-- A real upper bound for all periodic rates gives a norm bound at the
same rate on *every* diagonal block. -/
lemma Flag.diagonal_dae (F : Flag A) (h : Aligned A)
    {b : ℝ} (hb : beta A ≤ (b : EReal)) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ i : Fin F.r, ∀ t Y, Word (F.part i) 0 t Y →
      ‖Y‖ ≤ K * Real.exp (b * t) := by
  obtain ⟨s, hs, _, hbasis, _⟩ := Submodule.exists_finset_span_eq_linearIndepOn ℝ (transitions A)
  obtain ⟨C, _, hC⟩ := tests_bound hb hs
  refine finite_uniform (P := fun i : Fin F.r => fun K =>
    ∀ t Y, Word (F.part i) 0 t Y → ‖Y‖ ≤ K * Real.exp (b * t))
    (fun _ _ _ hkd hk t Y w => (hk t Y w).trans
      (mul_le_mul_of_nonneg_right hkd (Real.exp_pos _).le)) ?_
  intro i
  obtain ⟨K, hK, hctrl⟩ := F.trace_control i h hbasis
  refine ⟨max ‖(1 : Op E)‖ (K * C), fun t Y w => ?_⟩
  rcases eq_or_lt_of_le w.nonneg with rfl | ht
  · simp [w.zero]
  obtain ⟨X, hw, ha, hy⟩ := F.lift_word i w
  rw [← F.compress i ha (hy ht)]
  refine (hctrl ⟨_, hw.mem_algebra⟩).trans
    ((mul_le_mul_of_nonneg_left (hC t ht X hw) hK).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

lemma Flag.diagonal_le_beta (F : Flag A) (h : Aligned A) (i : Fin F.r) :
    exponent (F.part i) 0 ≤ beta A := by
  by_contra! hn
  obtain ⟨b, hb, hb'⟩ := EReal.exists_between_coe_real hn
  obtain ⟨K, _, H⟩ := F.diagonal_dae h hb.le
  exact hb'.not_ge (exponent_le_const (K := K) fun t _ Y w => H i t Y w)

end SwitchedDAE
