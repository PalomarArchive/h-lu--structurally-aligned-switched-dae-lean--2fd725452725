module
public import DAE.Bounded

/-!
# Euler products near a fixed horizon

With product boundedness, prefixes and suffixes are uniformly bounded over a finite
horizon. Compare a word of n Euler steps to n DAE intervals of duration t/n.
-/

public section
noncomputable section
open Filter Topology NormedSpace
open scoped ENNReal

namespace SwitchedDAE

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : Modes ι E} {X Y : Op E} {ε s t : ℝ}

/-- Telescoping with bounds on all prefixes and suffixes. -/
lemma product_distance (U V : ι → Op E) (N : ℕ) {R S η : ℝ}
    (hr : 0 ≤ R) (he : 0 ≤ η)
    (hu : ∀ a : List ι, a.length ≤ N → ‖(a.map U).prod‖ ≤ R)
    (hv : ∀ a : List ι, a.length ≤ N → ‖(a.map V).prod‖ ≤ S)
    (hd : ∀ p, ‖U p - V p‖ ≤ η) (w : List ι) (hw : w.length ≤ N) :
    ‖(w.map U).prod - (w.map V).prod‖ ≤ R * S * (w.length * η) := by
  suffices ∀ a : List ι, a.length + w.length ≤ N →
      ‖(a.map U).prod * ((w.map U).prod - (w.map V).prod)‖ ≤ R * S * (w.length * η) by
    simpa using this [] (by simpa)
  clear hw
  induction w with
  | nil => simp
  | cons p w ih =>
    intro a ha
    have hl : (a ++ [p]).length + w.length ≤ N := by
      simp only [List.length_append, List.length_singleton]
      rw [List.length_cons] at ha
      omega
    have h := ih _ hl
    simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append,
      List.prod_cons, List.prod_nil, mul_one] at h
    rw [List.length_cons] at ha
    have h' : ‖(a.map U).prod * (U p - V p) * (w.map V).prod‖ ≤ R * η * S :=
      (norm_mul_le _ _).trans
        (mul_le_mul ((norm_mul_le _ _).trans
          (mul_le_mul (hu a (by omega)) (hd p) (norm_nonneg _) hr))
          (hv w (by omega)) (norm_nonneg _) (by positivity))
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, List.length_cons,
      show (a.map U).prod * (U p * (w.map U).prod - V p * (w.map V).prod) =
        (a.map U).prod * U p * ((w.map U).prod - (w.map V).prod) +
        (a.map U).prod * (U p - V p) * (w.map V).prod by
          simp only [mul_sub, sub_mul, mul_assoc, sub_add_sub_cancel]]
    exact (norm_add_le _ _).trans ((add_le_add h h').trans_eq (by push_cast; ring))

variable [Finite ι]

lemma PB.euler_growth (hp : PB A) :
    ∃ K d : ℝ, 1 ≤ K ∧ 1 ≤ d ∧ ∀ e : ℝ, 0 < e → ∀ w : List ι,
      ‖(w.map (SwitchedDAE.euler A e)).prod‖ ≤ K * Real.exp (d * (w.length * e)) := by
  obtain ⟨K, d, hK, hd, H⟩ := hp.euler
  have hk := zero_le_one.trans hK
  have hd0 := zero_le_one.trans hd
  refine ⟨K, d, hK, hd, fun e he w => (H _ he w).trans ?_⟩
  rw [mul_left_comm d, Real.exp_nat_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (by simpa [add_comm] using Real.add_one_le_exp (d * e)) _) hk

variable [CompleteSpace E] [Nontrivial E]

lemma Aligned.step_distance (ha : Aligned A) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ e s : ℝ, 0 ≤ s → s ≤ 1 → ∀ p,
      ‖euler A e p - flow A 0 p s‖ ≤ D * (|e - s| + s ^ 2) := by
  obtain ⟨D, hD, H⟩ := uniform_bound fun p =>
    max ‖A.D p‖ (‖A.D p‖ ^ 2 * Real.exp ‖A.D p‖ * ‖A.P p‖)
  refine ⟨D, hD, fun e s hs hs' p => ?_⟩
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp (H p)
  rw [mul_add]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (euler A s p) _).trans (add_le_add ?_
    ((ha.euler_error p hs hs').trans (mul_le_mul_of_nonneg_right h₂ (sq_nonneg _))))
  rw [euler, euler, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right h₁ (abs_nonneg _)

/-- For a bounded time horizon the same word, with a different common step,
costs at most a constant times the accumulated first- and second-order errors. -/
lemma PB.rescale (hp : PB A) (ha : Aligned A) (T : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ e s : ℝ, 0 < e → 0 < s → s ≤ 1 → ∀ w : List ι,
      w.length * e ≤ T → w.length * s ≤ T →
      ‖(w.map (SwitchedDAE.euler A e)).prod - (w.map fun p => flow A 0 p s).prod‖ ≤
        C * (|w.length * e - w.length * s| + w.length * s * s) := by
  obtain ⟨K, d, hK, hd, H⟩ := hp.euler_growth
  obtain ⟨J, b, hJ, hb, G⟩ := hp.local_bound ha
  obtain ⟨D, hD, E'⟩ := ha.step_distance
  have hk := zero_lt_one.trans_le hK
  have hj := zero_lt_one.trans_le hJ
  have hD' := zero_lt_one.trans_le hD
  have hd' := zero_le_one.trans hd
  have hb' := zero_le_one.trans hb
  let R := K * Real.exp (d * T)
  let S := J * Real.exp (b * T)
  have hr : 0 < R := by unfold R; positivity
  have hs : 0 < S := by unfold S; positivity
  refine ⟨R * S * D, by positivity, fun e u he hu hu' w hw hw' => ?_⟩
  have hh := product_distance (SwitchedDAE.euler A e) (fun p => flow A 0 p u) w.length
    (S := S) hr.le (by positivity : 0 ≤ D * (|e - u| + u ^ 2))
    (fun a hl => (H _ he a).trans (by
      unfold R
      apply mul_le_mul_of_nonneg_left _ hk.le
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr hl) he.le).trans hw) hd'))
    (fun a hl => (G 0 le_rfl _ _ (equidistant A 0 hu a)).trans (by
      unfold S
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) hu.le).trans hw') hb')) hj.le))
    (E' e u hu.le hu') w le_rfl
  refine hh.trans_eq ?_
  rw [← mul_sub, abs_mul, Nat.abs_cast]
  ring

/-- In a narrow time window, rescale all n factors to duration t/n.
The width can be chosen independently of the mode word. -/
lemma PB.near_time (hp : PB A) (ha : Aligned A) (ht : 0 < t)
    {m η : ℝ} (hm : ∀ X, Word A 0 t X → ‖X‖ ≤ m) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ e : ℝ, 0 < e → e < δ → ∀ w : List ι,
      |w.length * e - t| < δ → ‖(w.map (SwitchedDAE.euler A e)).prod‖ ≤ m + η := by
  obtain ⟨C, hC, H⟩ := hp.rescale ha (t + 1)
  let δ := min (t / 2) (min (1 / 2) (η / (C * (1 + 2 * t))))
  have hδ : 0 < δ := by unfold δ; positivity
  have hdt : δ ≤ t / 2 := min_le_left _ _
  have hd1 : δ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have heη : δ ≤ η / (C * (1 + 2 * t)) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ, hδ, fun e he he' w hw => ?_⟩
  obtain ⟨hl, hr⟩ := abs_lt.mp hw
  have hn : 0 < (w.length : ℝ) := pos_of_mul_pos_left (by linarith : 0 < w.length * e) he.le
  let u := t / w.length
  have hu : 0 < u := by unfold u; positivity
  have heq : w.length * u = t := mul_div_cancel₀ t hn.ne'
  have hule : u ≤ 2 * δ := by
    rw [show u = t / w.length from rfl, div_le_iff₀ hn]
    nlinarith [mul_le_mul_of_nonneg_left he'.le hn.le]
  have hstep := H e u he hu (by linarith) w (by linarith) (by linarith)
  rw [heq] at hstep
  have hdiff : C * (|w.length * e - t| + t * u) ≤ η := by
    calc
      _ ≤ C * (δ + t * (2 * δ)) := by gcongr
      _ = δ * (C * (1 + 2 * t)) := by ring
      _ ≤ η := (le_div_iff₀ (by positivity : 0 < C * (1 + 2 * t))).mp heη
  have hw' := equidistant A 0 hu w
  rw [heq] at hw'
  have hn' := (norm_sub_norm_le _ _).trans (hstep.trans hdiff)
  linarith only [hm _ hw', hn']

end SwitchedDAE
