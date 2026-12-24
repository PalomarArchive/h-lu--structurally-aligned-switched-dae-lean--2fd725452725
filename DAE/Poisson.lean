module
public import DAE.Exponential

/-!
# From Euler products to perturbed flows

Expand each exponential in powers of P + εD. A finite sum of exponential bounds in
the total word length can be summed one interval at a time.
-/

@[expose] public section
noncomputable section
open Filter Topology NormedSpace
open scoped ENNReal

namespace SwitchedDAE

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : Modes ι E} {X Y : Op E} {ε s t : ℝ}

/-- The Euler matrix of a full relaxation step. -/
def euler (A : Modes ι E) (ε : ℝ) (p : ι) : Op E := A.P p + ε • A.D p

lemma euler_decomposition (A : Modes ι E) (he : ε ≠ 0) (s : ℝ) (p : ι) :
    s • generator A ε p =
      (-(s * ε⁻¹)) • (1 : Op E) + (s * ε⁻¹) • euler A ε p := by
  rw [generator, euler, smul_add, smul_add, smul_smul, smul_smul, inv_mul_cancel_right₀ he,
    smul_sub, neg_smul]
  abel

/-- The prefix w may have any length. This avoids multiplying the
prefactor K once per switch. -/
lemma perturb_products (F U : ι → Op E) {K B η : ℝ}
    (hk : 0 ≤ K) (hb : 0 ≤ B) (he : 0 ≤ η)
    (hf : ∀ w : List ι, ‖(w.map F).prod‖ ≤ K * B ^ w.length)
    (hu : ∀ p, ‖U p - F p‖ ≤ η) (w : List ι) :
    ‖(w.map U).prod‖ ≤ K * (B + K * η) ^ w.length := by
  suffices ∀ a : List ι,
      ‖(a.map F).prod * (w.map U).prod‖ ≤ K * B ^ a.length * (B + K * η) ^ w.length by
    simpa using this []
  induction w with
  | nil => simpa using hf
  | cons p w ih =>
    intro a
    have H := ih (a ++ [p])
    simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append,
      List.prod_cons, List.prod_nil, mul_one, List.length_append, List.length_cons,
      List.length_nil, zero_add] at H
    have H' : ‖(w.map U).prod‖ ≤ K * (B + K * η) ^ w.length := by simpa using ih []
    rw [List.map_cons, List.prod_cons, List.length_cons,
      show (a.map F).prod * (U p * (w.map U).prod) =
         (a.map F).prod * F p * (w.map U).prod +
         (a.map F).prod * (U p - F p) * (w.map U).prod by
           rw [mul_sub, sub_mul, add_sub_cancel, mul_assoc]]
    refine (norm_add_le _ _).trans (le_trans (add_le_add H
      (d := K * B ^ a.length * η * (K * (B + K * η) ^ w.length)) ?_) ?_)
    · exact (norm_mul_le _ _).trans (mul_le_mul
        ((norm_mul_le _ _).trans (mul_le_mul (hf a) (hu p) (norm_nonneg _) (by positivity)))
        H' (norm_nonneg _) (by positivity))
    · exact le_of_eq (by rw [pow_succ B, pow_succ]; ring)

variable [CompleteSpace E]

lemma poisson_flow (A : Modes ι E) (he : ε ≠ 0) (s : ℝ) (p : ι) :
    flow A ε p s = Real.exp (-(s * ε⁻¹)) • exp ((s * ε⁻¹) • euler A ε p) := by
  let := NormedAlgebra.restrictScalars ℚ ℝ (Op E)
  rw [ode_flow A he, euler_decomposition A he, exp_add_of_commute
    ((Commute.one_left _).smul_left _), exp_scalar, smul_mul_assoc, one_mul]

omit [CompleteSpace E] in
/-- A finite sum of scalar exponentials majorizes a matrix exponential if
the corresponding geometric sequences majorize its powers. -/
lemma exp_envelope {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    {α : Type} [Fintype α] {u : ℝ} (hu : 0 ≤ u)
    (c r : α → ℝ) (B U X : R)
    (h : ∀ n : ℕ, ‖B * U ^ n * X‖ ≤ ∑ i, c i * r i ^ n) :
    ‖B * exp (u • U) * X‖ ≤ ∑ i, c i * Real.exp (u * r i) := by
  have hm := ((exp_series_hasSum_exp' (𝕂 := ℝ) (u • U)).mul_left B).mul_right X
  have hr :=
    hasSum_sum (L := SummationFilter.unconditional ℕ) (s := Finset.univ) (a := fun i => c i * Real.exp (u * r i))
      (f := fun i (n : ℕ) => c i * ((n.factorial : ℝ)⁻¹ * (u * r i) ^ n))
      (fun i _ => (exp_scalar_series (u * r i)).mul_left (c i))
  refine hm.norm_le_of_bounded hr fun n => ?_
  rw [smul_pow, smul_smul, mul_smul_comm, smul_mul_assoc, norm_smul,
    Real.norm_of_nonneg (by positivity : 0 ≤ (n.factorial : ℝ)⁻¹ * u ^ n)]
  refine (mul_le_mul_of_nonneg_left (h n) (by positivity)).trans_eq ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_pow]; ring

/-- Lift a majorant for all Euler words to every continuous-time switched
transition. Only the common rate is used, and all durations remain free. -/
lemma Word.poisson {α : Type} [Fintype α] (w : Word A ε t X) (he : 0 < ε)
    (c r : α → ℝ) (h : ∀ v : List ι,
      ‖(v.map (euler A ε)).prod‖ ≤ ∑ i, c i * r i ^ v.length) :
    ‖X‖ ≤ ∑ i, c i * Real.exp (((r i - 1) * ε⁻¹) * t) := by
  let U := euler A ε
  suffices ∀ a : List ι, ‖(a.map U).prod * X‖ ≤
      ∑ i, c i * r i ^ a.length * Real.exp (((r i - 1) * ε⁻¹) * t) by
    simpa using this []
  induction w with
  | empty => simpa [U] using h
  | @step v Y p s hs w ih =>
    intro a
    let m := s * ε⁻¹
    let d := fun i => c i * r i ^ a.length * Real.exp (((r i - 1) * ε⁻¹) * v)
    have hh (n : ℕ) : ‖(a.map U).prod * U p ^ n * Y‖ ≤ ∑ i, d i * r i ^ n := by
      have hz := ih (a ++ List.replicate n p)
      simp only [List.map_append, List.map_replicate, List.prod_append, List.prod_replicate,
        List.length_append, List.length_replicate, pow_add] at hz
      exact hz.trans_eq (Finset.sum_congr rfl fun i _ => by dsimp [d]; ring)
    have hl := exp_envelope (show 0 ≤ m by unfold m; positivity) d r _ _ _ hh
    rw [poisson_flow A he.ne', smul_mul_assoc, mul_smul_comm, norm_smul,
      Real.norm_of_nonneg (Real.exp_pos _).le, ← mul_assoc]
    refine (mul_le_mul_of_nonneg_left hl (Real.exp_pos _).le).trans_eq ?_
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [d, m]
    rw [show (r i - 1) * ε⁻¹ * (s + v) = -(s * ε⁻¹) + ((r i - 1) * ε⁻¹ * v + s * ε⁻¹ * r i) by ring,
      Real.exp_add, Real.exp_add]
    ring

lemma Word.poisson_one (w : Word A ε t X) (he : 0 < ε) {K B : ℝ}
    (h : ∀ v : List ι, ‖(v.map (euler A ε)).prod‖ ≤ K * B ^ v.length) :
    ‖X‖ ≤ K * Real.exp (((B - 1) * ε⁻¹) * t) := by
  simpa using w.poisson he (fun _ : Unit => K) (fun _ => B) (by simpa using h)

end SwitchedDAE
