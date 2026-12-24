module
public import Solution

/-!
# Exact checks of the two theorems

A stationary system and the zero system test the finite and lower endpoints.
The binary shear from Section 4.1 tests the failure criterion with a nontrivial interval of joint
limits. A different idempotent makes both upper endpoints infinite.
These tests import the finished proof and supply no lemmas to it.
-/

@[expose] public section
noncomputable section
open Filter Topology NormedSpace SwitchedDAE
open scoped ENNReal

namespace Boundary

def stationary : Modes Unit ℝ := ⟨fun _ => 1, fun _ => 0⟩

lemma stationary_flow (p : Unit) (ε s : ℝ) : flow stationary ε p s = 1 := by
  simp [flow, stationary, generator]

lemma stationary_worst (ε : ℝ) {t : ℝ} (ht : 0 < t) : worst stationary ε t = 1 := by
  refine le_antisymm (worst_le.mpr ?_) ?_
  · intro X w
    have h : X = 1 := by
      clear ht
      induction w with
      | empty => rfl
      | step p s hs w ih => rw [ih, stationary_flow, one_mul]
    simp [h]
  · simpa only [stationary_flow, norm_one, ENNReal.ofReal_one] using
      (Word.single stationary ε () ht).le_worst

theorem stationary_test {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝[>] 0)) :
    beta stationary = 0 ∧ (∀ ε, exponent stationary ε = 0) ∧
    (∀ ε, scale stationary ε = 1) ∧ jointLimits stationary e = {0} := by
  have h : Aligned stationary := by simp [Aligned, stationary]
  have hp : PB stationary := by
    refine ⟨1, fun w => ?_⟩
    induction w with
    | nil => simp
    | cons p w ih => simpa only [List.map_cons, List.prod_cons,
        show stationary.P p = 1 from rfl, one_mul] using ih
  have hex (ε : ℝ) : exponent stationary ε = 0 := by
    apply Tendsto.limsup_eq
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    simp [rate, stationary_worst ε ht]
  have hb := ((theorem_1_2 stationary h).2.2.2.1 hp).trans (hex 0)
  refine ⟨hb, hex, scale_one hp, ?_⟩
  rw [(theorem_1_3 stationary h).2.2 e he, hb, hex, Set.Icc_self]

def zeroFamily : Modes Unit ℝ := ⟨fun _ => 0, fun _ => 0⟩

theorem zero_test {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝[>] 0)) :
    beta zeroFamily = ⊥ ∧ exponent zeroFamily 0 = ⊥ ∧
    jointLimits zeroFamily e = {⊥} := by
  have h : Aligned zeroFamily := by simp [Aligned, zeroFamily]
  have hz : ∀ p, zeroFamily.P p = 0 := fun _ => rfl
  obtain ⟨_, _, _, _, hb, h₀, _⟩ := theorem_1_2 zeroFamily h
  have hβ := hb.mpr hz
  have hfull := (h₀ hz).1
  exact ⟨hβ, hfull, by rw [(theorem_1_3 zeroFamily h).2.2 e he, hβ, hfull, Set.Icc_self]⟩

abbrev Space := ℝ × ℝ × ℝ

def upper (a b c : ℝ) : Op Space := LinearMap.toContinuousLinearMap
  { toFun := fun x => (x.1 + a * x.2.1 + b * x.2.2, c * x.2.2, x.2.2)
    map_add' := by intros; ext <;> simp <;> ring
    map_smul' := by intros; ext <;> simp <;> ring }

lemma upper_apply (a b c : ℝ) (x : Space) :
    upper a b c x = (x.1 + a * x.2.1 + b * x.2.2, c * x.2.2, x.2.2) := rfl

lemma upper_mul (a b c d f g : ℝ) :
    upper a b c * upper d f g = upper d (f + a * g + b) c := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [mul_apply_eq_comp, upper_apply, Prod.mk.injEq]
  exact ⟨by ring, trivial⟩

/-- A real eigenvalue detected on the first basis vector. -/
lemma first_eigenvalue (X : Op Space) (r : ℝ)
    (h : X (1, 0, 0) = r • (1, 0, 0)) : ‖r‖ ≤ gelfandRadius X := by
  let v : Space := (1, 0, 0)
  have hv : ‖v‖ = 1 := by simp [v, Prod.norm_def]
  have hp (n : ℕ) : (X ^ n) v = r ^ n • v := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, show X v = r • v from h, smul_smul, pow_succ]
  have H := gelfandRadius_le_of_norm_pow_le (a := r) (b := X) 1 (fun n => by
    simpa only [hp, norm_smul, hv, mul_one, one_mul] using (X ^ n).le_opNorm v)
  have hr := gelfandRadius_smul r (1 : ℝ)
  simp only [smul_eq_mul, mul_one, gelfandRadius_one] at hr
  exact hr ▸ H

lemma upper_radius (a b c : ℝ) : gelfandRadius (upper a b c) = 1 := by
  let T := upper a b c
  have hd : (T ^ 2 - T) ^ 2 = 0 := by
    apply ContinuousLinearMap.ext
    intro x
    simp [T, sq, mul_apply_eq_comp, upper_apply]
  have hz : gelfandRadius (T ^ 2 - T) = 0 := by
    have e := gelfandRadius_pow_of_ne_zero (T ^ 2 - T) (by decide : (2 : ℕ) ≠ 0)
    rwa [hd, gelfandRadius_zero, eq_comm, sq_eq_zero_iff] at e
  have h := (((Commute.refl T).pow_right 2).sub_right (Commute.refl T)).gelfandRadius_add_le
  rw [add_sub_cancel, hz, add_zero, gelfandRadius_pow_of_ne_zero _ (by decide : (2 : ℕ) ≠ 0)] at h
  refine le_antisymm (by change gelfandRadius T ≤ 1; nlinarith) ?_
  simpa using first_eigenvalue T 1 (by simp [T, upper_apply])

def binary (p : Bool) := if p then upper 0 0 1 else upper 1 0 0

def shear : Modes Bool Space := ⟨binary, fun p => -binary p⟩

lemma shear_support : Aligned shear := by
  intro p
  cases p <;> simp [shear, binary, upper_mul]

lemma decay (p : Bool) (s : ℝ) : flow shear 0 p s = Real.exp (-s) • binary p := by
  have h : SemiconjBy (shear.P p) ((-s) • (1 : Op Space)) (s • shear.D p) := by
    rw [SemiconjBy, mul_smul_comm, mul_one, smul_mul_assoc, (shear_support p).2.1, neg_smul]
    simp [shear]
  let := NormedAlgebra.restrictScalars ℚ ℝ (Op Space)
  have he := h.exp_right.eq
  rw [exp_scalar, mul_smul_comm, mul_one] at he
  rw [dae_flow]
  exact he.symm

lemma shear_form {t : ℝ} {X : Op Space} (w : Word shear 0 t X) (ht : 0 < t) :
    ∃ a b c, X = Real.exp (-t) • upper a b c := by
  induction w with
  | empty => exact (lt_irrefl _ ht).elim
  | @step u Y p s hs w ih =>
    rcases eq_or_lt_of_le w.nonneg with hu | hu
    · subst u
      rw [w.zero, mul_one, decay, add_zero]
      cases p <;> exact ⟨_, _, _, rfl⟩
    obtain ⟨a, b, c, rfl⟩ := ih hu
    rw [decay, smul_mul_assoc, mul_smul_comm, smul_smul, ← Real.exp_add, ← neg_add]
    cases p <;> simp only [binary, Bool.false_eq_true, ite_false, ite_true, upper_mul] <;>
      exact ⟨_, _, _, rfl⟩

lemma shear_beta : beta shear = ((-1 : ℝ) : EReal) := by
  have h {X : Op Space} {t : ℝ} (w : Word shear 0 t X) (ht : 0 < t) :
      gelfandRadius X = Real.exp (-1 * t) := by
    obtain ⟨a, b, c, rfl⟩ := shear_form w ht
    rw [gelfandRadius_smul, upper_radius, Real.norm_of_nonneg (Real.exp_pos _).le,
      mul_one, neg_one_mul]
  refine le_antisymm (beta_le.mpr fun _ ht _ w => (h w ht).le) ?_
  have w := Word.single shear 0 true (zero_lt_one : (0 : ℝ) < 1)
  refine le_iSup_of_le (1 : ℝ) (le_iSup_of_le zero_lt_one
    (le_iSup_of_le _ (le_iSup_of_le w ?_)))
  rw [radius_formula, h w zero_lt_one]
  exact (le_log_rate zero_lt_one).mpr le_rfl

lemma shear_unbounded : ¬ PB shear := by
  let v : Space := (0, 0, 1)
  let w := fun n : ℕ => (List.replicate n [false, true]).flatten
  have hm (n : ℕ) : ((w n).map shear.P).prod v = ((n : ℝ), 0, 1) := by
    induction n with
    | zero => simp [w, v]
    | succ n ih =>
      rw [show w (n + 1) = false :: true :: w n by simp [w, List.replicate_succ]]
      simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp, ih]
      simp [shear, binary, upper_apply]
  rintro ⟨K, hK⟩
  obtain ⟨n, hn⟩ := exists_nat_gt K
  have h := (norm_fst_le (((w n).map shear.P).prod v)).trans
    ((((w n).map shear.P).prod.le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hK _) (norm_nonneg v)))
  rw [hm] at h
  exact hn.not_ge (by simpa [v, Prod.norm_def] using h)

theorem shear_test {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝[>] 0)) :
    exponent shear 0 = ⊤ ∧ Tendsto (exponent shear) (𝓝[>] 0) (𝓝 ((-1 : ℝ) : EReal)) ∧
    jointLimits shear e = Set.Icc ((-1 : ℝ) : EReal) ⊤ ∧
    ∀ t : ℝ, 0 < t → Tendsto (fun ε => worst shear ε t) (𝓝[>] 0) (𝓝 ⊤) := by
  obtain ⟨_, lim, hc, _⟩ := theorem_1_2 shear shear_support
  obtain ⟨_, htime, hset⟩ := theorem_1_3 shear shear_support
  have ht := hc.mpr shear_unbounded
  refine ⟨ht, shear_beta ▸ lim, by rw [hset e he, shear_beta, ht], fun t hp => ?_⟩
  exact unbounded_worst shear_unbounded hp ▸ htime t hp

def duplicate : Op Space := LinearMap.toContinuousLinearMap
  { toFun := fun x => (x.1, x.1, x.2.2)
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

def expanding : Modes Bool Space :=
  ⟨fun p => if p then duplicate else upper 1 0 0, fun _ => 0⟩

lemma expanding_support : Aligned expanding := by
  have hid : duplicate * duplicate = duplicate := by
    apply ContinuousLinearMap.ext
    intro x
    rfl
  intro p
  cases p <;> simp [expanding, upper_mul, hid]

lemma expanding_beta : beta expanding = ⊤ := by
  by_contra hn
  obtain ⟨b, hb, _⟩ := EReal.exists_between_coe_real (lt_top_iff_ne_top.mpr hn)
  have h2 : 2 ≤ gelfandRadius (expanding.P false * expanding.P true) := by
    have h := first_eigenvalue (expanding.P false * expanding.P true) 2 (by
      change upper 1 0 0 (1, 1, 0) = (2 : ℝ) • ((1, 0, 0) : Space)
      norm_num [upper_apply])
    simpa using h
  have h : Continuous (fun u => Real.exp (b * (u + u))) := by fun_prop
  have hh : 2 ≤ Real.exp (b * ((0 : ℝ) + 0)) := by
    refine ge_of_tendsto ((h.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))) ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hw := (Word.single expanding 0 false hu).mul (Word.single expanding 0 true hu)
    refine h2.trans ?_
    simpa [expanding] using beta_le.mp hb.le _ (add_pos hu hu) _ hw
  norm_num at hh

theorem expanding_test {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝[>] 0)) :
    exponent expanding 0 = ⊤ ∧ Tendsto (exponent expanding) (𝓝[>] 0) (𝓝 ⊤) ∧
    jointLimits expanding e = {⊤} := by
  have hfull := top_unique (expanding_beta ▸ beta_le_exponent expanding)
  refine ⟨hfull, expanding_beta ▸ (theorem_1_2 expanding expanding_support).2.1, ?_⟩
  rw [(theorem_1_3 expanding expanding_support).2.2 e he, expanding_beta, hfull, Set.Icc_self]

end Boundary

#print axioms Boundary.stationary_test
#print axioms Boundary.zero_test
#print axioms Boundary.shear_test
#print axioms Boundary.expanding_test
