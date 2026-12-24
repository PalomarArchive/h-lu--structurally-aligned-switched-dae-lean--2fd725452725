module
public import DAE.Definitions
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Complex spectral radius of a real endomorphism

The matrix of the complexification preserves power growth. Characteristic roots
control the trace and a determinant estimate proves the one-sided continuity needed
for the singular limit.
-/

@[expose] public section
noncomputable section
open Filter Topology NormedSpace
open scoped ENNReal

namespace SwitchedDAE

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : Modes ι E} {X Y : Op E} {ε s t : ℝ}

/-- Trace on real continuous endomorphisms. -/
def tr (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Op E →ₗ[ℝ] ℝ where
  toFun X := LinearMap.trace ℝ E X.toLinearMap
  map_add' X Y := map_add (LinearMap.trace ℝ E) X.toLinearMap Y.toLinearMap
  map_smul' r X := map_smul (LinearMap.trace ℝ E) r X.toLinearMap

lemma idempotent_trace_zero [FiniteDimensional ℝ E] (hi : X * X = X)
    (ht : tr E X = 0) : X = 0 := by
  have hid : IsIdempotentElem X.toLinearMap := congrArg ContinuousLinearMap.toLinearMap hi
  have h0 : X.toLinearMap = 0 := LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero hid ht
  ext x
  exact DFunLike.congr_fun h0 x

/-- Equivalent norms on the image of an algebra embedding give identical
power growth. The codomain can have larger real dimension. -/
lemma radius_embedding {R S : Type} [NormedRing R] [NormedRing S]
    [NormedAlgebra ℝ R] [NormedAlgebra ℝ S]
    [FiniteDimensional ℝ R] [FiniteDimensional ℝ S]
    (f : R →ₐ[ℝ] S) (hf : Function.Injective f) (x : R) :
    gelfandRadius (f x) = gelfandRadius x := by
  obtain ⟨g, hg⟩ := f.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hf)
  apply le_antisymm
  · refine gelfandRadius_le_of_norm_pow_le ‖f.toLinearMap.toContinuousLinearMap‖ fun n => ?_
    rw [← map_pow]
    exact f.toLinearMap.toContinuousLinearMap.le_opNorm _
  · refine gelfandRadius_le_of_norm_pow_le ‖g.toContinuousLinearMap‖ fun n => ?_
    rw [← map_pow]
    have he : g (f (x ^ n)) = x ^ n := DFunLike.congr_fun hg _
    simpa only [he] using (show ‖g (f (x ^ n))‖ ≤ ‖g.toContinuousLinearMap‖ * ‖f (x ^ n)‖ from
      g.toContinuousLinearMap.le_opNorm _)

section Matrix
open scoped Matrix.Norms.Operator
variable {n : Type} [Fintype n] [DecidableEq n]

private lemma eigen_bound (M : Matrix n n ℂ) {z : ℂ} (h : z ∈ M.charpoly.roots) :
    ‖z‖ ≤ gelfandRadius M := by
  have hs := Matrix.mem_spectrum_of_isRoot_charpoly (Polynomial.isRoot_of_mem_roots h)
  rw [← ENNReal.ofReal_le_ofReal_iff (gelfandRadius_nonneg M),
    ← spectrum.spectralRadius_eq_gelfandRadius, spectralRadius_eq_of_unital, ofReal_norm]
  exact le_iSup_of_le z (le_iSup_of_le hs le_rfl)

private lemma roots_count (M : Matrix n n ℂ) : M.charpoly.roots.card = Fintype.card n :=
  (IsAlgClosed.splits M.charpoly).natDegree_eq_card_roots.symm.trans
    M.charpoly_natDegree_eq_dim

private lemma sum_roots_bound (s : Multiset ℂ) (r : ℝ)
    (h : ∀ z ∈ s, ‖z‖ ≤ r) : ‖s.sum‖ ≤ s.card * r := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    rw [Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      add_comm (s.card * r)]
    exact (norm_add_le _ _).trans (add_le_add (h _ (Multiset.mem_cons_self _ _))
      (ih fun _ hz => h _ (Multiset.mem_cons_of_mem hz)))

private lemma trace_complex_le (M : Matrix n n ℂ) :
    ‖M.trace‖ ≤ Fintype.card n * gelfandRadius M := by
  rw [Matrix.trace_eq_sum_roots_charpoly, ← roots_count M]
  exact sum_roots_bound _ _ fun _ => eigen_bound M

private lemma prod_lower (s : Multiset ℂ) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ z ∈ s, r ≤ ‖z‖) : r ^ s.card ≤ ‖s.prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    rw [Multiset.prod_cons, Multiset.card_cons, pow_succ', norm_mul]
    exact mul_le_mul (h _ (Multiset.mem_cons_self _ _))
      (ih fun _ hz => h _ (Multiset.mem_cons_of_mem hz)) (pow_nonneg hr _) (norm_nonneg _)

private lemma det_lower (M : Matrix n n ℂ) (z : ℂ) {b : ℝ}
    (hb : b ≤ ‖z‖) (hm : gelfandRadius M ≤ b) :
    (‖z‖ - b) ^ Fintype.card n ≤ ‖(Matrix.scalar n z - M).det‖ := by
  rw [← Matrix.eval_charpoly, (IsAlgClosed.splits M.charpoly).eval_eq_prod_roots,
    M.charpoly_monic.leadingCoeff, one_mul]
  have h := prod_lower (M.charpoly.roots.map fun w => z - w) (sub_nonneg.mpr hb)
  rw [Multiset.card_map, roots_count] at h
  apply h
  intro v hv
  obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hv
  exact (sub_le_sub_left ((eigen_bound M hw).trans hm) _).trans (norm_sub_norm_le _ _)

/-- A one-sided continuity argument suffices. If all eigenvalues lie in
a smaller disk, the determinant at a fixed outer root stays away from zero. -/
private lemma radius_above [Nonempty n] (M : Matrix n n ℂ) {b : ℝ}
    (h : b < gelfandRadius M) :
    ∀ᶠ N in 𝓝 M, b < gelfandRadius N := by
  obtain ⟨z, hz, he⟩ := spectrum.exists_nnNorm_eq_spectralRadius M
  have he' : ‖z‖ = gelfandRadius M := by
    rw [spectrum.spectralRadius_eq_gelfandRadius] at he
    have hh := congrArg ENNReal.toReal he
    simpa [ENNReal.toReal_ofReal (gelfandRadius_nonneg M)] using hh
  have hb := h.trans_eq he'.symm
  have hdet : (Matrix.scalar n z - M).det = 0 := by
    rw [← Matrix.eval_charpoly]
    exact Matrix.mem_spectrum_iff_isRoot_charpoly.mp hz
  have hc : Continuous (fun N : Matrix n n ℂ => ‖(Matrix.scalar n z - N).det‖) :=
    (continuous_const.sub continuous_id).matrix_det.norm
  have hlt : ‖(Matrix.scalar n z - M).det‖ < (‖z‖ - b) ^ Fintype.card n := by
    rw [hdet, norm_zero]
    exact pow_pos (sub_pos.mpr hb) _
  filter_upwards [(hc.tendsto M).eventually (gt_mem_nhds hlt)] with N hn
  exact lt_of_not_ge fun hle => hn.not_ge (det_lower N z hb.le hle)

end Matrix

open scoped Matrix.Norms.Operator
open Module

variable [FiniteDimensional ℝ E]

/-- Scalar extension in an arbitrary real basis. -/
def complexMatrix (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : Op E →ₐ[ℝ] Matrix (Fin (finrank ℝ E)) (Fin (finrank ℝ E)) ℂ :=
  (Algebra.ofId ℝ ℂ).mapMatrix.comp
    ((LinearMap.toMatrixAlgEquiv (finBasis ℝ E)).toAlgHom.comp
      { toFun := fun X : Op E => X.toLinearMap
        map_one' := rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl
        map_mul' := fun _ _ => rfl
        commutes' := fun _ => rfl })

lemma complexMatrix_injective : Function.Injective (complexMatrix E) := by
  intro X Y h
  exact ContinuousLinearMap.coe_injective
    ((LinearMap.toMatrixAlgEquiv (finBasis ℝ E)).injective
      (Matrix.map_injective Complex.ofReal_injective h))

lemma complexMatrix_radius (X : Op E) :
    gelfandRadius (complexMatrix E X) = gelfandRadius X :=
  radius_embedding _ complexMatrix_injective X

theorem spectralRadius_complexMatrix (X : Op E) :
    spectralRadius ℂ (complexMatrix E X) = ENNReal.ofReal (gelfandRadius X) := by
  rw [spectrum.spectralRadius_eq_gelfandRadius, complexMatrix_radius]

lemma trace_bound (X : Op E) :
    ‖tr E X‖ ≤ (finrank ℝ E : ℝ) * gelfandRadius X := by
  have he : (tr E X : ℂ) = (complexMatrix E X).trace := by
    change (LinearMap.trace ℝ E X.toLinearMap : ℂ) = _
    rw [LinearMap.trace_eq_matrix_trace ℝ (finBasis ℝ E)]
    exact AddMonoidHom.map_trace Complex.ofRealHom _
  have hh := trace_complex_le (complexMatrix E X)
  rwa [← he, Complex.norm_real, Fintype.card_fin, complexMatrix_radius] at hh

lemma radius_lower [Nontrivial E] {b : ℝ} (h : b < gelfandRadius X) :
    ∀ᶠ Y in 𝓝 X, b < gelfandRadius Y := by
  let _ : NeZero (finrank ℝ E) := ⟨(finrank_pos (R := ℝ) (M := E)).ne'⟩
  have h' := radius_above (complexMatrix E X) (b := b) (by rwa [complexMatrix_radius])
  have hc : Continuous (complexMatrix E) :=
    (complexMatrix E).toLinearMap.continuous_of_finiteDimensional
  filter_upwards [(hc.tendsto X).eventually h'] with Y hy
  rwa [complexMatrix_radius] at hy

lemma radius_formula (X : Op E) :
    spectralRadius ℂ (extension X) = ENNReal.ofReal (gelfandRadius X) :=
  spectralRadius_complexMatrix X

end SwitchedDAE
