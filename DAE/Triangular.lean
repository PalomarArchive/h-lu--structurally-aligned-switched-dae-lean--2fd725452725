module
public import DAE.Quotient

/-!
# A polynomial estimate along a flag

Each coordinate defect lands one step lower in the flag. Summing its contributions
over a product costs at most one power of the length per strict drop.
-/

@[expose] public section
noncomputable section
open Filter Topology NormedSpace
open scoped ENNReal

namespace SwitchedDAE

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : Modes ι E} {X Y : Op E} {ε s t : ℝ}

variable [FiniteDimensional ℝ E]

/-- Normalized transitions form a monoid. The coordinate estimate concerns
all products, whereas the full norm bound below concerns only single pieces. -/
structure Controlled (F : Flag A) (S : Set (Op E)) (K : ℝ) : Prop where
  one : 1 ∈ S
  mul : ∀ {X Y}, X ∈ S → Y ∈ S → X * Y ∈ S
  stable : ∀ {X}, X ∈ S → ∀ j ≤ F.r, ∀ x ∈ F.V j, X x ∈ F.V j
  diag : ∀ {X}, X ∈ S → ∀ i : Fin F.r, ∀ x ∈ F.V (i.val + 1),
    ‖F.proj i (X x)‖ ≤ K * ‖x‖

namespace Controlled
variable {F : Flag A} {S : Set (Op E)} {K H : ℝ}

lemma prod_mem (hs : Controlled F S K) (l : List (Op E)) (hl : ∀ X ∈ l, X ∈ S ∧ ‖X‖ ≤ H) :
    l.prod ∈ S := by
  induction l with
  | nil => exact hs.one
  | cons X l ih =>
    exact hs.mul (hl X List.mem_cons_self).1 (ih (fun Y hy => hl _ (List.mem_cons_of_mem _ hy)))

lemma defect_mem (hs : Controlled F S K) {M : Op E} (hm : M ∈ S)
    (i : Fin F.r) {x : E} (hx : x ∈ F.V (i.val + 1)) :
    M (F.proj i x) - F.proj i (M x) ∈ F.V i := by
  have h := (F.V i).sub_mem (F.proj_diff i (hs.stable hm _ i.isLt x hx))
    (hs.stable hm _ i.isLt.le _ (F.proj_diff i hx))
  rwa [map_sub, sub_sub_sub_cancel_left] at h

/-- For each piece, replacing the transported representative by the new
representative costs a term one level down in the flag. -/
lemma projected (hs : Controlled F S K) (hk : 1 ≤ K) (hh : 1 ≤ H)
    (i : Fin F.r) (j : ℕ) {C : ℝ} (hc : 1 ≤ C)
    (lower : ∀ l : List (Op E), (∀ M ∈ l, M ∈ S ∧ ‖M‖ ≤ H) →
      ∀ y ∈ F.V i, ‖l.prod y‖ ≤ C * (1 + l.length) ^ j * ‖y‖)
    (l : List (Op E)) (hl : ∀ M ∈ l, M ∈ S ∧ ‖M‖ ≤ H)
    {x : E} (hx : x ∈ F.V (i.val + 1)) (hy : Y ∈ S) :
    ‖l.prod (F.proj i (Y x))‖ ≤
      (K + l.length * (C * (1 + l.length) ^ j * (H * K + K))) * ‖x‖ := by
  have hK : 0 ≤ K := zero_le_one.trans hk
  have hH : 0 ≤ H := zero_le_one.trans hh
  have hC : 0 ≤ C := zero_le_one.trans hc
  induction l using List.reverseRecOn generalizing Y with
  | nil => simpa using hs.diag hy i x hx
  | append_singleton l M ih =>
    obtain ⟨hl', hm⟩ := List.forall_mem_append.mp hl
    obtain ⟨hm, hM⟩ := hm M List.mem_cons_self
    let z := M (F.proj i (Y x)) - F.proj i ((M * Y) x)
    have hz : z ∈ F.V i := hs.defect_mem hm i (hs.stable hy _ i.isLt x hx)
    have hn : ‖z‖ ≤ (H * K + K) * ‖x‖ := by
      rw [add_mul, mul_assoc]
      exact (norm_sub_le _ _).trans (add_le_add
        ((M.le_of_opNorm_le hM _).trans (mul_le_mul_of_nonneg_left (hs.diag hy i x hx) hH))
        (hs.diag (hs.mul hm hy) i x hx))
    have dz := (lower l hl' _ hz).trans (mul_le_mul_of_nonneg_left hn (by positivity))
    have recu := ih hl' (hs.mul hm hy)
    rw [List.prod_append, List.prod_singleton, mul_apply_eq_comp,
      show M (F.proj i (Y x)) = z + F.proj i ((M * Y) x) from (sub_add_cancel _ _).symm,
      map_add, List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
    refine (norm_add_le _ _).trans ((add_le_add dz recu).trans ?_)
    calc
      _ = (K + (l.length + 1 : ℝ) * (C * (1 + l.length) ^ j * (H * K + K))) * ‖x‖ := by ring
      _ ≤ _ := by gcongr; linarith

end Controlled

namespace Flag

lemma positive [Nontrivial E] (F : Flag A) : 0 < F.r := by
  by_contra! hn
  have he := F.last
  rw [Nat.eq_zero_of_le_zero hn, F.first] at he
  exact bot_ne_top he

/-- Polynomial growth at level j+1, uniform over all normalized families
with the prescribed bounds. Each passage to a higher level adds at most
one power of the number of pieces. -/
lemma level_bound (F : Flag A) {K H : ℝ} (hk : 1 ≤ K) (hh : 1 ≤ H)
    (j : ℕ) (hj : j < F.r) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ S, Controlled F S K → ∀ l : List (Op E),
      (∀ M ∈ l, M ∈ S ∧ ‖M‖ ≤ H) →
      ∀ x ∈ F.V (j + 1), ‖l.prod x‖ ≤ C * (1 + l.length) ^ j * ‖x‖ := by
  have hK : 0 ≤ K := zero_le_one.trans hk
  have hH : 0 ≤ H := zero_le_one.trans hh
  induction j with
  | zero =>
    refine ⟨K, hk, fun S hs l hl x hx => ?_⟩
    let i : Fin F.r := ⟨0, hj⟩
    have h0 := F.proj_diff i (hs.stable (hs.prod_mem l hl) _ hj x hx)
    change _ ∈ F.V 0 at h0
    rw [F.first, Submodule.mem_bot, sub_eq_zero] at h0
    rw [h0, pow_zero, mul_one]
    exact hs.diag (hs.prod_mem l hl) i x hx
  | succ j ih =>
    obtain ⟨C, hc, lower⟩ := ih (by omega)
    have hC : 0 ≤ C := zero_le_one.trans hc
    refine ⟨K + C * (1 + K) + C * (H * K + K), ?_, fun S hs l hl x hx => ?_⟩
    · exact hk.trans (le_trans (le_add_of_nonneg_right (by positivity))
        (le_add_of_nonneg_right (by positivity)))
    let i : Fin F.r := ⟨j + 1, hj⟩
    have hh' := hs.projected hk hh i j hc (lower S hs) l hl hx hs.one
    have hq : ‖F.proj i x‖ ≤ K * ‖x‖ := hs.diag hs.one i x hx
    have hd : ‖x - F.proj i x‖ ≤ (1 + K) * ‖x‖ := by
      rw [add_mul, one_mul]
      exact (norm_sub_le _ _).trans (add_le_add le_rfl hq)
    have hr := (lower S hs l hl _ (F.proj_diff i hx)).trans
      (mul_le_mul_of_nonneg_left hd (by positivity))
    rw [show l.prod x = l.prod (x - F.proj i x) + l.prod (F.proj i x) by
      rw [← map_add, sub_add_cancel]]
    refine (norm_add_le _ _).trans ((add_le_add hr hh').trans ?_)
    have hle : 1 ≤ (1 + (l.length : ℝ)) ^ j := one_le_pow₀ (by simp)
    calc
      _ ≤ C * (1 + l.length) ^ j * ((1 + K) * ‖x‖) +
          (K * (1 + (l.length : ℝ)) ^ j + l.length * (C * (1 + l.length) ^ j * (H * K + K))) * ‖x‖ := by
        gcongr
        exact le_mul_of_one_le_right hK hle
      _ = (K + C * (1 + K) + l.length * (C * (H * K + K))) * (1 + l.length) ^ j * ‖x‖ := by ring
      _ ≤ ((K + C * (1 + K) + C * (H * K + K)) * (1 + l.length)) * (1 + l.length) ^ j * ‖x‖ := by
        gcongr
        nlinarith [show 0 ≤ (K + C * (1 + K)) * (l.length : ℝ) by positivity,
          show 0 ≤ C * (H * K + K) by positivity]
      _ = _ := by rw [pow_succ]; ring

lemma product_bound [Nontrivial E] (F : Flag A) {K H : ℝ} (hk : 1 ≤ K) (hh : 1 ≤ H) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ S, Controlled F S K → ∀ l : List (Op E),
      (∀ M ∈ l, M ∈ S ∧ ‖M‖ ≤ H) →
      ‖l.prod‖ ≤ C * (1 + l.length) ^ (F.r - 1) := by
  have hr := F.positive
  obtain ⟨C, hc, Hc⟩ := F.level_bound hk hh (F.r - 1) (by omega)
  have hC := zero_le_one.trans hc
  refine ⟨C, hc, fun S hs l hl => l.prod.opNorm_le_bound (by positivity) fun x => ?_⟩
  exact Hc S hs l hl x (by rw [Nat.sub_add_cancel hr, F.last]; trivial)

end Flag
end SwitchedDAE
