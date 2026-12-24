module
public import DAE.Quotient
public import Mathlib.RingTheory.Artinian.Module

/-!
# Common irreducible flags

Select a minimal larger invariant subspace at each stage. The descending and
ascending chain conditions ensure minimal choices and termination.
-/

public section
noncomputable section
open Filter Topology NormedSpace
open scoped ENNReal

namespace SwitchedDAE

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : Modes ι E} {X Y : Op E} {ε s t : ℝ}

variable [FiniteDimensional ℝ E]

/-- The submodule correspondence for invariant subspaces of one factor.
Both directions are used, for the construction of a flag and the orbit argument. -/
lemma CommonFlag.irreducible_iff (F : CommonFlag A) (i : Fin F.r) :
    F.simpleFactor i ↔
    (∀ U, Invariant A U → F.V i ≤ U → U ≤ F.V (i.val + 1) →
      U = F.V i ∨ U = F.V (i.val + 1)) := by
  constructor
  · intro hs U hU hlo hhi
    let V := F.V (i.val + 1)
    let W := (U.comap V.subtype).map (F.lower i).mkQ
    have hw : Invariant (F.quotient i) W := by
      rintro p _ ⟨x, hx, rfl⟩
      obtain ⟨hp, hd⟩ := F.invariant _ i.isLt p x x.property
      obtain ⟨hp', hd'⟩ := hU p x hx
      exact ⟨⟨⟨_, hp⟩, hp', rfl⟩, ⟨⟨_, hd⟩, hd', rfl⟩⟩
    rcases hs W hw with he | he
    · left
      refine le_antisymm (fun x hx => ?_) hlo
      let y : V := ⟨x, hhi hx⟩
      have hy : (F.lower i).mkQ y ∈ W := ⟨y, hx, rfl⟩
      rw [he, Submodule.mem_bot] at hy
      exact (Submodule.Quotient.mk_eq_zero (F.lower i)).mp hy
    · right
      refine le_antisymm hhi (fun x hx => ?_)
      let y : V := ⟨x, hx⟩
      have hy : (F.lower i).mkQ y ∈ W := by rw [he]; trivial
      obtain ⟨z, hz, hzy⟩ := hy
      have hd : z.val - x ∈ U := hlo ((Submodule.Quotient.eq (F.lower i)).mp hzy)
      simpa only [sub_sub_cancel] using U.sub_mem (show z.val ∈ U from hz) hd
  intro hstep W hW
  let V := F.V (i.val + 1)
  let U := (W.comap (F.lower i).mkQ).map V.subtype
  have hlo : F.V i ≤ U := by
    intro x hx
    let y : V := ⟨x, (F.strict _ i.isLt).le hx⟩
    have hz : (F.lower i).mkQ y = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hx
    exact ⟨y, show (F.lower i).mkQ y ∈ W from hz.symm ▸ W.zero_mem, rfl⟩
  have hhi : U ≤ V := by
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  have hinv : Invariant A U := by
    rintro p _ ⟨x, hx, rfl⟩
    obtain ⟨hp, hd⟩ := F.invariant _ i.isLt p x x.property
    obtain ⟨hp', hd'⟩ := hW p ((F.lower i).mkQ x) hx
    exact ⟨⟨⟨_, hp⟩, hp', rfl⟩, ⟨⟨_, hd⟩, hd', rfl⟩⟩
  rcases hstep U hinv hlo hhi with e | e
  · left
    apply bot_unique
    intro z hz
    obtain ⟨x, rfl⟩ := (F.lower i).mkQ_surjective z
    apply (Submodule.Quotient.mk_eq_zero (F.lower i)).mpr
    exact show x.val ∈ F.V i from e ▸ (show x.val ∈ U from ⟨x, hz, rfl⟩)
  · right
    apply top_unique
    intro z _
    obtain ⟨x, rfl⟩ := (F.lower i).mkQ_surjective z
    have hm : x.val ∈ U := e.symm ▸ x.property
    obtain ⟨y, hy, hyx⟩ := hm
    have hxy : y = x := Subtype.ext hyx
    exact hxy ▸ hy

/-- Grow a flag from any common invariant subspace. Well-foundedness in
both directions follows from finite dimensionality. -/
lemma chain_above (A : Modes ι E) (U : Submodule ℝ E) (hU : Invariant A U) :
    ∃ r : ℕ, ∃ V : ℕ → Submodule ℝ E,
      V 0 = U ∧ V r = ⊤ ∧ (∀ i < r, V i < V (i + 1)) ∧
      (∀ i ≤ r, Invariant A (V i)) ∧
      (∀ i < r, ∀ W, Invariant A W → V i ≤ W → W ≤ V (i + 1) →
        W = V i ∨ W = V (i + 1)) := by
  induction U using (wellFounded_gt (α := Submodule ℝ E)).induction with
  | h U ih =>
    by_cases he : U = ⊤
    · exact ⟨0, fun _ => U, rfl, he, fun _ h => (Nat.not_lt_zero _ h).elim,
        fun _ _ => hU, fun _ h => (Nat.not_lt_zero _ h).elim⟩
    have ht : Invariant A ⊤ := fun _ _ _ => ⟨trivial, trivial⟩
    obtain ⟨V, ⟨hlt, hV⟩, hmin⟩ := wellFounded_lt.has_min
      {W | U < W ∧ Invariant A W} ⟨⊤, lt_top_iff_ne_top.mpr he, ht⟩
    obtain ⟨r, B, h₀, h₁, hs, hinv, hirr⟩ := ih V hlt hV
    let C : ℕ → Submodule ℝ E := fun n => Nat.casesOn n U B
    refine ⟨r + 1, C, rfl, h₁, ?_, ?_, ?_⟩
    · rintro (_ | i) hi
      · exact show U < B 0 from h₀.symm ▸ hlt
      · exact hs i (Nat.lt_of_succ_lt_succ hi)
    · rintro (_ | i) hi
      · exact hU
      · exact hinv i (Nat.le_of_succ_le_succ hi)
    · rintro (_ | i) hi
      · change ∀ W, Invariant A W → U ≤ W → W ≤ B 0 → W = U ∨ W = B 0
        rw [h₀]
        intro W hw hu hwv
        exact or_iff_not_imp_left.mpr fun hn =>
          hwv.eq_of_not_lt (hmin W ⟨lt_of_le_of_ne hu (Ne.symm hn), hw⟩)
      · exact hirr i (Nat.lt_of_succ_lt_succ hi)

/-- Every family, even before imposing the support identities, has a
common flag with irreducible real factors. -/
theorem flag_exists (A : Modes ι E) : Nonempty (Flag A) := by
  have hz : Invariant A ⊥ := by
    intro p x hx
    rw [Submodule.mem_bot] at hx
    simp [hx]
  obtain ⟨r, V, h₀, h₁, hs, hv, hirr⟩ := chain_above A ⊥ hz
  let F : CommonFlag A := ⟨r, V, h₀, h₁, hs, hv⟩
  exact ⟨⟨F, fun i => (F.irreducible_iff i).mpr (hirr _ i.isLt)⟩⟩

end SwitchedDAE
