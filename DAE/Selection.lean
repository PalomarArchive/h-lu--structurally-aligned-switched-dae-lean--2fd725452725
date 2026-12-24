module
public import DAE.Horizon

/-!
# Choosing horizons without taking subsequences

First arrange that each sufficiently late perturbation can reach a prescribed
neighbourhood beyond any fixed time. Then choose a single sequence using nested
neighbourhoods.
-/

public section
noncomputable section
open Filter Topology NormedSpace
open scoped ENNReal

namespace SwitchedDAE

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : Modes ι E} {X Y : Op E} {ε s t : ℝ}

/-- Diagonal selection with no extraction in the outer index. An arbitrary
finite initial part receives the positive time 1. -/
lemma select_horizons {f : ℕ → ℝ → EReal} {a : EReal}
    (h : ∀ U ∈ 𝓝 a, ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, ∃ t ≥ T, f n t ∈ U) :
    ∃ t : ℕ → ℝ, (∀ n, 0 < t n) ∧ Tendsto t atTop atTop ∧
      Tendsto (fun n => f n (t n)) atTop (𝓝 a) := by
  classical
  obtain ⟨U, hU⟩ := (𝓝 a).exists_antitone_basis
  let P := fun n k : ℕ => ∃ t : ℝ, (k : ℝ) + 1 ≤ t ∧ f n t ∈ U k
  have hp (k : ℕ) : ∀ᶠ n in atTop, P n k := h (U k) (hU.mem k) _ (by positivity)
  let j := fun n => Nat.findGreatest (P n) n
  have hs (n : ℕ) : ∃ t : ℝ, 0 < t ∧ (P n (j n) →
      (j n : ℝ) + 1 ≤ t ∧ f n t ∈ U (j n)) := by
    by_cases hh : P n (j n)
    · obtain ⟨t, ht, ht'⟩ := hh
      exact ⟨t, lt_of_lt_of_le (by positivity) ht, fun _ => ⟨ht, ht'⟩⟩
    · exact ⟨1, zero_lt_one, fun h' => False.elim (hh h')⟩
  choose t ht hsel using hs
  have hh (k : ℕ) : ∀ᶠ n in atTop, (k : ℝ) + 1 ≤ t n ∧ f n (t n) ∈ U k := by
    filter_upwards [hp k, eventually_ge_atTop k] with n hn hkn
    have hkj : k ≤ j n := Nat.le_findGreatest hkn hn
    obtain ⟨ht₁, ht₂⟩ := hsel n (Nat.findGreatest_spec hkn hn)
    exact ⟨le_trans (by gcongr) ht₁, hU.antitone hkj ht₂⟩
  refine ⟨t, ht, tendsto_atTop.mpr fun T => ?_, hU.toHasBasis.tendsto_right_iff.mpr ?_⟩
  · obtain ⟨k, hk⟩ := exists_nat_gt T
    exact (hh k).mono fun _ h' => le_trans (by linarith) h'.1
  · exact fun k _ => (hh k).mono fun _ h' => h'.2

variable [CompleteSpace E] [Nontrivial E] [Finite ι]

/-- Every large time threshold admits a fixed horizon with rate above
any real strict lower bound on the DAE limsup. -/
lemma high_horizon (ha : Aligned A) {c : ℝ} (hc : (c : EReal) < exponent A 0)
    {T : ℝ} (hT : 0 < T) :
    ∀ᶠ e in 𝓝[>] 0, ∃ s ≥ T, (c : EReal) < rate A e s := by
  obtain ⟨s, hs, hst⟩ := ((frequently_lt_of_lt_limsup (h := hc)).and_eventually
    (eventually_ge_atTop T)).exists
  have hpos := hT.trans_le hst
  have hh : ENNReal.ofReal (Real.exp (c * s)) < worst A 0 s :=
    lt_of_not_ge fun h => hs.not_ge ((log_rate_le hpos).mpr h)
  filter_upwards [(fixed_time ha hpos).eventually (lt_mem_nhds hh)] with e he
  exact ⟨s, hst, lt_of_not_ge fun h => he.not_ge ((log_rate_le hpos).mp h)⟩

variable [FiniteDimensional ℝ E]

lemma low_horizon (F : Flag A) (ha : Aligned A) {c : ℝ} (hc : beta A < (c : EReal)) :
    ∀ᶠ e in 𝓝[>] 0, ∀ T : ℝ, ∃ t ≥ T, rate A e t < (c : EReal) := by
  filter_upwards [(singular_limit F ha).eventually_lt_const hc, self_mem_nhdsWithin]
    with e he hp
  intro T
  exact ((eventually_ge_atTop T).and
    ((rate_tendsto ha (ne_of_gt hp)).eventually_lt_const he)).exists

variable [Nonempty ι]

/-- Above the periodic endpoint and below the full endpoint, an arbitrarily
large horizon hits any prescribed neighbourhood. The proof also handles
both finite endpoints even when they coincide. -/
lemma finite_horizon (F : Flag A) (ha : Aligned A)
    {a : ℝ} (lo : beta A ≤ (a : EReal)) (hi : (a : EReal) ≤ exponent A 0)
    {U : Set EReal} (hu : U ∈ 𝓝 (a : EReal)) {T : ℝ} (hT : 0 < T) :
    ∀ᶠ e in 𝓝[>] 0, ∃ t ≥ T, rate A e t ∈ U := by
  obtain ⟨l, u, ⟨hl, hr⟩, hs⟩ :=
    (mem_nhds_iff_exists_Ioo_subset' ⟨_, EReal.bot_lt_coe a⟩ ⟨_, EReal.coe_lt_top a⟩).mp hu
  obtain ⟨b, hlb, hba⟩ := EReal.exists_between_coe_real hl
  obtain ⟨c, hac, hcu⟩ := EReal.exists_between_coe_real hr
  filter_upwards [high_horizon ha (hba.trans_le hi) hT, low_horizon F ha (lo.trans_lt hac),
    self_mem_nhdsWithin] with e hhigh hlow he
  obtain ⟨s, hst, hb⟩ := hhigh
  obtain ⟨t, hts, hc⟩ := hlow s
  rcases le_total (rate A e s) (a : EReal) with h | h
  · exact ⟨s, hst, hs ⟨hlb.trans hb, h.trans_lt hr⟩⟩
  rcases le_total (a : EReal) (rate A e t) with h' | h'
  · exact ⟨t, hst.trans hts, hs ⟨hl.trans_le h', hc.trans hcu⟩⟩
  obtain ⟨v, hv, hv'⟩ := crossing ha (ne_of_gt he) (hT.trans_le hst) hts h h'
  exact ⟨v, hst.trans hv.1, hv'.symm ▸ mem_of_mem_nhds hu⟩

theorem realize (F : Flag A) (ha : Aligned A)
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝[>] 0)) {a : EReal}
    (lo : beta A ≤ a) (hi : a ≤ exponent A 0) : a ∈ jointLimits A e := by
  apply select_horizons (f := fun n => rate A (e n))
  intro U hu T hT
  apply he.eventually (p := fun ε => ∃ t ≥ T, rate A ε t ∈ U)
  cases a using EReal.rec with
  | bot =>
    obtain ⟨c, hc⟩ := EReal.mem_nhds_bot_iff.mp hu
    filter_upwards [low_horizon F ha (lo.trans_lt (EReal.bot_lt_coe c))] with ε h
    obtain ⟨t, ht, hr⟩ := h T
    exact ⟨t, ht, hc hr⟩
  | coe a => exact finite_horizon F ha lo hi hu hT
  | top =>
    obtain ⟨c, hc⟩ := EReal.mem_nhds_top_iff.mp hu
    filter_upwards [high_horizon ha ((EReal.coe_lt_top c).trans_le hi) hT] with ε h
    obtain ⟨t, ht, hr⟩ := h
    exact ⟨t, ht, hc hr⟩

end SwitchedDAE
