# From the manuscript to Lean

## Scope and independent statements

The source is Haibo Lu, *Maximal Lyapunov exponents of switched
differential-algebraic equations under structurally aligned singular
perturbations*, v1.0.0. The [PDF](https://github.com/h-lu/structurally-aligned-switched-dae-public/blob/be4430fb5697ce3e044b2751603ec883cb38731c/paper.pdf) and [TeX](https://github.com/h-lu/structurally-aligned-switched-dae-public/blob/be4430fb5697ce3e044b2751603ec883cb38731c/paper.tex)
are identified by [MANUSCRIPT.sha256](../PAPER-SHA256.md).
The scope starts at the projector identities (1.1), as in the first
sentence of Theorem 1.2. Both theorems concern the common rate $1/ε$.

| Paper | Independent statement | Checked declaration in [Solution](../Solution.lean) |
| --- | --- | --- |
| Theorem 1.2, page 3, TeX lines 196–217 | [Challenge, line 159](../Challenge.lean#L159) | [`SwitchedDAE.theorem_1_2`](../Solution.lean#L14) |
| Theorem 1.3, page 4, TeX lines 229–247 | [Challenge, line 180](../Challenge.lean#L180) | [`SwitchedDAE.theorem_1_3`](../Solution.lean#L49) |

All names below are in `SwitchedDAE`. The [statement file](../Challenge.lean)
contains the definitions and two declarations with empty proof slots. Its
only imports are seven Mathlib modules. The [proof definitions](../DAE/Definitions.lean)
are a separate copy. The verifier checks text equality of this prefix
as well as the kernel-level comparison of the elaborated targets.
The two top-level proofs assemble results derived in the proof library.
Neither theorem takes a flag, growth bound, trace estimate, convergence
fact, or external result about switched systems as a hypothesis.

## Data, signals and growth rates

| Paper notation | Lean object | Mathematical identification |
| --- | --- | --- |
| $\mathcal M$, $n\ge1$ and an induced norm | `[Finite ι] [Nonempty ι]`, `[Nontrivial E] [FiniteDimensional ℝ E]`, `Op E` | The ambient space is an arbitrary nonzero finite-dimensional real normed space. Continuous linear endomorphisms with the operator norm include every real matrix on $\mathbb R^n$ in the chosen norm. |
| (1.1) | `Modes`, `Aligned` | $P_p^2=P_p$, $D_pP_p=P_pD_p=D_p$. No orthogonality, common rank, commutativity across modes, or rank restriction. |
| (1.2) | `generator`, `flow` | The zero branch is $\exp(sD_p)P_p$. The nonzero branch uses $D_p+ε^{-1}(P_p-I)$, with one fixed parameter for the entire word. Only positive perturbations are used in the conclusions. |
| (1.3) | `Word.empty`, `Word.step` | Empty word at time zero. Every step appends the last positive interval and multiplies on the left. Induction enumerates all finite lists, with no length cap or lower bound on positive durations. |
| Definition 1.1 | `worst`, `rate`, `exponent` | A supremum in `ℝ≥0∞`, then the extended logarithm divided by the positive time, then `limsup` over real time at $+∞$. In particular, zero and unbounded norms give the correct infinite rates. |
| (1.4) | `extension`, `beta` | Take the real matrix in a basis, extend its entries to $\mathbb C$, and use Mathlib's `spectralRadius ℂ`. Both suprema range over precisely the positive-time DAE products. |
| Projection products | `PB` | One real bound for all lists, including the identity. List order ranges over every finite product. Adding the identity can always be absorbed by increasing a bound. |
| (1.5) | `Invariant`, `CommonFlag`, `Flag`, `CommonFlag.Factor`, `CommonFlag.quotient` | For $i=0,\ldots,r-1$, restrict to $V_{i+1}$, then use `Submodule.mapQ` on $V_{i+1}/V_i$ with its quotient norm. Levels outside $0,\ldots,r$ are never used. |
| (1.9) | `scale` | $L=1$ when projection products are bounded and $L=ε^{-1}$ otherwise. |
| (1.10) | `jointLimits` | For a fixed sequence $ε_n$, only the positive horizons $t_n$ are quantified existentially. They tend to infinity along the entire original sequence. |

Every locally finite signal restricts to a word on a finite interval. A
word extends by holding its last mode and can also be repeated periodically.
The endpoint is before any new switch. [Words](../DAE/Words.lean) proves the
zero-time convention, concatenation, periodic powers and arbitrary cuts
inside a mode. Thus the inductive definition implements exactly the
transition-set convention in (1.3). The additional [encoding proofs](tools/Encoding.lean) establish that the
displayed mode-dependent quasi-Weierstrass splitting implies all three
support identities (`Encoding.from_splitting`) and that `Word` is equivalent
to the list product with the stipulated duration sum (`Encoding.word_iff_list`).
The reduction of arbitrary regular pencils to this form is outside the targets.

## Every conclusion of Theorem 1.2

| Conclusion | Proof |
| --- | --- |
| Common irreducible flags exist and the result holds for each of them | [`flag_exists`](../DAE/Existence.lean) by the chain conditions. [`Flag.factor_nontrivial`](../DAE/Factors.lean), [`CommonFlag.irreducible_iff`](../DAE/Existence.lean) and [`Flag.quotient_aligned`](../DAE/Representatives.lean) check each quotient intrinsically. |
| (1.6), $\lambda_ε\to β$ as $ε\downarrow0$ | [`singular_limit`](../DAE/Growth.lean) uses [`periodic_lower`](../DAE/Rates.lean) and the polynomial estimate between strict real cuts. The order topology of `EReal` includes both infinities. |
| (1.6), $β=\max_j\lambda_0^{(j)}$ | [`Flag.maximum`](../DAE/Factors.lean) gives `IsGreatest` on the range. This asserts membership, including a maximizing factor, and domination of every factor. |
| (1.7), $\lambda_0=+∞$ exactly for unbounded full products | [`full_criterion`](../DAE/Bounded.lean) proves both directions. `unbounded_worst` gives $M_0(t)=+∞$ at every positive time in this case. |
| (1.8), $β=+∞$ exactly when some quotient has unbounded products | [`Flag.block_criterion`](../DAE/Growth.lean) and [`Flag.quotient_pb`](../DAE/Representatives.lean). |
| Bounded products imply $β=\lambda_0$ | [`PB.beta_eq`](../DAE/Growth.lean) also uses the estimate at $ε=0$ on this branch. |
| Failure of (Q) exactly for full unboundedness and boundedness on every factor | [`failure_criterion`](../DAE/MainLimit.lean) and `Flag.quotient_pb`. Failure is literally the negation of convergence to the full DAE exponent. |
| All projectors zero | [`zero_word`, `zero_exponent`, `zero_conclusion`](../DAE/MainLimit.lean) give $-∞$ for the full exponent, every quotient exponent, the periodic supremum and the singular limit. `beta_eq_bot_iff` also proves the converse in §2.1 by taking traces at vanishing positive times. |

The statement defines `CommonFlag.simpleFactor` by quantifying over all
real submodules of the actual quotient. `Flag` requires this for each factor.
The proof library establishes both directions of the correspondence. The inverse image of an invariant subspace of the
factor is an invariant intermediate subspace. Conversely an invariant
intermediate subspace descends under the quotient map. The construction uses the inverse-image argument. The
argument about the orbit in the transition algebra uses the direct image. Strict inclusions give nontrivial factors,
and `Flag.positive` gives $r\ge1$.

## Every conclusion of Theorem 1.3

| Conclusion | Proof |
| --- | --- |
| (1.9) | [`uniform_polynomial`](../DAE/Factors.lean) instantiates [`poly_conclusion`](../DAE/Growth.lean). For $β=b\in\mathbb R$, one $C\ge1$ works for every $0<ε\le1$, positive $t$, and flag. Select a flag of minimal length and use $1+Lt\ge1$ to extend its estimate to all flags. |
| $\lambda_ε\le β+Cε$ | [`poly_exponent`](../DAE/Growth.lean) removes the polynomial at fixed $ε$. The constant is the one in the preceding estimate. |
| $M_ε(t)\to M_0(t)$ for each fixed $t>0$ | [`fixed_time`](../DAE/FixedTime.lean) in `ℝ≥0∞`. The lower bound also covers $M_0(t)=+∞$, and the upper bound includes zero. |
| (1.10), containment | [`joint_lower` and `joint_upper`](../DAE/Joint.lean) bound every limit by the stated endpoints. A real upper cut above the full exponent forces bounded projection products, hence $L=1$. |
| (1.10), attainment | [`realize` and `select_horizons`](../DAE/Selection.lean) construct horizons on the original sequence. [`joint_interval`](../DAE/Joint.lean) proves set equality in `EReal`, including coincident endpoints and both infinite values. |

The finite-$β$ premise is confined to the first conjunct.
`Tendsto ε atTop (𝓝[>] 0)` means convergence to zero with eventual
strict positivity. It includes every prescribed positive sequence and
requires no monotonicity. The horizons are strictly positive at every
index, as required for $b_ε(t)$. A finite initial segment may always be
assigned time 1 without changing either limit. [`Encoding.horizons`](tools/Encoding.lean)
proves equality with the version quantifying over all real sequences
tending to infinity.

## Proof correspondence and substitutions

1. **§2.1 and (2.1)–(2.2).** [`Aligned.exact_flow` and `Word.approx`](../DAE/Words.lean)
   keep the same modes and durations. [Spectral](../DAE/Spectral.lean)
   proves `radius_formula` by an injective algebra map, equivalence of power
   growth on its image, and Mathlib's complex Gelfand formula. A determinant
   at an outer root proves the lower semicontinuity used here. Repetition
   gives [`log_period_le_exponent`](../DAE/Rates.lean).
2. **§2.1 boundedness and §2.2, Lemma 2.1.** [Exponential](../DAE/Exponential.lean)
   bounds the series remainder. [Poisson](../DAE/Poisson.lean) treats
   $U_p=P_p+εD_p$. If every length-$m$ Euler word is bounded by
   $\sum_i c_i r_i^m$, `Word.poisson` bounds every flow word by
   $\sum_i c_i\exp((r_i-1)t/ε)$. This follows by summing the exponential
   series interval by interval with arbitrary prefixes. [Bounded](../DAE/Bounded.lean)
   and [Transfer](../DAE/Transfer.lean) use this identity and a telescoping
   product estimate in the original norm. This replaces the adapted norms
   and preserves a single multiplicative prefactor across switches. The
   converse uses the paper's short-interval limit and the inverse final flow.
3. **§2.3, Lemma 2.2 and (2.7)–(2.8).** [Radical](../DAE/Radical.lean)
   uses the Fitting decomposition for right multiplication by $YX$ in the
   finite-dimensional transition algebra. If $YX$ is not nilpotent, the
   component of the unit in the stabilized range is a nonzero idempotent in
   the left ideal generated by $YX$. The trace hypothesis rules this out.
   This replaces Newton's identities. [Orbit](../DAE/Orbit.lean) puts $P_p$
   and $D_p$ in the algebra by a limit and a right derivative and proves the
   irreducible orbit argument. [TraceBound](../DAE/TraceBound.lean) uses a
   linear section of the finite trace measurements and the complex-root
   trace bound. A finite common prefactor follows for all diagonal products at the
   chosen real upper rate.
4. **Quotient coordinates.** [Quotient](../DAE/Quotient.lean) chooses
   representatives by complementary projections. [Representatives](../DAE/Representatives.lean)
   constructs maps $e$ and $q$ with $qe=I$ and proves the product and flow
   formula for $Z\mapsto eZq$. Positive-time words correspond in both
   directions. The empty word is handled separately because $eq$ need not
   be the identity on the ambient space. Fixed norm factors disappear
   in `exponent_comparison`. The full boundedness equivalence then transfers
   to the intrinsic quotients.
5. **§2.4, (2.10)–(2.12).** After [normalization](../DAE/Normalize.lean),
   cut into at most $\lceil Lt\rceil$ pieces. [Triangular](../DAE/Triangular.lean)
   replaces the ordered block expansion by induction on flag levels. Each
   error of transporting a representative lies one level lower. Summing
   over the possible positions costs one power of the length per drop,
   hence degree $r-1$. [Growth](../DAE/Growth.lean) derives the reverse
   maximum inequality by transferring a strict common upper rate for the
   factors to the perturbed full system and using the periodic lower bound.
   This avoids a separate block-spectrum equality.
6. **§3.1, fixed-time part of Proposition 3.1.** [Rescale](../DAE/Rescale.lean)
   compares $m$ Euler steps to $m$ DAE intervals of length $t/m$ when
   $mε$ is close to $t$. Away from this window, [FixedTime](../DAE/FixedTime.lean)
   uses two tilted exponentials with arbitrarily small coefficients at
   $t$. Their Poisson transforms tend to the same coefficients. This
   directly proves convergence of worst norms and avoids the stronger
   convex-hull and Hausdorff statements.
7. **§3.2.** [Horizon](../DAE/Horizon.lean) proves the long-time limit
   and the bound by each positive-time rate using repeated splitting.
   Extending or trimming an interval gives continuity of the finite
   perturbed worst norm. Apply the intermediate value theorem to
   $M_ε(u)-\exp(au)$. For each large lower time threshold, the fixed-time
   and singular limits supply the two sides needed in [Selection](../DAE/Selection.lean).
   A nested neighbourhood basis and `Nat.findGreatest` give a horizon at
   every index, with separate arguments for $-∞$ and $+∞$.

The scope excludes the general pencil normal-form theorem, unequal
relaxation rates, Hausdorff convergence, the individual-signal and decision
results, and any general claim about all examples. Four additional
[boundary calculations](tools/Boundary.lean) test specializations of the
two requested statements.
