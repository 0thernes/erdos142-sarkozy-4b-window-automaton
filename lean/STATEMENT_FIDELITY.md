# Statement Fidelity, Anti-Vacuity, and Epistemic Scope Audit

**Repository:** `0thernes/erdos142-sarkozy-4b-window-automaton`  
**Author:** Alexander Stephen Donahue (ORCID: `0009-0006-8168-9648`, Independent Researcher, Spokane, WA, USA)  
**Toolchain:** Lean `v4.36.0` (zero Mathlib dependencies, `autoImplicit = false`, `warningAsError = true`)  
**Status:** Independent research preprint and verified artifact package — **not peer reviewed**.  
**Erdős Problem #142 Status:** **OPEN** (this work improves the lower-bound exponent for the Furstenberg–Sárközy square-difference-free constant `4b` in Terence Tao's `optimizationproblems` catalog; it does not resolve Erdős Problem #142).

---

## 1. Honest Verification Boundary (Three Distinct Layers)

We strictly separate what is verified by each independent layer:

1. **Layer 1 — Lean 4.36.0 Kernel Proofs (Zero Mathlib, Zero `sorry`, Standard Axioms Only `[propext, Classical.choice, Quot.sound]`):**
   - **Abstract Automaton & All-Depths Lifting (`AbstractAutomaton.lean`):** Machine-checked proofs of interval placement monotonicity (`placeInterval_monotone`), cross-branch ordering (`placeInterval_cross_precedes`), window containment (`placeInterval_sub_window`), single-step depth transition (`transitionStep`), inductive all-depths existence (`buildAllDepths`), exact integer Perron moment-growth induction (`perron_growth_induction`), and strict exponential-over-polynomial / finite-depth surpassing lemmas (`exp_beats_poly_nat`, `growth_surpasses_base_power`, `fixed_length_crossing`).
   - **`(5, 43)` 3-State 5-Window Automaton (`Cert215Automaton.lean`):** Machine-checked proof of the structural uniqueness of the single active `same5` edge `(4, 5)` in Naslund's `S17` (`s17_active_same5_unique`), acyclicity (`s17_strictly_acyclic`), zero same-mod-43 edges (`s17_zero_same_mod43_edges`), all 5,745 exact integer inequalities (`cert215_windows_valid`, `cert215_containments_valid`, `cert215_ordering_valid`, `cert215_unique_syms_valid`), full instantiation of `policy215 : CompositeWindowPolicy 3 r5Prop r43Prop Q215 Q215`, and the all-depths existence witness `cert215_all_depths (m : Nat) (s : Fin 3)`.
   - **`(19, 23)` Pareto Frontier, 6 Paley Chains, Binary First-Return Crossing, and Global Budget (`Cert437AndWorldRecord.lean`):** Machine-checked verification of all 6 Paley chains (`3, 7, 11, 31, 59, 103`, lengths `2, 3, 4, 7, 9, 11`), primality and pairwise distinctness of all 11 prime supports (`all_supports_prime_and_distinct`), exact 2-pair Pareto dominance over all 36 QR-or-equal `(19, 23)` window pairs (`cert437_pareto_dominates_all_pairs`, `cert437_strict_overlap_margin`), exact binary first-return crossing at $\alpha = 0.758077208511$ (`binaryD28_fixed_length_crossing_new_alpha`), strict 9-component budget surplus (`budget_sum_strictly_exceeds_alpha`), strict dominance over `Don2026-4b-allN` (`0.758076596813`) and `Nas2026b` (`0.7580758318008816`), and `> 10,000x` certificate compression (`compression_exceeds_10000x`).

2. **Layer 2 — Independent Zero-Float, Zero-Division Exact Integer Python Oracle (`scripts/verify_all.py`):**
   - Self-audits its own AST to confirm zero floating-point literals, zero `float(...)` calls, and zero true-division (`ast.Div`) operations.
   - Verifies SHA-256 digests of all four JSON certificates (`data/*.json`), all 5,745 `(5, 43)` inequalities, all **2,702,580** exact integer `(19, 23)` edges (`2,681,725` hard + `20,855` `same19` edges against the 2-pair Pareto frontier), all **49,061** binary first-return edges, and exact $2^{160}$-scaled rational/logarithmic moment margins for all 9 components (including all 3 `(5, 43)` Perron rows and the explicit finite crossing depths $m_{215} = 899{,}702{,}693{,}450$, $m_{437} = 457{,}210{,}401{,}947$, and $n_{\mathrm{bin}} = 10^{14}$).
   - Executes two **direct modular square-difference-free smoke tests** (depth-3 `(5, 43)` alphabet over $249{,}696$ ordered pairs / $64{,}296$ directed edges; depth-2 `(19, 23)` 480-word sample over $229{,}920$ ordered pairs / $28{,}280$ directed edges including $6{,}300$ cross-block `same19` edges) and **5 adversarial negative controls**.

3. **Layer 3 — Classical All-$N$ Transfer (Paper Proof, Building on Krachun 2026 & Naslund 2026):**
   - The analytic transfer from finite coprime ranked-block / ordered-interval alphabets (and the depth-28 binary first-return dictionary) via the Chinese Remainder Theorem and Naslund's all-$N$ square-difference-free construction to the asymptotic bound $D(N) \ge N^{0.758077208511 - o(1)}$ for all sufficiently large $N$ is proved rigorously in `paper/main.tex` (Sections 2–5).

---

## 2. Line-by-Line Statement Fidelity Table

| Paper Result | Lean Declaration | Exact Fidelity & Scope Note |
|---|---|---|
| Theorem 2.1 (Composite Window Automaton Lifting) | `SarkozyWindowAutomaton.transitionStep`, `SarkozyWindowAutomaton.buildAllDepths` | Exact match: proves every valid `CompositeWindowPolicy` lifts to a valid depth-$(m+1)$ ordered interval alphabet for all $m \in \mathbb{N}$ and all states $s \in \mathrm{Fin}\,K$. |
| Theorem 2.2 (Perron Moment-Growth & Finite-Depth Crossing) | `SarkozyWindowAutomaton.perron_growth_induction`, `growth_surpasses_base_power`, `fixed_length_crossing` | Exact match in $\mathbb{N}$ arithmetic; directly applied with integer rational scaling. |
| Theorem 3.1 (Uniqueness of Active `same5` Edge in `S17`) | `Cert215.s17_card`, `s17_strictly_acyclic`, `s17_zero_same_mod43_edges`, `s17_active_same5_unique` | Exact match: verifies `activeSame5Edges = [(4, 5)]` inside the Lean kernel. |
| Theorem 3.2 (`(5, 43)` 3-State 5-Window Automaton) | `Cert215.policy215`, `Cert215.cert215_all_depths` | Exact match: all 5,745 integer inequalities checked by `decide`; instantiates `buildAllDepths`. |
| Theorem 4.1 (`(19, 23)` 8-Window 2-Pair Pareto Dominance) | `WorldRecord.cert437_windows_valid`, `cert437_pareto_dominates_all_pairs`, `cert437_strict_overlap_margin` | Lean proves exact Pareto dominance and strict overlap margin; the full 2,702,580-edge table of the 3,645-branch transition graph is certified by the zero-float Python oracle (`verify_all.py`). |
| Theorem 5.1 (Binary First-Return Crossing at $\alpha = 0.758077208511$) | `WorldRecord.binaryD28_fixed_length_crossing_new_alpha` | Exact match for fixed-length binomial crossing from the verified $2^{160}$ bucket counts; the 49,061-edge leaf order is certified by `verify_all.py`. |
| Theorem 5.2 (Global 9-Component Budget & World Record) | `WorldRecord.budget_sum_strictly_exceeds_alpha`, `strictly_beats_don2026_4b_allN`, `strictly_beats_nas2026b`, `all_supports_prime_and_distinct` | Exact match on all 9 exact rational budgets and pairwise-coprime prime supports. |

---

## 3. Anti-Vacuity & Adversarial Controls

- **Non-Vacuity:** `WorldRecord.non_vacuity_budgets_positive` proves all 9 budget numerators are strictly positive; `Cert215.cert215_all_depths 0 0` constructs a concrete nonempty witness alphabet.
- **Adversarial Controls in Lean:** `Cert215.adversarial_inverted_window_rejected`, `WorldRecord.adversarial_raised_alpha_rejected`, plus a live CI tamper test confirming the Lean kernel rejects a forged budget claim with non-zero exit code.
- **Adversarial Controls in Python (`scripts/verify_all.py`):** 5 live negative controls must all fail with `AssertionError`.
