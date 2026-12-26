# Odd Composite Residue-Window Automata & New Furstenberg–Sárközy All-$N$ Lower-Bound World Record ($\alpha = 0.758077208511$)

**Author:** Alexander Stephen Donahue ([ORCID `0009-0006-8168-9648`](https://orcid.org/0009-0006-8168-9648))  
**Affiliation:** Independent Researcher, Spokane, WA, USA  
**Contact / Web:** `0_0@0thernes.art` · [0thernes.art](https://0thernes.art) · [github.com/0thernes](https://github.com/0thernes)  
**Licenses:** Code (`lean/`, `scripts/`, `.github/`): `Apache-2.0` ([LICENSE](LICENSE)) · Manuscripts & Documentation (`paper/`, `dist/`, `*.md`): `CC-BY-4.0` ([LICENSE-DOCS](LICENSE-DOCS))  
**Peer-Review Status:** Independent research preprint and verified artifact package (**not peer reviewed**).  
**Erdős Problem #142 Status:** **OPEN** (this work advances the Furstenberg–Sárközy square-difference-free constant `4b` in Terence Tao's `optimizationproblems` benchmark; it does not resolve Erdős Problem #142).

---

## Headline Result

For all sufficiently large $N$, there exists a square-difference-free subset $A \subseteq \{1, \dots, N\}$ with
$$|A| \ge N^{0.758077208511 - o(1)}, \qquad \alpha = \frac{758077208511}{10^{12}} = \mathbf{0.758077208511}.$$

| Benchmark | Method (Composite Factors `(5,43)` & `(19,23)`) | Certified All-$N$ $\alpha$ | Delta vs Prior | Composite Certificate Size |
|---|---|---:|---:|---:|
| Ruzsa (1984) | Product mod 65 | `0.733077...` | — | `7` words |
| Lewko (2015) | Product mod 205 | `0.7334117...` | `+3.34e-4` | `12` words |
| Krachun (2026) | Ranked-block barrier break | `0.7527964558...` | `+1.94e-2` | depth-1 |
| Naslund (2026, `Nas2026b`) | Binary automaton + depth-1 `(5,43)`, `(19,23)` | `0.7580758318008816` | `+5.28e-3` | `3,662` words |
| Donahue (2026, `Don2026-4b-allN`) | Explicit power alphabets $S_{17}^6$ + $B_{437}^2$ | `0.758076596813` | `+7.65e-7` | `37,423,594` words |
| **This Work (Dec 26, 2026)** | **`(5,43)` 3-state + `(19,23)` 1-state automata** | **`0.758077208511`** | **`+6.12e-7`** | **`3,696` branches (`10,125x` smaller!)** |

### Mathematical Mechanism
1. **General Odd Composite Residue-Window Automaton Theorem (`AbstractAutomaton.lean`):** Generalizes finite-state window recursions to arbitrary odd composite moduli $(p_1, p_2)$ by tracking leading base-$p_1$ residue windows $W[s, r] \subset (0,1)$ across $K$ automaton states, proving inductive all-depths lifting (`buildAllDepths`), exact integer Perron moment growth (`perron_growth_induction`), and explicit finite-depth surpassing (`growth_surpasses_base_power`).
2. **`(5, 43)` 3-State, 51-Branch, 5-Window Automaton (`data/cert_215_automaton.json`, `2,089 bytes`):** We prove inside Lean (`s17_active_same5_unique`) that out of all 21 `same5` edges of Naslund's `S17`, **exactly one** (`(4, 5) = ((0, 24), (0, 22))`) is not transitively implied by `diff5` paths. Trimming the extreme child windows ($W[1,4]_{\mathrm{hi}} \approx 0.94886 < 1$ and $W[2,3]_{\mathrm{lo}} \approx 0.05108 > 0$) unlocks $> 5\%$ overlap at every depth, compressing `Don2026`'s `24,137,569`-word $S_{17}^6$ by **`473,285x`** while strictly raising $f_{5,43}$.
3. **`(19, 23)` 1-State, 3,645-Branch, 8-Window Automaton (`data/cert_437_automaton.json`, `156,310 bytes`):** Tracking the 8 leading mod-19 residue windows reduces all 36 QR-or-equal window pairs to an exact **2-pair Pareto frontier** `[(9484440648, 0), (9999999319, 498691654)] / 10^10` ($\max(H - L) \le 0.95014 < 1$), unlocking $\approx 5\%$ overlap across all `20,855` `same19` edges and compressing `Don2026`'s `13,286,025`-word $B_{437}^2$ by **`3,645x`** while strictly raising $f_{19,23}$.

---

## Independent Verification & Reproduction

### 1. Zero-Mathlib Lean 4.36.0 Kernel Replay
```bash
cd lean
lake build
lake env lean VerifyAxioms.lean
lake env leanchecker SarkozyWindowAutomaton
lake env leanchecker Solution
```

### 2. Zero-Float, Zero-Division Exact $2^{160}$ Python Oracle (`< 3s`)
```bash
python scripts/verify_all.py
python scripts/check_readme_axioms.py
```

---

## Verbatim Lean 4.36.0 `#print axioms` Audit (`lean/AXIOMS_OUTPUT.txt`)

```text
'SarkozyWindowAutomaton.placeInterval_monotone' does not depend on any axioms
'SarkozyWindowAutomaton.placeInterval_cross_precedes' depends on axioms: [propext, Classical.choice, Quot.sound]
'SarkozyWindowAutomaton.placeInterval_sub_window' depends on axioms: [propext, Classical.choice, Quot.sound]
'SarkozyWindowAutomaton.transitionStep' depends on axioms: [propext, Classical.choice, Quot.sound]
'SarkozyWindowAutomaton.buildAllDepths' depends on axioms: [propext, Classical.choice, Quot.sound]
'SarkozyWindowAutomaton.perron_growth_induction' depends on axioms: [propext, Classical.choice, Quot.sound]
'SarkozyWindowAutomaton.exp_beats_poly_nat' depends on axioms: [propext, Classical.choice, Quot.sound]
'SarkozyWindowAutomaton.growth_surpasses_base_power' depends on axioms: [propext, Classical.choice, Quot.sound]
'SarkozyWindowAutomaton.fixed_length_crossing' depends on axioms: [propext, Classical.choice, Quot.sound]
'SarkozyWindowAutomaton.Cert215.s17_card' does not depend on any axioms
'SarkozyWindowAutomaton.Cert215.s17_strictly_acyclic' does not depend on any axioms
'SarkozyWindowAutomaton.Cert215.s17_zero_same_mod43_edges' does not depend on any axioms
'SarkozyWindowAutomaton.Cert215.s17_active_same5_unique' depends on axioms: [propext]
'SarkozyWindowAutomaton.Cert215.cert215_windows_valid' does not depend on any axioms
'SarkozyWindowAutomaton.Cert215.cert215_containments_valid' does not depend on any axioms
'SarkozyWindowAutomaton.Cert215.cert215_ordering_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
'SarkozyWindowAutomaton.Cert215.cert215_unique_syms_valid' does not depend on any axioms
'SarkozyWindowAutomaton.Cert215.policy215' depends on axioms: [propext, Classical.choice, Quot.sound]
'SarkozyWindowAutomaton.Cert215.cert215_all_depths' depends on axioms: [propext, Classical.choice, Quot.sound]
'SarkozyWindowAutomaton.Cert215.adversarial_inverted_window_rejected' does not depend on any axioms
'SarkozyWindowAutomaton.WorldRecord.paley_chain_3_valid' does not depend on any axioms
'SarkozyWindowAutomaton.WorldRecord.paley_chain_7_valid' does not depend on any axioms
'SarkozyWindowAutomaton.WorldRecord.paley_chain_11_valid' does not depend on any axioms
'SarkozyWindowAutomaton.WorldRecord.paley_chain_31_valid' does not depend on any axioms
'SarkozyWindowAutomaton.WorldRecord.paley_chain_59_valid' does not depend on any axioms
'SarkozyWindowAutomaton.WorldRecord.paley_chain_103_valid' does not depend on any axioms
'SarkozyWindowAutomaton.WorldRecord.all_supports_prime_and_distinct' does not depend on any axioms
'SarkozyWindowAutomaton.WorldRecord.cert437_windows_valid' does not depend on any axioms
'SarkozyWindowAutomaton.WorldRecord.cert437_pareto_dominates_all_pairs' does not depend on any axioms
'SarkozyWindowAutomaton.WorldRecord.cert437_strict_overlap_margin' does not depend on any axioms
'SarkozyWindowAutomaton.WorldRecord.binaryD28_mass_certificate_new_alpha' depends on axioms: [propext]
'SarkozyWindowAutomaton.WorldRecord.binaryD28_fixed_length_crossing_new_alpha' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SarkozyWindowAutomaton.WorldRecord.budget_sum_strictly_exceeds_alpha' does not depend on any axioms
'SarkozyWindowAutomaton.WorldRecord.strictly_beats_don2026_4b_allN' does not depend on any axioms
'SarkozyWindowAutomaton.WorldRecord.strictly_beats_nas2026b' does not depend on any axioms
'SarkozyWindowAutomaton.WorldRecord.compression_exceeds_10000x' does not depend on any axioms
'SarkozyWindowAutomaton.WorldRecord.non_vacuity_budgets_positive' does not depend on any axioms
'SarkozyWindowAutomaton.WorldRecord.adversarial_raised_alpha_rejected' does not depend on any axioms
'Solution.target_perron_growth' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.target_finite_depth_surpass' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.target_cert215_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.target_cert437_pareto' does not depend on any axioms
'Solution.target_binary_crossing' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.target_world_record_budget' does not depend on any axioms
```

---

## Honest Epistemic Boundaries & AI Disclosure

See [lean/STATEMENT_FIDELITY.md](lean/STATEMENT_FIDELITY.md) and [CLAIMS.md](CLAIMS.md) for the full line-by-line mapping separating:
1. Lean 4.36.0 kernel-checked theorems (`AbstractAutomaton.lean`, `Cert215Automaton.lean`, `Cert437AndWorldRecord.lean`, `Solution.lean`),
2. Zero-float $2^{160}$ Python certifications (`scripts/verify_all.py`, covering the 2,702,580-edge `(19,23)` table and exact logarithmic moment inequalities), and
3. The Krachun–Naslund CRT all-$N$ analytic transfer proved in `paper/main.tex`.

**AI Disclosure:** Computational search, Lean 4 formalization drafting, and LaTeX typesetting were assisted by AI research agents under Alexander Stephen Donahue's direction. Every mathematical claim rests solely on the deterministic Lean 4.36.0 kernel proofs and independently executable zero-float verification artifacts.
