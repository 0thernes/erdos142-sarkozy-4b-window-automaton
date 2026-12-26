/- SPDX-License-Identifier: Apache-2.0
Palomar Challenge specification for the Odd Composite Residue-Window Automaton
and Furstenberg-Sarkozy 4b World Record (alpha = 0.758077208511).
-/
import SarkozyWindowAutomaton.AbstractAutomaton
import SarkozyWindowAutomaton.Cert215Automaton
import SarkozyWindowAutomaton.Cert437AndWorldRecord

set_option autoImplicit false
set_option warningAsError true

namespace Challenge

open SarkozyWindowAutomaton
open SarkozyWindowAutomaton.Cert215
open SarkozyWindowAutomaton.WorldRecord

/-- Headline Theorem 1: Abstract Perron moment-growth induction for K-state automata. -/
theorem target_perron_growth {K : Nat} (M : Fin K → Fin K → Nat)
    (v z0 : Fin K → Nat) (a c : Nat)
    (hrow : ∀ s : Fin K, a * v s ≤ finSum (fun j => M s j * v j))
    (hbase : ∀ s : Fin K, c * v s ≤ z0 s) :
    ∀ (m : Nat) (s : Fin K), c * a ^ m * v s ≤ matPowVec M z0 m s := by
  sorry

/-- Headline Theorem 2: Strict Perron growth beats any initialization penalty at a finite depth. -/
theorem target_finite_depth_surpass (a b c c_den : Nat)
    (hb : 0 < b) (hba : b < a) (hc : 0 < c) :
    ∃ m : Nat, c_den * b ^ (m + 1) < c * a ^ m := by
  sorry

/-- Headline Theorem 3: Exact certification of the 3-state 5-window (5, 43) automaton. -/
theorem target_cert215_valid :
    checkWindows215 = true ∧ checkContainments215 = true ∧
    checkOrdering215 = true ∧ checkUniqueSyms215 = true ∧
    activeSame5Edges = [(4, 5)] := by
  sorry

/-- Headline Theorem 4: Exact Pareto dominance for the 1-state 8-window (19, 23) automaton. -/
theorem target_cert437_pareto :
    windows19.all (fun (d1, _, h1) =>
      windows19.all (fun (d2, l2, _) =>
        if !(d1 == d2 || WorldRecord.isNonzeroQR 19 ((d2 + 19 - d1) % 19)) then true
        else pareto19.any (fun (ph, pl) => h1 ≤ ph && pl ≤ l2))) = true := by
  sorry

/-- Headline Theorem 5: Binary first-return fixed-length crossing at alpha = 0.758077208511. -/
theorem target_binary_crossing :
    ∃ n k : Nat, k ≤ n * 29 ∧ scale160 ^ n < bin (words binaryD28MassNewAlpha n) k := by
  sorry

/-- Headline Theorem 6: Global 9-component budget surplus and strict dominance over Don2026-4b-allN. -/
theorem target_world_record_budget :
    totalBudgetNum * alphaDen > alphaNum * budgetDen ∧
    alphaNum * 1000000000000 > 758076596813 * alphaDen := by
  sorry

end Challenge
