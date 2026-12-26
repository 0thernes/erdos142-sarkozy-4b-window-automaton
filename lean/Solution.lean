/- SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648).
Complete sorry-free, Mathlib-free Lean 4.36.0 solution discharging every Challenge target.
-/
import SarkozyWindowAutomaton

set_option autoImplicit false
set_option warningAsError true

namespace Solution

open SarkozyWindowAutomaton
open SarkozyWindowAutomaton.Cert215
open SarkozyWindowAutomaton.WorldRecord

theorem target_perron_growth {K : Nat} (M : Fin K → Fin K → Nat)
    (v z0 : Fin K → Nat) (a c : Nat)
    (hrow : ∀ s : Fin K, a * v s ≤ finSum (fun j => M s j * v j))
    (hbase : ∀ s : Fin K, c * v s ≤ z0 s) :
    ∀ (m : Nat) (s : Fin K), c * a ^ m * v s ≤ matPowVec M z0 m s :=
  perron_growth_induction M v z0 a c hrow hbase

theorem target_finite_depth_surpass (a b c c_den : Nat)
    (hb : 0 < b) (hba : b < a) (hc : 0 < c) :
    ∃ m : Nat, c_den * b ^ (m + 1) < c * a ^ m :=
  growth_surpasses_base_power a b c c_den hb hba hc

theorem target_cert215_valid :
    checkWindows215 = true ∧ checkContainments215 = true ∧
    checkOrdering215 = true ∧ checkUniqueSyms215 = true ∧
    activeSame5Edges = [(4, 5)] :=
  ⟨cert215_windows_valid, cert215_containments_valid,
   cert215_ordering_valid, cert215_unique_syms_valid,
   s17_active_same5_unique⟩

theorem target_cert437_pareto :
    windows19.all (fun (d1, _, h1) =>
      windows19.all (fun (d2, l2, _) =>
        if !(d1 == d2 || WorldRecord.isNonzeroQR 19 ((d2 + 19 - d1) % 19)) then true
        else pareto19.any (fun (ph, pl) => h1 ≤ ph && pl ≤ l2))) = true :=
  cert437_pareto_dominates_all_pairs

theorem target_binary_crossing :
    ∃ n k : Nat, k ≤ n * 29 ∧ scale160 ^ n < bin (words binaryD28MassNewAlpha n) k :=
  binaryD28_fixed_length_crossing_new_alpha

theorem target_world_record_budget :
    totalBudgetNum * alphaDen > alphaNum * budgetDen ∧
    alphaNum * 1000000000000 > 758076596813 * alphaDen :=
  ⟨budget_sum_strictly_exceeds_alpha, strictly_beats_don2026_4b_allN⟩

/-- Direct witness that the 3-state `(5, 43)` automaton generates valid alphabets at every depth `m`. -/
def target_cert215_all_depths (m : Nat) (s : Fin 3) :=
  cert215_all_depths m s

end Solution
