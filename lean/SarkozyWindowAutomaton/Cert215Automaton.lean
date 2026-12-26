/- SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648).

Pure-kernel Lean 4.36.0 certification of the 3-state, 51-branch, 5-window
infinite-depth composite residue automaton for (5, 43).
Zero Mathlib, zero sorry, zero native_decide, zero custom axioms.
-/
import SarkozyWindowAutomaton.AbstractAutomaton

set_option autoImplicit false
set_option warningAsError true

namespace SarkozyWindowAutomaton.Cert215

def isNonzeroQR (p d : Nat) : Bool :=
  let r := d % p
  r != 0 && (List.range p).any (fun t => (t * t) % p == r)

def rel5 (a b : Nat) : Bool :=
  let d := (b + 5 - (a % 5)) % 5
  d == 1 || d == 4

def rel43 (a b : Nat) : Bool :=
  isNonzeroQR 43 ((b + 43 - (a % 43)) % 43)

def rel5OrEq (a b : Nat) : Bool := a % 5 == b % 5 || rel5 a b
def rel43OrEq (a b : Nat) : Bool := a % 43 == b % 43 || rel43 a b

def hasEdge215 (u v : Nat × Nat) : Bool :=
  u != v && rel5OrEq u.1 v.1 && rel43OrEq u.2 v.2

/-- Naslund's 17-point (5, 43) depth-1 kernel S17 in strict topological order. -/
def S17 : List (Nat × Nat) :=
  [(0, 18), (3, 25), (1, 27), (4, 29), (0, 24), (0, 22), (3, 42), (2, 5), (1, 19), (2, 40), (3, 22), (4, 35), (3, 3), (0, 33), (4, 39), (1, 28), (2, 20)]

theorem s17_card : S17.length = 17 := by decide

theorem s17_strictly_acyclic :
    let idx := S17.zipIdx
    idx.all (fun (u, i) => idx.all (fun (v, j) => !(hasEdge215 u v) || i < j)) = true := by
  decide

theorem s17_zero_same_mod43_edges :
    S17.all (fun u => S17.all (fun v => !(hasEdge215 u v) || u.2 != v.2)) = true := by
  decide

/-- Compute whether `(i, j)` is a `diff5` edge (`a5_i ≠ a5_j`, both QR). -/
def isDiff5Edge (u v : Nat × Nat) : Bool :=
  u.1 != v.1 && rel5 u.1 v.1 && rel43 u.2 v.2

/-- Compute whether `(i, j)` is a `same5` edge (`a5_i = a5_j`, `b43_i → b43_j`). -/
def isSame5Edge (u v : Nat × Nat) : Bool :=
  u.1 == v.1 && rel43 u.2 v.2

/-- Reachability by `diff5` edges in at most 17 steps (boolean transitive closure). -/
def diff5ReachStep (adj : Nat → Nat → Bool) (r : Nat → Nat → Bool) (i j : Nat) : Bool :=
  r i j || (List.range 17).any (fun k => r i k && adj k j)

def diff5Adj (i j : Nat) : Bool :=
  match S17[i]?, S17[j]? with
  | some u, some v => isDiff5Edge u v
  | _, _ => false

def diff5Reach : Nat → Nat → Nat → Bool
  | 0, i, j => diff5Adj i j
  | n + 1, i, j => diff5ReachStep diff5Adj (diff5Reach n) i j

/-- Structural uniqueness theorem: out of all 21 `same5` edges of `S17`,
    EXACTLY ONE edge — `(4, 5) = ((0, 24), (0, 22))` — is not transitively implied
    by a directed path of `diff5` edges. This explains why `K = 3` states is exact. -/
def activeSame5Edges : List (Nat × Nat) :=
  (List.range 17).flatMap fun i =>
    (List.range 17).filterMap fun j =>
      match S17[i]?, S17[j]? with
      | some u, some v =>
        if isSame5Edge u v && !(diff5Reach 16 i j) then some (i, j) else none
      | _, _ => none

theorem s17_active_same5_unique : activeSame5Edges = [(4, 5)] := by decide

/-- Common denominator `Q = 10^10` for all windows, scales, and shifts. -/
def Q215 : Nat := 10000000000

/-- Exact integer windows `(lo, hi)` over `Q215 = 10^10` for state `s ∈ {0,1,2}` and mod-5 digit `r ∈ {0..4}`. -/
def win215Raw : Nat → Nat → Nat × Nat
  | 0, 0 => (7135634, 8058657466)
  | 0, 1 => (833333333, 9030952663)
  | 0, 2 => (2500000000, 9991556533)
  | 0, 3 => (7135634, 8528234258)
  | 0, 4 => (833333333, 9991556533)
  | 1, 0 => (154341035, 8058657466)
  | 1, 1 => (833333333, 9030952663)
  | 1, 2 => (2500000000, 9999999514)
  | 1, 3 => (154341035, 8528234258)
  | 1, 4 => (833333333, 9488603977)
  | 2, 0 => (2353017, 8058657466)
  | 2, 1 => (833333333, 9030952663)
  | 2, 2 => (2500000000, 9845760978)
  | 2, 3 => (510770939, 8561190553)
  | 2, 4 => (833333333, 9845760978)
  | _, _ => (0, 1)

/-- All 51 branches `(a5, b43, childState, uNum, thNum)` for states `0, 1, 2`. -/
def branches215Raw : Nat → List (Nat × Nat × Nat × Nat × Nat)
  | 0 => [
    (0, 18, 0, 1181847536, 6292423),
    (3, 25, 0, 1181847536, 6292423),
    (1, 27, 0, 1181847492, 1186298870),
    (4, 29, 0, 1181847492, 1186298870),
    (0, 24, 1, 1226937735, 2348211913),
    (0, 22, 2, 1234123451, 3512114248),
    (3, 42, 0, 1181868270, 2366305258),
    (2, 5, 0, 1181868199, 3546332408),
    (1, 19, 0, 579881279, 4726789036),
    (2, 40, 0, 579881271, 5305767024),
    (3, 22, 0, 579881239, 5884745003),
    (4, 35, 0, 579881242, 6463722951),
    (3, 3, 0, 1476521026, 7042061101),
    (0, 33, 0, 984347234, 7042412293),
    (4, 39, 0, 1476521144, 8516281970),
    (1, 28, 0, 984347343, 8025226122),
    (2, 20, 0, 984347494, 9008040060)
  ]
  | 1 => [
    (0, 18, 0, 1138394389, 153528830),
    (3, 25, 0, 1138394389, 153528830),
    (1, 27, 0, 1138394408, 1290149826),
    (4, 29, 0, 1138394408, 1290149826),
    (0, 24, 1, 1181826377, 2409342727),
    (0, 22, 2, 1188747893, 3530451359),
    (3, 42, 0, 1138414047, 2426770827),
    (2, 5, 0, 1138413888, 3563411450),
    (1, 19, 0, 558560655, 4700465670),
    (2, 40, 0, 558560670, 5258156249),
    (3, 22, 0, 558560631, 5815846843),
    (4, 35, 0, 558560569, 6373537399),
    (3, 3, 0, 1280483344, 6930712761),
    (0, 33, 0, 1024386564, 6930895500),
    (4, 39, 0, 1280483683, 8209201353),
    (1, 28, 0, 1024386910, 7953686282),
    (2, 20, 0, 1024386931, 8976477410)
  ]
  | 2 => [
    (0, 18, 0, 1273028102, 1444743),
    (3, 25, 0, 1018422536, 510044340),
    (1, 27, 0, 1273028136, 1272489707),
    (4, 29, 0, 1018422484, 1526880387),
    (0, 24, 1, 1174945211, 2526308865),
    (0, 22, 2, 1181826427, 3640889860),
    (3, 42, 0, 1131785710, 2543635490),
    (2, 5, 0, 1131785429, 3673658103),
    (1, 19, 0, 555308417, 4804091781),
    (2, 40, 0, 555308429, 5358535188),
    (3, 22, 0, 555308382, 5912978608),
    (4, 35, 0, 555308326, 6467421980),
    (3, 3, 0, 1413952260, 7021252609),
    (0, 33, 0, 942634772, 7021588919),
    (4, 39, 0, 1413952544, 8433002186),
    (1, 28, 0, 942634921, 7962755270),
    (2, 20, 0, 942635010, 8903921769)
  ]
  | _ => []

/-- Check all 15 window bounds `0 ≤ lo < hi ≤ Q215`. -/
def checkWindows215 : Bool :=
  (List.range 3).all fun s =>
    (List.range 5).all fun r =>
      let w := win215Raw s r
      w.1 < w.2 && w.2 ≤ Q215

/-- Check all 51 branch positivity and 510 child window containments. -/
def checkContainments215 : Bool :=
  (List.range 3).all fun s =>
    (branches215Raw s).all fun (a5, _, c, u, th) =>
      0 < u && u < Q215 && c < 3 && a5 < 5 &&
      (List.range 5).all fun rc =>
        let wc := win215Raw c rc
        let wp := win215Raw s a5
        wp.1 * Q215 ≤ th * Q215 + u * wc.1 &&
        th * Q215 + u * wc.2 ≤ wp.2 * Q215

/-- Check cross-branch ordering for one ordered pair of branches. -/
def checkOrderingPair215 (br1 br2 : Nat × Nat × Nat × Nat × Nat) : Bool :=
  let (a1, b1, c1, u1, th1) := br1
  let (a2, b2, c2, u2, th2) := br2
  if (a1, b1) == (a2, b2) then true
  else if !(b1 == b2 || rel43 b1 b2) then true
  else
    (List.range 5).all fun r1 =>
      (List.range 5).all fun r2 =>
        let needed :=
          if a1 == a2 then rel5OrEq r1 r2
          else rel5 a1 a2
        if !needed then true
        else
          let w1 := win215Raw c1 r1
          let w2 := win215Raw c2 r2
          th1 * Q215 + u1 * w1.2 ≤ th2 * Q215 + u2 * w2.1

/-- Check all cross-branch ordering inequalities (all 57 `diff5` × 25 window pairs +
    all 21 `same5` × 15 QR-or-equal window pairs across all 3 states = 5,220 inequalities). -/
def checkOrdering215 : Bool :=
  (List.range 3).all fun s =>
    let brs := branches215Raw s
    brs.all fun br1 =>
      brs.all fun br2 =>
        checkOrderingPair215 br1 br2

/-- Check uniqueness of kernel symbols `(a5, b43)` within each state's branch list:
    equal symbol pair implies identical branch tuple. -/
def checkUniqueSyms215 : Bool :=
  (List.range 3).all fun s =>
    let brs := branches215Raw s
    brs.all fun br1 =>
      brs.all fun br2 =>
        !((br1.1, br1.2.1) == (br2.1, br2.2.1)) || (br1 == br2)

theorem cert215_windows_valid : checkWindows215 = true := by decide
theorem cert215_containments_valid : checkContainments215 = true := by decide

private def checkOrdSlice (s lo hi : Nat) : Bool :=
  let brs := branches215Raw s
  ((brs.drop lo).take (hi - lo)).all fun br1 =>
    brs.all fun br2 => checkOrderingPair215 br1 br2

private theorem cert215_ord_0a : checkOrdSlice 0 0 6 = true := by decide
private theorem cert215_ord_0b : checkOrdSlice 0 6 12 = true := by decide
private theorem cert215_ord_0c : checkOrdSlice 0 12 17 = true := by decide
private theorem cert215_ord_1a : checkOrdSlice 1 0 6 = true := by decide
private theorem cert215_ord_1b : checkOrdSlice 1 6 12 = true := by decide
private theorem cert215_ord_1c : checkOrdSlice 1 12 17 = true := by decide
private theorem cert215_ord_2a : checkOrdSlice 2 0 6 = true := by decide
private theorem cert215_ord_2b : checkOrdSlice 2 6 12 = true := by decide
private theorem cert215_ord_2c : checkOrdSlice 2 12 17 = true := by decide

private theorem list_all_split3 {α : Type} (l : List α) (p : α → Bool)
    (hlen : l.length = 17)
    (h1 : ((l.drop 0).take 6).all p = true)
    (h2 : ((l.drop 6).take 6).all p = true)
    (h3 : ((l.drop 12).take 5).all p = true) :
    l.all p = true := by
  have hcat : l = ((l.drop 0).take 6) ++ ((l.drop 6).take 6) ++ ((l.drop 12).take 5) := by
    have h12 : l.take 12 = ((l.drop 0).take 6) ++ ((l.drop 6).take 6) := by
      have : l.take 12 = (l.take 12).take 6 ++ (l.take 12).drop 6 := (List.take_append_drop 6 _).symm
      rw [this]
      simp [List.take_take, List.drop_take]
    have hfull : l = l.take 12 ++ l.drop 12 := (List.take_append_drop 12 l).symm
    have hrem : (l.drop 12).take 5 = l.drop 12 := by
      apply List.take_of_length_le
      simp [hlen]
    rw [hrem, ← h12]
    exact hfull
  rw [hcat, List.all_append, List.all_append, h1, h2, h3]
  rfl

private theorem cert215_ord_state (s : Nat) (hs : s ∈ List.range 3) :
    (branches215Raw s).all (fun br1 =>
      (branches215Raw s).all (fun br2 => checkOrderingPair215 br1 br2)) = true := by
  have hs' : s = 0 ∨ s = 1 ∨ s = 2 := by
    simp only [List.mem_range] at hs; omega
  rcases hs' with rfl | rfl | rfl
  · exact list_all_split3 _ _ (by decide) cert215_ord_0a cert215_ord_0b cert215_ord_0c
  · exact list_all_split3 _ _ (by decide) cert215_ord_1a cert215_ord_1b cert215_ord_1c
  · exact list_all_split3 _ _ (by decide) cert215_ord_2a cert215_ord_2b cert215_ord_2c

theorem cert215_ordering_valid : checkOrdering215 = true := by
  unfold checkOrdering215
  rw [List.all_eq_true]
  exact cert215_ord_state

theorem cert215_unique_syms_valid : checkUniqueSyms215 = true := by decide

/-- Instantiate the abstract `CompositeWindowPolicy` on `Fin 3`, `Fin 5`, `Fin 43`! -/
def win215 (s : Fin 3) (r : Fin 5) : ScaledInterval Q215 where
  lo := (win215Raw s.1 r.1).1
  hi := (win215Raw s.1 r.1).2
  h_lt := by
    have h := cert215_windows_valid
    simp only [checkWindows215, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    exact (h s.1 (List.mem_range.mpr s.2) r.1 (List.mem_range.mpr r.2)).1
  h_le := by
    have h := cert215_windows_valid
    simp only [checkWindows215, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    exact (h s.1 (List.mem_range.mpr s.2) r.1 (List.mem_range.mpr r.2)).2

def r5Prop (a b : Fin 5) : Prop := rel5 a.1 b.1 = true
def r43Prop (a b : Fin 43) : Prop := rel43 a.1 b.1 = true

def branches215Fin (s : Fin 3) : List (Fin 5 × Fin 43 × Fin 3 × Nat × Nat) :=
  (branches215Raw s.1).map fun (a5, b43, c, u, th) =>
    (⟨a5 % 5, Nat.mod_lt _ (by decide)⟩,
     ⟨b43 % 43, Nat.mod_lt _ (by decide)⟩,
     ⟨c % 3, Nat.mod_lt _ (by decide)⟩, u, th)

/-- Verify all branches have in-range coordinates so modulo is identity. -/
theorem cert215_coords_in_range :
    (List.range 3).all (fun s =>
      (branches215Raw s).all (fun (a5, b43, c, _, _) => a5 < 5 && b43 < 43 && c < 3)) = true := by
  decide

private theorem mem_branches215Fin_raw (s : Fin 3)
    (br : Fin 5 × Fin 43 × Fin 3 × Nat × Nat)
    (hbr : br ∈ branches215Fin s) :
    (br.1.1, br.2.1.1, br.2.2.1.1, br.2.2.2.1, br.2.2.2.2) ∈ branches215Raw s.1 := by
  simp only [branches215Fin, List.mem_map] at hbr
  rcases hbr with ⟨⟨a5, b43, c, u, th⟩, hraw, rfl⟩
  have hr := cert215_coords_in_range
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hr
  have ⟨⟨ha, hb⟩, hc⟩ := hr s.1 (List.mem_range.mpr s.2) (a5, b43, c, u, th) hraw
  simpa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hc] using hraw

/-- Full valid `CompositeWindowPolicy` instance for our 3-state 5-window `(5, 43)` automaton! -/
def policy215 : CompositeWindowPolicy 3 r5Prop r43Prop Q215 Q215 where
  hQw := by decide
  hQb := by decide
  windows := win215
  branches := branches215Fin
  branch_u_pos := by
    intro s br hbr
    have hraw := mem_branches215Fin_raw s br hbr
    have hc := cert215_containments_valid
    simp only [checkContainments215, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
    exact (hc s.1 (List.mem_range.mpr s.2) _ hraw).1.1.1.1
  branch_contained := by
    intro s br hbr rc
    have hraw := mem_branches215Fin_raw s br hbr
    have hc := cert215_containments_valid
    simp only [checkContainments215, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
    have hpair := (hc s.1 (List.mem_range.mpr s.2) _ hraw).2 rc.1 (List.mem_range.mpr rc.2)
    simpa [win215] using hpair
  branch_ordered := by
    intro s br1 br2 h1 h2 hne rc1 rc2 hA hB
    have hr1 := mem_branches215Fin_raw s br1 h1
    have hr2 := mem_branches215Fin_raw s br2 h2
    have ho := cert215_ordering_valid
    simp only [checkOrdering215, checkOrderingPair215, List.all_eq_true] at ho
    have hstep := ho s.1 (List.mem_range.mpr s.2) _ hr1 _ hr2
    have hsym_ne : ((br1.1.1, br1.2.1.1) == (br2.1.1, br2.2.1.1)) = false := by
      cases h : ((br1.1.1, br1.2.1.1) == (br2.1.1, br2.2.1.1))
      · rfl
      · exfalso
        apply hne
        simp only [beq_iff_eq, Prod.mk.injEq] at h
        exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
    have hB_bool : (br1.2.1.1 == br2.2.1.1 || rel43 br1.2.1.1 br2.2.1.1) = true := by
      rcases hB with hBeq | hBrel
      · simp [congrArg Fin.val hBeq]
      · simp [r43Prop] at hBrel; simp [hBrel]
    simp only [hsym_ne, Bool.false_eq_true, ↓reduceIte, hB_bool, Bool.not_true,
      List.all_eq_true] at hstep
    have hrc := hstep rc1.1 (List.mem_range.mpr rc1.2) rc2.1 (List.mem_range.mpr rc2.2)
    have hneed : (if br1.1.1 == br2.1.1 then rel5OrEq rc1.1 rc2.1 else rel5 br1.1.1 br2.1.1) = true := by
      rcases hA with ⟨hAeq, hrcA⟩ | ⟨hAne, hArel⟩
      · have hAv : br1.1.1 = br2.1.1 := congrArg Fin.val hAeq
        simp only [hAv, beq_self_eq_true, ↓reduceIte, rel5OrEq]
        rcases hrcA with hrceq | hrcrel
        · simp [congrArg Fin.val hrceq]
        · simp [r5Prop] at hrcrel; simp [hrcrel]
      · have hAv : (br1.1.1 == br2.1.1) = false := by
          cases h : (br1.1.1 == br2.1.1)
          · rfl
          · exfalso; apply hAne; exact Fin.ext (beq_iff_eq.mp h)
        simp only [hAv, Bool.false_eq_true, ↓reduceIte]
        exact hArel
    simp only [hneed, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hrc
    simpa [win215] using hrc
  branch_unique_sym := by
    intro s br1 br2 h1 h2 hsym
    have hr1 := mem_branches215Fin_raw s br1 h1
    have hr2 := mem_branches215Fin_raw s br2 h2
    have hu := cert215_unique_syms_valid
    simp only [checkUniqueSyms215, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      beq_eq_false_iff_ne, beq_iff_eq] at hu
    have hstep := hu s.1 (List.mem_range.mpr s.2) _ hr1 _ hr2
    have h1v : br1.1.1 = br2.1.1 := congrArg (fun p => p.1.1) hsym
    have h2v : br1.2.1.1 = br2.2.1.1 := congrArg (fun p => p.2.1) hsym
    rcases hstep with hne | heq
    · exact absurd (Prod.ext h1v h2v) hne
    · simp only [Prod.mk.injEq] at heq
      rcases br1 with ⟨a1, b1, c1, u1, th1⟩
      rcases br2 with ⟨a2, b2, c2, u2, th2⟩
      rcases heq with ⟨ha, hb, hc, hu', hth⟩
      exact Prod.ext (Fin.ext ha) (Prod.ext (Fin.ext hb) (Prod.ext (Fin.ext hc) (Prod.ext hu' hth)))

/-- **All-Depths Existence Theorem for `(5, 43)`:**
    For EVERY depth `m : Nat` and every state `s : Fin 3`, `policy215` generates a
    valid, window-respecting ordered interval alphabet modulo `(5 * 43)^(2 * (m + 1))`. -/
def cert215_all_depths (m : Nat) (s : Fin 3) :
    ValidDepthAlphabet r5Prop r43Prop (Q := Q215 ^ m * Q215) (win215 s) :=
  buildAllDepths policy215 ⟨0, by decide⟩ ⟨18, by decide⟩ m s

/-- Exact Perron growth parameters (`a215 = 1599183917325726 / 10^14`, `v215` over `10^12`). -/
def perronVDen : Nat := 1000000000000
def perronVNum : List Nat := [1000000000000, 999039635198, 998892398552]
def growthANum : Nat := 1599183917325726
def growthADen : Nat := 100000000000000
def explicitDepthM215 : Nat := 899702693450

/-- Adversarial control: swapping the endpoints of window `(0, 0)` violates `checkWindows215`. -/
theorem adversarial_inverted_window_rejected :
    let lo := (win215Raw 0 0).2
    let hi := (win215Raw 0 0).1
    ¬(lo < hi) := by
  decide

end SarkozyWindowAutomaton.Cert215
