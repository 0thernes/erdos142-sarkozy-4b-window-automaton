/- SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648).

Abstract Composite Residue-Window Automaton Theorem and Binary Return Crossing
for Furstenberg-Sarkozy lower bounds (zero Mathlib, zero sorry, zero native_decide).
-/

set_option autoImplicit false
set_option warningAsError true

namespace SarkozyWindowAutomaton

/-- An integer-scaled interval `[lo, hi]` with common positive denominator `Q`
    (representing `[lo / Q, hi / Q] ⊆ [0, 1]`). -/
structure ScaledInterval (Q : Nat) where
  lo : Nat
  hi : Nat
  h_lt : lo < hi
  h_le : hi ≤ Q
  deriving DecidableEq, Repr

/-- Exact precedence `[lo1 / Q1, hi1 / Q1] ≤ [lo2 / Q2, hi2 / Q2]`
    expressed purely in `Nat` arithmetic: `hi1 * Q2 ≤ lo2 * Q1`. -/
def intervalPrecedes {Q1 Q2 : Nat} (I1 : ScaledInterval Q1) (I2 : ScaledInterval Q2) : Prop :=
  I1.hi * Q2 ≤ I2.lo * Q1

/-- Exact containment `[lo1 / Q1, hi1 / Q1] ⊆ [lo2 / Q2, hi2 / Q2]`. -/
def intervalSub {Q1 Q2 : Nat} (I1 : ScaledInterval Q1) (I2 : ScaledInterval Q2) : Prop :=
  I2.lo * Q1 ≤ I1.lo * Q2 ∧ I1.hi * Q2 ≤ I2.hi * Q1

/-- Affine placement `th / Qb + (u / Qb) * [lo / Qc, hi / Qc]`
    has denominator `Qb * Qc` and endpoints `[th * Qc + u * lo, th * Qc + u * hi]`. -/
def placeInterval {Qb Qc : Nat} (u th : Nat) (hu : 0 < u) (I : ScaledInterval Qc)
    (h_top : th * Qc + u * I.hi ≤ Qb * Qc) : ScaledInterval (Qb * Qc) where
  lo := th * Qc + u * I.lo
  hi := th * Qc + u * I.hi
  h_lt := Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left I.h_lt hu) _
  h_le := h_top

/-- Affine placement preserves interval precedence when using the same branch `(u, th)`. -/
theorem placeInterval_monotone {Qb Qc : Nat} (u th : Nat) (hu : 0 < u)
    (I1 I2 : ScaledInterval Qc)
    (ht1 : th * Qc + u * I1.hi ≤ Qb * Qc)
    (ht2 : th * Qc + u * I2.hi ≤ Qb * Qc)
    (h12 : I1.hi ≤ I2.lo) :
    intervalPrecedes (placeInterval u th hu I1 ht1) (placeInterval u th hu I2 ht2) := by
  simp only [intervalPrecedes, placeInterval]
  have hmul : u * I1.hi ≤ u * I2.lo := Nat.mul_le_mul_left u h12
  have hadd : th * Qc + u * I1.hi ≤ th * Qc + u * I2.lo := Nat.add_le_add_left hmul _
  exact Nat.mul_le_mul_right (Qb * Qc) hadd

/-- Cross-branch precedence from window bounds: if `I1 ⊆ W1` and `I2 ⊆ W2`,
    and the placed windows satisfy `th1 * Qw + u1 * W1.hi ≤ th2 * Qw + u2 * W2.lo`,
    then the placed child intervals satisfy `place(u1,th1,I1) ≤ place(u2,th2,I2)`. -/
theorem placeInterval_cross_precedes {Qb Qc Qw : Nat} (hQw : 0 < Qw)
    (u1 th1 u2 th2 : Nat) (hu1 : 0 < u1) (hu2 : 0 < u2)
    (I1 I2 : ScaledInterval Qc) (W1 W2 : ScaledInterval Qw)
    (ht1 : th1 * Qc + u1 * I1.hi ≤ Qb * Qc)
    (ht2 : th2 * Qc + u2 * I2.hi ≤ Qb * Qc)
    (hsub1 : intervalSub I1 W1)
    (hsub2 : intervalSub I2 W2)
    (hwin : th1 * Qw + u1 * W1.hi ≤ th2 * Qw + u2 * W2.lo) :
    intervalPrecedes (placeInterval u1 th1 hu1 I1 ht1) (placeInterval u2 th2 hu2 I2 ht2) := by
  simp only [intervalPrecedes, placeInterval]
  have h1 : I1.hi * Qw ≤ W1.hi * Qc := hsub1.2
  have h2 : W2.lo * Qc ≤ I2.lo * Qw := hsub2.1
  have hmul : (th1 * Qc + u1 * I1.hi) * Qw ≤ (th2 * Qc + u2 * I2.lo) * Qw := by
    calc (th1 * Qc + u1 * I1.hi) * Qw
        = th1 * Qw * Qc + u1 * (I1.hi * Qw) := by grind
      _ ≤ th1 * Qw * Qc + u1 * (W1.hi * Qc) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left u1 h1) _
      _ = (th1 * Qw + u1 * W1.hi) * Qc := by grind
      _ ≤ (th2 * Qw + u2 * W2.lo) * Qc := Nat.mul_le_mul_right Qc hwin
      _ = th2 * Qw * Qc + u2 * (W2.lo * Qc) := by grind
      _ ≤ th2 * Qw * Qc + u2 * (I2.lo * Qw) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left u2 h2) _
      _ = (th2 * Qc + u2 * I2.lo) * Qw := by grind
  have hcancel : th1 * Qc + u1 * I1.hi ≤ th2 * Qc + u2 * I2.lo :=
    Nat.le_of_mul_le_mul_right hmul hQw
  exact Nat.mul_le_mul_right (Qb * Qc) hcancel

/-- Cross-branch containment from window containment: if `I ⊆ Wc` and the placed
    child window `th + u * Wc` lies inside parent window `Wp`, then `place(u,th,I) ⊆ Wp`. -/
theorem placeInterval_sub_window {Qb Qc Qw : Nat} (hQw : 0 < Qw)
    (u th : Nat) (hu : 0 < u)
    (I : ScaledInterval Qc) (Wc Wp : ScaledInterval Qw)
    (ht : th * Qc + u * I.hi ≤ Qb * Qc)
    (hsub : intervalSub I Wc)
    (hlo : Wp.lo * Qb ≤ th * Qw + u * Wc.lo)
    (hhi : th * Qw + u * Wc.hi ≤ Wp.hi * Qb) :
    intervalSub (placeInterval u th hu I ht) Wp := by
  constructor
  · simp only [placeInterval]
    have hmul : Wp.lo * (Qb * Qc) * Qw ≤ (th * Qc + u * I.lo) * Qw * Qw := by
      calc Wp.lo * (Qb * Qc) * Qw
          = (Wp.lo * Qb) * Qc * Qw := by grind
        _ ≤ (th * Qw + u * Wc.lo) * Qc * Qw :=
            Nat.mul_le_mul_right Qw (Nat.mul_le_mul_right Qc hlo)
        _ = (th * Qw * Qc + u * (Wc.lo * Qc)) * Qw := by grind
        _ ≤ (th * Qw * Qc + u * (I.lo * Qw)) * Qw :=
            Nat.mul_le_mul_right Qw (Nat.add_le_add_left (Nat.mul_le_mul_left u hsub.1) _)
        _ = (th * Qc + u * I.lo) * Qw * Qw := by grind
    exact Nat.le_of_mul_le_mul_right hmul hQw
  · simp only [placeInterval]
    have hmul : (th * Qc + u * I.hi) * Qw * Qw ≤ Wp.hi * (Qb * Qc) * Qw := by
      calc (th * Qc + u * I.hi) * Qw * Qw
          = (th * Qw * Qc + u * (I.hi * Qw)) * Qw := by grind
        _ ≤ (th * Qw * Qc + u * (Wc.hi * Qc)) * Qw :=
            Nat.mul_le_mul_right Qw (Nat.add_le_add_left (Nat.mul_le_mul_left u hsub.2) _)
        _ = (th * Qw + u * Wc.hi) * Qc * Qw := by grind
        _ ≤ (Wp.hi * Qb) * Qc * Qw :=
            Nat.mul_le_mul_right Qw (Nat.mul_le_mul_right Qc hhi)
        _ = Wp.hi * (Qb * Qc) * Qw := by grind
    exact Nat.le_of_mul_le_mul_right hmul hQw

/-- Helper: top bound `th * Qc + u * I.hi ≤ Qb * Qc` follows immediately from containment inside `Wp` (`Wp.hi ≤ Qw`). -/
theorem place_top_bound {Qb Qc Qw : Nat} (hQw : 0 < Qw)
    (u th : Nat) (I : ScaledInterval Qc) (Wc Wp : ScaledInterval Qw)
    (hsub : intervalSub I Wc)
    (hhi : th * Qw + u * Wc.hi ≤ Wp.hi * Qb) :
    th * Qc + u * I.hi ≤ Qb * Qc := by
  have hmul : (th * Qc + u * I.hi) * Qw ≤ (Qb * Qc) * Qw := by
    calc (th * Qc + u * I.hi) * Qw
        = th * Qw * Qc + u * (I.hi * Qw) := by grind
      _ ≤ th * Qw * Qc + u * (Wc.hi * Qc) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left u hsub.2) _
      _ = (th * Qw + u * Wc.hi) * Qc := by grind
      _ ≤ (Wp.hi * Qb) * Qc := Nat.mul_le_mul_right Qc hhi
      _ ≤ (Qw * Qb) * Qc := Nat.mul_le_mul_right Qc (Nat.mul_le_mul_right Qb Wp.h_le)
      _ = (Qb * Qc) * Qw := by grind
  exact Nat.le_of_mul_le_mul_right hmul hQw

/-- Abstract two-coordinate composite low-code relation on word lists:
    `relWord r w1 w2` holds iff `w1 = w2` or at the first differing coordinate `r a b` holds. -/
def relWord {A : Type} [DecidableEq A] (r : A → A → Prop) : List A → List A → Prop
  | [], [] => True
  | a :: xs, b :: ys => if a = b then relWord r xs ys else r a b
  | _, _ => False

/-- Strict lexicographic first-difference relation on composite pairs `(w1, w2)`. -/
def compositeEdge {A B : Type} [DecidableEq A] [DecidableEq B]
    (rA : A → A → Prop) (rB : B → B → Prop)
    (x y : List A × List B) : Prop :=
  x ≠ y ∧ relWord rA x.1 y.1 ∧ relWord rB x.2 y.2

/-- An entry of a window-respecting composite low-code alphabet: stores the leading
    first-coordinate digit `headA : A` explicitly alongside `tailA : List A`, `wordB : List B`,
    and scaled interval `iv : ScaledInterval Q`. -/
structure AlphabetEntry (A B : Type) (Q : Nat) where
  headA : A
  tailA : List A
  wordB : List B
  iv : ScaledInterval Q

def AlphabetEntry.wordA {A B : Type} {Q : Nat} (e : AlphabetEntry A B Q) : List A :=
  e.headA :: e.tailA

/-- A valid finite depth-`m` window-respecting ordered interval alphabet for a state `s`:
    every entry satisfies `iv ⊆ W headA`, and `compositeEdge` implies `intervalPrecedes`. -/
structure ValidDepthAlphabet {A B : Type} [DecidableEq A] [DecidableEq B]
    (rA : A → A → Prop) (rB : B → B → Prop)
    {Qw Q : Nat} (W : A → ScaledInterval Qw) where
  entries : List (AlphabetEntry A B Q)
  contained : ∀ e ∈ entries, intervalSub e.iv (W e.headA)
  ordered : ∀ e1 ∈ entries, ∀ e2 ∈ entries,
    compositeEdge rA rB (e1.wordA, e1.wordB) (e2.wordA, e2.wordB) →
    intervalPrecedes e1.iv e2.iv

/-- Base case (`m = 1`): ANY singleton word `([a0], [b0])` carrying window `W a0`
    is trivially a valid depth-1 window-respecting ordered interval alphabet. -/
def singletonAlphabet {A B : Type} [DecidableEq A] [DecidableEq B]
    (rA : A → A → Prop) (rB : B → B → Prop)
    {Qw : Nat} (W : A → ScaledInterval Qw) (a0 : A) (b0 : B) :
    ValidDepthAlphabet rA rB (Q := Qw) W where
  entries := [⟨a0, [], [b0], W a0⟩]
  contained := by
    intro e he
    simp at he
    subst he
    exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  ordered := by
    intro e1 h1 e2 h2 hedge
    simp at h1 h2
    subst h1; subst h2
    exact False.elim (hedge.1 rfl)

/-- A finite-state composite residue-window policy over `K` states and a finite
    list of first-block kernel symbols `(a_i, b_i)`. -/
structure CompositeWindowPolicy (K : Nat) {A B : Type} [DecidableEq A] [DecidableEq B]
    (rA : A → A → Prop) (rB : B → B → Prop) (Qw Qb : Nat) where
  hQw : 0 < Qw
  hQb : 0 < Qb
  windows : Fin K → A → ScaledInterval Qw
  /-- Branches for state `s`: `(a, b, child, u, th)`. -/
  branches : Fin K → List (A × B × Fin K × Nat × Nat)
  branch_u_pos : ∀ s br, br ∈ branches s → 0 < br.2.2.2.1
  branch_contained : ∀ s br, br ∈ branches s → ∀ rc : A,
    (windows s br.1).lo * Qb ≤ br.2.2.2.2 * Qw + br.2.2.2.1 * (windows br.2.2.1 rc).lo ∧
    br.2.2.2.2 * Qw + br.2.2.2.1 * (windows br.2.2.1 rc).hi ≤ (windows s br.1).hi * Qb
  branch_ordered : ∀ s br1 br2, br1 ∈ branches s → br2 ∈ branches s →
    (br1.1, br1.2.1) ≠ (br2.1, br2.2.1) →
    ∀ rc1 rc2 : A,
    ((br1.1 = br2.1 ∧ (rc1 = rc2 ∨ rA rc1 rc2)) ∨ (br1.1 ≠ br2.1 ∧ rA br1.1 br2.1)) →
    (br1.2.1 = br2.2.1 ∨ rB br1.2.1 br2.2.1) →
    br1.2.2.2.2 * Qw + br1.2.2.2.1 * (windows br1.2.2.1 rc1).hi ≤
    br2.2.2.2.2 * Qw + br2.2.2.2.1 * (windows br2.2.2.1 rc2).lo
  branch_unique_sym : ∀ s br1 br2, br1 ∈ branches s → br2 ∈ branches s →
    (br1.1, br1.2.1) = (br2.1, br2.2.1) → br1 = br2

/-- **Main Inductive Transition Theorem (Odd Composite Residue-Window Automaton):**
    If every state `c : Fin K` carries a valid depth-`m` window-respecting ordered
    interval alphabet with denominator `Qc`, then one transition step of a valid
    `CompositeWindowPolicy` produces a valid depth-`(m+1)` window-respecting ordered
    interval alphabet at every state `s : Fin K` with denominator `Qb * Qc`. -/
def transitionStep {K : Nat} {A B : Type} [DecidableEq A] [DecidableEq B]
    {rA : A → A → Prop} {rB : B → B → Prop} {Qw Qb Qc : Nat}
    (P : CompositeWindowPolicy K rA rB Qw Qb)
    (child : ∀ c : Fin K, ValidDepthAlphabet rA rB (Q := Qc) (P.windows c))
    (s : Fin K) :
    ValidDepthAlphabet rA rB (Q := Qb * Qc) (P.windows s) :=
  let liftOne (br : A × B × Fin K × Nat × Nat) (hbr : br ∈ P.branches s)
      (e : AlphabetEntry A B Qc) (he : e ∈ (child br.2.2.1).entries) :
      AlphabetEntry A B (Qb * Qc) :=
    let hu := P.branch_u_pos s br hbr
    let hsub := (child br.2.2.1).contained e he
    let hhi := (P.branch_contained s br hbr e.headA).2
    let htop := place_top_bound P.hQw br.2.2.2.1 br.2.2.2.2 e.iv (P.windows br.2.2.1 e.headA) (P.windows s br.1) hsub hhi
    ⟨br.1, e.wordA, br.2.1 :: e.wordB, placeInterval br.2.2.2.1 br.2.2.2.2 hu e.iv htop⟩
  let allEntries :=
    (P.branches s).attach.flatMap fun ⟨br, hbr⟩ =>
      (child br.2.2.1).entries.attach.map fun ⟨e, he⟩ => liftOne br hbr e he
  { entries := allEntries
    contained := by
      intro x hx
      simp only [allEntries, List.mem_flatMap, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hx
      obtain ⟨br, hbr, e, he, rfl⟩ := hx
      simp only [liftOne]
      have hsub := (child br.2.2.1).contained e he
      have hbc := P.branch_contained s br hbr e.headA
      exact placeInterval_sub_window P.hQw br.2.2.2.1 br.2.2.2.2
        (P.branch_u_pos s br hbr) e.iv (P.windows br.2.2.1 e.headA) (P.windows s br.1)
        _ hsub hbc.1 hbc.2
    ordered := by
      intro x1 hx1 x2 hx2 hedge
      simp only [allEntries, List.mem_flatMap, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hx1 hx2
      obtain ⟨br1, hbr1, e1, he1, rfl⟩ := hx1
      obtain ⟨br2, hbr2, e2, he2, rfl⟩ := hx2
      simp only [liftOne, AlphabetEntry.wordA] at hedge ⊢
      by_cases hsym : (br1.1, br1.2.1) = (br2.1, br2.2.1)
      · have hbreq : br1 = br2 := P.branch_unique_sym s br1 br2 hbr1 hbr2 hsym
        subst hbreq
        have hce : compositeEdge rA rB (e1.wordA, e1.wordB) (e2.wordA, e2.wordB) := by
          obtain ⟨hne, hA, hB⟩ := hedge
          refine ⟨?_, ?_, ?_⟩
          · intro heq
            apply hne
            have h1' : e1.wordA = e2.wordA := congrArg Prod.fst heq
            have h2' : e1.wordB = e2.wordB := congrArg Prod.snd heq
            exact Prod.ext (congrArg (br1.1 :: ·) h1') (congrArg (br1.2.1 :: ·) h2')
          · simpa [relWord, AlphabetEntry.wordA] using hA
          · simpa [relWord] using hB
        have hprec := (child br1.2.2.1).ordered e1 he1 e2 he2 hce
        simp only [intervalPrecedes] at hprec
        have hQcPos : 0 < Qc := Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.zero_le _) e1.iv.h_lt) e1.iv.h_le
        have hle_ep : e1.iv.hi ≤ e2.iv.lo := Nat.le_of_mul_le_mul_right hprec hQcPos
        exact placeInterval_monotone br1.2.2.2.1 br1.2.2.2.2
          (P.branch_u_pos s br1 hbr1) e1.iv e2.iv _ _ hle_ep
      · obtain ⟨_, hA, hB⟩ := hedge
        have hA_cond :
            (br1.1 = br2.1 ∧ (e1.headA = e2.headA ∨ rA e1.headA e2.headA)) ∨
            (br1.1 ≠ br2.1 ∧ rA br1.1 br2.1) := by
          simp only [relWord] at hA
          by_cases ha : br1.1 = br2.1
          · simp only [ha, ↓reduceIte] at hA
            left
            refine ⟨ha, ?_⟩
            by_cases hrc : e1.headA = e2.headA
            · exact Or.inl hrc
            · simp only [hrc, ↓reduceIte] at hA; exact Or.inr hA
          · simp only [ha, ↓reduceIte] at hA
            exact Or.inr ⟨ha, hA⟩
        have hB_cond : br1.2.1 = br2.2.1 ∨ rB br1.2.1 br2.2.1 := by
          simp only [relWord] at hB
          by_cases hb : br1.2.1 = br2.2.1
          · exact Or.inl hb
          · simp only [hb, ↓reduceIte] at hB; exact Or.inr hB
        have hwin := P.branch_ordered s br1 br2 hbr1 hbr2 hsym e1.headA e2.headA hA_cond hB_cond
        have hsub1 := (child br1.2.2.1).contained e1 he1
        have hsub2 := (child br2.2.2.1).contained e2 he2
        exact placeInterval_cross_precedes P.hQw
          br1.2.2.2.1 br1.2.2.2.2 br2.2.2.2.1 br2.2.2.2.2
          (P.branch_u_pos s br1 hbr1) (P.branch_u_pos s br2 hbr2)
          e1.iv e2.iv (P.windows br1.2.2.1 e1.headA) (P.windows br2.2.2.1 e2.headA)
          _ _ hsub1 hsub2 hwin }

/-- Inductive all-depths construction: starting from singleton depth-1 alphabets,
    a valid `CompositeWindowPolicy` generates a valid depth-`(m+1)` ordered interval
    alphabet at EVERY `m : Nat` and EVERY state `s : Fin K`. -/
def buildAllDepths {K : Nat} {A B : Type} [DecidableEq A] [DecidableEq B]
    {rA : A → A → Prop} {rB : B → B → Prop} {Qw Qb : Nat}
    (P : CompositeWindowPolicy K rA rB Qw Qb) (a0 : A) (b0 : B) :
    (m : Nat) → ∀ s : Fin K, ValidDepthAlphabet rA rB (Q := Qb ^ m * Qw) (P.windows s)
  | 0, s => by
      have hq : Qw = Qb ^ 0 * Qw := by simp
      exact hq ▸ singletonAlphabet rA rB (P.windows s) a0 b0
  | m + 1, s => by
      have step := transitionStep P (buildAllDepths P a0 b0 m) s
      have hq : Qb * (Qb ^ m * Qw) = Qb ^ (m + 1) * Qw := by rw [Nat.pow_succ]; grind
      exact hq ▸ step

/-- **Exact Integer Perron Moment-Growth Induction Theorem.** -/
def finSum {K : Nat} (f : Fin K → Nat) : Nat :=
  (List.finRange K).foldl (fun acc j => acc + f j) 0

theorem finSum_mono {K : Nat} (f g : Fin K → Nat) (h : ∀ j, f j ≤ g j) :
    finSum f ≤ finSum g := by
  simp only [finSum]
  have aux : ∀ (l : List (Fin K)) (a b : Nat), a ≤ b →
      l.foldl (fun acc j => acc + f j) a ≤ l.foldl (fun acc j => acc + g j) b := by
    intro l
    induction l with
    | nil => intro a b hab; exact hab
    | cons x xs ih =>
      intro a b hab
      exact ih (a + f x) (b + g x) (Nat.add_le_add hab (h x))
  exact aux (List.finRange K) 0 0 (Nat.le_refl 0)

theorem finSum_mul_left {K : Nat} (c : Nat) (f : Fin K → Nat) :
    finSum (fun j => c * f j) = c * finSum f := by
  simp only [finSum]
  have aux : ∀ (l : List (Fin K)) (a : Nat),
      l.foldl (fun acc j => acc + c * f j) (c * a) =
      c * l.foldl (fun acc j => acc + f j) a := by
    intro l
    induction l with
    | nil => intro a; rfl
    | cons x xs ih =>
      intro a
      simp only [List.foldl_cons]
      rw [← Nat.mul_add, ih]
  simpa [Nat.mul_zero] using aux (List.finRange K) 0

def matPowVec {K : Nat} (M : Fin K → Fin K → Nat) (z0 : Fin K → Nat) : Nat → Fin K → Nat
  | 0, s => z0 s
  | m + 1, s => finSum (fun j => M s j * matPowVec M z0 m j)

theorem perron_growth_induction {K : Nat} (M : Fin K → Fin K → Nat)
    (v z0 : Fin K → Nat) (a c : Nat)
    (hrow : ∀ s : Fin K, a * v s ≤ finSum (fun j => M s j * v j))
    (hbase : ∀ s : Fin K, c * v s ≤ z0 s) :
    ∀ (m : Nat) (s : Fin K), c * a ^ m * v s ≤ matPowVec M z0 m s := by
  intro m
  induction m with
  | zero =>
    intro s
    simpa [matPowVec, Nat.pow_zero, Nat.mul_one] using hbase s
  | succ m ih =>
    intro s
    simp only [matPowVec]
    have hstep1 : finSum (fun j => M s j * (c * a ^ m * v j)) ≤
                  finSum (fun j => M s j * matPowVec M z0 m j) :=
      finSum_mono _ _ (fun j => Nat.mul_le_mul_left (M s j) (ih j))
    have hpull : finSum (fun j => M s j * (c * a ^ m * v j)) =
                 (c * a ^ m) * finSum (fun j => M s j * v j) := by
      have heq : (fun j => M s j * (c * a ^ m * v j)) =
                 (fun j => (c * a ^ m) * (M s j * v j)) := by
        funext j; grind
      rw [heq, finSum_mul_left]
    have hrow_mul : (c * a ^ m) * (a * v s) ≤ (c * a ^ m) * finSum (fun j => M s j * v j) :=
      Nat.mul_le_mul_left (c * a ^ m) (hrow s)
    have hlhs : c * a ^ (m + 1) * v s = (c * a ^ m) * (a * v s) := by
      rw [Nat.pow_succ]; grind
    rw [hlhs]
    exact Nat.le_trans hrow_mul (by rw [← hpull]; exact hstep1)

/-- **Exponential Beats Polynomial & Finite Depth Threshold Theorem.** -/
theorem exp_beats_poly_nat (u v C d : Nat) (hu : 0 < u) (huv : u < v) :
    ∃ K : Nat, C * (K + 1) ^ d * u ^ K ≤ v ^ K := by
  have hbernoulli : ∀ k : Nat, u ^ k + k * u ^ (k - 1) ≤ (u + 1) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      cases k with
      | zero => simp
      | succ k =>
        have h1 : (u + 1) ^ (k + 2) = (u + 1) ^ (k + 1) * (u + 1) := Nat.pow_succ _ _
        rw [h1]
        have h2 := Nat.mul_le_mul_right (u + 1) ih
        have hpow_k1 : u ^ (k + 1) = u ^ k * u := Nat.pow_succ u k
        have hpow_k2 : u ^ (k + 2) = u ^ (k + 1) * u := Nat.pow_succ u (k + 1)
        have hstep : u ^ (k + 2) + (k + 2) * u ^ (k + 1) ≤
            (u ^ (k + 1) + (k + 1) * u ^ k) * (u + 1) := by
          have heq : (u ^ (k + 1) + (k + 1) * u ^ k) * (u + 1) =
              u ^ (k + 2) + (k + 2) * u ^ (k + 1) + (k + 1) * u ^ k := by
            rw [hpow_k2, hpow_k1]; grind
          omega
        exact Nat.le_trans hstep h2
  have hdouble : 2 * u ^ u ≤ v ^ u := by
    have hb := hbernoulli u
    have heq : u * u ^ (u - 1) = u ^ u := by
      cases u with
      | zero => omega
      | succ u' => rw [Nat.pow_succ, Nat.mul_comm]; rfl
    rw [heq] at hb
    have h2 : 2 * u ^ u ≤ (u + 1) ^ u := by omega
    exact Nat.le_trans h2 (Nat.pow_le_pow_left huv u)
  have hpow2_poly : ∀ (e : Nat) (B : Nat), ∃ M : Nat, B * (M + 1) ^ e ≤ 2 ^ M := by
    intro e
    induction e with
    | zero =>
      intro B
      have hlin : ∀ n : Nat, n < 2 ^ n := by
        intro n; induction n with
        | zero => simp
        | succ n ih => rw [Nat.pow_succ]; omega
      exact ⟨B, by simp; exact Nat.le_of_lt (hlin B)⟩
    | succ e ih =>
      intro B
      have hlin_le : ∀ n : Nat, n + 1 ≤ 2 ^ n := by
        intro n; induction n with
        | zero => simp
        | succ n ih => rw [Nat.pow_succ]; omega
      obtain ⟨m, hm⟩ := ih (B * 2 ^ (e + 1))
      refine ⟨2 * m, ?_⟩
      have h1 : 2 * m + 1 ≤ 2 * (m + 1) := by omega
      have h2 : (2 * m + 1) ^ (e + 1) ≤ 2 ^ (e + 1) * ((m + 1) ^ e * (m + 1)) := by
        calc (2 * m + 1) ^ (e + 1) ≤ (2 * (m + 1)) ^ (e + 1) := Nat.pow_le_pow_left h1 (e + 1)
          _ = 2 ^ (e + 1) * (m + 1) ^ (e + 1) := Nat.mul_pow 2 (m + 1) (e + 1)
          _ = 2 ^ (e + 1) * ((m + 1) ^ e * (m + 1)) := by rw [Nat.pow_succ (m + 1) e]
      calc B * (2 * m + 1) ^ (e + 1)
          ≤ B * (2 ^ (e + 1) * ((m + 1) ^ e * (m + 1))) := Nat.mul_le_mul_left B h2
        _ = (B * 2 ^ (e + 1) * (m + 1) ^ e) * (m + 1) := by grind
        _ ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul hm (hlin_le m)
        _ = 2 ^ (2 * m) := by rw [← Nat.pow_add, Nat.two_mul]
  obtain ⟨M, hM⟩ := hpow2_poly d (C * u ^ d)
  refine ⟨u * M, ?_⟩
  have hle1 : u * M + 1 ≤ u * (M + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
  have hle2 : C * (u * M + 1) ^ d ≤ 2 ^ M := by
    calc C * (u * M + 1) ^ d ≤ C * (u * (M + 1)) ^ d := Nat.mul_le_mul_left C (Nat.pow_le_pow_left hle1 d)
      _ = C * (u ^ d * (M + 1) ^ d) := by rw [Nat.mul_pow]
      _ = C * u ^ d * (M + 1) ^ d := (Nat.mul_assoc _ _ _).symm
      _ ≤ 2 ^ M := hM
  calc C * (u * M + 1) ^ d * u ^ (u * M)
      ≤ 2 ^ M * u ^ (u * M) := Nat.mul_le_mul_right _ hle2
    _ = (2 * u ^ u) ^ M := by rw [Nat.mul_pow, ← Nat.pow_mul]
    _ ≤ (v ^ u) ^ M := Nat.pow_le_pow_left hdouble M
    _ = v ^ (u * M) := (Nat.pow_mul v u M).symm

/-- Strict Perron growth beats any fixed initialization penalty at a finite depth `m`:
    if `0 < b < a` and `0 < c`, then `∃ m, c_den * b^(m+1) < c * a^m`. -/
theorem growth_surpasses_base_power (a b c c_den : Nat)
    (hb : 0 < b) (hba : b < a) (hc : 0 < c) :
    ∃ m : Nat, c_den * b ^ (m + 1) < c * a ^ m := by
  obtain ⟨m, hm⟩ := exp_beats_poly_nat b a (c_den * b + 1) 0 hb hba
  simp only [Nat.pow_zero, Nat.mul_one] at hm
  refine ⟨m, ?_⟩
  have hstep : c_den * b ^ (m + 1) < a ^ m := by
    calc c_den * b ^ (m + 1)
        = (c_den * b) * b ^ m := by rw [Nat.pow_succ]; grind
      _ < (c_den * b + 1) * b ^ m := by
          have hpos : 0 < b ^ m := Nat.pow_pos hb
          have : (c_den * b) * b ^ m + b ^ m = (c_den * b + 1) * b ^ m := by
            rw [Nat.add_mul, Nat.one_mul]
          omega
      _ ≤ a ^ m := hm
  calc c_den * b ^ (m + 1) < a ^ m := hstep
    _ = 1 * a ^ m := (Nat.one_mul _).symm
    _ ≤ c * a ^ m := Nat.mul_le_mul_right _ hc

/-- Weighted length-bucket crossing for variable-length binary return codes. -/
abbrev Term := Nat × Nat
def mass (xs : List Term) : Nat := (xs.map Prod.snd).sum
def bin (xs : List Term) (k : Nat) : Nat := mass (xs.filter fun x => x.1 == k)
def words (alphabet : List Term) : Nat → List Term
  | 0 => [(0, 1)]
  | n + 1 => alphabet.flatMap fun x => (words alphabet n).map fun y => (x.1 + y.1, x.2 * y.2)

theorem mass_shift (x : Term) (xs : List Term) :
    mass (xs.map fun y => (x.1 + y.1, x.2 * y.2)) = x.2 * mass xs := by
  induction xs with
  | nil => simp [mass]
  | cons y ys ih => simp only [List.map_cons, mass, List.sum_cons] at *; rw [Nat.mul_add, ← ih]

theorem mass_flat (a xs : List Term) :
    mass (a.flatMap fun x => xs.map fun y => (x.1 + y.1, x.2 * y.2)) = mass a * mass xs := by
  induction a with
  | nil => simp [mass]
  | cons x a ih =>
    rw [List.flatMap_cons]
    have h : mass ((xs.map fun y => (x.1 + y.1, x.2 * y.2)) ++
        a.flatMap (fun x => xs.map fun y => (x.1 + y.1, x.2 * y.2))) =
        mass (xs.map fun y => (x.1 + y.1, x.2 * y.2)) +
        mass (a.flatMap fun x => xs.map fun y => (x.1 + y.1, x.2 * y.2)) := by
      simp [mass, List.sum_append]
    rw [h, mass_shift, ih]; simp [mass, Nat.add_mul]

theorem mass_words (a : List Term) (n : Nat) : mass (words a n) = (mass a) ^ n := by
  induction n with
  | zero => simp [words, mass]
  | succ n ih => rw [words, mass_flat, ih, Nat.pow_succ, Nat.mul_comm]

theorem words_bounded (a : List Term) (L n : Nat)
    (ha : ∀ x ∈ a, x.1 ≤ L) : ∀ x ∈ words a n, x.1 ≤ n * L := by
  induction n with
  | zero => intro x hx; simp [words] at hx; subst x; simp
  | succ n ih =>
    intro x hx
    rw [words, List.mem_flatMap] at hx
    obtain ⟨u, hu, hv⟩ := hx
    rw [List.mem_map] at hv
    obtain ⟨v, hv, rfl⟩ := hv
    have h1 := ha u hu; have h2 := ih v hv
    rw [Nat.succ_mul]; omega

def bins (xs : List Term) (L : Nat) : List Nat := (List.range (L + 1)).map (bin xs)

theorem sum_zip (a b : Nat → Nat) (ks : List Nat) :
    (ks.map (fun k => a k + b k)).sum = (ks.map a).sum + (ks.map b).sum := by
  induction ks with
  | nil => simp
  | cons k ks ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem bin_cons (x : Term) (xs : List Term) (k : Nat) :
    bin (x :: xs) k = (if x.1 = k then x.2 else 0) + bin xs k := by
  by_cases h : x.1 = k <;> simp [bin, mass, h]

theorem unit_sum (m a v : Nat) (h : a < m) :
    ((List.range m).map (fun k => if a = k then v else 0)).sum = v := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    by_cases he : a = m
    · subst a
      have hz : ∀ l : List Nat, (∀ k ∈ l, k < m) →
          (l.map (fun k => if m = k then v else 0)).sum = 0 := by
        intro l hl
        induction l with
        | nil => rfl
        | cons k ks ih2 =>
          have hk := hl k (by simp)
          have hne : m ≠ k := by omega
          simp [hne, ih2 (fun x hx => hl x (by simp [hx]))]
      simp [hz (List.range m) (fun k hk => List.mem_range.mp hk)]
    · simp [ih (by omega), he]

theorem bins_sum (xs : List Term) (L : Nat) (h : ∀ x ∈ xs, x.1 ≤ L) :
    (bins xs L).sum = mass xs := by
  induction xs with
  | nil =>
    have hz : ∀ l : List Nat, (l.map (bin [])).sum = 0 := by
      intro l; induction l with
      | nil => rfl
      | cons k ks ih => simp [bin, mass] at *; exact ih
    exact hz _
  | cons x xs ih =>
    have hx := h x (by simp)
    have hrest : ∀ y ∈ xs, y.1 ≤ L := fun y hy => h y (by simp [hy])
    simp only [bins] at *
    have he : (List.range (L + 1)).map (bin (x :: xs)) =
        (List.range (L + 1)).map (fun k => (if x.1 = k then x.2 else 0) + bin xs k) :=
      List.map_congr_left (fun k _ => bin_cons x xs k)
    rw [he, sum_zip, unit_sum (L + 1) x.1 x.2 (by omega), ih hrest]; rfl

theorem list_sum_bound (xs : List Nat) (B : Nat) (h : ∀ v ∈ xs, v ≤ B) :
    xs.sum ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have h2 := ih (fun y hy => h y (by simp [hy]))
    simp only [List.sum_cons, List.length_cons, Nat.succ_mul]; omega

theorem fixed_length_crossing (a : List Term) (D L : Nat)
    (hD : 0 < D) (hm : D < mass a) (hL : ∀ x ∈ a, x.1 ≤ L) :
    ∃ n k : Nat, k ≤ n * L ∧ D ^ n < bin (words a n) k := by
  obtain ⟨n, hn⟩ := exp_beats_poly_nat D (mass a) (2 * (L + 1)) 1 hD hm
  rw [Nat.pow_one] at hn
  have hlen : n * L + 1 < 2 * (L + 1) * (n + 1) := by
    rw [Nat.mul_comm n L, Nat.mul_assoc, Nat.mul_succ, Nat.add_mul, Nat.one_mul]; omega
  have hstrict : (n * L + 1) * D ^ n < 2 * (L + 1) * (n + 1) * D ^ n :=
    Nat.mul_lt_mul_of_pos_right hlen (Nat.pow_pos hD)
  have hb : (n * L + 1) * D ^ n < (mass a) ^ n := Nat.lt_of_lt_of_le hstrict hn
  by_cases hex : ∃ k : Nat, k ≤ n * L ∧ D ^ n < bin (words a n) k
  · obtain ⟨k, hk, hv⟩ := hex; exact ⟨n, k, hk, hv⟩
  · exfalso
    have hbs : (bins (words a n) (n * L)).sum = (mass a) ^ n := by
      rw [bins_sum _ _ (words_bounded a L n hL), mass_words]
    have hbound : ∀ v ∈ bins (words a n) (n * L), v ≤ D ^ n := by
      intro v hv
      simp only [bins, List.mem_map] at hv
      obtain ⟨k, hk, rfl⟩ := hv
      have hk2 : k ≤ n * L := by have := List.mem_range.mp hk; omega
      exact Nat.le_of_not_gt (fun hgt => hex ⟨k, hk2, hgt⟩)
    have hs := list_sum_bound _ _ hbound
    simp [bins] at hs hbs; omega

end SarkozyWindowAutomaton
