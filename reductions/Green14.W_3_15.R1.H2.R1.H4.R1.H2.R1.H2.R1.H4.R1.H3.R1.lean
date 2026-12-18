import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1
import Mathlib

-- Reduction Green14.W_3_15.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H3.R1 of step Green14.W_3_15.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H3: a two-level case split on cells chosen by a look-ahead search,
-- so that each case fits one kernel-checked branching certificate.

namespace OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1

def H1 : Prop :=
  ∀ r : Fin 217 → Bool, r 108 = false → r (Fin.ofNat 217 114) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 114 → r i = false) →
    r (Fin.ofNat 217 103) = false →
    r (Fin.ofNat 217 101) = false →
    r (Fin.ofNat 217 107) = false →
    r (Fin.ofNat 217 105) = false →
    r (Fin.ofNat 217 99) = false →
    r (Fin.ofNat 217 104) = true →
    r (Fin.ofNat 217 115) = true →
    r (Fin.ofNat 217 89) = true →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 16, 0 < d.val ∧ ∀ t : Fin 14,
      r (Fin.ofNat 217 (217 - (14 - t.val) * d.val)) = false

def H2 : Prop :=
  ∀ r : Fin 217 → Bool, r 108 = false → r (Fin.ofNat 217 114) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 114 → r i = false) →
    r (Fin.ofNat 217 103) = false →
    r (Fin.ofNat 217 101) = false →
    r (Fin.ofNat 217 107) = false →
    r (Fin.ofNat 217 105) = false →
    r (Fin.ofNat 217 99) = false →
    r (Fin.ofNat 217 104) = true →
    r (Fin.ofNat 217 115) = true →
    r (Fin.ofNat 217 89) = false →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 16, 0 < d.val ∧ ∀ t : Fin 14,
      r (Fin.ofNat 217 (217 - (14 - t.val) * d.val)) = false

def H3 : Prop :=
  ∀ r : Fin 217 → Bool, r 108 = false → r (Fin.ofNat 217 114) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 114 → r i = false) →
    r (Fin.ofNat 217 103) = false →
    r (Fin.ofNat 217 101) = false →
    r (Fin.ofNat 217 107) = false →
    r (Fin.ofNat 217 105) = false →
    r (Fin.ofNat 217 99) = false →
    r (Fin.ofNat 217 104) = true →
    r (Fin.ofNat 217 115) = false →
    r (Fin.ofNat 217 97) = true →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 16, 0 < d.val ∧ ∀ t : Fin 14,
      r (Fin.ofNat 217 (217 - (14 - t.val) * d.val)) = false

def H4 : Prop :=
  ∀ r : Fin 217 → Bool, r 108 = false → r (Fin.ofNat 217 114) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 114 → r i = false) →
    r (Fin.ofNat 217 103) = false →
    r (Fin.ofNat 217 101) = false →
    r (Fin.ofNat 217 107) = false →
    r (Fin.ofNat 217 105) = false →
    r (Fin.ofNat 217 99) = false →
    r (Fin.ofNat 217 104) = true →
    r (Fin.ofNat 217 115) = false →
    r (Fin.ofNat 217 97) = false →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 16, 0 < d.val ∧ ∀ t : Fin 14,
      r (Fin.ofNat 217 (217 - (14 - t.val) * d.val)) = false

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1.H3 := by
  intro part1 part2 part3 part4 r h0 h1 h2 h3 h4 h5 h6 h7 h8 noRed noBlue
  rcases Bool.eq_false_or_eq_true (r (Fin.ofNat 217 115)) with e1 | e1
  · rcases Bool.eq_false_or_eq_true (r (Fin.ofNat 217 89)) with e2 | e2
    · exact part1 r h0 h1 h2 h3 h4 h5 h6 h7 h8 e1 e2 noRed noBlue
    · exact part2 r h0 h1 h2 h3 h4 h5 h6 h7 h8 e1 e2 noRed noBlue
  · rcases Bool.eq_false_or_eq_true (r (Fin.ofNat 217 97)) with e2 | e2
    · exact part3 r h0 h1 h2 h3 h4 h5 h6 h7 h8 e1 e2 noRed noBlue
    · exact part4 r h0 h1 h2 h3 h4 h5 h6 h7 h8 e1 e2 noRed noBlue

end OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1
