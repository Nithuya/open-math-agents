import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1

/-! The bit-parallel progression lemmas, the binary tree decoder and the endpoint argument below
are copied from the merged proof proofs/Green14.W_3_15.R1.H2.R1.H4.R1.H4.R1.H3.R1.H2.lean
(namespace OMA.EndGapSIMD2), which adapts them from proofs/Green14.W_3_15.R1.H1.R1.H3.R1.H1.lean
by Michael Siebert and proofs/Green14.W_3_15.R1.H2.R1.H2.R2.H3.R1.H1.lean by Cole Dexter
(Apache-2.0). The branch trees and their propagation bounds are new, computed for this step
by a look-ahead search. -/

namespace OMA.EndGapSIMD2
private def Goal (N : Nat) (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < N ∧
    ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b
private def Bit (m i : Nat) : Prop := m.testBit i = true
@[simp] private lemma bit_or {a b i} : Bit (Nat.lor a b) i ↔ Bit a i ∨ Bit b i := by
  change (a ||| b).testBit i = true ↔ _; simp [Bit]
@[simp] private lemma bit_and {a b i} : Bit (Nat.land a b) i ↔ Bit a i ∧ Bit b i := by
  change (a &&& b).testBit i = true ↔ _; simp [Bit]
@[simp] private lemma bit_down {a k i} : Bit (Nat.shiftRight a k) i ↔ Bit a (i + k) := by
  change (a >>> k).testBit i = true ↔ _; simp [Bit, Nat.add_comm]
private lemma bit_up {a k i} : Bit (Nat.shiftLeft a k) i ↔ k ≤ i ∧ Bit a (i - k) := by
  change (a <<< k).testBit i = true ↔ _
  simp [Bit, Nat.testBit_shiftLeft, decide_eq_true_eq]
private lemma shl_eq (a b : Nat) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b
private def low (n : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 n) 1
@[simp] private lemma bit_low {n i} : Bit (low n) i ↔ i < n := by
  change ((1 <<< n) - 1).testBit i = true ↔ _
  rw [Nat.shiftLeft_eq, one_mul]
  simp [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
private def joinBits (k a b : Nat) : Nat :=
  Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)
private lemma join_lo {k a b i} (hi : i < k) : Bit (joinBits k a b) i ↔ Bit a i := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit a i
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ k ≤ i := Nat.not_le_of_gt hi
  simp [hi, hnot]
private lemma join_hi {k a b i} (hi : k ≤ i) : Bit (joinBits k a b) i ↔ Bit b (i - k) := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit b (i - k)
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ i < k := Nat.not_lt_of_ge hi
  simp [hi, hnot]
private def tiles : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := tiles n m
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 512 n))
private lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 512 n = 512 * 2 ^ n := by
  change 512 <<< n = 512 * 2 ^ n
  rw [Nat.shiftLeft_eq]
private lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 512) : tiles n m < 2 ^ (512 * 2 ^ n) := by
  induction n with
  | zero => simpa [tiles] using hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (512 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 512 * (2 ^ n * 2) = 512 * 2 ^ n + 512 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)
private lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 512) (hj : j < 2 ^ n) (hx : x < 512) :
    Bit (tiles n m) (512 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 512 * j + x < 512 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 512 * 2 ^ n ≤ 512 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (512 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 512 * j + x - 512 * 2 ^ n = 512 * (j - 2 ^ n) + x by omega]
      exact ih hh
private def AtBit (j m x : Nat) : Prop := Bit m (512 * j + x)
private def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b
private lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)
private lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1
private def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 512 → ¬ AtBit j m x
private lemma low_lt_512 {N : Nat} (hN : N ≤ 218) : low N < 2 ^ 512 := by
  change (1 <<< N) - 1 < 2 ^ 512
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 218 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 218 < 2 ^ 512 := Nat.pow_lt_pow_right (by decide) (by decide)
  omega
private lemma masked_M (N g : Nat) (hN : N ≤ 218) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hhi).mp h)
  omega
private lemma masked_and_M {N g m : Nat} (hN : N ≤ 218) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2
private lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1
private lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)
private def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
private def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M
private lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN
private lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN
private lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (512 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
private lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 512 * j + x - k = 512 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 512 * (j' + 1) + x - k = 512 * j' + (512 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (512 + x - k) (by omega) (by omega) (by omega) hb)
private def force3 (M d r : Nat) : Nat :=
  let d2 := 2 * d
  Nat.lor (Nat.lor (Nat.land (shR1 M d r) (shR1 M d2 r))
                   (shL1 M d (Nat.land r (shR1 M d2 r))))
          (shL1 M d2 (Nat.land r (shR1 M d r)))
private lemma force3_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : 2 * d ≤ 294)
    (hmr : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3 (tiles g (low N)) d r) := by
  intro x hx h
  unfold force3 at h
  dsimp only at h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨ha, hb⟩ := bit_and.mp h1
      obtain ⟨hx1, hr1⟩ := shR1_at hN hj hx (by omega) hmr ha
      obtain ⟨hx2, hr2⟩ := shR1_at hN hj hx hd' hmr hb
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn
        refine ⟨true, x, d, hd, by change x + 2 * d < N; exact hx2, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using hcx
        · simpa [ht1] using fr _ hx1 hr1
        · simpa [ht2, Nat.mul_comm] using fr _ hx2 hr2
    · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx (by omega) (masked_and_left hmr) h2
      obtain ⟨hr0, hb2⟩ := bit_and.mp h'
      obtain ⟨hx2, hr2⟩ := shR1_at hN hj (by omega) hd' hmr hb2
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn
        refine ⟨true, x - d, d, hd, by change x - d + 2 * d < N; omega, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using fr _ (by omega) hr0
        · simpa [ht1, show x - d + d = x by omega] using hcx
        · simpa [ht2] using fr _ hx2 hr2
  · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx hd' (masked_and_left hmr) h3
    obtain ⟨hr0, hb1⟩ := bit_and.mp h'
    obtain ⟨hx1, hr1⟩ := shR1_at hN hj (by omega) (by omega) hmr hb1
    cases hcx : c x with
    | false => rfl
    | true =>
      exfalso; apply hn
      refine ⟨true, x - 2 * d, d, hd, by change x - 2 * d + 2 * d < N; omega, ?_⟩
      intro t ht; change t.val ≤ 2 at ht
      rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
      · simpa [ht0] using fr _ (by omega) hr0
      · simpa [ht1, show x - 2 * d + d = x - 2 * d + d by rfl] using fr _ hx1 hr1
      · simpa [ht2, show x - 2 * d + 2 * d = x by omega] using hcx
private def Run (N : Nat) (c : Nat → Bool) (j d p r : Nat) : Prop :=
  ∀ x, x < N → AtBit j r x → x + (p - 1) * d < N ∧ ∀ t < p, c (x + t * d) = false
private lemma run1_ok {N c j d b} (fb : Fact N c false j b) : Run N c j d 1 b := by
  intro x hx hb; refine ⟨by simpa using hx, fun t ht => ?_⟩
  have : t = 0 := by omega
  simpa [this] using fb x hx hb
private lemma run_join {N c j g d p q a b} (hN : N ≤ 218) (hj : j < 2 ^ g)
    (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmb : Masked N g b)
    (ha : Run N c j d p a) (hb : Run N c j d q b) :
    Run N c j d (p + q) (Nat.land a (shR1 (tiles g (low N)) (p * d) b)) := by
  intro x hx h
  obtain ⟨ha0, hb0⟩ := bit_and.mp h
  obtain ⟨hpa, hca⟩ := ha x hx ha0
  obtain ⟨hxp, hbb⟩ := shR1_at hN hj hx hpd hmb hb0
  obtain ⟨hqb, hcb⟩ := hb (x + p * d) hxp hbb
  refine ⟨?_, fun t ht => ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · exact hca t hlt
  · have := hcb (t - p) (by omega)
    rwa [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at this
private def Need (N : Nat) (c : Nat → Bool) (j d p s : Nat) : Prop :=
  ∀ x, x < N → AtBit j s x → x + (p - 1) * d < N ∧ ∃ t < p, c (x + t * d) = true
private lemma st15_need {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 15) :
    Need N c j d 15 (shR1 (tiles g (low N)) (8 * d) (shR1 (tiles g (low N)) (6 * d) (tiles g (low N)))) := by
  intro x hx h
  have hd8 : 8 * d ≤ 294 := by omega
  have hd6 : 6 * d ≤ 294 := by omega
  obtain ⟨hx1, hb1⟩ := shR1_at hN hj hx hd8 (masked_shR1 hN) h
  obtain ⟨hx2, hb2⟩ := shR1_at hN hj hx1 hd6 (masked_M N g hN) hb1
  have h14 : x + 14 * d < N := by omega
  refine ⟨h14, ?_⟩
  by_contra hno
  push Not at hno
  apply hn
  refine ⟨false, x, d, hd, by simpa using h14, ?_⟩
  intro t ht
  exact Bool.eq_false_iff.mpr (hno t.val (by omega))
private lemma need_left {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmr : Masked N g r)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d q r) :
    Need N c j d p (Nat.land st (shR1 (tiles g (low N)) (p * d) r)) := by
  intro x hx h
  obtain ⟨hst, hsr⟩ := bit_and.mp h
  obtain ⟨hx1, t, ht, hct⟩ := hs x hx hst
  obtain ⟨hxp, hrx⟩ := shR1_at hN hj hx hpd hmr hsr
  obtain ⟨_, hcr⟩ := hr (x + p * d) hxp hrx
  refine ⟨?_, ?_⟩
  · have hmul : (p - 1) * d ≤ (p + q - 1) * d := Nat.mul_le_mul_right d (by omega)
    omega
  by_cases hlt : t < p
  · exact ⟨t, hlt, hct⟩
  · have hf := hcr (t - p) (by omega)
    rw [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at hf
    rw [hf] at hct
    exact False.elim (Bool.noConfusion hct)
private lemma need_right {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmst : Masked N g st)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d p r) :
    Need N c j d q (shL1 (tiles g (low N)) (p * d) (Nat.land st r)) := by
  intro x hx h
  obtain ⟨hpx, hsr⟩ := shL1_at hN hj hx hpd (masked_and_left hmst) h
  obtain ⟨hst, hrr⟩ := bit_and.mp hsr
  obtain ⟨hx1, t, ht, hct⟩ := hs (x - p * d) (by omega) hst
  obtain ⟨_, hcr⟩ := hr (x - p * d) (by omega) hrr
  refine ⟨?_, ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · have hf := hcr t hlt; rw [hf] at hct; exact False.elim (Bool.noConfusion hct)
  · refine ⟨t - p, by omega, ?_⟩
    have ht_eq : x + (t - p) * d = x - p * d + t * d := by
      have hp1 : p + (t - p) = t := by omega
      calc x + (t - p) * d
        _ = (x - p * d + p * d) + (t - p) * d := by rw [Nat.sub_add_cancel hpx]
        _ = x - p * d + (p + (t - p)) * d := by rw [Nat.add_assoc, ← Nat.add_mul]
        _ = x - p * d + t * d := by rw [hp1]
    rwa [ht_eq]
private lemma need_or {N c j d p a b} (ha : Need N c j d p a) (hb : Need N c j d p b) :
    Need N c j d p (Nat.lor a b) :=
  fun x hx h => (bit_or.mp h).elim (ha x hx) (hb x hx)
private lemma force2_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 294) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 2 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.land st (shR1 (tiles g (low N)) d b)) (shL1 (tiles g (low N)) d (Nat.land st b))) := by
  intro x hx h
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨bst, br⟩ := bit_and.mp h1
    obtain ⟨_, t, ht, hct⟩ := hs x hx bst
    obtain ⟨hx1, bb⟩ := shR1_at hN hj hx hd hmb br
    have hf1 := fb _ hx1 bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simpa using hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, hsb⟩ := shL1_at hN hj hx hd (masked_and_left hmst) h2
    obtain ⟨bst, bb⟩ := bit_and.mp hsb
    obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
    have hf0 := fb _ (by omega) bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct
private lemma force3_need_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
    (hj : j < 2 ^ g) (hd : 2 * d ≤ 294) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 3 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.lor (Nat.land (Nat.land st (shR1 (tiles g (low N)) d b)) (shR1 (tiles g (low N)) (2 * d) b))
        (shL1 (tiles g (low N)) d (Nat.land (Nat.land st b) (shR1 (tiles g (low N)) (2 * d) b))))
       (shL1 (tiles g (low N)) (2 * d) (Nat.land (Nat.land st b) (shR1 (tiles g (low N)) d b)))) := by
  intro x hx h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨h1a, br2⟩ := bit_and.mp h1
      obtain ⟨bst, br1⟩ := bit_and.mp h1a
      obtain ⟨_, t, ht, hct⟩ := hs x hx bst
      obtain ⟨hx1, bb1⟩ := shR1_at hN hj hx (by omega) hmb br1
      obtain ⟨hx2, bb2⟩ := shR1_at hN hj hx hd hmb br2
      have hf1 := fb _ hx1 bb1
      have hf2 := fb _ hx2 bb2
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · simpa using hct
      · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
      · rw [hf2] at hct; exact Bool.noConfusion hct
    · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx (by omega) (masked_and_left (masked_and_left hmst)) h2
      obtain ⟨h2a, br2⟩ := bit_and.mp h'
      obtain ⟨bst, bb0⟩ := bit_and.mp h2a
      obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
      obtain ⟨hx2, bb2⟩ := shR1_at hN hj (by omega) hd hmb br2
      have hf0 := fb _ (by omega) bb0
      have hf2 := fb _ hx2 bb2
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
      · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct
      · rw [hf2] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx hd (masked_and_left (masked_and_left hmst)) h3
    obtain ⟨h3a, br1⟩ := bit_and.mp h'
    obtain ⟨bst, bb0⟩ := bit_and.mp h3a
    obtain ⟨_, t, ht, hct⟩ := hs (x - 2 * d) (by omega) bst
    obtain ⟨hx1, bb1⟩ := shR1_at hN hj (by omega) (by omega) hmb br1
    have hf0 := fb _ (by omega) bb0
    have hf1 := fb _ hx1 bb1
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
    · simpa [show x - 2 * d + 2 * d = x by omega] using hct
private def force15 (M d b : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (shR1 M d2 b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b7 := Nat.land b4 (shR1 M d4 b3)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let st15 := shR1 M d8 (shR1 M d6 M)
  let st7 := Nat.land st15 (shR1 M d7 b8)
  let st8 := shL1 M d7 (Nat.land st15 b7)
  let st4 := Nat.lor (Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4)))
                     (Nat.land st7 (shR1 M d4 b3))
  let st3 := shL1 M d4 (Nat.land st7 b4)
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  let f2 := Nat.lor (Nat.land st2 (shR1 M d b)) (shL1 M d (Nat.land st2 b))
  let f3 := Nat.lor (Nat.lor (Nat.land (Nat.land st3 (shR1 M d b)) (shR1 M d2 b))
              (shL1 M d (Nat.land (Nat.land st3 b) (shR1 M d2 b))))
              (shL1 M d2 (Nat.land (Nat.land st3 b) (shR1 M d b)))
  Nat.lor f2 f3
private lemma force15_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 15)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (shR1 M d2 b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b7 := Nat.land b4 (shR1 M d4 b3)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let st15 := shR1 M d8 (shR1 M d6 M)
  let st7 := Nat.land st15 (shR1 M d7 b8)
  let st8 := shL1 M d7 (Nat.land st15 b7)
  let st4 := Nat.lor (Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4)))
                     (Nat.land st7 (shR1 M d4 b3))
  let st3 := shL1 M d4 (Nat.land st7 b4)
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  have hr1 : Run N c j d 1 b := run1_ok fb
  have hr2 : Run N c j d 2 b2 := by
    simpa [b2, Nat.one_mul] using run_join hN (p := 1) (q := 1) hj (by decide) (by decide) (by omega) hmb hr1 hr1
  have hmb2 : Masked N g b2 := masked_and_left hmb
  have hr3 : Run N c j d 3 b3 :=
    run_join hN (p := 2) (q := 1) hj (by decide) (by decide) (by omega) hmb hr2 hr1
  have hmb3 : Masked N g b3 := masked_and_left hmb2
  have hr4 : Run N c j d 4 b4 :=
    run_join hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 hr2 hr2
  have hmb4 : Masked N g b4 := masked_and_left hmb2
  have hr7 : Run N c j d 7 b7 :=
    run_join hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega) hmb3 hr4 hr3
  have hr8 : Run N c j d 8 b8 :=
    run_join hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 hr4 hr4
  have hmb8 : Masked N g b8 := masked_and_left hmb4
  have h15 : Need N c j d 15 st15 := st15_need hN hj hn hd hd'
  have h7 : Need N c j d 7 st7 :=
    need_left hN (p := 7) (q := 8) hj (by decide) (by decide) (by omega) hmb8 h15 hr8
  have h8 : Need N c j d 8 st8 :=
    need_right hN (p := 7) (q := 8) hj (by decide) (by decide) (by omega) (masked_shR1 hN) h15 hr7
  have h4 : Need N c j d 4 st4 := need_or
    (need_or
      (need_left hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 h8 hr4)
      (need_right hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) (masked_shL1 hN) h8 hr4))
    (need_left hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega) hmb3 h7 hr3)
  have h3 : Need N c j d 3 st3 := need_right hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega)
    (masked_and_left (masked_shR1 hN)) h7 hr4
  have hm4 : Masked N g st4 :=
    masked_or (masked_or (masked_and_left (masked_shL1 hN)) (masked_shL1 hN))
              (masked_and_left (masked_and_left (masked_shR1 hN)))
  have h2 : Need N c j d 2 st2 := need_or
    (need_left hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 h4 hr2)
    (need_right hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hm4 h4 hr2)
  have hm2 : Masked N g st2 := masked_or (masked_and_left hm4) (masked_shL1 hN)
  exact fact_or
    (force2_ok hN hj (by omega) hm2 hmb h2 fb)
    (force3_need_ok hN hj (by omega) (masked_shL1 hN) hmb h3 fb)
private def gatherAcc (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => gatherAcc f n (Nat.lor acc (f (Nat.add n 1)))
private lemma gatherAcc_fact {N c b j} {f : Nat → Nat} :
    ∀ n acc, (∀ d, 0 < d → d ≤ n → Fact N c b j (f d)) → Fact N c b j acc →
      Fact N c b j (gatherAcc f n acc)
  | 0, _, _, ha => ha
  | n + 1, acc, hf, ha =>
    gatherAcc_fact n (Nat.lor acc (f (n + 1)))
      (fun d hd1 hdn => hf d hd1 (Nat.le_succ_of_le hdn))
      (fact_or ha (hf (n + 1) (Nat.succ_pos n) (Nat.le_refl _)))
private def step (M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 108 s.2) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 s.1) M
  (r, b)
private def advance (M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance M n (step M s)
private def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (512 * 2 ^ g) ∧ s.2 < 2 ^ (512 * 2 ^ g)
private lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
private lemma step_sound {N g j : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, hmr, _, _, _⟩
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 108 s.2) M
  have fb' : Fact N c false j b := fact_and_left <| gatherAcc_fact 108 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr fr) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 s.1) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 15 s.1
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩
private lemma advance_sound {N g j : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) : ∀ k s, StateOk N g j c s → StateOk N g j c (advance (tiles g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => advance_sound hN hj hn k (step (tiles g (low N)) s) (step_sound hN hj hn hs)
private def diffuse : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := diffuse n m
    Nat.lor v (Nat.shiftRight v (Nat.shiftLeft 1 n))
private lemma diffuse_bit : ∀ n m i, Bit (diffuse n m) i ↔ ∃ y < 2 ^ n, Bit m (i + y)
  | 0, m, i => by
    constructor
    · intro h; exact ⟨0, by decide, by simpa [diffuse] using h⟩
    · rintro ⟨y, hy, h⟩; have hy0 : y = 0 := by omega
      subst hy0; exact h
  | n + 1, m, i => by
    rw [diffuse]
    rw [bit_or, bit_down, shl_eq, one_mul, diffuse_bit n m i, diffuse_bit n m (i + 2 ^ n)]
    constructor
    · rintro (⟨y, hy, h⟩ | ⟨y, hy, h⟩)
      · exact ⟨y, lt_of_lt_of_le hy (Nat.le_mul_of_pos_right _ (by decide)), h⟩
      · refine ⟨2 ^ n + y, ?_, ?_⟩
        · rw [Nat.pow_succ, Nat.mul_two]; omega
        · rwa [← Nat.add_assoc]
    · rintro ⟨y, hy, h⟩
      rw [Nat.pow_succ, Nat.mul_two] at hy
      by_cases hlt : y < 2 ^ n
      · exact Or.inl ⟨y, hlt, h⟩
      · refine Or.inr ⟨y - 2 ^ n, by omega, ?_⟩
        rwa [Nat.add_assoc, Nat.add_sub_of_le (by omega)]
private structure Block where
  size : Nat
  red : Nat
  blue : Nat
  tailCode : Nat
private def leaf (s : Nat × Nat) (next : Nat) : Block := ⟨1, s.1, s.2, next⟩
private def collect : Nat → Nat → (Nat × Nat) → Block
  | 0, code, s => leaf s code
  | h + 1, code, s =>
    match Nat.beq (Nat.land code 1) 0 with
    | true => leaf s (Nat.shiftRight code 1)
    | false =>
      let p := Nat.land (Nat.shiftRight code 1) 255
      let bit := Nat.shiftLeft 1 p
      let l := collect h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      let off := Nat.mul 512 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red,
        joinBits off l.blue r.blue, r.tailCode⟩
private lemma collect_cover {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} :
    ∀ h code (s : Nat × Nat), Fact N c true 0 s.1 → Fact N c false 0 s.2 →
      0 < (collect h code s).size ∧
      ∃ j < (collect h code s).size, Fact N c true j (collect h code s).red ∧ Fact N c false j (collect h code s).blue
  | 0, code, s, fr, fb => by
    simp only [collect, leaf]
    exact ⟨by decide, 0, by decide, fr, fb⟩
  | h + 1, code, s, fr, fb => by
    rw [collect]
    cases hb0 : Nat.beq (Nat.land code 1) 0
    · dsimp only
      let p := Nat.land (Nat.shiftRight code 1) 255
      let bit := Nat.shiftLeft 1 p
      have hbit_uniq : ∀ x, Bit bit x → x = p := by
        intro x hx
        obtain ⟨hle, hb1⟩ := bit_up.mp hx
        have : x - p = 0 := by
          cases hd : x - p with
          | zero => rfl
          | succ m =>
            have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
            simp [Nat.testBit_succ] at hb1'
        omega
      let l := collect h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      cases hcp : c p with
      | true =>
        have fr' : Fact N c true 0 (Nat.lor s.1 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2) fr' fb with
          ⟨hlpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_left hlpos _, j, lt_of_lt_of_le hj (Nat.le_add_right _ _), ?_, ?_⟩
        · intro x hx hrx
          have hlt : 512 * j + x < 512 * l.size := by dsimp only [l] at *; omega
          exact hfrj x hx ((join_lo hlt).mp hrx)
        · intro x hx hbx
          have hlt : 512 * j + x < 512 * l.size := by dsimp only [l] at *; omega
          exact hfbj x hx ((join_lo hlt).mp hbx)
      | false =>
        have fb' : Fact N c false 0 (Nat.lor s.2 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fb x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h l.tailCode (s.1, Nat.lor s.2 bit) fr fb' with
          ⟨hrpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_right _ hrpos, l.size + j, Nat.add_lt_add_left hj l.size, ?_, ?_⟩
        · intro x hx hrx
          have hle : 512 * l.size ≤ 512 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 512 * (l.size + j) + x - 512 * l.size = 512 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hrx
          rw [hsub] at this
          exact hfrj x hx this
        · intro x hx hbx
          have hle : 512 * l.size ≤ 512 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 512 * (l.size + j) + x - 512 * l.size = 512 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hbx
          rw [hsub] at this
          exact hfbj x hx this
    · dsimp only [leaf]
      exact ⟨by decide, 0, by decide, fr, fb⟩
private def ClosedState (N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
private def reject (N g rounds height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (height + 1) code s
  let M := tiles g (low N)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true =>
    let state := advance M rounds (Nat.land z.red M, Nat.land z.blue M)
    let clashes := Nat.land (Nat.land state.1 state.2) M
    let active := Nat.land (tiles g 1) (low (512 * z.size))
    Nat.beq (Nat.land (diffuse 9 clashes) active) active
private lemma reject_sound {N : Nat} (hN : N ≤ 218) {g r0 height code : Nat}
    {s : Nat × Nat} (hchk : reject N g r0 height code s = true) :
    ClosedState N s := by
  intro c hn fr fb
  unfold reject at hchk
  dsimp only at hchk
  let z := collect (height + 1) code s
  have hle_b : Nat.ble z.size (Nat.shiftLeft 1 g) = true := by
    by_contra hne
    have hbf : Nat.ble z.size (Nat.shiftLeft 1 g) = false := Bool.eq_false_iff.mpr hne
    change (match Nat.ble z.size (Nat.shiftLeft 1 g) with | false => false | true => _) = true at hchk
    rw [hbf] at hchk
    exact Bool.noConfusion hchk
  change (match Nat.ble z.size (Nat.shiftLeft 1 g) with | false => false | true => _) = true at hchk
  rw [hle_b] at hchk
  dsimp only at hchk
  have hz_le : z.size ≤ 2 ^ g := by
    have h1 : z.size ≤ Nat.shiftLeft 1 g := Nat.ble_eq.mp hle_b
    simpa [Nat.shiftLeft_eq] using h1
  rcases collect_cover hN (height + 1) code s fr fb with ⟨hzpos, j0, hj0, hfr0, hfb0⟩
  have hj0' : j0 < z.size := hj0
  have hj0g : j0 < 2 ^ g := lt_of_lt_of_le hj0' hz_le
  let M0 := tiles g (low N)
  have hM0lt : M0 < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let init0 : Nat × Nat := (Nat.land z.red M0, Nat.land z.blue M0)
  have hs0_init : StateOk N g j0 c init0 :=
    ⟨fact_and_left hfr0, fact_and_left hfb0, masked_and_M hN, masked_and_M hN,
      land_lt_of_lt hM0lt, land_lt_of_lt hM0lt⟩
  let s0 := advance M0 r0 init0
  have hs0 : StateOk N g j0 c s0 := advance_sound hN hj0g hn r0 init0 hs0_init
  rcases hs0 with ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩
  let clashes := Nat.land (Nat.land s0.1 s0.2) M0
  let active0 := Nat.land (tiles g 1) (low (512 * z.size))
  have ha0 : Bit active0 (512 * j0) := by
    apply bit_and.mpr
    refine ⟨(tile_bit g (Nat.one_lt_two_pow (by decide)) hj0g (by decide : 0 < 512)).mpr (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
    omega
  have heq : Nat.land (diffuse 9 clashes) active0 = active0 := Nat.beq_eq.mp hchk
  have hdiff : Bit (diffuse 9 clashes) (512 * j0) := by
    have := ha0
    rw [← heq] at this
    exact (bit_and.mp this).1
  rcases (diffuse_bit 9 clashes (512 * j0)).mp hdiff with ⟨x, hx512, hcx⟩
  have hxpow : x < 512 := by simpa using hx512
  obtain ⟨hx12, hxm⟩ := bit_and.mp hcx
  obtain ⟨hxr, hxb⟩ := bit_and.mp hx12
  have hxN : x < N := bit_low.mp ((tile_bit g (low_lt_512 hN) hj0g hxpow).mp hxm)
  have hct : c x = true := fr0' x hxN hxr
  have hcf : c x = false := fb0' x hxN hxb
  rw [hct] at hcf
  exact Bool.noConfusion hcf
private lemma branch {N : Nat} {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState N (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState N (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState N s := by
  intro c hn fr fb
  have hbit_uniq : ∀ x, Bit (Nat.shiftLeft 1 p) x → x = p := by
    intro x hx
    obtain ⟨hle, hb1⟩ := bit_up.mp hx
    have : x - p = 0 := by
      cases hd : x - p with
      | zero => rfl
      | succ m =>
        have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
        simp [Nat.testBit_succ] at hb1'
    omega
  cases hcp : c p with
  | true =>
    exact h1 c hn (fun x hx h => (bit_or.mp h).elim (fr x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp)) fb
  | false =>
    exact h2 c hn fr (fun x hx h => (bit_or.mp h).elim (fb x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp))
private lemma chk (g r0 h c : Nat) {s : Nat × Nat}
    (hk : reject 218 g r0 h c s = true) : ClosedState 218 s :=
  reject_sound (by decide) hk
private lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 218 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 218 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 218 s :=
  branch p h1 h2
private theorem endpoint_blocked_blue (r : Fin 217 → Bool) (c : Nat → Bool)
    (agree : ∀ i : Fin 217, c i.val = r i) (endpoint : c 217 = false)
    (noRed : ∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true)
    (noBlue : ∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false)
    (forces : ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14)*d < 218 ∧
      ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a+t.val*d) = b) :
    ∃ d : Fin 16, 0 < d.val ∧ ∀ t : Fin 14,
      r (Fin.ofNat 217 (217 - (14 - t.val) * d.val)) = false := by
  have color_at (p : Nat) (hp : p < 217) : c p = r (Fin.ofNat 217 p) := by
    have index : Fin.ofNat 217 p = ⟨p, hp⟩ := Fin.ext (Nat.mod_eq_of_lt hp)
    rw [index]
    exact agree ⟨p, hp⟩
  obtain ⟨b,a,d,positive,bounded,mono⟩ := forces
  cases b
  · simp only [Bool.false_eq_true, if_false] at bounded mono
    by_cases inside : a+14*d < 217
    · have ha : a < 217 := by omega
      have hd : d < 217 := by omega
      exfalso
      apply noBlue ⟨a,ha⟩ ⟨d,hd⟩ positive inside
      intro t
      have ht : t.val ≤ 14 := by omega
      have within : a+t.val*d < 217 :=
        (Nat.add_le_add_left (Nat.mul_le_mul_right d ht) a).trans_lt inside
      rw [← color_at _ within]
      exact mono t ht
    · have last : a+14*d = 217 := by omega
      refine ⟨⟨d, by omega⟩, positive, ?_⟩
      intro t
      have ht : t.val ≤ 13 := by omega
      have scaled := Nat.mul_le_mul_right d ht
      have within : a+t.val*d < 217 := by omega
      have same : 217 - (14-t.val)*d = a+t.val*d := by
        rw [Nat.sub_mul]
        omega
      rw [show 217-(14-t.val)*d = a+t.val*d from same, ← color_at _ within]
      exact mono ⟨t.val, by omega⟩ (by change t.val ≤ 14; omega)
  · simp only [if_true] at bounded mono
    have inside : a+2*d < 217 := by
      by_contra! outside
      have last : a+2*d = 217 := by omega
      have endRed := mono (2 : Fin 15) (by decide)
      change c (a+2*d) = true at endRed
      rw [last, endpoint] at endRed
      contradiction
    have ha : a < 217 := by omega
    have hd : d < 217 := by omega
    exfalso
    apply noRed ⟨a,ha⟩ ⟨d,hd⟩ positive inside
    intro t
    have ht : t.val ≤ 2 := by omega
    have within : a+t.val*d < 217 :=
      (Nat.add_le_add_left (Nat.mul_le_mul_right d ht) a).trans_lt inside
    rw [← color_at _ within]
    exact mono ⟨t.val, by omega⟩ ht
/- Each completed block has its own kernel-checked certificate. -/
private structure CheckedBlock (red blue : Nat) : Type where
  valid : ClosedState 218 (red, blue)

set_option maxHeartbeats 0 in
private def bc0_0 : CheckedBlock 0x20002c0500020000000000000000000000 0x200000000000000000000000003faa8000000000000000000000000 :=
  ⟨chk 10 9 27 0x7fa0c8d2d49d07997c834ea724996a6b099429124f56a5291a0aa835493c4654a3fd4f908ff588a59b92183827612f389a2c4e858c1d0f4590f2a513448572c513435294b5194c8b18f8284eab114529429cc87a3e9491213f4193f39a4aed4c876a1e8346916a30758793a3253b14f4f49c752650724a52a92454d67fa4e9fa524ca74b99096a27a5aa848d26c2089ea769fa863990a222ae969d2143eab43fd3a993c884c7d0f45429cf5195484553a9090a3aa72670a7324a524e1252e431f4b527898570671f4850f275134dd152324fca704929e729f9522bbb4794b5518f93a1db214b61e8aa652949546772728fa0e8a93a5266a29275264c15364a2d6469d4929424690a3ea4c41926a7099a7a4e8b035c1cf2769838c9254c86b93a529d908938ce5451d5aa4ca52145b5e652a7441af23aa528b126a99e8c9264754f66e14e5493b09297211e73929b2d07384a72948c9284a52652143449c65164351941d524667a20d35465154dd3d49d294e9112a5db4f898530ed89a0e9fc854310a4450954c7c4ea07294b5624552923a7993294cfc79252292b2a6529a193d9bc641a479a79924cc9421515769623b51a44652458f2454fa4253b1313529dda848a746a4a9ea928e8fa4253a524f31f519bc4755d56c3482855f1a479266964f2a5118e90a8687590c1d092ce30871284a518250ab652984ab192b67e28c96cecad4d61e4f52792a265352d4ec4989248582429425894a4c85509946b05552c4ad295da3cce43c94238825a60c753b2a942ed4d44d1747d1e5465694a6654b294a75ad241253f5196a9a8f31127e9aca424e7a235463c95a52c640e2b5464a120e758e94944457d4d5456186a7a4fe9249913268993cc7489a949e56aa4194a7494a35356a13552588a7089aaaa4a5468f22d55b098f85fe6e5acb50ae4f39116acc9509484534b529c7c236428a96a549219fa3e496764566f077fa1c8e8306b24f369323990a0a2539125d077278e68d2155256c8d4654b4f41033fd299bc35095247fc7d0744ad48510f2ac6f47d398c96aa5a0e26f1949c5f8690617d1aa92a8b556860aac889d439a646909b439561a4ab3aa328a932552b4f24cced2722cb3952d3293926428f29eb04456329d1daa51feb99096d1531f55c84884c951a34a7aa4a228aa524550e8ea242c94a9d129548a9224854397239a9d4626aa693a56ccd2d2229495a8493b1f0a922e722bb3749d4f9488b90851ab4f24a4a72e471a583d2a6865f4eb0d58a3c4183ec8445672832268b4a55d494ea5191e4f4a315c7d1c428d078e876a8c968af5f8c91e0d71922d0723e42515290d4dd1d02851637a3a32c569296a1a9cc4c44c8b1d45f76a0e4e83a9bd4f214a41560f2529e538ea8f4c88ed1c35a4a4ea7a86947534754fc5d2747d83c8409dabd25192b465339529086488e6b5751914d41d945d2d52d83a12215259a83a99e724e65313498750ca49a1476a1a83890984714f5154e5138c837d666ea51138aa721446976ab292ab411c753493d214a74552144c18ddb338c8a79ca845acaea59494654e389159082866696bb6264345192a529906f20c711d6325d493184711d5334560e425074cd3989aa50eaf (by decide +kernel)⟩

set_option maxHeartbeats 0 in
private def bc0_1 : CheckedBlock 0x6c0500020000000000000000000000 0x200000000000000000000200003faa8000000000000000000000000 :=
  ⟨chk 9 10 22 0xa2a0a4a9d2152913e44cb95792e4287da1562164894e913518c9039b04974495a4ed248510f2938cd50d13158a064281334758c55291d49d21449c0c23d2eff95858a6aff2763e5186f2752922d2d15f8ea52a1c0e2610f2b4a52550e229b15a2849d17b94d453935a6a05f22e729fa970d4bc94c7d3514badc3c4fd3352d2f47ebf114384362294a8647c0d4628657c9d28d128fc450d4d499a069aa872943e268d2824ec85284a5a95351a50e2e9469485f692a091e56c8f7f847ccd3752d2f0a2a0954730e2977d8509341c45da5d060e8727aa38e841ca51d8788f0aeab91e9ca7ea4a1c7320cb109fa9d0e8aa8e5253f4554797a8a0d2388eb495166707888511749329d4743d430de0df41428ae498c23186f2e92e348215262b94f4122461175590e6a10de8d1a50f2b0ae2de95a7e9dc0d0f4394e42926a1ca4af9421bd0f41c53cdd3b2be96758684f46f1d483a92a14fca08a29743c7420e8723e830d115588eb0f234aaa8a1423aa1c93a490a3b91e5391b11112a34a63e0af93e5f45064c755e2f90757c7528b1d1c53597d250d15f97887ab95ea1ca4bd94699a2b1f28f0f89aa420d5a378ea4285f27d1f4ecb389e95aa99ca92a8a5a0777b4b52f2f11a498c33f4393a14a5cc7c6f27e9d1f48551851cb53327e2657c9990a53abc185414194ea93069715e458872829da2c7514a9d2a2998a93722c9d28499429725b41c50e49906ad214751bd5221c834952d4d5492e52f2f075359152655e968afcbd2d4cd162751a1275f1d499428551cd0e0ae5592643cd51d5646f54c4e0f1908f95835cac9d829d2e9bd65329fc353147d1a4966b21 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
private def bc0_2 : CheckedBlock 0x2c0500020000000000000000000000 0x200000000000000000000200043faa8000000000000000000000000 :=
  ⟨chk 10 10 21 0x5c44cca4a541c5254a4d893a1c793252f4d52e26d46185276085112b86a0e87a1c6554c741534949697110634682ea6b398ea6216a97ce53350e7a86bfc5c4a54693e0a546cbca3a89374bca509e875255554c242e8a15190a4f9fe1ff1f4b8ff1ad1393a5e28cc99a89c947111d52f4f4f24448f4bc14c798e8ba874250d4a4a554c5493a22868f24853556cb9434794954b4b8c949d134450d388ff4354b445361fe90c450d25f1328a1a64a9a9e51a09e90a1a9e94256a5c8d8c892a332f2d54b44c79216124ccad5354552d3d03a328a39e48725c9a3ed2f2fc749ec341963a868bf0921279c4d52049164e2ad157265f645a4297a27272662ac4255f334ac859a92e3c9424ca3e0b292ab4a1214995053d97c649595a9b09a5055a2ea62869413ed1f3fe7a0eb1f3fd0d23cf21749cc747917c6920f3120f094648ca12ad978852b457e5e8e93c5d25e98c64349e626a98a85d11949c7147d0f0d49511454ae8d61765f031198e8854bc9747c9fbcd110eb0343aa48ca3495c841c52146a6a435523ec2420688ad48b9395e9a85ca14998c84fb048b4691d424f3434af07579a5e8e8bf4754c4e52930a99e83ac4c57c1c524eb252ae2213e97aa29a9570749d1d90887a6427aff3ca7e93d24a30a3a0ef34bc93294ff4cc8454a42145a4d7c8d4960e51c4479c4e3e3fd492253b14b7dc9d074dc44c4c83c847fcbc2f94aa9226475074bd134dcf290aaca4a5e3594689a42994962a25e928d6a0946879531d2272123457e2692c465224c898711ac89a590a9f0a28f206898d6499f69ba6a54ca40c6559cd253cc5411a90d0cf245546898ff2874d2867597897d0ca928e7644e531f84935143518af89a7e9bc0d2f3ec0c681c4d074189bc852f4251e3ed274fccc55cfa35a429b86b89a4a24c99504a59789f265461acba94c54358be08f17eca6f2b438a126b28c5d0faa54a69288a6f1f8ca744c93511a52ced4790a3a4ed0e44d52449591329d52d5d495312a51d94843c642968787aa48d04ca5ce2273135491b1f2961a2b64e9528d4d44ce8655ca193b294dd1a286a2a668d1e693549378cc4c041368be8da390e2274352a22485271f8491f0c29dcb475474525192265a52e3e8e890c662a23d3344d154ec754e91f46532464934b9c48fa26465134e9324592e8d13299951505194cc8d2be9dc7d0ea9838894a50d25c27c934294a4ec667a10e5cc8488933264874e6428d05d4f6b2a950dfea722638a8e53a622745283751d3521c751a4934b9c48b839077f9362749b50427a87528a322c9d25c891e4ab0ba69272879a89ca6b1f21c38a4e9f9d89b5253b4d437aa4ad9893194bec9d8831c55a368a54e82a97c9daa46d2763eff14ab691264a622945d54c1e2a2ba4ec7d0344c83a668f8ea712ac21f354b98c3c8e63791e2faa4aea5b298883ca0e973fd2f5b48929c6f23c4b8c651a1e479453ecb6c4ca4cbc1e62aaba8687a6e634ecd49495a368f2445298fa6c39a2688a6a99a2a94aa61226437abe5062a566520fe8e9b43c1a52144423ea5a43414b57284a5288d0ce25046f4a4754448f8694f4ea90bfd369714a888ba1bd113ca8c81837cfe8e25d5b1e6723aa22349474464e1399dc25112b7418f85d2ba4ca220964c9be8e449471a53f4988924e3e651d5419489f87aa756c269d49398aa61ab1 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
private def bc0_3 : CheckedBlock 0x22c0100030000000000000000000000 0x200000000000000000000000003fea8000000000000000000000000 :=
  ⟨chk 9 8 18 0x29b1f2ac8591a42ca347c972351f2d44ca6a5a9f92d2345d28c25e5a852a62729216a2a7e9d0a397e8da2a5a17e8fa8e93d169ab69299e84baac8f26c55c9c5c95646d0c259ea8fa7a52a761e97a569b94725c6494a8f91e43a360e29d2923c54d1e8b23e55a7617210927a827d14458baa392f414c93b4ad3f1d5650ba95a3ea388336890c2d0a27ceb41283315c8b95292126c2f90a388ea3ca2d2b3149710e8d0da4591e438ea9592e49d06724c5212734143d4722427e51a7c8f90c2c5051ec528297ac885083478850ca45a3d3fac8e24fe8e52cad0f071528712fca721c97a0c7d521162748bacc2c97099a0a6c4d9d47a9328d04baca8ec5089a14833485d3a87538aa6530d0bf25e53a6e8d24c9ba39214bc4852f2151a4e8ce4d9525fd1e264781a506498eaa91929b1524da742fd13368be0979969b136491e44c9b49a365220d5713f134fd371b52185c2415d524592e4e88909787a9c9d2fe8e478652348f09b3a93a46d0c8b1b50f9485f29252d4f89ca52b51e4e0be9d4e447a272727e4348d5489f4e917291478691689cb61613254ac2aecac3d52e54abb29143394c44393e47c9c3093a93a8625ca322d274689922d1e438754349d54d163f11 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
private def bc0_4 : CheckedBlock 0x22c0110020000000000000000000000 0x200000000000000000000000003fea8010000000000000000000000 :=
  ⟨chk 8 8 15 0x9996a7b2912547973210fb114dc4da22909352652f49d4b8992f8c91e5484c91a548cb131528f2e433cf63e9312126ca9949724a45ca524ca5b13215212a4793783f1e51e4f48f51c2c4696d4b4855353d2e49189a5e95a162a50b2ba4dc7d5494248994a325cb6aa2a192296a7a0e2970754b984992a61e49a3c1ad131b52e48ae63217ea928cb1a5d474fc8c83e9dd525199430952a192e2ba2fd248d0d2712963e44a3e22f713285a6224e32c4e5254846a444691f1f48f48a643de6e94906a94f632c5 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
private def bc0_5 : CheckedBlock 0x100022c0100020000000000000000000000 0x200000000000000000000000003feb8010000000000000000000000 :=
  ⟨chk 9 7 18 0x8b4945a8d28c94a989d4892a49a91d2d6869395b0b23a3094d9395a909321165abdc9328cad2a68b1f24f2b0399ca62a589fa19434b987548af9469f53c4fd0c28e5a498ea4c90a90cfc7ba3ca5aa6169593f51434a7ea2a65190afad4c33924a9f91d5567289256a98fc3429c79438ce4fd263e8339354fd0d43d2d2710f135a89cd3c8f45826a6b4b49d1354aac226a324cbf27d3f52d434688929d0a958ab4b4558899853e525165f87547a565192e7d29c7110f85a865f85fce5451a55d8f88795827d564f185455749789849c4e4e8d5a82353e8fc4d2b23e0db2d93a568b29c47d2d93aae9294e95a8e87a5c26d2d4fcd6a3113aea0695a4e42c65321a495cfc7d28cf71ee89a8b1f0899d63ebf1324991a8f13923d0ea723f0f54ca410f25e8b438c912a5844e8745929529f9614851914687ad29091e2d34b51c1c48551e97412fc942ae433f85855a867aa4b0b28a35a8e175524c90a4bc4ca29470f0a950e271994861a7ef714b23def4f26a37a8eaf9594d54329aaeca50b2353e52c4e4e4853f9584cc942fd52428bf3f4a51914b2744c939432116593abab48a1ca53256e3226d525f94652d163e9d (by decide +kernel)⟩

set_option maxHeartbeats 0 in
private def bc0_6 : CheckedBlock 0x22c0100020000000000000000000000 0x200000000000000000001000003feb8010000000000000000000000 :=
  ⟨chk 10 8 22 0x27c4886725cab4bd135aa32508ca38a4c8f2a44594d2d47d224ba19c5aaad1f24498aa4a8a3d26c503caad128c8ab1a5092244961a5f89cd04f28f11e711413c9744e4bb375a88c95693508bf24c52c938692f43cbf559755204b9e5134dc8f24d279e97f1952d2f06b85c2438c853a11698a6e53b1421edeaea7e49c2d820dea3916b508f40d564fa24559215766a81a329111e4fa1455a5c2161a2ea328e9063794e4baa43390940d0d3885d04341cd5274f9561747d4d84123c1bd3e714b9471bc9f4288b2fcab54a744fd4b629527b88ead490a449d0e2970e2a90d28530626978a393654c4e122d64e21c62cbd4749e0606093cd64293b130f5ada7b3f14b4e4d67bc94bda7eadc7e162744ec0c4f2151e13ea8952f740c81c9d2f8ca4e527529689a5e878713049d176a228c9c97f0d4bd4524d130309be73370ba9d8f95144c21d1e899464949317ca255ce4bcc86162333724e1218a8f2f227f0b44cbf28d2f47e731d10785c84f71129d11e5192e488d61c92624d5623d4e0be45aac8f2458a23f1d245454ec644847152ca34e84f484a31a51e5595b099a88f94e87a16978ba89ad47a91e0ecbaa286b425132a25d25ce21ad129d13aa303ec0e6ea1a9e9fa5697a3242a1e3d506a918ac108cdd4f7486164945a85d4e84f42952a59ee60d3c315eb1f119aecdca8a3e4fc9c4fa5e262caf5958bca9f1347cc14c48fc661f3511f549464e98a2a4a322c85304ab11697a8a5190a9d1365fb16262c286c4d4f2a4ab56cc587a061226b2fca32161243455a1e51a8a378413890b1328b2140d4f4709d1c4851f53151e1a5f44797a124acc190827cd69d16a4ea3251e5e989744fb0437982a906e971ea2fb4d51d5752c9f32a162613af7484852a51e9394a34938f724a9383d85a569ba76426287728e1375995a7290a6e5d24c23c7551e9652e724989dd0e429fc2c10e93479473783d2b27ba15454e64ac509cddc93b590b25d459094662c7e1a0ca45c352f47cf79688d4b45f526a3c7d374ac5665a21442a972d2749749ca989bd489aa247c2e97351a3ab22fa8fab227c4c9d2458a47c7125c4e9bc8f0a28720c28e8e37a9d521a4215ee22d1e549749d8591f13c4391f3151351c9e911f49d0f7a3aa448a5d270d27e9b8512147d20c42994972448d43a8703948571169b912acc2c1b652a19033061611e5554a9ca1cbc2a4aa4495d28c2b739868914851f0bb58d608947c2eb25d24e27982af8c18f92e97834995135491e93077558de564858755655b24e96790f32f43d1f44d5255cab434a4cad3b0aa43a5f372b28f505162826548b14314d65647942cbe08f4a53f4ad37a5a5e4ae4f592a4ba11e94d2d2149d1f2431349a763a2731f23c86bdc8fb152714e89c749384298ca94e92b2748513aa9539295bc93cbc86ced8b5923a21cc10daa32e42e652850be4797297539136290f9790f28d034ad2747c2fa4f2f10b214e9bc18c857b8de434f74a51d8f88eaa51e44e5e938ca6421c8f5a90a4ec8f26a9d8c89ca92549851912153c3c072718c93254a7441e32b94dc10e618c8af94f39a693244c363e4653f06f9680ad5235cfc43a271f27ca39c89f2ac35c651f90c3484a3251a42b920e8ca3e5688322d27909094352151a3c10aa344c84cde3229c3d51e422ae4e20d1e9d8588f28ca914389a1aa3a5649ca32748d2668b2127a968a7216538e22d923431dd371069ba3e6a8fa7295a4f190eeadcbdeea5 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
private def bc0_7 : CheckedBlock 0x800000002c0100020010000000000000000000 0x200000000000000000000000203fea8000000000000000000000000 :=
  ⟨chk 10 8 27 0xdb2d1fea5a06207294463a8789790a74a0a96889fe87a5281ac48882bcec2953b4b2e9ff0125a1012b52f454b62264a52a6bdc224ee5ac6f81a229091eed12d446529b89ca5dfe17cff4e52125690c3d1f26f0705f8192e2bc4d110fb4ba0687a3dda21ca325d0f4a483a871111e94bd5620b6970f54b91d29721a897cb2a453a055438de890ea5f1dc792528b1acff1da9ca86a884495d56359214e5fe97306a32522ea44851ea489129d808b6a5280d44a1ad71f2522247515c7d1aca5b05655748328c9da1c4494cddee8d0b9445629485d275f624c9d08d948b19686f9cbd551899fe5564a23412f4988a829c939898a54edb451c8f2b95611a7d21c8b1551222c974985f358635c94a44d2242cb6021d55b3d55d13ab08e2469fe42c95ef27096c4d11485417a9fe44e031510a618d241d132bcb121e664e5452b63e5ecf53e83ca751f7b8a51f545087a2a56819ee8f7682bc0d1f44cada228f897514fb89bb446a26f594955505451413e9da5682c51e8d554a5504ad8fa273911150d27aaa9a61565a289da0ca6022c2653fd012ac8f1f4ad037d054a3ea523c9ea9d10764a2294bb62a2340cd927d44c751492e8f289a4c565493c84330cba23d5e9d8eaa4a394b51e0e4e5217ba0628b655c490cac49d0491054ab33924e024899276a3a3b66e06f31d2e4a474ba245170749cf71537bab6929634955b10d1d7694337c3c76a029c8df030534594b5348b4748edacde2a65d648ad49c551e0a30343c7d9951f44c155922066f47816c543d50f132270f47cca1bc6546a2c22d13819397d86f8fa1e80aa48aa1e89a4a8fa029122a4551d3b424e726523491898930b48d244ed8f88f9291387823f2d2ace602979483ca4aa1c74485252e86724cf3070ee94a3a92c3c588731315580a4a9bc555621c0fb9ca1e269096187a3f2941d0a1230740c80c4cb2c3c7ba52498d64a4ba4a4931ac9097697151152ea265f47944e929088b8394b87c741463a41c4335a0210d153d46b1e541484a2c3ca5c04be6f4e80ed0f2149d51514a957442c0c90880d8e821765220d0e3cc5447e92488f2a2a428a9529bc747ba528f9253b52951d4f5245f5551f536422c7414a62a43c35a245317e3a234531ae029715b94a3e25d07536428a83cdec1ac8943caa3e8be3ca5d372463ac97fb1423a972165215e51922b94a4a9215da4b449aac492a479214c96296547c8525c6f4e82b96525d1f6f4cc932ac25d26b90b1a4eca96c7c47aca51a3a8f92e3c90a9d2ca8f90a6b8392d23c968ea2232d234d64b5260df390aa3792e8f7692d4298156d949d808a8bb54124e8f9daaea2a9293745435abc974b4cb2915742946214a91c53757a7447cc92965a76abab90872aa3def19 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
private def bc0_8 : CheckedBlock 0x100002c0100020010000000000000000000 0x200000000000000008000000203fea8000000000000000000000000 :=
  ⟨chk 10 9 22 0x89485134cc872c48f1ea0be9ca5c8b95a7e51a26570ff44d2e43a5299a9c54e5a9fa1aa5a7294bdc90a8a9588f9494611701474a329c5f9cc7c9096b44e024063e2ba8f4a5ee169b5c95fe44c0e5299289e2b91e7fa1ef72c5014b84b95c41a4a80c34c1ca50343d461ff1d22699a3e92a56819297f8777b925329cd3a21a975390d495293dc7d0c70f29cb094ea3895c3c7580a4a5150f47c44a93257b875406524ae3a970aa9f656a297d948b59874b4064a2d7451f6665254a43e3a9d2269991e9489d4352523deeaf0a2c7d2e25d3a43c9d58a3aff1da4ea8e9997d579ff0338d0c5787fab7254b4a1a3cab4a61e40cff126af9585148f92a52637b816d01578afa79db0d1390e52957d0c96d7cab8982b9bd4157c8b4548f3fe3e9b0879f8f51c45f0d20ba869e487a591b014748f0634391a3aa723ebb420f531f6928ea73159582968729c8f1f6072b27f013d65245453a8a348beb11dcaca8a456da872be439f417e971d22af59995f05f5c53a1bd453a94e794a499a520b28da28e2194d21bceab10c686885948e23ea8e3e203330e2afa729494f1f1ea52a530d7b92b20222c7594a3aaf27228a75a1a1a43c7c5ed2b3b6b28ea665f89aa42be99c7c4a6fe4d9254696547a3ef590841aaaff0d62e88d4e83c9529d29a54a528d2fbd49f8a1a7f5b2434f418e21ccff126bf8975b5ea9c9525f50e8f0d09d94a9a9c9431a4e2a4c7c38a8f2d588b6a5ca923445477494931bcf22ea5247a743a92e1e4a94e94d469292eac6964e5492067f956a2d044d92f2d09ba1a348f08f1ed5447e525491ab5894aa61a498499e55656c752348aa864fa922ea1a929e53a21c554794e91246c3c934947547d2c1e55a4288f21d366089702d1cc9fbf8be6b23c89468928413191e794ed6602182949cc6514d4a5458f94c1b52e9496d505fe2bd0c3993e50916a78ae2fa34b5a86ad0e72d06b12f392a4571dc752253f4b6b60c71f0658fa2cce2e650a5e8623e734fc34a290d08946bfc9b17d4facc9425cea928e6469062b8ad8f25f18d1f504ce9d2962b821d75823e95a0c725484ad4e941145529689b45a3dee4a54b28e6f57ca3ad626689af95a46c7c2fa3e47ebe9d0ceab0651e8fa0fa38e453a609569f89c9c3a94e514a34e89f5593354d1e8682a64e95d9496a921be269f87751a870353e52287018f8a2ca49cabea995242a522be865669f3311e4f847d3d5f54ecaa0a8727106a1c3451c3ca48a350ca750447ce533b2c7c576524ec94a2cfdef192265494a9f8fa525014b5074951f50c56abd214790a0d6a3d2d1f1ea8fc9d5d04951e2d2baf52969e0cb134855f3323b4324e8fcfd3a2ac8f29c8d29614b4d5b6430724f1329289c04a790f1914b8094657a272d116809da448d6ae95a8a90744d214e9155782d4286b3d5463050f25a9852a9c5091628d5f8ea264f91e2c5131da51942aaae253d2e3e504a14855f3946490834a0690d66868fabb2516221c6f1d45323d164fa7e4ec9c209363b857d664a2f86f4591e57e4e9fcb61a48428ea9ce49d90853e2b2199c1d0150c2ac8540499a026940eb28ec9480962358ea9fc9c8693a58c7dfe1629fa1c8b23c9d28d0f2b6b986b4e55b29ca386d3c9f982ae91653952a493b1f14f57a671930aa5c940cb57ae832ad35b576731311a388a7d2dee9ca4229a4e91b4b147031ef3f4843ace4d743085ad8249f55922d2735a7e87cb6530b (by decide +kernel)⟩

set_option maxHeartbeats 0 in
private def bc0_9 : CheckedBlock 0x8002c0100020010000000000000000000 0x200000000000000008001000203fea8000000000000000000000000 :=
  ⟨chk 10 8 19 0x224c52341da46d2ca5a3c76bfcb98f876a5d4928c50d415151f1f4dcb91723795f1396ab301032b077faca96628a8a164ed0b2148d2a5db4b8f95e968a2aa42a34595b146295228b5f1396295249a9cb9ae6971f13ba5c2e830d1daa09624793a29b3b959479993b9b91f2be53c8f8f8fa4e95699d04c94dd8a898871bd0d504ab23c3b4a92448b21e9253a6e8988923c9d57cce162a5337fc54282ff0de0f49351cab27682648ba76d2d8a51a26244a58a0954da56a1cc92349d0911a45523e824e626ae9d61725097318f2b38a324c39a3e9d29c299d55221a4b537285412a50e928f35921a478a0c348f5395223d2629cd6929574b0ba498de479d451a76164940c6eda5c350b4dc194a78fa7e92a6e15ced859637f916871e475468a74948d194911e48b25c1c4e62e8ca4348f196729b8a3d14afa74ab25a92a3c2c70d24a86d1cc98fa7e49a6e1549347957393cd2d8a217430e6a90892755f3722a57ce4c589c7418e3e58880a8a97a8a6615c9d434215224bd347d6292d4cca50913a8ab43ce61574ba18732da7f9263d09d31a73453888b43539214871f66e2454d1749d92b1682282a5cad43174c94fc488e24e9569b8797f8378c47722d372ace7478e8a6abf411571d1ff378a8632ac8f1c432ae4af1ac13d4a5187514d220f50a3495e5d314a391f2ae725286b1e4a39f947578aba1c3424e1a629f4c92be49848a4d72a694a4789f55cb45593f7f9153055e4e51f1d06e1f87fa2a3c8ce731f4a55590a57a3a9d116378ea5393e929924789e8d85c84809531155961a5acaf214974e8a74358b419082166657a7480ab48d2430d14b2d01ce6ea7d96829db16b22bcb927c9d8993f0c5b28ea55a1a4ec2d3b24d1f8e84eab33b494a4a4a96a3b1321c2be16548e69990a9d8439168eabe27374e5db19 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
private def bc0_10 : CheckedBlock 0x2c0100020010000000000000000000 0x200000000000000008001080203fea8000000000000000000000000 :=
  ⟨chk 10 9 22 0x1152741569d929532949cc5141a3a3e1d51d929628ac3c26d1294c344698aaba323b4a30b13b66e949564792662c552715b225464998a56a4f1324251c6672fb21e09fabf3b4de528998b3986a669385d0de9dbb4893ed13089ab9f651a864b4af89b049d8e95f1e4b128d2944d1d8a98321aa1a765593a479834e51362a4e99c751550424e26518ed44ca3468aba194562ca64a4e4c918289ccd430deab9262b25d24cc992ca44a592c58cc0c1b48fa862eab515485628ca4a43c5461a21ea19230d275273cd2c75052ab32b86a4aa1a4e51d274b52b2961e8c93950c9d28ab12963ead1775163e8c88cc7cfa071a1a970f4fd3747e4aa3a0826e4aa32872116251a4a60565a1c7c9085c95b43878ad2863ea8a5cce63e50d3f9295e15b658ccedda4ed43297250aefb16251a4b15484a0a760eb39a294a29651ce5432461a4953a2a345245372751a2c51e28d731fa68a2c86263b53f08b90a968984b491a6c851343d8a15d5251b052506dbea7689a06aca8a468235da96c7d3f27caf23d8247e4b4316f576b289a4b1910e23f1352ebb2794c0414b1f80a1e122ada871f43e4a26f258a89b07352e1e256a7d0d592b2c52e94b49c94a5464a9868939d43998a9397447a4c49c653a3150d454b7a668795ea592e9ca2a9bc952b7693747c8089f43d1f46b040ed31cad334dd1f44ca346c94498495655d3b53792a3e9fc640d627a34329368511a9d1f52d89a320ed8c9ac9b2a55e3b51e14689e0e3e4e52f4328ea6c9ca2a2ac994bdc545138c8af9696d4b41474724e0213e5c91f01196434d0358df4d80a329691353c851d46f23d268fa863eca43c95628e32a3a3e89a6f1d1434048f908a714eab215572e46523e5aed6094d0a78f827a9a8d948fb0107980c85190ab7aa269bc7496a2a5052147e1a0ca37a1572435032254a404a53e947295378e85312d9daba9b9746d948af47632a311e8a880a3d164994a06b8acb55e5063e8cab44f9134dd1f2e5128cb2415f378c98250d1d519724dcb14851d056a31490ce7660ae63eed9c8558b7a1b414e54d27cf25cd2d2128617c45c354922a9d90a1e5ca72ed24237a729da3aa3942a0abcc92d33729b290ed489064283291a9f8691609fa4d0c5f0aca8e9f43d272ed05194e8ed55e6e43526232a398c5122417ca14f90e9b936ed22c38a4d5e1945346457a4d0f4de52f710e53912948ea4ea2a90916585414e4a6d2cb9485192071d2fe449223dd1940d3a2746557d64ba5355d15ead4a51d49833ccd432bc1d55e4f2d29b9439c89e579228aa5a99bdc15b599ba3e87769531e5928f25a18c575055e4f91a143214bb413b53a4e65218e6ea392c2c7b8571d46f1dc891f52b1ad7d5554543c798090b0406de9ca4f7f2e63f4d4de424dcb6a432b42d1f8e95f49d0b47d5a8a895d449b49c4da4f0f09c9226d1cc792b4af9bc2cb4a52851073329a93a3e999518081e6ff2b4ed1f4dc17d22aca35331758a314a2a3d3a1a446a7e99a6ec510a9ca6e9b2f73b769532929dacea994c93a664ea3caf85c844988726c9318cb6a351e939490ea4893a2ed053721442d6447d378aa6d3f2345a5414dce527ada662e3370695091a4fd1c9bd348aa67292f6544a7b998a4e848ad64f95e4e90b0d5b68e93d0616f713749d336290f244af1e616a89371d928106ed9cc343a9823993a4890a514af5269a0979c8af25ea30d27527a0c94858579695c6a24ea7eabc3434c2e4a3ea8b29a19450ba358da389014ad1f4bce562ff (by decide +kernel)⟩

set_option maxHeartbeats 0 in
private def bc0_11 : CheckedBlock 0x100002c0100022000000000000000000000 0x200000000000000000000000203fea8000010000000000000000000 :=
  ⟨chk 8 8 17 0x40c968ff3e8da4d54b1ff3f06f1327e4f09e9ac9c89d0c43c3c16eda41cbf1de972f46c048390644846a7cff23a9a8fa2e8da3f43c2c1f51210c4fce687a251a40445a271d43d52ed11210f1d484ea9a8ba174f296a528ca9c3a8c604343d2c809e4ed46857d0946885a361e938ce97a1c17e62859e56a0bb0b4592e21c7902ec050b3ea1a46a243bbb55213125cf23aa0e8d22d628f0d21b4b522d2f43a2a4b88ccbe26227197688d58893a341a60289a5e8392f31a5c9f3cab41364f9e5620f2772e89f848fa9d (by decide +kernel)⟩

set_option maxHeartbeats 0 in
private def bc0_12 : CheckedBlock 0x100100002c0100020000000000000000000000 0x200000000000000000000000203fea8002010000000000000000000 :=
  ⟨chk 9 8 20 0x44d3503fd2669428eb0b1f4a346436a1a4044c53ef74acbf4bc8924cc128cfab51263dcc91fe898a697a4c22e1a648fa76a3289a5e874288f9129347946a921a18c89992a90c71f2160694fefaa906f56d524bbd4ca98c347112740eb32d2032f428710c9848d286a628526cdab11594993e27d59464a92e8ea848714649326d4342d0349d2f2aec32a50947947225461bca94251f44c7321233a3ca358a74494e604daba5f5b1ff012af131cca2d0d5247c4263e7a994bf1cc86a0685ac6ff4944394f2b05397eb68186912e53994ff438ed7b89f2750d0d684c0c751a5194c49b0cb2b5f843afc4ba1a4ea124d8d23f89d5c4ba628489e2129d25e4a5496253d0c5892e2c5317fa0284a4a08f09105655553a7acbd0a56c89424f54bca28ea87a168fa127a9ee44a4e9d4c4404d244b048690e278d22e90b3de1ea90651f5098f839bdc2097d0f1a47d4ae0247c75ada5c5aa065489d2d5092a61ea18eaa721257616a2a06a191f7b8712245940d3a1a58230e5e2ab434bc951e12eadcbc4669f0f06d80a129fa9692c7ca78aed6e1e869ea92c2c47e96aba7e81d0c319168593e4ec4c1b512388b281a3254a9d468d (by decide +kernel)⟩

set_option maxHeartbeats 0 in
private def bc0_13 : CheckedBlock 0x100002c0100020040000000000000000000 0x200000000000000001000000203fea8002010000000000000000000 :=
  ⟨chk 8 8 18 0x11d8592624cac91e87a5ca3133a285f11d92a3ca34feb28fd351a3d4712b4a34bc58926569865d0f5429468d3188d2da9abd51f1ea8f4952f515493a9e44748da1a4e9aa5e20c90a4ea54ad354bc3b5214d4e68d11f3d61e4f98ebe8910a2874d3d513242479d4a52c53f85a0683a2a0a2d3cf34b042d0e4ab894abf115a6ac492a8b139988ea6a8aa4aae91a759783194a1478329cc3a29257fd0e3f090ca4983992651528a78eb073d45d14e1f96231881a9cde40d26186bf579352fcac7703ecd6e284c7c41c9c7fabe29475a0a3f2f4284ce9a97a563f17e18deea2a3443cc68a8ca8fa12a2a5eb11ef2721a7924d1e3dd5aa92b6a2a0e76885515079990d8f8ad514afa8b330853aabe2e95f52c9d257b856d14858988f90b5f5181be7e7d1168d30c594eaaea965f19 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
private def bc0_14 : CheckedBlock 0x100002c0100020000000000000000000000 0x200000000000000001000000203fea8002050000000000000000000 :=
  ⟨chk 10 9 22 0x27c13eb2a8c87469164b96a509366b11a4d90eed1011c4a34fcaea90794b9521bcf541c83d1d01054a34c71f1e54693ac45a94aa705ed3f191e4a915276c1d1a7512d4f83ca1c38994731a49b2a51a11aa94c4833e8348ca8d56843c05195294915e834bd2b2b45d1e442cf290c94a528a5291a5a8ba3cc0418d0f151c48e91a2e85d2b545808f238aa5260f2a91c5191213dd193891685a3ea50f7548a987a32a1a4a15b54a1ca6a3ef723f0b4952130a354e41c5d0e25250f43a2a939ee85a945190142d334c6be2030f1472542d0e8d2164b4d2389360f54a21cba5490943d014b42674b43c9492cbc53a5d311eaf746d4d122945924c8912d529ee9090e8fc2ca9912139a9a2546958614ba347112f2fd33afc648e8a523ef79995323656214712965e474ad3e88795a512344751f278e630a1f454650ea97690120ca321d2d25a99a0698a568f82494c4b6be7aa0e98d4d093190e8511238a8a81a721eac943d2e1645f0be631ea2ca1d5217e128d0ca4b91aad1353488e38a5a98a564d95a8b08598823c3d5a939e56210e6094f1f0e64b86d3256a1b54af716a4bc04a191aed20eb1044a934b4ad0e5757e8c8f293a629787d09645a9479234b57b8710a62a4c52b49d622d4b14b857a948d4c49776d4cea8f29a85912368be3e94e8084fc044963a4e50124e8ec947b9f526a1a3f0b6084851f85a4f4d1f43ea850a27d4d388712151d1f48903ccbd26429d4565262d63a808fa8754845c7ca750d0b136f710a5fc04a1a3b2f10a2151d44a16499010858fd34837baa54a2a55f50c2d64a47a7224c7125cc190c7c928874d4711124fb053f23e42a1c2c538a59c8ea14d5f988aaa3e8a1d66a514a1a18972255992bdc294795a88547d824b875063a191e4d64ea3bdd3f51553011438fa020fe8a18d1e1ee80aa50eaacbd1a4544b86940428552388ca9392e36cbd26871e42fa4a61849c7c1591acbe8d3c8af47c613486954d34a24942a66635c7c794394af7569575148391e98d7c6d026a6a854691f136389e46d56849d35adc7d2b405312568fa6d2e57545215528758bfc9c9073184b9c4ea04da3ebe5fcaca34fc38d0c2568950d1b0776824d1e5f83aa4d372b50c25c87ada7eff2be57c894e4a596a8b138094b046ab4b122697314841168daf95f4dcb4518ad9d6865690f397b8a71464795a4b926404b12b4a30e250a251b392be1c49f2848529cad30cb111a3aa9673438f8b506b569e4a115a2e845984d206b3cab60252d64528405263cad51e8911a319392350a8f912388ea1d51e1c4ad1d48f45ac64e2e23c9d45191e2264a3489f22e5a93a7e8d24c195124f9263c8eaa10713a96a215464788d45a94b89274b428cd67922d39acab44e51fa69594e48fa84794394f4791a0ad52ce52d45ac61642cbf02869f5b295439384792ead295418fa7ef70ad9ca8e324045797e478f28fcacf749c49dee8991e1f48529c8f4688b0fd4a23e5118ca751d7c17dda56cc33d4539131d20345295138f852ce53f05f29d0a5684947bb42b6be5fc7e562148f93a1c1751e24e269fa8634cc423ca52365629b274e48d31845d05454e4792273143ac44e562499073d4a98de5f8be4192653a272b1072714aaf0772c4a721c694692731429d5530d (by decide +kernel)⟩

set_option maxHeartbeats 0 in
private def bc0_15 : CheckedBlock 0x2c0101020000000000000000000000 0x200000000000000000001000203fea8000010000000000000000000 :=
  ⟨chk 10 9 22 0x44c8508f5ccf5351f40c67d28eab4952f50c9f5a90a48c04a9202979ee548ab06f97a8a8fa06930fb27187439e93f1911e1313c91ea96294217d2f0be90a5eff44d450ae85a2655a9693ca51f23c45aa5264f8fb24d3712240c89a4d3719d075050f09344a3c41e8319226a76285d44d0751c929528ca728994783a4247df53785aac6292647853aac9fa4d4323c55a260729090a4c7962a3e24d52155424d54e51e16ff3ac74b5a0e8fa265b50b1ad461123cc1d561333fe0e796286144c559264dcea2ad230b47c9b91e97aae1c94648926f78c82e275b5db4ac90e1549f44a424adee484794994d8f83d5195d3aa3c91049a172543c6bac91249d515490790bfc2792744d072fc9f17cf2465528791226e792a539224349f47726692ab27350dfe24d22ab808ab26e478793a9267f81b49f28c73aca264a2fa3339073acc85131397f8ff49a1e8ca163ed4689c7c898e6113a3a0e85d64f2262798ca1e2dea39e4777f89ac951334b163a1feb0c74874bd0f52c9bc7d2127caca3290a3e4850f4ad1f2a51ea18a3d2d392a54d4b54547e5f0107322602ac98a92a6b130fa23d5bac89f8ea3e2ae428ca8689c2c0acffa19ac4d632878a8a3f1343d0b2af1926685a26a5a8f254c53ef710b23c73809f689a3a81897a3f0144d0f40ca19bcd6a308eaa42b49519978de4f84049ef747a4e528d1fe53c8f878a4a25393886f04f21e4a8fa7aa0a728f4b61689a3a07196a253d4c49a9d652225134a5354f5315c8428dea70855388723cc65ca3a8fcd5865184ad4b43c1d1f4a44a6028191d83a7216c8344b148fa422b51f4851e8e92296c2c9ac4c18d0b3aae5262b49890f44c89a5b0b3692d39a24368e71d12585a26878e7211414f83e8ca8985a45560c2349272514921d12ab2833747d4211f499563d1123a80ad567fa5e751f50e3fcab2fcba5187d89c7447d2640c97c3d4328cf712713288fb2954925405071433740d0b2de85a3a908434fbfc90c3c5163a85a869ba5681a1e8f085a1d2105527d2d0f40513558ff4c44c5258ea6a89a427da1621ca680aac8f39827a1e6351a245465697a7226e5728d2f1f44dc8760d4724d4b83db63aa909e2f72f54926489394f8b4b0b45a5aba2a3254ad1f50c9bcbe3a14647a5f254ae064044fd0c6b24d4f47d2f28c97c96261c557214a9574a37b89293e80d5d2f296a323c51c7d2b87ca51aed (by decide +kernel)⟩

set_option maxHeartbeats 0 in
private def bc0_16 : CheckedBlock 0x2c0100024000000000000000000000 0x200000000000000000001000203fea9000010000000000000000000 :=
  ⟨chk 9 9 18 0x2ae8391e87a16c547ca30c247bdc6b11e3fc8f25d393c9522734d7b893898105fe479e4694e50e5183cc3d3935c04184d70910997a724bc51499017b8af09395cd3015051924c38883a0d2680a769ba4e872b3138683f4049321d1e40433a450d44d56a527425c4ba9642a1f254c53744c87a869d8489ef2550e56496270d1ee99c2c27d2e8a85d4552521d1e9ba2749348872968990197a4c23e6a8d5488f1414395e1c5152c952930c29f0e22ca941dc4b9650e979468d9c93b0f78fa569bc341449320ca3afa3c56507afa741253a98a4a9991e9f1414eeb65048f1942365e9f95e9283eaa4af9c95d3b9ba1e322724b9649108b244978cc4d56ed087a5cf2348a31244de3e85a9a439e51e13597a5a9ca0e7fa5d5605f479442d4ec63534ab46897d65354e8348f28f0a092ea690ec526d2742cf2ab0a142d2f41c71438abcd49b49d2eff2762a3150f13b28cd2a0a1646d0c4288fc2d271950e4793727a9dcc46344d4d5050b47cf3398684f8ca55c1cff1e49b262a184f9e44da74854dd0f9ac4d3b42ca393a85a6e2351e4dc7e12b1 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
private def bc0_17 : CheckedBlock 0x2c0100020200000000000000000000 0x200000000000000000001000203fea9004010000000000000000000 :=
  ⟨chk 10 9 19 0xc65341c4e641e2a42c953a34bb490a12224a90d67380818e028f92a3206f85a1e7352c85872a38ca48c1d1f4bd3a09ca9c6f86a333f27c9d2732543c26f592a5124ea9a8f2722ea6e478e29282ec34711cd134c537494bca6f094494b4653b1f8e9190391451f216329d21c6951423d352ea3aa911242cc4378e623cae97ce5da0872263f09217013d4c1bed130aa9b8fa3990b41a0289aa480a3a47813cba891bd528c8574ecbc368b25f5124790b164711bd4e0e5ee28e7ba7ea5a1243e8a2fe267315747a1e9fc0d2f4ec96528d0979a471a686d9d8e611ea94390d48939468912363e434468b94d4a339475154bc12469869722728d434b98092297cecd625a9bcec8f23e9ba1d0d4552113614443c2c5d23d374546b8e8879082c2a5944aa468d61cbb5158fa273915247c3b4e246a1cf7478d68acbd124d476a029da1228b41485098f82bcd73b485378c945150a240c5151ce2214894651b2f4ea94196268ca3e97a2a195253ed370fb90ae42966b1510f97bdd0313e9ba3a24b5d47c2c3693e13d1343d0346ca51247ca90ae7d8a5a3e8c91e428de8d2a6532f0ae43a7642c94388da42a3e92c1caec2cb976b24a0a26908a6a9c35cb49d121a690927d0f274c7473b66a514b99d9524dc9d21ca98a852d21a09dab92748f51421682a2a62a91da98a34649759dcd63e48452e6a96d348d08d27e5a6326b3b25b1526a8f21ca3cde1628ea52e48f5153708796852a7c8f2a50a9888336a6b1525a21c854fc4c101428e28f52842c05729895b8483f176764f68a0b923e028aa949e8ca857686523d355153b46876a1476a6ca91da8d1365d15b42c2c3690b1aca92891aa586c7e720878aa5a90a128f0824394d10f153d5314849b98d030c67bab698c3d1e08f9a98d7284a146d0de8f83b4ca6f1c47947a268d085848359c5728aa765e3245cc7d131740da538f8acc045cc7cbecdcc98588b8986f23d1581a154507dc0e7e47a260a7a3c7c38a3c5753d1384a8a8d25a2e8da1b52144d0f4044263e45a1e479551a4853a8acbe52b1 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
private def bc0_18 : CheckedBlock 0x2c0100020000000000000000000000 0x200000000000000000001000203fea9004210000000000000000000 :=
  ⟨chk 10 10 22 0x5d049a92b54493a3163224e124f51f514f54250312f27d6a5790a5c8c34e92eff18a97a328f93a93126579230b21a2e816a6a9d2d50d42d264bbde527508540d15485194e9292e442a751540d260e25d484bf2251d4f92e13e5c974f7488972fd562450eed06f3fd8a1549f8f8ff4266623e9b465094987f93e55858d27910f276b27a8799889d8c839d2cbf43d2f0513ca749784862c0cc18ff12c2eb14f22cce50f14b44aa28f97f0924d2f0a742e129d10362a5e3a2248ca748542c87165da34821655ac9ea87a12890c2590ae2fa4c258bb2f1cc174bf39912a59ea3fd0312d2f848b29d13986a3287a969794a348f845a241bc895ac74455226292eed25e4ba1e8d7f9268487985b247f94e1f56a3492252e128c8a724254bfd0a21c894245861ea93148516b3ca5d1e3fd2b44c9dc651f2d3452452f4e8632d44b90642d5948497539599b91f42d3a8d16a628f2468d229d5285a4c4e837aa253ce49293aa19454bc9f29e731f46846a428911a9d49887525138588d42e3244c871a552718e84ed450f09a90f2147e1234926854351d0894e66aa694589844cd491236421220e691468eb4d8484851f28a827316f4269a42a832f40d3a1a5438688929c2d74ba1d2541113398e8298a9c443a728090123a3a4687d235414351f474e2235414ec7524c49c346b47cb9428436422ba754fd7eaca275f0d64cc5d6826b5451f215595fced3b1903d2e81c63b1f44d594351544a3229a8f0ba8c8419c4ae37a3aa3a3ebf1dc3ac4d3a09d3aa3a8aa1a5d21d26a929a8ea6a9c886c64506335f2e54d90a7623d59048d4d594ee1a5666f192250f0b528afc643a93a4cd0a50a8a96a63134e4358e25c818cda9d225390a6b915e27aa4a197a4c548de538ee4f889488a8c4cbf27e324652696a7250c4e63295a3ebf42d1317f2d428a08a28eaa41d63e99c652d47a940c3194e92f2744f4b89d488379d46529c34952ff14a9d23298c350a1f45d27473214754953125d1e8d1fe4491e10b0d3fd454c48f4693342c910738ca2a0fa86c6492851138c9c54a22411c9e28a3285a965061a7121a28a3239a141bd0a931f45d02b3a90f47a8a8d21a97548591950d2a542877681950e3a9da912344690e13b43a16489d489484e6850a13162a4549192a3e496163b51d14d5250e2c3394b94a46cbd0b424e2ff0c652e4a8a8871519b8fa99aa5214943ca5d1f6289f08e9bcfa42aa460d0e8d1d4977695f1e6168f071438f2930dab8aba1e5211d616a684bc4ddab9649372669b9218686f96c2c49a3439c248f9fe86a1246869499c41c4554b616628d23ca3c0c636a12b93885718c62bb469478c57f8ea11224341a18ea34a1271868751e50121d0d21290a1a534ed4b4c9399c448672848e68f46a5c0d31547880c7c3acdd1a7fa8a22c8523c22e8b3903990a348fc5518d1e499164b9122ec55da10429c9322ce23c90a18c75a3d04528438d2a2d2e82849395054f1f11a8acc61aa90b911e5492f2b24ce29ba1627c8f25d579a835cbc9751c1e69a1ccd47fa345cc2e4211e9d90a3a8c632aa4798a80a28b9792f8f9bc9f25c6710d454a2cd4b494b2f22e9a7109797a869ba3e8f84a756226f0b454911a421c45c2c692a92680912a510192a3a85a344991a4dcc524e3a87aa4338a95fbb453a5c328ba2a9da4685d54ac55707 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
private def bc0_19 : CheckedBlock 0x20000c0100028200000000000000000000 0x200000000000000000000000023faa8000000000000000000000000 :=
  ⟨chk 9 8 18 0x2d38ab476a7487214072289753a34a0a3b50a8907d215292e8d2910a129d191453742a3a8495a284b93e83c473194e8d202ca9cca428aa9ca845d1b47d43b54538ed1ecda488d53dd291bd0a479354b451445294949497278a22853d50727d12c91aa96a420b3010479d842ced0f38a74ed2890e434ed41d1130e91a3a20e89cec8b19c6b9c90944d378886b446425144846676f10d6d52773734889c1d194748f4dd0982a949ca1a4382523f1c9152b9ea2c9ecda488ba1cc2b1ed0a1cc7b389214e525232819eb29414d522301226818a22e4ca2454e5d41c12511428e22a8ba488a699329455ee80c348ca2248c74d6272f1484a1c35050d32940473117113d4a39ea50903648453265280894bd622206c92852544432cde3a1760a6d0968d645455e21561aa4a4280a951211d3d8e42e4f665434670f11ca85050c13dd11899ea8694283a026b3546f3e88b1448911d86972454872448e08e4da3b0d449b44e512458e65d24253a5a9e8c60c72d12150cf53389a4a8515b4352507ba4c754e2b2a5a0a96a0f495c9f61ec35a3aa4a4b3b574aba8635487226925beb2496a60aa8941e76216bf2d07b6accc44a2e26652761c907446268089d93ca79bd0743483a848ea32650ab15359f5da52ca08f116632464fb90a533b0b280c3c47622909db250c6851138c919474f5565239ca522326b9286b9085de3241087391ef2524b2115dda44d253d6226503ed7539a4a2a2c8e29b87b819bd3a99 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
private def bc0_20 : CheckedBlock 0x220000c0100020200000000000000000000 0x200000000000000000000000023faa8008000000000000000000000 :=
  ⟨chk 9 10 23 0x8521c8d25292a423691ab12b4359e28a9525cbb4469f4359363ea529d0994684ecfa34c752948d25425120b99ca4292a32994a53a50c3890e4949622534488e288a7515214691397990a2aa7a84a2a438ce8952856e76968d2f16494321ca52744b62a5ca526b58864cf52d2e5da9f0b91e8454d32948525589214ed25445352e5da3e8f53b53a3c4ed0fa3c5129ea4a94a229c8894ea1254b549107e2786b4e49d495113d9229922264a943543d3d8c92e49976a725c4ed4e9bc56d4d4965a908ed7894a14a559ca228712984a4276a1a889eab10871bcda4e4851bc78a425f67288a1d29425aa4e844bb51a3c877648ed325222a4b94ca9e3e0d282a5239a341f4f29912286a4a569721254aed01ca65053e832d442a97252925354a6b62e511769829286b1f4828fa654a52546a2494a125288521e1a92915769325cac49ba7a8aa4a1f4a52367256e224d64218e1294a753f4b14d41499788e69aa528889929e60bc54d7684ccb44397339495110ce5ca4aed305121854dcca85294b9588fb11a8ea0eafa2319535250ba0f719454a49f51d31721214ca2fb254686529622ed11a88ca53b3306990a6e4e8a69a65248632469924448d23299aba2891a94a229d2baa52be7d3984e90e7328eb907a8c93a46a948c9f67212556a1c911229d3247d2962a11aa532529246999ac9d3b5e2f7 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
private def bc0_21 : CheckedBlock 0x20040c0100020200000000000000000000 0x200000000000000000002000023faa8008000000000000000000000 :=
  ⟨chk 8 9 17 0x21a5bc448fa223c83da9c893693e13e8942885928de1bd1ec921c1ad721ee8fd0523868c92721229e9ae5aa71bcda434fa2471f4fd0f1f6021bc853264a88a64107012246927c4fbcc4c9bcd64391ea5152648f7224a7a3e87a3a53bc4d647a4a8d11f5b93e3e96a1ed1f0ba419368899285224419f4b52025aa7c2651f809eea5899378f353a34d72925a4490e20c7904c9ae5a9a84c9cd3b55cf792a6741424258ba8f0de3291f2028fcb53d3591f29252871e6aca868891513ba584dab9ac8794c350a4d44fd0d399ac8746ac40d68ebcd4a2e509085adc953f4cd23455624465223f3b4a44ece626cdf434687948d11235329d (by decide +kernel)⟩

set_option maxHeartbeats 0 in
private def bc0_22 : CheckedBlock 0x20000c0100020200000000000000000000 0x200000000000000000002000423faa8008000000000000000000000 :=
  ⟨chk 10 9 21 0xa1c353d3eca79f69e9aaa1bb42b70d96a42a49394ea7a6ac553713e8687727c1cd32289ad3a59daa9bc646a87126aab9e61ccee6b2b63296a2b0f039ce52176aba5690752c10f83b0abaafab7394861a9ea6e10f4393c6b08d80a427b6a9014fe320e4771bd3a139809ec915055d2a50d414af1f139465354b56720afb20b0125a9ac1c3ee5a869da4d60e3e93a6f9f89ca24b52742c5f6a1c85073c42953a96a5282a7b191325ac953e037c06434d24283c3483a752510d556723292243a4aed13a27c79485352d46b80853aa4ed1f60a4e4ed354c98ca525955b2aa514a4b7c64ad9e41ee72c9155799da649ae1b3f8f8769625293e6ada44b4ef5b5553509b2156e4d54e648de4f93aadc641b6861357696264913432c2d527e7a2656f4ec7e1e0d6a09626ace4144c99ccfd4d27f233dd030d22e93e2a51e32841d32ed488f242809e8f388eea51947921448c3f418ca878de994e8a940cfb190d53267a23cf740e1a23ca48ca36a24b712241a7c819a4399bc449ee9913ea49234b76c94319e252932324993dcd66ac849f9ee8c844cfd4b1a47d245193dcd654ca4a091f48e1a9a9239486a872a7196322a4fa87057a093d78a6a27d3f8c9433dd3394826a3234c347d226424fe062833d87c169eb923e878770da995293e494f14889f13b418fb1921e3ec7d2513e911bd722e4834d48d0832967e469bd5f4949b0a926d1a4889b52a3c3990ea09223294246c7cae1ac5d1f43887695e7e99a069b9e287a94634940f67e27a1e7b3065c8bcbcd112861a35438a7a55535115455d143054a44b5aa3b5372e4659ca1a355e25762294d2e3e928b935511173254a61e871373eca2368ca3c8aa0a2ed157a39c51a11c7328e829e6908f3879f6714cd1540d4a8f0415e2a5a8a229b9074d48d2943c9e68fbc54330676305118788f92a7d1247c0fc879ed214b4631ac6f36a64a91e48f27e3991fa5a5292a2a99a06889e28785c81053349454aa650aa549747690512d3343d113c5126d6aa1c8688fa1e770fd32318ed438739291e911da8c8ae43de23ce06548f3090bb49e54d2c575da9ba533f16147c3d3310d3291f030de8fa1ef143a354e1c4ae879934f2948b26f4fc8fb542b319525034a51a91099d7e4ab9038c7d3b4fc8d3587111b191f467206879bc8b10f38a328f28a9428892974ed1953e51e7e5260690925879399186b41ced26681c952348a225291937a653b1d0ca1b48d4794b2b63295a39cdcb908747b54279b5623548f27c671f447d6d3a10e528a29091b570f19d8e69f8082b5613569a9d90f0307b9b8b9808e69f0f23486726c33aae4d8ca9d1a56263c8708721537571a51a64a3e4a234912151511e4693b1e5aa92a729d2b6323549f2946aa6694ac5214f4572744e48d4de9aae8fa9e95a4ea7614427a353d2de530109d6aa731911a4ec75119f8ad123a190ead95ad54f48e95a1c48d29de654c29d3a8ececa92b5334fd5b6a8d5438b964c651128e4d85f4e27356e525687156d0e0a49a51f4b26aa3a15e725878358f14a6728ca0a47a353d1a4ad2744493aa51393991e4a48f469724eac4ae87b23696295124790e67d3f2b562276a92e63a27f194e8449b49d2354ed51aa7892242a3ac929a52c6f4793b254463f09 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
private def bc0_23 : CheckedBlock 0x200c0100020200000000000000000000 0x200000000000000000000200023faa8000000000000000000000000 :=
  ⟨chk 9 8 19 0x99172132b9285364b91e57a26439b4ad0ee388479a4714152d4853639922a508e9cd3132499a29aa1ef314861a1ee81cbc9b9491f3249b4c4a59ca7e8d17e3890e215368691f424404d276a6c7715247a7e14ced26d358f87d2a62a80a12876a84e4ab1d435094545ca0f053cc86a064781c6734b8fa0a47438a2682a931f20b1554d7c3de6e5c97d4be0248daa1f6128e81de5ad52c3052bc878acd54a11e8509d9f4975c98cf74f8572147d3b51f405321f49b29a6a9cc6aa529f9131cc8ea2729424a91da84b54718f87380832a52868fdee8711f2945726cf6137294350910d54c0494bdce6bf1da4a513434ca9a9aa52a129f1ea84a3a8f46a2447e6e94a2a4d41ef5fa790e4dc348d47cb79cc22aa08db1f6a84fe2a908e36d27d2f2361b3b529332946a93921e2a5491a4ba531f28e9c90d979398fa429aa52329bc6aa7e261034d8e6a52351e13e9fcc52109b51cde4fcdc9da261dca926e4627e66328639ab5451d4d9f93e5bca486a6e326b6999214a51a8f26a26f352a53d2f70d4396f2f12f4a5525b91e56daa56c7e124541951a89a2b2927e919230a9248baa521d290ca8d4192f899370d21a737a88721290a3c43aa31f4a44050a35491a3e854e451e0e5d96a2676cd4378a51946d4186f42add72b1071379360bf89a6c8719414b3943ccc730d33f6a8972465223c9b1bd3f06d8391d51e729925c39a5e915cc642967344cc60de9b1cd290fa9f6a847cc6b9455293d43cc7947a6d62113a3a3e513cc47de69b106238e64289f51c8b47e7679c65211ab15528244e2af2e44fa3e529725151d47d294bcdf474c831a6cf52949105d1ea84994f7399062da7c7a9368f0c69491310391a3a476534747c79cfd214d9ea164f3529bd1a9d (by decide +kernel)⟩

set_option maxHeartbeats 0 in
private def bc0_24 : CheckedBlock 0x200000c0100020220000000000000000000 0x200000000000000000000202023faa8000000000000000000000000 :=
  ⟨chk 8 9 20 0x8d56d0cd544416d3242a0a88abd3511b0f0a4ced4a6aa529a8a39cc5d18d298aa0a21a6919252afc972363e1cc469e687414a58791156d034c8730e640cda3ea6535415014455e8920a8a8a3a8480942318f62e85d2850a284fa9905d1f53264972569bd5e439571e22772548d354b5316aa251151d054a4a95f82a57e7b26487234971bd054463e1432e6b6235234a5129aa8e56c961eed23e378338ee378fd4a79a5215c6311d1761e88a329491f1da79d1cf51c9bd1a9d28e76a0a948f3495471bc9d2bf15415354a61e2bed52753943e3eb122a28a87469453b5320f68d948b51e62248d624349d0c618cae39a357e3cc9925c8751e1e4545b0f639c447d4dd4d4a55ef7 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
private def bc0_25 : CheckedBlock 0x200000c0100020200000000000000000000 0x200000000000000000000202023faa8000020000000000000000000 :=
  ⟨chk 10 9 21 0xb5244f72249d09d2269642bb4a3a46888f613c912252948d5e7b8674a4f7444fa37881ce51143d254bd1f07d3c83e9bde26b4e8399ac774145d1546527c7d0f13ea96828ca2a9bdda990af1e56a7686f4294b4cb241acf14e82252f81a9690a3e99d3602246997b8512ae4fcb50d445217691115e78a1a4291144a5f0113b47d114bcf648bb60aa51578085b829ee29705294deb125a7b93e429227695a10f2d3b42bab56214580a3e8aa727b9cd4a294b93e89096aa5202b14a456bb53a10a8921e42b242254e07d21d6a3ca248580a2ad513ead1125c9926abb43c9121c4894f9ea5c9229d0b6ccced4292e8794e8a8ad56d0eb11da58bdcc7350b9379aa5693b52820a5525cfa48a7c2be7a0c6d5415113e8b9244ba990856aa5a568e23e9223547d4ca221ce0aa50af6493e568fa88a6a94bdc10ad52e4f625e41ca7ca53d1552f202d55792e851254bcb99d9bd32202851722f685788e68aa64f7414915281dc634d4fa3894a48d6d3eed3583d922732e5290b6829da2e42da5a76cec8e888631542c8c61f9922e8aa398731e4852dcec87059578593cced8e9e240c79c752d4bd013b5727b36a648e865324ed4c87b21e992850a4a4872e95737b554e2bc470ed3893b4286b48a7c7989ea155d40e520472e9ac7b488fa4ec85768631de222225c88e8516d5e565030faa288e20e87a067d358e73b378a3c3d16992724886b2148e9753d4c86d2148b2893322cb27b88522e221bc7b1da9aa229790a799ad1538a953b1910d1e50e082a1b293da15aa3d532164791c51648882a1a7b02dca4f71f44515425034bc99a0239a2a7b8474343d144f73c511354f33b90f4ccf747c511750ea54495a1aa48912852e4692b4888f12fcf65247b438874144063e5fceca3a3e8b116ab9bcae8ca95da1ab1547c6f1aa691ee29c5391687878ed2722da9d1f3788334a144a5ea650de5d58827c145c9dc873eaa427e1e1ab333d4f143cf64b90f20a86a5e6aa6b3b14a4bd5c4154a7b0f1435293da1c39c4486a3e4a4d528b1f378e6424f11e32d46452d2ead85fea2f11cedf3b4351f4f81ab4552a1a4b8df3b26497c152d09f6acd49aca61e6b8089f0fa10ed51c5214945bb6aaf3b4d5291aa3c5294352f549072957e7b2ae47c94c14f14954f41d3155d0e4ba061ecde5721e3ea6aa58e686a3e52c7112947d3b788ca7d40cde2453318d051aa64848cd51d484f1436970f4953e6b76865296a3916359bc328e70f26f330e71f0df2958827a964596d22e8e4b18c8394b194e64184c9ccb61da4f425191cc994a452d32175094664a79a44259e4d69f0b6cec6b1c473809da4ca3e949bc1c6123c932949ed3a26e8903f3b4f687a1c6b21a87a5c5fcd45f83050f1f44a8a7327486aa28c91179a6a9f1225fca5ee3d4ed4a4f72b6f315c4352e9995206b2ca133b818988973b42cbc496528288b2a4c9328e23cd294e84253a7131c3c4288951551369491c48b2783b52d329ec949924593e5e225014d44d4bd053b41649676838b248b27898cee066504d649daf18792d37a1d4e8d (by decide +kernel)⟩

set_option maxHeartbeats 0 in
private def bc0_26 : CheckedBlock 0x20c0100020200000000000000000000 0x200000000000000000002202023faa8000000000000000000000000 :=
  ⟨chk 9 11 18 0x1250e46f474f53547acd49926e48c6481ae426c8d8493f4a5118182eae45ca6e1e9795124291887adc8fa3a94aca464a42474187a14369e53948676b9098a8247d6d25172972a61e9ba6e1a17252c35214249b0d69793a46937297a84e9acb983ac4a5919324b721a992761e16f0f81813a4cd6e330f40c09e9935ade7a1ad6213b42a9678c3d0d40c4ec77549321eb5146592234de8894b9aca50e1528d25e99116b748a9c2e52e4d952077310d54b66351445124446b5387b8c91151d454e89726c4d975469214a61a07b25ea2a4dbe3a2e5aa891bc23535789aa4ca8294a740d3414291a3badc4cab71913a5c8de3d9aa43a9c6a962528f63b84b4754e21cde3eaa676295512e423aa9b1846a0f1d1530d9d8671223dc141e9230d26286c453689089234f643c712366aa29229d0b94291a52ade7f1f10d5b93e3b90e4794f2fc8f2dca521eb114a46889495e208d87c961a8cd6d360a786a0b1f48d2f49443c9d58835c651f5290f4ca6d72f7 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
private def bc0_27 : CheckedBlock 0x20000000c0100020200000000000000000000 0x200000000000000000002202223faa8000000000000000000000000 :=
  ⟨chk 10 9 21 0x1e286a9486a1252888a64a523dea9b4753522292a6a5ca724ec6d9489b4c8c94251d43c2b7253d51a8a85764b098e91d98a5b4b14392cf45464b0d78c7c26a9f2bd0f0798cc0daa5b47111238c7d434554d4344e537033d5115292921a4741bce2af2e60697a3f193d532213194948f0a5425199dc7c9928f292450d0489ce3247852e7f2594c0c9ca3a41d2599a1a888a7a87094365243d294cbd51a9d0d211535a0c8f4cc47d3f43d214256e99ae413cd2ada6a54a664fe5b294293a1bc8756c4ec8792c7c94ccc8f468692748d47c994d8548a3aa48d988e235c341be7621aa5cfc8f3988d43925adc244edaa8886d4a531929329b09ec9536b981ac4a0a064d5e22655247e324793520e9a95d0e1bc2aaa42ba1c3c60e5061a90ceca8cc42af3b83c654a41c4ee0f192255e234c92b41331d92c3d392223887890ac92c49d4e457a9e2bcae3897e5090a4391e5893b5192c0d194d88190e9dc9450e762771f274572663a98a4b0715192843e86711229b15ed5a08f198c3459e4b2909915e0f195cbb478a3e26d0e125ada3e9b22532888a5ae4a55884f912929328fbc51a234994e899a728d2971f27652164890b65ba9a992a4b127f290868d6b72b49b14b8f93e9ba7e87d24d210a839aa6b2753226c9aaaab68fa4cb54ed50cf19c8bf03d1a4ed5f93e47de281a7a6b4fcab9321453f27d359ca0ea183f8fa7a4da76321a47744844bc50d54a94a5a6609b1e48535aae83ade1e5489d27e7e0ba4dd04ae84f9ee6692a9b6752ca0d463eb910f13f768b29290a8aa429ea6f1943532264892745ecf151ece83a869bc650d5295b495374d84ca74318d6852b45f9322b93a9b2b299cd5aaaf9d84ec64225368c95a7b1a45f8b654a9a3d93e09f56e6aa1cec9ca872912e94a6aa6a7e2b85748ab4d62249f1e4592442cc9439c3c5f9451f4e84f4785197a342884ecd50d4545fc65aa5667243535569521e2a1cec8f15150e7644891224d281a5e47a344e9e29b2a69aa529a164711f539528a2978f294adc5291e8709f20d3faa8f23693a13a879e5361de6a4ed5a276949373f09e8f43d1a18e5e47c8b1450eb184c0412dadc3d365349b4649f325372953557887c9487031ac46588a1e78d6e6216e9aa45391ec4c90f4116205ca648db8a6cafad90e9ac3c2bcc9504a5525e24ec542c4994d8d25790e3eaa65b9531110ea289c9531116f154dca5eaf7 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
private def bc0_28 : CheckedBlock 0xc0100020200000000000000000000 0x200000000000000000202202223faa8000000000000000000000000 :=
  ⟨chk 9 11 19 0x13708b2de228ac342c61e3594a3e93a47899a78ed9890f82a5e3550eb90f68aa5e266538f72f43813325a34b12de4b7721e5282c2450cd64591e3d8573785743a2a26452922ad91e8d4e8911ec9921e662eea79527125221e8792a0e478dea1a354e1ec575bc744c87321ca29bd4a649aa1c455e6eada8e9fc250f948ad922a1972ed29652d4397a9ca1a96a51220ae87245314685729d522a573078e8ed2de5f8e63d93258d0c871be4a083cb52f1a54a649330d09797b54adca47d29e2a454b902f4294a8a8de4690d4be124342161ab91e48d08d99c24afcdcb61bd0f45ac49113220f0f42a1246a5e4bd163d88337a9c7d5bcec9e887c04a294a4a1bc1be52878328de9d8e93947622155ee7b4c8f782abc56d3143c54ada57c44b9969da4e46f2fd0f8e93a0555a8deaf23c44afd0f94856d0d39515110bf468bf4fe7688a1f29809593dcb12744de12809ee4cc44879723dc36ac4b52b6620f7432dcb132613292b31d14b3dbb42bec9448de1571be3a8d1b435a64710ae912b4b976876a128d4e90958cee4a9b03b93246b5483a5aa51be76355252e4852b45d236524a6221ecbf7b89b1070ae9b22c7b1dc919da95290279ac919da524a4de47a228d0711bd5b1ed5e1453b4754a2bd72994e93b2ca0de4293a7b174915782d96f3b5ca641bd3248b249fa128d5388d10a469ed051bd0f19 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
private def bc0_29 : CheckedBlock 0xa0c0100020000000000000000000000 0x200000000000000000000000023faa8000200000000000000000000 :=
  ⟨chk 10 9 19 0x17d2fb683090b0d4b6b63ac6421c5d1ec9a8ca3409ccbe1aa29e3192dd1f95a2d110c212f8691e8395a468fa2222e1ea92562954147a3e878234ad1361a44a6e4f91f050b72948848c0c8b5486907d948f28ca348f91f47a8691a1eb114192a1b114ba6cb9af68f8b1145829332b1f51e3a847a34a124294ac52e5481f4b68f0be47a528d5a8771740db2588ac44968a8ca6e94a353a42d114f8a2a3c9fa3e98ab28c9530516a90c2c8cc454a3c55953413d4f78840d4b4d47c2c9d2072527c5293782a5e2ea4a9691a6493f191374dca42bad695a6e8cc7d232718a535114a61a14a92a22948ea9b046d2d163d98229e494297e6e06dac8719495b8c88b5295b9c9191ed5251e8b0d97a4222e4e1a465274a725c4649d2a53986853a749113a97a2a635b8f867032c96968b0a2c96968fa1c4a6964da5c831ec21a9192a9c4d93218eb28f8c2c954e338f69d87b0c30aae8c9278f97e2455222d2e60843ab371256a59634528a8ca5aa8a43355745698654d34099bda2c216ef19a7a1e5f84890d3e29c9f0e2608d2b522e9643d2b52d2e55d1954ca4ca5652528b3924c7d13788c7d0f15f88ab295a8e4da5c3149326c8bac9124bad4911864d8a8c2cb128ea1a164da44bf27c4c54332a5cd25aca42634b539424ca5229e721f6161c52ec90a5b248d5351198a3e4ad1f43c9b21e975348322c9394a72a98687d3248922ca90719694590a5629e7298896a1d524952843e966b28e8fa2c8fc847b0674982fe8b114852b4a5624645351192d151a3da6c38a52a295248d294649743d327d075a5a7c5f94593ab24f932a5a4422d0686a7a5a4831364fab3459c90b4c90d5495349d4513719d36bf0fc6b2169f2167b12bb4a2c90c3e32a54e89e8714acd65393e5489f858574d90f4e9265142dc7d5715aa5a7c4dd342623ed2c9b4fa4d4753d1b29026cb52144a7245836a1e2dab4852744ea1e99126a924e54916694e6b2a50a6d151a498f698842a9a8d25a710db510933942d4a1c48723413c8d94a1a911f53210d1f43d2954835c3d295352b4bb25e31327a5349f2db0f214911e4995064295a063247725d471e28f24c9f0794794a94834c852951d415a94723d1f43d2e17e62489329b2523588f9588f9087d8f85f18d3612e4ccac9b0c998a9f2948adc4ca8b2f1362dc9b94aa61a2ba4e9532b27c47a3e4d89ed3c516564dd370da0a5e1ac8e99152a504c9f48787897c35229c85152f0d57656c98c823e8a7551c87a3e0752d92e41a451f2165621642b709327cb60ea2ea1503488b14ba6c3a96a0f30d25d36a908f3e94a4853d16a9e85da6aa64294a54cac918fc9c0a2a5d332b3ea7a4d9524850a52c660a1528f14a0a5438bf0d95a9a9e89ea66523064e929634f27c4a56a3cc4c43a4a29c8f11f2b2c49321d0549c4e963250b1133291e61b4ba7a1e908a5a94998993e16b9 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
private def bc0_30 : CheckedBlock 0x80c01001a0000000000000000000000 0x200000000000000000000000223faa8000200000000000000000000 :=
  ⟨chk 9 8 18 0x12f0143d0d0575eb238792f4a61a12f2335a4f4b0da81a32a68a2a727d535da87941206258655350d3a94d42a5a91538a69227554839a9c4fd614b8246339797cff499f4aea06879fe93a1a750553989189e974984f3aa14a7a028c8a79b49ea150149c42a3eff0db0f272809cd2e6b4c9231411c47920d314e52d869b4ed5894b2b00e52e81bb42ba06919d5223ca6c48a4e908a52646d4b63207d4ca732d304a92465223e978da48c65daa6894a9b4f29b270a78ea994982a96c97428f2282909b5632f86bec465523991e528fa2a414b27cfcfb4ca4c732968f91e47cb09fe39cad494848fa182dc340be5b959cca9a69d52216c47c0d0f4d8711271f465314846b025f1f465212da66574343d2e14e5d1d50f4b53d40c5051f46529958d652e5e256ffa6ccc21b4d48bec18d291d65699c850b0506d0da851071912b419f5324f926534f21fe419d448d33a6a3294a3d5204f498e699126a6c1441c944365291a66958f21960a51c79939299290d4d9d40eb254152da0bb43b48642aae928c24dc65230b (by decide +kernel)⟩

set_option maxHeartbeats 0 in
private def bc0_31 : CheckedBlock 0x80c01000a0000000000000000000000 0x200000000000000000000000223faa8100200000000000000000000 :=
  ⟨chk 10 9 20 0x4845387b3a9f639c649c9593ee5e8290d88a1e7894d91a2c8288b272489d48f5361a88a4678aa413f869225f95a3e8aa3251622879e2928a4a3e23d1711464f191925234489163dab47d94a6ca082aac4ad4147515c7d4791a1622568d284eb453c50d142acc140db155891b294b91154cf103992b174ea3ea0c5b1846d47a2d4a48cfb45447a3e95d34b5c0c8183ca3d194a4ea419e30525e21421885a3a96a297c486528f2535510662d35f6a1880d651995c34107595264296a827889994c2c0ea8f3c50d4cc9523271015f888a9d2304d468f2768ea48c96961cc4d98245a2a22e1f2515b190e71f94807394d3e9691c3c52c0d1521f0578828a4c9525fadcfd2f868232654b8f6419532f0834983490ab10758f86d3290a990a4d14ca8d4b8f6548bf09e86cbc8348ca5f6c32968fa1e21e8aa4a454da992a4a523411e6d4c95252d35e250d5ba284dc949fc065222b4d05b978e6a0a1e992345367214139a661f45192589521454ca363f299594948c34a73297d827856642994b9225492194cbc536b254922c588fa44a126c3a8971d4732f94e459369929a3a90ab1a08c5cbc5891654a8662e5e488e68326e532b8683ed2cbd87326e868fab7452a4a485ed7e8b49d1a3e953298888f53c9b099459b48d256969e30f11727256789438691a50e5a5264e9aa44a7c94495220a74ca44b1214a91f48d479272353e9fca616f50c1ad91615c7b29c991393d84d622808fd175b24e3e1e2a711145a64b124d391ce4a216520992ea925889aad74d4f4adce63e94c5426e5243d292b56208354a2d4a22aa6a2c971cd4347c3aa6d3205d26d3246d355915a45ca44fceb4148c04618da0d2990da6295a508f29b4b82ca52b14cc692a2b383a8fc4f3493623a654545933454e61169913345ca4459cc214bb41565232509e9d6b7319195b0aaa2c91ada872755d2f15f2b5165092e5049750d3622e520aca3eb68b4c89fa64ed4bc3a8f6949170d48c96060f564d94ed43493294248a63890a121b29da559ca2c9b4941434bb244ba353921448ab61a808b4c35524353952d341222f906428ea54cfa17c4f49a5c348ed53551b59ac9b15241aa2a69268b8693913945923410a922e1b4d282978095b12790d34aea4218e1e1ced3590e6b4ce42c4852461a9e9174112ea0c8e4a990e217d255750d58842c35031f53243c6b569394844870687d3d1629f7b21480a646d11ea71ed25608a713c3aa028690f56a4a43d32972d2a8c0d220c93dcfd1f0f645c3d3354ca4214adaca5e4fd49163295053121450cbd215340e655b5a652e265436096b5284695b59087ab52e39a072903a9db6b18c81ab232a4c499f4b62434d45a644fd2e818eb494886549c39a4f0d4f453c3d5305958c14f53949d2b09320cc92c4a51f424ca7a6b0657210997aa1e0db2b53d1660ca450516539425894a3ea53331213b53e23542143219a42888d359433c9cc7ad05321375d059aeca4908349b6b646a724e6aea78aed3e669911aad45c94b99261534d7a9da56a2a0752b6869fca52186856ca4ed1e41e6865bd43a683cd35369991649949569da9992a4616ff (by decide +kernel)⟩

set_option maxHeartbeats 0 in
private def bc0_32 : CheckedBlock 0x120080c0100020000000000000000000000 0x200000000000000000000000223faa8080200000000000000000000 :=
  ⟨chk 9 9 17 0xababca927e9b8eaa7abab513a732b28b27f212525288f9093e1169b2956a23d520fa9329487264694855f2713262962468870595765226cf28d2844e90eb12bcc109e58a144a5164293326f691e47b50c2c6875d43ce64d8652755e997f857cdc8d0da4290d628f2215476095d58899508a114d565294f89f43a92c146887a7c24d0a36abc9956810d375922d6aff34c951914396a6e94923465390eaa549d29234b51e53a57d37609215a4a515d464c12a50d2333743d5c73a78acd2d3949c52eae266bb2d106a91264b4691f50d2af5d4c93654ca493a4a90a3294a748ca67370999b93a4dd0a184d25094f21c1ea64a126cda52ab460a6e09332537a59ee1a1d53a52ad55e1835d0be0ba992b6ba509625a9a43e8575821a55a29cad5495d5a9624ed666729181348a6ce47d6086b5293b217fc4c42a9aaea2a9386d1f4a6ad499aa4b11fe8d099b06924696a1b48d5864b47478af48cafcccad91299a965491a9c9ed3549c3aa3c2bd2349cc64591a994e939868a7a64a71fea926c7b50cb50513496a8f27d3f0ea9d2be52f5 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
private def bc0_33 : CheckedBlock 0x100080c0100020000000000000000000000 0x200000000000000000000200223faa8080200000000000000000000 :=
  ⟨chk 10 9 21 0x514a12152722413a7b22ce298a4e9324a22c0c64b4538ab254a645a88b9394349ce20f65ac352754a948091654a6e236628f842d6d314942d69662893e55438c94b4524e9898a2b5312a4f624b314293b375785493e990b6a64b11d51693a8646a3c872b62869927c756290e8f9622ee93d0d1f0f75b46d1499a4e1f5431cc872bd27a5ca5eb2305fa7f673d8116c592a4693a64b1116a521c60c7e9623f3320a4c98a549eca72da50d275b6674b24a23260a648d23e24aa4bf3d84cabcbf21d45459966e04155ece9b9954f4bca797e9aa4e8f952878a1c94a72b47147d2732d2e521218f93323e92d2c6794a1e8524a224a72341ccaf25d37a1a4e5ba5a32418ce43d1f40d169909a9b8ce6325e1eb1f4be66879033d5234dc62c947acd51920729579ed3a1ed4b0bf93ab6a5a2c11953a668a9d2969718a852a61ac31718f829d0aa9a18a6b164a0a74ea35390e29a94a1255d4d539a6a0a13a492bd527b49eb6498496b6f5405314dd1f49d1606b4c96aa191e54d6c539172f4a4348a722c2c9ec9d23c34a152946845e6c690f618645d6caf9ed1b590389ec97348e7434c8526be8d589272581bfc4e8873d8ea429322ae3993a67a78935fa862c2931ed1e56d4311f2955c429434fe5224d0e4cc947b7f84495ab526537578bf1529396a46a3c9f2bc991cd2112724d3a5a93e5291a2bc8f1cca5234f68c90e5688b1168f1f48d1e51f4cd1493a3e0b53dd0ca9265457a9439883995ebf25e4a11657d153149c972a6332991a6c15a975899212e85304674993e2154a17c9f4681fa4b1f26e93abd5727d324e5315149727c9998615da6a3582528919c55e40d6a2faff47ca29f52e0d28d48d0b432bab4a7243cd44fc9c93a8b191774c90a5291b2d08fa1d323e95e5094a0fb433148d27caf55ca6ad61a24e6096a5691b4311b579482f8ea46a3e8527ca528653a9e4f95e314ca994ed2cd610a872a6991f4629a4b5284932944e5195dd0f5714e5693210e992c4a124cce52c7c1c4655ed27315359ba1a94abc4851a3a94249afcb5bfd16051619249321c8695ead15c75264618925a99d520c690afc9921c17cae578a11cd211b48d1f4794c97e5493a3927c92a5207d50abc9d234975144cab68690bfc0d24693ea598652548f2b54d95f4642b69f464c6c122c0ea449c55e45a6426b2d464e2a523e2529321c8b2655e3cab442a324345b3fd21448e62634b48539515825387d22d32c511f2850e3ea5221a62d2d395344c4c5a5d155b26406d43986be498ea94932ff4597e8d07d248da3aa425fa6c62894a1a9f22493296961e6ba116a729489468a52bc494a4793fd36b51062e8c3112a2a4a2bccb4b485032d47915e7304f4e4eb353892528a92a7c61975356294a1037f8bec31dca54685155f29224794d8734dc85495294e49b8ca7432ab6459422848b7fa3e2caa69daaeca44a69b372962fd2921d5f86a9b311161270d2e3295ad5e4c9da52cb45284ca535d3e9314a65a4a5da144a11753b33248bf027cc5354a666ff0bf4c6970d4dd2d5aaa4f713 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
private def bc0_34 : CheckedBlock 0x80c0101020000000000000000000000 0x200000000000000000001000223faa8080200000000000000000000 :=
  ⟨chk 10 9 25 0x224b52e44bd6a8a8978cbeca7a6a8ca272b0c6ff0935c8fb0b0ba3eaa45062a42a0639a0236a44a5a429395a948938c867225528184c51e48a8a5ca4ca085ca449731d35f64552146616514a9484449fe98a8a54abc44a42912b31923e29c855542be4f3d16c672ea32b995c1444986018de28962a7c93564912673521626316069c9138a91531642829130c689cd6522269f24d722669354889cccc57d8246530518d132e4899fea91b6562b290942ff2e5050d2172489d485328399127b4dcf1244b989a7e16ed24e0e65ccf4aed150b8c98a7a89ba5f3d8a848c922d9747b47ca5a4c2b98646572a291993cf6521ad1528210a93d0479909e30b0eaa91f624e898be3cc86166d3d50147cc5a68216759099447d72938aca4f3342a573d2441acaf85885c9cc39ea3e6d828851f49ca572747c549ed291392a32b1eb154de9aae93306d44c7b32d347552652a1c2c348fa5b7f8510f549a47415640e4288f2ff4dd2952e174d92878cdd214945f53389855214c525e4a214a98a815ea1acc94da48851484b647cfaff41452e4b4507592ae4289f72976a64a687dc151f465354949bc2c9329a5e3b49aa4223f234d44bc068a859cc1db5192bc443a6f192664ca16264871cca90ef0f2fcf60a99ac3b1f50e5f8fc2f9ec9315c5bab92f298989aa0b3f23282a9a92a6a3d8995aced4953539c7ca28f72120a8fa62a2a6a92cbc8990e3dc3d860ca2270143a64a90548d71f4e66a29aa4a729922735133032062d9ee4b5b2a220231d346b103214d68fa1d3298854c4e6b2b0f614326cc5015644bc865681c14a392197aaaa78e641686075399ec3dcbd4f4397f2929290a262153553c5651342a6aa4c849aad2a4a72272854d5da9ba532543c2dfe1f50f10f8290543e524c8448ea979090f988434a53592a732b40c38a42264691274cc852992c2d1e8d (by decide +kernel)⟩

set_option maxHeartbeats 0 in
private def bc0_35 : CheckedBlock 0x80c0100024000000000000000000000 0x200000000000000000001000223faa9080200000000000000000000 :=
  ⟨chk 10 9 22 0x99aa43ee5e92a1e8fa26a18e32907b3ee526926c42849464d2a2a72988fa0ff99a147129e99a868f9fe9585f2a6269123d312874528a7d15e9b94a4c3ee5285a324da7c24497ca61a92a463ee3e99894c8d594be1e252fb48e3247c9b95828a6739858a4bc4a2a84949944942c5649194c6626871861e2c302cbc64a8688b979528776a9a495374653348d1f097978f643bed2b30657d392a42d34b545391848592d0e3f132730b09789a7c5ed13489363092e85a5f0f948b521d1e25e9110ea94948b4e4244d254bb4478ae43881d0c8623f434e44bcbea943c5490e7b9590f515572142bcbd0349d391851650d251a617290513da4a4d91635a72797fa34584fb86a2a95856482488d29bc4c9bc7c166a34591886ce5251a6165a5431197d9194e525aca3ea2871a1b0caba56548494a22a9ec5b27e871302ec65434892e8d14f48a268fa3291959a1a2b270910c349e46286af89a065b1ecd69b22a27d258c91a45a4f0b9490d1162471f2b923244ca2489f8c89b57a161c53a3c49d2a435c3c9f1372444f16cf6afa1c4d394bdda21aa910c524f12a952af15923438ce4accbd1f5150e8b0aa9b29297286910a49364698b1342e4a12e54cae1a1ec9b22d0b4be2a4351f26c7b9cd3407b95aa543bd8d69386b2bc8b494691228d858914dca5fe9909b4e8c38689d8592314d3112e4ed148542e521de5e21d294785507e12797aae5f0494966a938998aa1a949c46d43a2d430f22992e25e52273594a5329b01b5339c8f2874a5170b7f84d9b45b34ac43582a4af4664e98a4df62967da4c0a7da652497d8d70d618a9959624ac958aea949dfe2644dca424e4e98c648fa4e4da1e16a93478809ec4a54f2031916cf152492935783ca6d632b27c8785b3b91a418f233b0e8685c148295e21a4782d9c55f434ca164590d1c53545452c6d89a670b1e223f233fd363fd338588f9a89b8091a8b9c90d23c9ba0a95a46af26d0b0fb3921c8b4d486841a3d2635a6f2f25e5798632a5 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
private def bc0_36 : CheckedBlock 0x80c0100020000000000000000000000 0x200000000000000000001000223faa9084200000000000000000000 :=
  ⟨chk 10 11 22 0x464b51367a96a47d722e66610c6985a4c17c4f4e8b94f90eed26a4d90f48c5b42d0313a73449015c4f28c95d5c64e3fc97ca52340d0e34a342b9434e916939350b238ca5fe2ae93cad235c90e173414a4a290f0f45443bb4731fe4b9daac93a3b68a98c8c25a462d91b034d89b031bb5215c9369d21c8d3d46985ac4a493617515195daac8f234a32a5a4e9120607d94c1412f4580a750343d1527294894a34a94648cd65457d8d6ada870d618a6c8425b297dab647c6430aa6a9e9351d21564830c661a34a5515f70d203159385552e56287214b44393b1f4a45491e90a531549c45a7262a42a0a8657c3493a424b90a499524e48525d2741ab6fb7a90d40d5143d2112d5355956d0386a47272ba2a295a5eca267291d49d2466b29c82cad0b195c90520282a868d06b80b14908d6a1a8a9cc3428262c3657031013dc5491c9c40e1a80a0a8a82462b234ad0f27aa480a0a4cc506b70f29b230ed2ac555286a0648e4e8b7f887ca54d28e4d9ea8aa3243cf50f62529b86a2a9357a4f2b29a50d270c38695e4ed668294823cac57a6c9ec9ca7d0c4e987292872f1368f49c0c12e42cad454ea7aa18934d94b50c9b22c7b46c4c97a1e4d88d04888e2d4e91b0352cb147d433168a5345c69a5ca8a468369230fa1a6c9d4a5ea11257bc42bde24b943516a242916aeca415e87590e6488e29d3144293f1989c8c16e463c49d2bc975ca323c5294647b05b11cc533a5a498399acac8ca8c9dc55164a720c4715c93a1a4478a32b913d51c9d7897294abc438f107b468ea774894750c7b578734a5729b89bb48198a938be50ca7155274890a292629c447c8d272526305a9117d2e1627149927578aca14f12e46305a6875131ad6972b218c9762a1c932bca0c9c0dd7262903454f15444358b413b5225445340c2e49191a07434b94d57a4f5b358f505a246628e36ba18beaf8ca732b227d03a18b27890a768ad8f15ae869ba8aa393c871cd4946a44bbabcf62b72b40c8192f17b57c7e776185121cf6406468d4589193f4323c9588f454c54069a499e427c862d8852988e2f8f681a342991e8b0933580e73d91d04ed3a889508f642abd36ff08733a8e07e2ebd51e469260fd0d5643948c8d4dc26c8f7aa1b290ca93488a0a068c926914e848a761e435434cd4b7692d3b483014a3cbe51e2651e4e8785387b694851943ce69d5c9035a4f51da7a9cca48be348a4dae6690a1e4d8650d685284a4a34794389d3d49b1a4791d51e8b01d6af0345485a088726c7b23d432820d741434ea6520c3da8685a68329653a4a5272147b40d1a4cdda917f8868a32140c3d0ca90a2a1469e7aa5aac87593d04a7848a4e1a918aa36ab228a32aeca42e6323d4ca909229d0ff214a253e722971399919093358f64da26a5ab34943521216861ae5a3fe6e22d22ed57c2e4a99 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
private def bc0_37 : CheckedBlock 0x24000c0100028000000000000000000000 0x200000000000000000000000823faa8000200000000000000000000 :=
  ⟨chk 8 8 17 0xf194a4ca5265194ed0f2564b4733c6263691e2b2b51b63a4fd2b90880d2c7321432a2487a568ca3a1ccda908579496937a648f23a214b99995a4756a404834888ca3cda93a1b044b61a464b5244a98e9262b2368e65496b134750da5852c648ad2456a926599937478699089dc645265a2a4858ca83332924f9274b0a948c742967d43460c74eb215cc1c8cc24283214786d1d4584851b51e932a65689c9c5094e5c95943d521427515a50c645aae43aaa480c3c1727534a332106529e330910b2d09ba1ca4f61167526d4b45460c850f49c869214fd0f8ea6e96a26939bd324541d50a32ccc23cd23ec9c3686d32a323ec7434a2709252458eab512b5364294a7a96a4eb908b124ba41aa526d5 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
private def bc0_38 : CheckedBlock 0x10020000c0100028000000000000000000000 0x200000000000000000000040823faa8000200000000000000000000 :=
  ⟨chk 9 9 18 0xff24c6d4f41cd3e0a2a49427523d2b7fa871d22a60a7239a964799242c1c83c948991d5ca7a4788f49a5a536025344f0cb2b454a7050a1473a6a2b13405fe5368615f4ad27a6a82ff929e22330d3243189336916508653a9e34d1732d2c2a0a7e34a971d83a642654d7fa32a5232195195ca5a3a8a26483c65217e8e64a0e933e8afc0469528183493494eff5095540449a030d11914602499f491a0e959e31d4b532d522a9595789a4a1d471304b5294a1038a654d35a8ea4ab30744cd311109265595553528e4e4999d94af123daa83a829d15743439a749b89a864993b27464bfca13a8aca6443697138885527c9313b429498a93e9a9271360845a66a595915e869f8ac9a4490b2752147d4fd0ea124c5be26498ea8ea74248554cc146873b8ca9222cd2a509b3e86f4586b42b248c8691f4a59d45f1ec55115abcec525423d8be3a8cb3314b2d8989c9ec3dd24854345d62693a1850c4c49b02759281667a96d5c1fd7c554cc1589e7545a65aa17cfb3fd1eed (by decide +kernel)⟩

set_option maxHeartbeats 0 in
private def bc0_39 : CheckedBlock 0x220000c0100028000000000000000000000 0x200000000000000000100040823faa8000200000000000000000000 :=
  ⟨chk 10 9 20 0xff2d49e8a12252d52c733c63ac1274850fa5a8b08ce891193ea1460ad48ca766684885939392d6962165b110a17fab4224851be5a07542cdc194ff4190e3aa3269065438ea89182b99988530522ed10a7f89cad5198ea5a7890d0576093a6d1ea2ae369edfe4e45d4ea33332530949c4a4c13e93a93a1234ad436cb6223fd114cc9d83822dff3349d394255a2445765a9e8f160d5d111d4889523a9073d83e953497f9733376a4c2b2871d5da124d222a24bc50a3888a9d67254d338c95b5354b21c57d37349da43a33334249bcb450c9e2214437a129cbc50d1a51156a944e5fea5a5242a5a2c24489f42a6aed4743c6772d0658c8fa0e33b2e65a8ea445ca4e0e93b241ff398892b808b49f4851d49d434c94f4f594864bd527928c98c832a72f12e41a55b291eac921b11968ae96524cc178916a49732d768c912d1ad16438fb4994e928ff49529474b93a86f809018c93b39142648ca968d676a322b652434ff3251915b292193b1513a4950d274fb9ca022b46b222a48650f67253ab260d5e5a1f6c1495152b4c994d2c32652328934369624ef69293b27369254652949c8a9e24ea1a18292a3a45abb57948a6a52939694b50dda3b5758c995222b34d07214275768bb07474b8a031105544519545da652b4aea5620e92a16328e91108576c654d32a745a5da496724285580a32b9112b0a0209d57ebb11929da2d3493255f5762a21cc92863a22325454ed35bfc1b4d6ae95a535fe4e9593d4ff574ca64ca6669905180a4a93856cfb39525e209b3ebc6524063209a87264074414f54b4c826a950aed26d292b65a24cad21ca51d45293b4d496123b51906f4360292a3a4ece4214d72d4a4bec249b0bc9ac754c9364993a45a2280a534b49cda0ed1ba0ea90b9358a1ab6321765a0c233a1c752a4ca64a52930ae10a23c64a9438e234926a5292b4892b2519215da80a525746b96a641ecc63a81c6e26b8c87e84828e993e94b194951d424a294a744e8ea2940fcca31952870827b0d2752da851f5da8ea72a1998809d42854e3aa2c2e58234a1c9d1019991122e4e274751f6729a8ae9d4f19493992894bc612934b56ad5 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
private def bc0_40 : CheckedBlock 0x20000c0100028000000000000000000000 0x200000000000000000102040823faa8000200000000000000000000 :=
  ⟨chk 9 9 20 0x3c48e8ea9328449ab43d64aa69011823d4de99d053949d72277013d652285198e92576a1a2473910a99a06284ea93aaf257f8ed04742a5757475e2991019ca7696a2a84a32a52967aa56c90ba2070f3a94a4ea5624e8e4ac78a3253a3b432d5571da8b4554b4ce7640c7b55c47557a1ccd157f8abccd0f21499a1a2664a37c0cabbc529a797324c5290a4999e4ed50f5538f53e8da4e63248cf14ed4d809017f89ea4cea0b09d5eab94a51916af1232a14dc459ea5096a87a335906d4cd2e3a564a11b48f1572e8de19d2680865405232251d52c5d14e6f24cda99928aca5b2b2b280a06a5a72933c51956891c050d464158da7f94b5666e1fe554dd320aa32a651e273374ed5b2576847bed0d4b4f14dd2b4654a1172b1eb2923cad13e50532529125ac0444a842398a42abaa0887a66855696a50c9454cb4ed464aba829f96a819530d1db37212809ea224b523cad2a61a4954240c8f2b529a79da9bd2e223c4932e501135093b50d1f4144b2849094ee32a51199593d1946f5389990a36995260e69c90b1943d1506747a1e9ba772576a64289594b519499e24955952dda276adc054f87ab47885d538ea2673b4750f2b441d663252e1aa908e455253da7286915435fe888ff939198ea8493a96948a49d4d2ac9724a52584a5ab56a93303accc91768769d64a78ced234440caed9b941868996a9531d076ce63a3b64a96ae42152624ca5a82a749476cb427a249cc053229d724646b43461528a5568a5a64a11da4d0ba8310ab940525488690aec94a17fc449ca22ed056a864ad529454c64b999d660e87 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
private def bc0_41 : CheckedBlock 0xc0104028000000000000000000000 0x200000000000000000000200823faa8000200000000000000000000 :=
  ⟨chk 9 9 18 0x9cc350f27a485193ed2687b04439122e936948fa41df68688a8bf22a5b4bdfe4395247b0489a4a8c91f07498931255a93e44a1e8191ec1464a901e9c47344a325491f073a93b1d07b4992243a1e52d012024f4ff1ed12418e61126542c4c25b3389bec80a261d448a671312f89bedfe40d1e2867d215e2936083590e26aa5cc513134e5193ec4bd524bd22328853e91208b1ed4591bc626998bf47a4d3b83bb44990d1f448a1e8ccbd0735878c64206494993f2909332a06879361ec9728a14495e23285661a654652691898465074967e911f6479ff331312468a22cff99c4c195233b0972452f35a770f43ab423c893d90a4048f348ad224ba2152117416b0392a24712a44e4a989832d65312562b8ca6d0ca2e8eab5035ab4ca47d1606175ea90ca44790a214ab96a7506d95ca65e5485d2a41d68eaf9ed2707544a142155238d5e2644d0790c3417d95a26665aaaea285acae5e2fa99c0d2b26d5789838a6694cae42ff498ed11230507328e621b211249b429374cdff134f84996a691643d8428ae869a602458b21a5137fab42d52b608613d8e647a241ce66868ba7f8ea87aa50e11d5fd6d2f25249bd4474ff4dd5f28a530317f1941d3b1110f9183aa6c48d433aa4476a15fe07a47a2436a147d24a4a4bf4cc1f51321958a948626ff06726d1254853ad65e3687525c9b24ca68ea6b42c0e220ca7b474789473c48fa58ff38a6f23484485221764a3e90a5053338a6e1c52f24a871cc7d485378ecac48471215123c52e297314551d485194b5354883dbb54749c4c789221d97e03d788f642a247f8852fc7b8aa3a8ca44d625d4e456673b8388a8e33324df6c9 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
private def bc0_42 : CheckedBlock 0x4c0100028000000000000000000000 0x200000000000000000000200823faac000200000000000000000000 :=
  ⟨chk 10 8 22 0x7fc053b10e15a48a025cd2e0e8aa424bd3b87c8c1c92624d0a5392e3a84151543e92909a5420ca594e8ad07d1958292ca49d4890724d2d3557221ea1245931329e9982fd169dc1c08545a942d8d69925daa8390e569230191a0a2449f2944b547285e2998ea53a149327458d01949724ea1e928329727893a7b22c0f757789ac45a773324e0e990b682897ca61e4ed379990f15c65458c3124991653a49ab44b5163dc444e878a1ca5264808ca21caa2e979318ea85053a15e35b3586f2141d60e1d61e5ae669929c21ea1428da0928515d32524ea47458abc3d6f094a161f5b4dc1c96f1ac6f4c8ea2026b4f475428874752d185215253d52954f611d26d589844cc208e6f215325ccbc434aea5eb9214ea9dc1c20e0e9f8ba9c8ea4ca2623d729311e4ca764297e90a269d7dc65030bf1ee2208b978ad53d43488bb0315b9797e21e9723869018c84bd6c44a770511d4be0691c3497c661e2833b21e9dc752d51c499154b51d439ec6a851498dea3932284bf51c5d24d4b3d853572932dc8d05838c3073434ea99244ad11299cecd520c6a82bb0451e06d51263aa322fa665e568de4eca505182a4c37d1cad0d23aa647d8384edaa87264e68b06fa493a8c95b1f6521130f094a267a751167d285821733313b8c84596a8a8e85551cfa7348c5d1e296a253520aa59e24ea8a938393717e1a09e7d4645d26450d2f2d8a25095c591844553294a0a2e92f2f85f86a4d5a5245d214754cd3511d4d48383c649e93751e0642ca42165291a7699a8e9a8eb4b435aa10524a1c8ea52a2a9652e0a56542a6ccc0af3739ab6ab9ab2d0930d889ee26304608ba1744990e991ee1a9685f2b4872448f2e4758ccbc3384ca4420d5a2650e2b4893da6a2fccd2d97c4c94a262e94a46491428993a8fa44c1491a32245234de3a4d51982905524b99dc1df6a917e435012e4a921a7fa65aa56a221471ad4324dfe888fa994143fc918a2a527d4ca3298a4a42d0de2ad13122a45bc4b605b78ac6a5926991269d22c5d90820a649d24c754c4694291536a5ad5898a18554ecae2ca46309267d22250d324490a47a0a525425c9b42664a91819191471d4899153c485ad9ad3247c952141491c453b879f69b (by decide +kernel)⟩

set_option maxHeartbeats 0 in
private def bc0_43 : CheckedBlock 0x1000c0100028000000000000000000000 0x200000000000000000000200863faac000200000000000000000000 :=
  ⟨chk 10 9 20 0x3188c93eb99ea9ac14349d26ca9092368fa0a28b4391e5f825ce242936ad359120854ea1a4dc4c10a591c53a4483d549418684d9f56a933ac444fa325a9521733d0d23a86d2569323c9f93d0d35464a96089f46444ad4514eaa98887f9a42db0d2b26d190788fa719488aa6693bfc8f2969fa8aac84993aa30d34a4d5b050eaa2a5a4b48982923a0a722253924c51e727d42495a5e9d9a83da748724c439d444a5a49c155224d451139c90a9d4b5058c9450b21d4693e9194e94d44869869c481a5693a468990e3fc3da1a7523c8982aa622155094648f56a944a64e839f65b6321ec1cd598394b8887d97923145193d8aca527d16410cfb4529b2149cde9d069215523195a378da3ea4c788b28b1e20a29d1b4e28914588a5e9e972758992b06f348a25290a4acfa4bc6718cda9312d7da250e1450d12f89a47290db1114a889cc86a7b4113a488faa0a1ef114589a5e87bfc7883952c24d828695597d6cff1bc81a1a968de91d0c7594a5652d2ba0889ce410cda428924e98e232724e13aad28aa0c1c48c96b22b4a28f661a473d10b1394893adf4104937ca65e1f489a8a494e62319358878fa4587aa4e78c8cff25a56c4cb6909ad3625e90a0e88a968a8a78790f22287a434324e4e8ccaca5a1e36922294751f4528ea3994f4b0ea85549114da324351150d4593c4c21b612b91ea8a961c4914847d1b5265846d44a9afb07f9f4d67d9160fb27a58894650aa695a1128f2e4ff1d47d1ccb73382a6412b5ca4cc64f8e29aa320ab271d44391307191ad4d69f0ea8288738a4cfa1060aa2d90e939c6269f1a41e293a1343165415191b627292329ea5ea5c0c8ca1a8738a4d5a22c27a2cc65166b1a49315a1acb22aa1d4a49c868a3a2b0f9e8da49e5e29666a59ac5ac7b35a0a498accec3a8dea3927050eb419381be1ead8ccac9ea524982da0a7d24c751b48b4be4e9c816e72a293b9eab67d22a49a72ad8ca1b131191d48c8eb212790f05b164859dc654b2ba4bd194555dad86d56e2650555a59439095b86c9cd7234c889ca452cb28c92316d3e2828c9ac506063ea1329499c4124d621416b09464d6490925a965266310a3084b0bf4849697a0c5738a4e020f19899ace2832153f3b08cc1c85248a3a43294243c64699a061d52688a8ea5c4c5062a949e281cece27b0b6839fe48c9ea429189f5064e789c4014c56433b918de83a8a48c4781c64d610335a42f113b9c93b48e7a94ab2a2c6626994e8b51d43797e7b28a2f97e2fe4617d5a930750ac3a9ad434e964124d6692e41ad239583a9f4671cc8b8983ec4e06514da2b650d3d91a966b1263aa729088cc56463c6769b9ff132da6536d5 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
private def bc0_44 : CheckedBlock 0xc0100028800000000000000000000 0x200000000000000000000210863faac000200000000000000000000 :=
  ⟨chk 9 8 19 0x9ed6cd6713d4a9465054eca18d643a8a0f73f06e9aa4a60932871532f8e8a14be2290843b24a4aa260a4a96a644293a21c7186a428ab547a96a94c44999e2a58785d18cc11b5454352f4851d8391116a888a0c3ca5ccc89515215251126729a19c51506f3a90a888a2c7666305154750d838ff41d1187aa60a436332b1fe24d528c91924ca93d93724d0a4e8b90c638b248511282a9444a75199985d12f2e8da7b15954a142254a9d10d4b5524eca5198886b028c75fe32a32754446d3c45c894c14a18f6ff41d154e5213aa5a3692b4a6321d56a4a5e2936080f60a9c93b334b53d49452bc5211260ca828aa2ca14753daa48ea0a2ec65321933d4a41e9270529652a152109d8ea0a368ba52c64454baa5883a0a751158392f82a1286a1e874593a4c9150878e93b3323b0f0e28ebc52d043ab333a583d1761ea2c15091051ec34f6a909cc766690a7622c651662b356ac4c3253d9d90a8887521507444994981d622a50b588a749e8de20a643a94a4496a84c14f613a7b07b8e9327510a50c7513d428df0f60c142e932c90491d50f2ea1a4ec45521272923d0704292637d0c2ea569da532541d0d3589d09392ca50d13d1bcaa43c74f6991599d8eac914199a94369520db294de27112569d9223292b4993388c163303 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
private def bc0_45 : CheckedBlock 0xc0100028000000000000000000000 0x200000000000000000000210863faac000a00000000000000000000 :=
  ⟨chk 10 10 19 0x2664e54c44f107592925426468294d4e52f105a1a5f3f0e3334442b60a9b48656ff46424499434b52b47da5aae33a5e444ad26430696958f70515b8487b21464a0a2ed2e86f13889912242c1525127356869ca4af105956d5c48ef62d8da3a90aff4d897bd533475093052d3c4d50ea52c3570b33244ba2461b05088d9dfe10a4dd0c8b10a95cbe0aad5493d4ac9b8cc4c45943264853888b17288849329752f54931495194ad5a25e6513411cd20a28b256939ac7b1951938ab68a14d239d4238919750517cea990713586b22d19828f6ad4887b1448b041ab4c249d17450314ba444cc34fa2153d414871325d4bc3eafc2b8ca648ba912568f16756c243d8ca8691f4b36820a56c4cda6f2fd361ac892b4448ea612456b0315a08556a7a2fc140b50a0cb134cc343046f82c74a8c265e2fc368ba99214a8ab481a4e90a269ea3b05424e24d86d0a21c5274ceb623a5a53e260fb335ca1632fb0a9828d21d53e3ec731948f32464bc43787d17666869e2a983a4a48d361c4295524d9747a9f46d8891344525292979fe9ea6e95a4a82954fb25227691bfcf140cba87a228e8fa82a6d3229711485393049b4952924a86c4c869292b4c135626f10ad4d88317489a5319998653052215d3397c0c819274f5034cd252069b0f626c9154a6697c4c32a6735ada42ff22607195a1c5b1fe78a6b1354a4240e330714d3a9928e9324858220d5a899312a53544ebe4d854c7434d347d93bec6aa528c82b6532f25e4bcdaa58b59ed2f99b54b58b69b899f64b54908fa78b4a6b134ad332e8ea8eaa452627191b60f0549c543595243d158e8494a31d81929253277a9154d95f8c85fca50906b3887126d1510a4dbd4a09365ac0c214d7090b62eaa527111452a6864fa2a9aa770710a47a0e61c64fb3a92b10a3d8baa0915112b6a92ff51509389378cccc55d521ae3205184a228ad353b07697a26a925e9a90a3dc6667075292925e5ca5654bd44bc24b27979c4d64ae42ff0655487d1bc9d96d151adfe9092978c4c8ac64958b95151d49449a4a2566588ccc1dc54e22272915f4f6528ac95118c923030b68c8548f72f455210cb1949667071214741bcff17652a997a2a83955484ad4549f90b298cbed3248d29256549274ca4a2b295c6652a1c3c2d8b24ca4a2929ecac2c9321ed531325f0948666ff14d496124bd524c83c4b58ea12931ec24d6b13949418a899cec4ba26991d419d2b35a4c5f9bc2fe869b23c8789b0d649495590df0f899ee33031528ca56466060a99d8f709504a1c4438c94990a5ac97e4cc652199c1daa9d (by decide +kernel)⟩

set_option maxHeartbeats 0 in
private def bc0_46 : CheckedBlock 0x22000c0100020000000000000000000000 0x200000000000000000000000823faa8008200000000000000000000 :=
  ⟨chk 10 8 18 0xdea0a3d3d2747d10d4a67a589b45056213ab18899294c3c9e8e6b508979a1f0507b50d154e65629e4dcad3794e5bcae1a0ea6aa728b2763229aaaa5a8796b1102a95b3d4392d58c041acb11166d326ae5746b5a8a95bc34a0c164ea507547916445524ac8f2a54a4e94f038a9c3c9bcc90fe9e47d5ca491e52a7423d194ad1a49846a24931ad321cc78a252553b04da4fc55eb621daa549596096f3d2524e956354990d54c95646b050f25878a3a3c4d8f282a520a7cfe973950529439c4a0a5233294b567a1bd3f22c734a54f2b087d2c6b3985d3552911286a526f4e49305d538e68f43993255ac740d28f2ac6a91e734ecad928d50e25095a1b4734790b252944dcaa15511284a519e9e9f953594393729f25116b72b67a234a925299a3c4d8e607539a751f25588a1cce0b090ed4c91e132394387b8292614e43a0a94a24438f2934946a90e4ae0a8f5a8711e53a0fc993cd0d588d54156e26c87304b714f4396e528a7225272960a8f12547847a1cda9927447ac4e6b92c25c81d6831d4242acd28f24d3b92a024ec1753b2524d322530d05cd061e48d1e9bc9429e1e7682f9331d1746523487a3aed60a1a0654c96b1d2e53779814e992a9b48549d09478a4cad3b49d3752d650e099a1ca478a92529491ed7214f4394ac32b07b5bc65370a0cad6e1d4674ec5950d8ed3d2d79a325f16f0f13243c52d727522486a963a76a3c5c89badceab595a479e286c9c99a6e56c260a9129210ac124c892a4b5888a79264494333172b58e933768b58f647ad61a1269943c10cda449423b4934288b1b48546b0444ad41cd1a2e9e64a1e4238f2358933a90a0de794ea6437a4e05d92a1e66878870e637c34f15ab5445525358f284a52ad10d5495ab79e85253a4d8d25290f112868487947a824cd7249aae379360aad50da1aa552b46b1b6ae47133b59dcaca76b59bcaea9c95a669ba7625655368eda090956adc248a2848f255d5a8f45c9408310672a0a5211c6f21cda8b2e6af0d588449da49c9522ff (by decide +kernel)⟩

set_option maxHeartbeats 0 in
private def bc0_47 : CheckedBlock 0x2000c0100030000000000000000000000 0x200000000000000000000200823faa8008200000000000000000000 :=
  ⟨chk 10 8 21 0xce5fa1e64a0a94a2caca0a5509635a0e5590749d5f2b5294bcab15d168d27a4a5054350a1cc995151a41e62a90d298a4e9292b29e6e16e1a4448a89ba162235a1aa2888aad0d24a86a562e8e28b27cbc5390e4acab22e22358e70f4c8772223ba2ca724e97a1e97798770499cc3455c3c6f5681d48d398caa912b37a5e97256a725e5fa4c1cc9314152e6e95a2c9756e8b0d14f0f5b92b28a8aa0a94ab2988ed51475175572223aa1a571c4920de5bd2d2b5661e8b478673cc979590fd3242879a347187a5c21b2ba291a3cab28f0da6f4eb0c9490e4e835a268b6a84949d6e51c8b09199e9e990ce4bab42e9162dc1435786c8c9393b5436a74de15ca92743795345414732b6388f24993a5b479112350d0e654a6451e8695adc25d2586bcc50e0210e4a7685b46a563cd2591929aca3c3c91e25729468adbceb237a761e9b14987849d459ccbd0f3248d8694105949d6f2f16f0f445aa4cd0f0e65061a91a668acc5050692da6c4b62286a0b27479450de4dc8346a2ab72144ae2280a2a8f10f9da22d51e657d6e498354791a10e9b22498a4c4566297a2693a0c348a28f0b68dab88f354f34bd0787c355214786cecd53cc2a4f343d1a3ac449ec553aa512e528f32b4974a40e6794e90e4bd2e719382748b36ca42fca54ea1a4ba870716c2d8ca3993a85116ad10eab4680fdaa7996c3ccb70d07996e9a86a353d5493d10e4eb548d12e4ea5245486c8d0520b290db43275aa6f4d81dcde5b10799a5e2af0d528da53a2d2525e39a5c86a4ca19169b5b8f348d2f4a53325c9994aa91d4404732da3439d0c55cea9487345c9c8712e43aac524f246a6c4191b0547c242a44cd6e56d0cd58296b4541a51597ca42e9373912f3189843e52618ee43aa5271b4a0d0c8b15f506729487134ab43494e4dd164992e49d2b25c9326e864ac456b6618e6429053114120d52a52af299cadc249064390f1dc6f1cc651d552195322a5473c889ab6418d7579cb561a04dce5aa4689722d6e55d5d458482da8eab0ad55e8aaeca450d365498b3108b9992924e6aa2d5a4fcaf96f3329d4351ebb2b13698838aaea1c9d2f4dd2b2ac10a754ba8aac9b68e23469126648d3579493f43c3622075438df570f28f27b270da262afced23544ea93a1e9585d435390da55544ed4c9094dd2b53899d7c28a835b49adc618aa5055f5ba520476ac54a11bd294dab448d32516765584bea2992b53b222b799859e7697a6e95a1e99aaeb794886ceebe539294ad268d22a62a866aa7a7681ad29ad9a48d24c8710f5f568948b45518a46a4e7324e694c88324d6e50d5b0e65b2ac6947a5c47a1293a82ac95954425d569dd0c8f3993b1e49323d290b68d4da764aff0399e6794789b265074941374186927848519482bd04b68f3893f4ed2f43c36a13250db134b493105879fe47a4a1ab0d4b52327b0924d2538c9c849e64ea6d07083194f224c97a0cff1950a3992947add2eb9 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
private def bc0_48 : CheckedBlock 0x2000c0104020000000000000000000000 0x200000000000000000000200823faa8018200000000000000000000 :=
  ⟨chk 10 9 20 0x61c3cc125cb5274a5a4e534c345592792528086543c43d32549230d0caa725ca2a2a9d266ab0de1949d1bc8b19e572961cbc4d93a2896a2a44e94db09f695a649591630cab24e4a4e96e9b05d244934e82dce64ea66993ce7260a0e24662564f326cb7559314353910f26d323493148c944e9450747d2cf2275331e64c925276928be86ca4a494e9d35a465f1d2562a48f29d56264a59328b19cab3592f111275488f2ac36a353a4bc8f4988b2ac8d0b63e93a263115591af3324324ed4458646a144793a930dab74d830d0d649314991af33048ea3ca2a2a8685732417d014961a751f6522463e8ea5723d198eadd22bf1823c60e9c86f97ab218278a5d264e94717c2fcbc97c3476a9cbf0c194a4c691ed22235860b68d25d36514a722c972247b0854e9524bca42a68a2b8f69b93a7d0935f95a378f69b2be4d8f67388848a5ca724c2fc65428f653c459225e2b8ce3b5294452f1d52e7d26c7b558879265f20d2f2ac730ae4ecb63984899239ca4ab097aacd747878678889da0294c3e8a971ec9ba8e9ea5a19e5e9492f1cd29878beca62a50cf66f0ce87a6d33131364b95a2ba8789e55a6f2f2fc5ec914b85aa5d5a3994d1a47d1cc7b6093713948c116469069aca444b82891b132b65ed2e28936558daad3588f2ad7e2e93b291438692f29d33515512144f1be269e93a2ea647909e0bda8691358f62eca5324d97ec9928bf1339284f97a7a3ea662a1449b1e4752ac971a491292538de398f24d84e9e67a9990f1ed2b97a641e4ea3481fcbd1a11abf29c3ea5c92a3d5650ca71e47b12ba4cbc6f4cb041cd222465e4ba7ab78e87b1bc9b0d651cde55a6f570a91bccc2d556429321f5154e84fe567d4bcbc2353623d5226c9991a852ad454eafe22ff (by decide +kernel)⟩

set_option maxHeartbeats 0 in
private def bc0_49 : CheckedBlock 0x2004c0100020000000000000000000000 0x200000000000000000000200823faac018200000000000000000000 :=
  ⟨chk 10 8 22 0x12529c1ce5649847ae4278f687bfc5395b3b97878cec5ccbc39c94434fa3997f2989a74528e61ff3f1fe87ced4b358434ad2da64c93b8a51751e49a4450d324e91e9894e3e813b4c9bcd2ff274a5077275ff433587b41d0d4e52d2ad374a4d511d4b98228aff25e4a4352b41d0156e1e1851f5921e2472b41d167d90743d2e9b91d98cbcad83b52d5b3ed498ea2286a0e478e75f4392d495290ad94cbc93434ab1563da1aff0b23a8ee51caea495a49d7d1120e43e8688a6e96a6294a5e428694a4264ba8b4c4730c2a5d7c8943b04a70a56a9498390a355329d0b49832f4947e5690f15e0e0fd072642ba1c73afa5e263243550736a74448da0db133fd56c1222648d294a157e129498ae47a924b821d325155a52c4ea32f262398f687d0e0a2652913f1a58242a6e8687b4cd64ad057aba0f5f3fc25d43405822af612b417d324b95aa2a1f29929372b6623c60f1318287a1a53c1464a5227427443af73b4347bb093ba5ca53216499568c910d3594e49ca50b2f48a3421aa72d8ea458ee1ed2b22dfe2648f488d524d721bc5c95b0d41c619075c94f2f21a37a5f1123c998912fa0e3786747957a4c741ba5e35445ab61aff12b3392b4ed072e4ff476664448b53c3d0e4bd15525453ed0d1434a61aad25e4ba3c94a1a97a6ea2c44b982957286abbfd3d4b42e54e4ee8696c3c949455252952d3d43a5ad51aa3fd0ea1ab4aba5c53a8a9688526464a86aca8ea69dc42a769eab2a695a87091a885d29cb68d516520ea2d29c56a1c99a482ba1d2f2f15629e3a45a8a9692f070874752d33a5f111575654d546524ea923c4978397b52d2d4a6224bc576a8439fea7a4d5a264c3a382dceca724e866f8982773383a94214e68d12b99d14105898ea83ccd0eab22243a3c11b4355a56ff13ac35faa42149721ca185724d2325c9d339be9e14c5b0de4392e4dd432da46d52b5057f89950d221b4ad21d1e0d64c8f6a193a5591f2520b114ee1e222a10449adaa15b95a8689a6e92b548f226932da7442aa57e9b0b4aa61a478834dd49187254c4a77f8b4aa46d23d7204199cbf1d14ec31169897b9490624d32ff13f1edfe2790d458bf3b48949282506864d8e694c3c933ec1d526538ae29c54855ad215699a8a46864592eff26e530d0b254a1aa2c442b62297a93310a91cceaad8b4a5f2986a5a99a62b9828afa0286a2c15d2b548999cd42ff12b8e9fe868ea9d90aa526d7eb7 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
private def bc0_50 : CheckedBlock 0x2000c0100020800000000000000000000 0x200000000000000000000200863faac018200000000000000000000 :=
  ⟨chk 9 9 19 0x8f2440d65d4e9014a4934887521e25cb997a7a5b1e4737fa6416d2205c9ad2f2f94b244ad331112f43e262772f808519e885799112460aa51864ea261e671284c12463a1cc2769e9f90a1d4a0a146d5c89343cf4912ca8790b131bd32215131c62244c97444f31d59210b132748b10f2ad16f323d115289123c4de9ef30db1182c6444c8b2e90e1742f96cf38285f8891e25e9314d82a323992e949d48713382c44f36189d50d054f50d222226851fe2ecbd112d91195b0c214ba911222ea1d321cd113cc48897c1c438e729869d592a913a4965e2e864c752f4ca0a2ac32a1c46552c38889cc34a2a9aa512f6190e45c448cc95098082b8accad13416a286cbc7b1bc8712686a5621e8b54a32f327f110972ae269f9e7439492f30d011e52921d1e23b25287114253b08e8b23cbb84bc750d1746f978f68891e4590f297fa344f51942a562e84ae0a7508cc150a36a657208e9ce0b2b7f84991a94cfcff43c4a61a2fae48f061a64f22e91e73548931327304fcffa1c145f39a5e752347f89e47883cbc30cff49c55193c9293fd0f4bd4d0eb1513b3fe870d42494c660a17cc38096d225248ca2a97a1b0552813b54a160aff11e52c751cc3f23e3a53525435fe910b282a1a8ca9516b7 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
private def bc0_51 : CheckedBlock 0x2000c0100020000000000000000000000 0x200000000000000000000200863faac018a00000000000000000000 :=
  ⟨chk 10 10 22 0x55d4349c23d6a21b6926cb52a44496a3a90d428fa8f5c860952a2cfd8684c142be97389365a837869338ba42cfc8f54916871e6a592b10695a1a5690d93a13432565f3ee0a92a447d8a918241a4a57c2de4ab1cad0d262fb2fa463a10e650b795a2c56b0456a1aa916e916187dc3461c94b58482ed25434f5311870d4948542425e4e2e90a479c42151d2e88525c5b2faa44bad5732f09ea5e8611f2b048a5e56875491d2ac8b4341f477559751a2442a6570d5b8b92bea1a4f5b5448b09925e8625d33515523051e2e42467f6112288a149f9b48b0ba715156f2b8289fc446b4dbfc2864595637a340ee7b45aa4494e29726dfe212fb037ad49156982428ab4ba346a9315149230cb64b8b91ed6a48833924b516c915687746aa42352e33d0e5f1311d44d224488d3e8b71d4479223ead53642afc247576a8a54792e4397e4890544483a0a0b70f3fc2d90e7b25ceaab055a232d83a94154794389b2e9475293382b555244cbf2ad092670541ca523c9894a618c353cb615a94a1a4154b1320b090ce2dc7443cc4be0b25b478ad48aa45fa5282a5e41cd54a5254348f8485fca48f1e586584fb41d3d4cadc94a263550544cb60aebf44d229b1334595656a1a53cab8f62d92f1354889aa536ff49c544c86b4be3aa08b90c34682c339929f71d4c91d3aa82794793712b619fe7912b1246d1adaa9b4962a24c913fc6f2a48d0a2a667e9da1293837bfd2709948a365e6b94836a4a9b30c39987332642da1e94a86468ab99a4e92cbe224dd1d35494986569aa26d4a1ab5b799ae321831b536d529499464aca1e09e92c751520f194c95b33038cbd0f494b0a4a8d0ba6b21ea19fe5492f468e697464a2952399bd3251d0926dab29097126ad957432a5fe25235bfe6697c46261d4a518652a3292ccd092343a92661845cae662a62a9384cd16c3111a2a3a8aa6c88c9c8ea450992a3c8c83c676a5494752ad1324e668ec1c272933ca8292a761acab24e321170915cab06b9da8616d83a4719444ff4ad1a898ce93a947524c1d4d67d99855c94ab8fa1cd274651a1ad2633a6c4991a93c4e52d50ada4a9b2a5198ea129d85d30d1af35fa7423255b05092a48c927465523e92e4da8a84adcaea9b132129d12b4b61e50ca92ad0f898a95f92f378245572f048d0e5e44e9612eab349ad5a1125fb0c5fc251e0a95fab327515095ba36522a48924a93a9a791369e9599396f3f05d35a4e49d2350d07a096f0f24a549bc4fe1a1dd45275234cca2a4c4ba246b49d86122b71ad732f286266a2e165e2f7279c84f51c9350c6fa6c4d324ec45a83270de9390e89aa4a6887d2d0926e8aa8aa0a74b92a2a19be5e8c88aaa5191552d43c8c9ad0e2ad4547c1c3c4d6264ab48a3247ab4448d6958998d6734392647956bf22a938a6a457eb7528a6a7655afc35a2aa293aa59f45595aa8a329da1c2fe4643d23041c1d3d4ec652f50cb79d8a1cbc3996a4790abf24c990aa6f2568713d35a5e5fd064ea505d2de5e3c8551ad2e4653243ae4a092621d234254550d4d264f29d894c253b2529da246916a75212935f89499c93a52a0a569dd5cd69b27a13b1926c8b5fa8621c9399c7b26455d1c931bcaca8b1950e521324395a5593a49c9c21e521f61a55d459ca365f136a85fa74a5264b74dd2f06b878b7978799bd1411eb54d88b52a5e2a44e89d3a8ba4395634912429529b0754e96a44a957f2705b47d54ce5430de49d164b95345097558339ec6ba2cb437a765e30c24c85aba6c692244ea94a95fc4e2301 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
private def bc0_52 : CheckedBlock 0xa0000c0100020000000000000000000000 0x200000000000000000000020823faa8008200000000000000000000 :=
  ⟨chk 10 9 23 0xa7bd4479571d3b4485fe958757a8ff23e3a8b4644251d9087f9d5523d58256d0c9d26a266608f6a1aac8f7a84da4f2b4749a982a791246a034b4650908d2d4e68f4b50e90a522ae6b06b469cd1d2b45a9172150dff11045246b20ea875648b2445d2d48d7aa126495a1cdda2829142453cd60ee3921d162e91a224671cd6a10f1d50522f508943bb5562b6522ad2b1433d18287060a1cd6ae956a3a340de6b1d67a46a3a55d0e9911143a5230ab4ac96aa38a3d7c53a1c794783aa456e23a3acf4873b453a42914c9cd437f848622752bea5a34a595aab4a4122428e6797a88e9e5217fa64a4932ed4ec94928ab48406955ad4a1266968ca3e873c63a2ba9128485464a9226124d87924e96a4aab7a91d485194f4893c52d5282acb4cf5ea79485191258e957090d6a526d3a5544e90e52cf5112424251d9e878cee6a4f653191355593af519290cb41a4f22351d48941275363d52d64a5222293aac9943c9516f323e9285f4ab19d3a45c0642569522969396b013cd1d11f4ad43be9324644ebce7a968bba2c994f5da8ec854a28f5f4ec992ce95a2c3c8b8c953a4287915469242a5257591bc55cd63a8f2994751654cf5fe28455d3253a2c9494b4a64a2ae8b8c88922d331d2ae474f38c89a1156a8fa940e73f2ac691e55b5ac249d9fe8496aad0a7789e695a3252e22569fea943b54aca4a559521a5e64b4d53cc50d214d5154b4876aced4a0a51a67a9ac0449e8294a669a8d3114545055126ca12ac753492743c944da6629c693b4b0aa656264a9275114f51e2dc34c4525a19cdfe1d4ab222378752b51e5ba668b15b234b79287fa8652a75aa2ac6756c044dbce1223cf3444848ab2b6559752d1fe8d928ab88a2c39a4a2221caa639a569e99d434c88347d272a48d27de69a8833cd1e9d7aac444894d6c526768b08f5b983438e92180a56938736a85c56e56d0e130516a908484ea82895935da4864a94a456e5290e1133d4752d494a93b5aa4752107e90c9532242994e92b26562b9 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
private def bc0_53 : CheckedBlock 0x80020c0100020000000000000000000000 0x200000000000000000000220823faa8008200000000000000000000 :=
  ⟨chk 10 8 21 0xc95a52d415294c48727a489324d4910d66a9736f4b8f652cec8f086ae4b63da6c30e5298a9246896aa65b5283da342da94b2a76d52b73189a22a914a389523c50d24499296764da2c35a4a2e48dad86f18e9e54a4e16c44a5c2dea7cee32a2935a5945ad9c427a8ea58f69a9228d122ab0a2882771be8e2ea3a9aaa62612e6b1744b9228d0ba7b4d92126ca52e5190719481be8a42c4d1a48494c4c78a4eb94c8b92e9aa08ba2c854a4a55226b3d25e333b24a94d6d118fa746a9922e4b2a86a5a64850ca7aa528d0ded535986244772253d5585aaa4a110e8ca5a0eb192e88736b249d2ac516268ea2253d0d152174612a4f14390b13476528d1218fadc4c632a4859061bda766a93b199ea22a59e244a9516a723e3d49d3c516434b790e9790d4be768b52c86a972506b4ed6c4352d4968eab21a9ba0919097a34691d51641912479564e95253b0c43a629b0ad13e8a30426c9943a2c9d919522366a5588d26e8e2454f139489f0c21ad1f44d294c8b755a2d5b13e8f8d694a444696ec12262b6794653233a529d1565b8eaa7276ad94e55aa63a0cf0d03593e1a44e328b1f48511e448fa282f123d1648a6c23f3b4bd16a582ec3536a923e1e27189a7a3ba9d922a52988b1435a3e94a4e89a123882b2695bc341330d5ba4e6d5c89d8b625d0c876a911568a8c8cb73d5114691e27b2544c30e8e8d2b55621aad444b9131a38ea1d51e389255cd053607af529ca514956d2c3aa6d09226a394e44d9223d1f294a71a4795b8974d887325314249b4a51b0d28e51d8a14f4746aac6494ad54585149c03986c4e8e47a3ec328e46a949d84b9ae4eb928a9ea5250c8b12518cf25ca5e829b4e95b4244492e6a90a45cc434d2438a3ca4d048fca4ad92d4368289a6c89889c347ac8ca5525118fa1c830d545a9d52b1 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
private def bc0_54 : CheckedBlock 0x280000c0100020000000000000000000000 0x200000000000000000000220a23faa8008200000000000000000000 :=
  ⟨chk 10 9 23 0x15922c528a3a33294d65e8d1fe4c4ff08580cbc6916e52c512943916a38ab22cce3d8af99c8d1ed19488d21ac7bac8524694b9228d295199788da186f50c7721d52ed09aa5d1a4a5da8494a48828ab27952535294eda1c142da4a144f11e297ca5864893e9d07655a4aa19434aca19434aef66b2adfe3b4829566194a7fcbd16137434252f4eac45492e58886bb53a7f91d27aa19434acab448f645846a331d4e936f128aa38a726cf62935b26e86ff28e3d93a48a8a39a66a195727a23c649b1128b046da5234378bb64a28e93d8412e24a44d6e528d406a20f63b8df51474a3a2c8725c2ea52b1549298a95b4ad8aff14a96a8a22d5f454accf5272ba62d1e530d0adc76924a60221501a88a976880d85221c54a9d04f93ae449c5f2953a539053fc6b4b8a3a3516ab13a8ac665e99029e6b49564b98e8adc64ab2a4ad4b48d4d54380889044a5eae8d2af1d50ca7789294d45466b0150c4d52b2a615a5e6b4bb144a52e4c95245a9dfe2b52d515274f429e6256cd496a34549792e66a4c9feac91f14ea3cf48d788754d66343828850a74c91a2342193287224a7458c518a2266aa2aa32f4b93eff01da5d1a2a4ce21c8d3d89719c7b92bc41c52e3d9224c93eb91525c9223e90e45a5a067afa1cb92464a9aaac468ad488ab26491194832145cbc54e2153e2645ca7ccf4376b045383ea94b12360262a3a1055491b497689f276a3bb44654aa73d8afc05212971d4942f2ed80b15194c951415150daa746498b144487b2a6329292221e8aed78830692ed091538ea42c64a5147768b6a92c5723b41ccf638a328e9da8d0a2ced1a76878cee324bd198ea2a2ba3a9ed52a52761654ce771911b25515da91a4213b8c95246bb63a990f2389325c845a354a8a92b54ac53a05e9795a3c60aa38e64c92e8d08b5451a21c8b29c80ad4f625d5a3390118d3b3508d584f64c93aac92f1cc97a3aa49695ab126b1d23a474ad9ab14306924b45d1649949445a451a2258a0f64ca363a0d67d10e4c95a912768b10e978c85294b4392244ccd1d25d52ed55c1c2d45b4f9165587d25646a86978f2b52b42c90943a1a37a7a34a2c9a90e850da2946d4354752d3b48d16a191a9935860d8498c5535182458f643a6b011329ad6498c244591b290c146a2a4590eab24e2da7d1210a9f284990869351a41d2b4c8ea0aa875589590e454d719529128b76883912b514a38a2c17ca113b978f6474a4751c5168505d2ac7b0f164a12516328745a349953850c9cff424a55887fad3451328d018cd69994f5980cd444c54a191b2f257250d646c9c52a42277074bca79aa4b091574d56a7891b291338e89f2946f1cd1d9ea4a5668a11583ced2b2ac8d9a89f4be53194e9070eda18ce94a5e2967b4ec8d4a52fa38bc51509b0c7c23505264f6959bc30b0747dda58894bc5054d4ce8707383894a32ed998de8b1da8288ebb45d10d84a774346482a3a8ca6aa3c1ce6979070f6829da7889a4544f83aae874587b1d45d1850746a9d52d5 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
private def bc0_55 : CheckedBlock 0x200080000c0100020000000000000000000000 0x200000000000000000002220a23faa8008200000000000000000000 :=
  ⟨chk 10 10 23 0x132969523e91f050da47bd4399223791ea5324d520a25c98c143897335838b96aa521c6231f3fc549823056a515361524bd0d0708b5492ead91e35adc4bd2e850ba9b829292dd0541ca2a5a3fd519a88994b051a1ec634b41eb49448d694a340c346aaeda96b044cd273d51a525273fcea96aa62223c8faa24dadc4dbfc25d0b110f546a1a5c9bc338de5c92e39a46469365053b30c8b10a4b9cc792349b5b8974a62216e9b04dd6d0b517f9ac2c3119391a44536894c9230c382a52f12acb725e5bbfc691437f92243a969aa5d5a464a9122978d6b716d788514d6739d92d5c86b21d570716e468ff2255296c443c516ad52835c9444890a36a2a0a8697a64b50da4cab41b52e10d8fa5d6e43912b90d65c8991bc83adc8945a95ab0110a978512ac7380835cbd257fa0e203334be6a4052f06b97bfc9b948f515ba0a6b254a4479eb2f2a507648c32ac1164baad1af54c5290d690bfd2d88b148892924223e5e61c4448a2307469721ccc30f53da4297a3c83a5e6f08b9788f1bea2a1bfc379e2b94c846c0446c7d3d22297a3d4a23c1e47b48435cbe02ff4a5aa1ac97bfd072b4d555a74465164d8e654880b55072a41363e73439590e68ca928fa2ca95b86b444a5078cce4a82a444788755912c110e9996e55aa48fa74517072f6192e0d648b24a9132a1822ca99ed6e5f01035d86b64ce8705151574a912eae952a8a149dadca46091e2b68b439594f56e18b2f05fada7ea79ad5f4b95b4e85150f594dc942de5eac9aa4fea24dc85fe26452c73828d691224872949b01ff2f55cfab74648ca1cd6448914da5c47e0eaba5a8c8c18296e4ee5ea91529d5cbb44bd1e8691a939564444c69244a529b4bd2e1db112350d4bd526a95950d2512747a1a46a8a558a1d153a44552515114b93b97b0c1448923eb2a491a4e88f44552a580838ccd110e6ada229d25ca8ab64e9169acbc2154f4ba67432b620a88d6d3150e4ed50ad999aa88a6297ab6528d21546913d2eb708f4183ac4529414ab998be4b8de43a5ea97f915274a91533119c8f8389d09d3148d20d1e54a1b0721a83952aca4a469369908f4d846cbca956c9b2ad3b1107e8f89e92e6b7f833d6e1a47addea504850ff4164ed54a52f0994bc4d428dab71ab351364cbb4b090b0728697a0e4da7572b10638296223e224e8da0f260a2236a3c44a655625345265592dd0509b113990d0514e9565a9164698688c044348d448734cc1413b2f9dc641b5aaf1529414bc16ca58287353d3b769621db454ee6a8ca527111e23c28275269cd22b704a512d52de0a2dcf2a90912a49a42a4a8ca1d722344888725d625c9414d48d1ed923254a2c553070de469522cb21435155065e92a644852254d5255932b70dac112f2360223c5b2ac73576a654c45ea2a280a5d291924692e5888dad8c5405590aba0ab2378c6574ba5a562438f7514a5332522c16c9dae84ea528d4290118c714b89d2158a56c9d4cc4450876a35165890a4e88d4c9354b9355cb543152e4c8f643916c112139894a448b1ccaebb50a485325a4a5589252967ab72a21cced076872912dcbd6e4387b25e871cd35515aa11e912649722e5220b2f21d822da7aa2c5b1cd0588aa5fea7 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
private def bc0_56 : CheckedBlock 0x80000c0100020000000000000000000000 0x200000000000000002002220a23faa8008200000000000000000000 :=
  ⟨chk 10 8 21 0x1d5ea84a3cf111d2c64a43d3d0508b4394e20a8b4783ca3d3a94927474a7244ad2d3351e288993290bab107b47a744d4f2b70ca4ebb447d664a234608b93d93a88925444e698a9c6723a82a3e860d6a723e5f4b0f60f5474bac5478c54469e4485395b2f1294c95b254883da9ced21c892343aa2d8223459c7b2da653a53d2f54aac225ea0a74b90a4c91a7896c415221455a5629721a90a9298a1280a9cf12d9363c4d6b71228fab48fa76860de0df011b4a5234850b180bb49d5396e5f3b12d3163a30d5b8090929f216aa62234ff2b45067a4da96ad8f24291a6491ef5172274b7324d5235454d4a578a9284c7c4ed325492213a52cf55a6085b3fc7321a0bc9f274a59ecec28256c9d21358f2996ac042149d244671ccd64dbb68628a6a9365c96a4e9d42155b3049d30e86628ff2dd014da647f96e62a8b290b764ab24e901275326a8732dd723147aa024d98a994d4b7a59e41328b4d8ff23d8a545014a535112a2a02ed2de80b16961ccc3aca1e4a1414a6968f274d529426c8b2753215d99a3f4ba2ab6f53b62256c54c5461952a49924391ec52b6b72e40c54c94a8521d494c509adbfc4d54a4b94b888a552d5a222754e97244541088d6e4e52d869d0add4682ff14ba0ae532234ad91a5ca65096ac041695050b5b4d4a97fbb65e3fc2661a5c8b2c9cb6324b896eff4b54923d164eaa254ab284d6c1a447c052d51531192f5424b92a56e2b55b4ec16e824693a54bd4ed0d6ff26d323d4525fe7aa1298a5aa08ea36a5c8539d0d290ad1d4997f9ea4e91a8490e26b091414cbd4eda584a51f35264c51018f84f3d6b6b7459453b480b146d101a0a8b2908f7a9fe994dc9418729ac8a2a758356dea52a1298c4434841a5c99101a19cca97f83696f013b57221a54add4ad55892f2a287132ed10eb102360287788ea6aa1a1eb7158a8a4e890c05254c9414d58a5263a2de86a1dda15d7693a4c9cc4ea3e5b25d012c5734b1721530131460c74225e2a29729a98a5060287a593a1aca5c0531524b958cee0f23 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
private def bc0_57 : CheckedBlock 0x200000c0100020008000000000000000000 0x200000000000000000000820823faa8008200000000000000000000 :=
  ⟨chk 9 11 21 0xab97d5d46a7a2c32f48c937d9e3290ac9268d48943564872e56a2453f0510d2d50997a862332f57e8e918919aa3e1574050e6d5155f2ad624f91950c435292465eac87da1a4c97ac60aad06f4a49197a2a14d51e5262a2b2f7a92978a3213a559732f12d36a8aaf93e4bd2255a8691ca60229b478f9472ad4d14594893559125ccbe0a4a64292a6424e5292b24af97b57e52aeac20ce8b4bc6d1f55d1635f4ad326085ecb1a296b29828933d46f26c30eae4fd6d2b8084348ba296a39c149b8fc442ad3ea297282a8e575191f6bdaae9328eb13247da7e525ec4d65aa6a2553324b120ab957c26ebe94a7444936f18fbccbaabe9384f1e41e56246a126520244a429d242ed1a44e50529cab94abe4f85b57e024e4379ea629951d494a78f8c557dda57d1f90a6622111469323ca7c319329d0d6ab0b6692444e86394926fb054994ab3390126e868a923053b55a0ea27ca41d51555d56f50674f87e9a90e4b556abc0453a4e29c732648d9491555927050993ed052a4ceab90155bb4474d24c9da4fae5823b54514eb920a425394949d4868e4987124d729f83899112359272924491dbd5f79d2cff (by decide +kernel)⟩

set_option maxHeartbeats 0 in
private def bc0_58 : CheckedBlock 0x20c0100020008000000000000000000 0x200000000000000000002820823faa8008200000000000000000000 :=
  ⟨chk 8 9 18 0x1272e44f5369d9324fc7da5972939ad19084d45434c525978484bf2b42423557633ee7e8c9092ac1c53f43a429ea928cbee4e9327e6197214ba1c840db4ba3c8d3d1f69ea8e6a93d27eaf27848a3d14b69eb2125f5f28a5bae4236866d28e4f8a3b0cee575512f83d4af2b5b85748d431dd722ac87235234dcfe1a0ab61cac9f49c9b23c30d2195a4e4355f26d1f47888b94ee0eb1095c163ab19219d92224521329921b5aa446622c7054852630c2b9864dc4488a427ac34d5589214442d8ce4c952f54753a2dd252521929b10ab721d6310e93356430d4c5354f51d21a9a8564d90aa1932588935bc157213e499525a91e489e2474911b51209949c753d2dc85244b15cc149d129515361628fa4a3b112424ec964f1f11625a3a3792106a9530d414964acbe9894392ca65e9da0ea7 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
private def bc0_59 : CheckedBlock 0x200c0100020008000000000000000000 0x200000000000000000002820a23faa8008200000000000000000000 :=
  ⟨chk 9 8 18 0xb085f7f91ea5c7496c05192e43fc90a7ac527c8f2e51f52e3a79051e1a1f53a6091f1da59fe5cc1c545394d64e49ab4525264550114f949fe55b14a1939724854b22a1827562c74b93cadc16e3cd352f6293aa3852c914396e931063c94b0f217e972f488b6c586a3e23e43926712e53f83927505230db2947d3b2746193a369222ac691f4c3499e456a1c535829fa7aff8a8a3cbc47d4b49a46c323e21e5eaba7eff242b90f2b7808b72e4870b71d4a6329918615cc39f93a5591e2e45c92686c1d15484ad1fe83a3e4c55a90cfd0eed296224484e31f9391f0f327475093fcb95b8a5c9c8d304b946486a92adadca59224655a5ca8a84a425aa1c3fd2d9092729656d4b51e4e36c34a8c65324655a56d6f0111d48509a89725bc7c49a1a132b9a5a32ed978b924d153b4a39524c91a49cfd1983c142763e8c897a74931d4ff36a2a1ff27172bdaa24da24b716b2dcfa328ea428da53dfe11b1f1b4f293828348c6b50c66d4645256a3e8f2848ea388da0675ac15093fd129aa331f10d1d4935a92f36c044351fa59fe97a32ed1194cc550ed51291b61a828208d30d4fdfe485ea4a5055c91f0abc053684855424c5979b55a272139a4c7e428f1b49092b485869d93684c348f836a8f0d0db1f42ae45360a8aa120e29cc2515414697f834d5d2108390ca54709a4d8de388f34d0ca7fa529da8e2fab73986880c852d10a94a126d195055cc9d6e52c44926768b742572969094dd5d1f05352d360f2b94b5314a438aaf1541509938ff2e63e6d6a897c248f98b3f48d2d10e828859aa828a9fe62c860eb1 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
private def bc0_60 : CheckedBlock 0xc0100020008000000000000000000 0x200000000000000000002822a23faa8008200000000000000000000 :=
  ⟨chk 10 8 21 0x12158a2ab71159085b6425091a29e39a658a5c9ac4c88f4bd274fcb64a4b94be42b15bc34a7a4225e3993b2723d214fd8a1f49d1946d2352506558a4a4ea428529256ca5a7e8d58adc95a6ca5a3e522762b1130411ac55ba4a84bc4d53b4a49720f258d5c589ea4893b5c93a56d0d119390952c6096e4cd0c874ac92a32b929686936958995c93ab13b443a4f1104b9d9361a6564cb567e286b148446a562d922618b1b7d2d1e1ac2c54b45b0c56cb1a5c24a5a1c47cac61bd492927465329a9dab904cd2d2b5cb565f01152949729098a173454846d2456e16286a8b4b04d27696589214353f53cae2248de21232e6564d95a6a96c6d13295a1a9691f271ea355652757d9da6aa69db21182619ea939413d62230dda182b94a64630e774b0c158c87a2a469d9732f808aec04a2879404d5a5a5243c8e124bcb950c3c9491e4b958adc6d29a86a029929a2d2c12a529435111b45ba65866a849d7d432de3a29aa1adc8526c356865bc7448cc4b5c667e1aab2d14b530521244438daa296e4893278d6d19282a2aa6ae941889e26ac064e154b50a79be1a3296a3e93f50d261a48744b54435aa588ca5352648adca6cbced5ccae0b1f11e10f2f4d68a26491868736488aa8a8f11eab434a2a6ad522a9d4963a2ad394d471264b14852504bd0525c7ec6b75c8566ca6b2344c9e2c92748fc444ca8ab11da10eed2971f2a61a4ec74d509d8e71f3b60a24cb1203212590eb9276ab9f8714d4a4846a653a4998af54ed1d21d0d0e236a1a48bb446ada3a8fad52027696221ce24c96eb991c1c2c49ea1a6aa6cad264c13b69e6185edab2f50ca70b5978796ac74a18a72c5aa8e98305105214c14068620ab5548854bc8762c4453ca746a224dc84889da48c5161a829da34a4a5c9b5623ca3a0ae49a0cb9908a8a1439cf476894964852e526404d705122792468897b444dab12224f46149a03212fadc10c91c752924311544d69995893315012222aab99adda2458a16d565acbc5b9da98c1498a22a4a725c8d51ce4a80ac444992544ab469aa4056e4cc860e15a4d9aa84a5e8e88acbc50e5250d326491f0d354132d597a7b01036cbd31aba529ea8a9cac6b690c8c3163a64a4a5a88e9274d4446b07d889aa1a692609925cc7c2dd3f86c064215b86a3a569231f2b7014382991e06d92d6d6e3490e42aca192b2c855b6ac34266b629a864e91eaec444ca864068a98ab5623c45324226972892dc242addfd3254a7a5cac486945445524c97244941489439ea430182cae4eff (by decide +kernel)⟩

set_option maxHeartbeats 0 in
private def bc0_61 : CheckedBlock 0x80000020c0100020000200000000000000000 0x200000000000000000000820823faa8008208000000000000000000 :=
  ⟨chk 8 8 16 0x275133d4a9c448f043c652123df63d6221dd2d46488986a38d6ae9561ad114bcab4653a5a8691ac5650956a1c6a9563b9f41c4f52fa451949d3e262d49152d3182ca4a7a7a94a4a9b91e15647d3d29889214ad3d8284993a6acf547445214ae26b1109495114a4f527434a95410abc44a5438653c4d52949d379b43d491bd8ab234b141458b54f12950e1a4b71423298278a1c9d0dac3a94f537d369e29452a44f51f49087a20d4aa08fa649d4a5b1413d4a488e2b52b49d2c51f0b03b1dc932dcc930c872969a8c8f1264f5295195167a5ad21137a6aba5a95b2917ba28fa48a74278dea54b44b592f18990b1b54544d621bcb51ad198e896a243a95abd96a9ea8b29294b126427a1690a8a5acde0b1f (by decide +kernel)⟩

set_option maxHeartbeats 0 in
private def bc0_62 : CheckedBlock 0x80000000c0100020000200000000000000000 0x200000000000000000000820a23faa8008208000000000000000000 :=
  ⟨chk 10 10 21 0x28a9bb54c1069ad96290c2c446425a9631f3ed051f6266265295a56d0d10d28c04c9b590d3060a588489e30b3ec949213ed1349c7d052f99c589f62a70d2ad0520afb153233c4ce24cf12430b2d4fb20278a164f05ad5a991d5262b5622a60a3c54a1ea82a4cc5294a9182b520282d149ca847aac62226592678f90b0ad7dac4931ac80c8c23e98ac65691a164993d1c40a357569326a8a52148d86a46b1414912d4be537fa1c54a0214ca158912454ea14d2651d2919c754e844d8a5092244aac4651f4450529a358228e9b2847d823d5cb69fec948d298aa2282a1206b3c9b45d86ac425a243a95649a22469fe9d6aafc9190a60a5248de25f949404889117a9e3138f878c84b523ac15343690a225e23a9829096256d3e164a49b29460cba1c50b43b55212fcc17d90b44442daaad3ecc130c264e288a3e809869311f86a960a6f077214adc348788a12524871826a85713d324f50f5b8089e98a999228aa64c14a488a6aa296a2352d4e4b52461a2fcafa5b5b15a9151cb15146f94817d1aad1132d465561f44a5335667b192729aa3424ebeb50ab456ac04a3956b09aa15a6aaba52933338aa62a28bda135b585311aabdcf46f516522fc267156a95a46a1a87214a558c162623a82aac489134688762a1237ab4439ea4053b04f43a1a828da0da5f16d22932265255a640ce8715d8a36a7a378ea44b2437a943790e1bd5a9094ab105297c2e94a6f4ca743a97e10a3696a932c557514195268095b094750e4493a16243c05094cc6f52b55f620aaeaaaa4a76771bc5298256933572ab4721c48e2a2c5091d5052a49d4741a4bf3ac8daa948b12a499a2a2ad23808a6aaa8d948a9829dd4956a22244a93ecaa9522f70dac912829dd114cd6d257fcbca790117521354ab12238a3284d3df6528f512f1ad0642d490769ece52544536c5424a92948fc04de28b1f06949a021c5014c95a793241f6b1a64a58fa6255a5615c8d9bc840f35b80a4a9d8d72f7f8c147c619365282532f7d9119b922ff1bd1f3ac048087da3e5d435fea5a1695a9e9382848a0262bec0ba8d3ed1162a6c4167a48a1aa95f8d542cbf47d294852f0b8c8d7e8f8d584a5e0ea6f52886a42bf4bcd24355ba2c0413745a6a5e1f697c8d2b2fd5b86a1692bd4958995169a36a522fdaa47e1297c1423e849d42ba6698a52909741dd266d12fa0a12a525e94ab236a667a4bd574dd5b1862b9b426d93312ca9da4745212a58698306d94c35234c52f4250b2568fa6615e6ea2c443989e64a62a48ae84c951a1c43c8924ae8b011331505746c45312464dca426e530956909256adc453d4be0aff58adc1e5526485d4c94a97a4a1832b3eca58f8ff0eac3355194a4fb0917d813dfe7d9c6427aa653a1062dc9988c8cf16289b2a48930c86a44ad0ea9d0ff3ec914865e8f9aa3c897975214a54b47d0d444ea99112274d54ca56558eaa095a88a960221251264525ea84a02869227514d434da5a8d57f83aa64a9354b52acf4a398a0aa7fa0275315324a56a47cab889016a85d51d924448952c849d2b61609b2dc04f50ea4d8994b51142e025592f4450116c978aac2e9a80ccd217a8c92651f42cab7f97442dea6a9fe7d8495924c924ea3fd0a25e34add0b1d54b0d08391c2486a4aa2a3e56d2585929849ea30e224051547cf54950ba0a744acf22482497495a6d2942d098090a7d94aad58841a94b5244c10d51b53d4c9828896a85c041b58655952859363e9115a854c454a48a24ad0714c4a55161a56a16296662a91f84ac60a8f (by decide +kernel)⟩

set_option maxHeartbeats 0 in
private def bc0_63 : CheckedBlock 0x800c0100020000200000000000000000 0x200000000000000000800820823faa8008208000000000000000000 :=
  ⟨chk 10 9 23 0x11d2d4212d53d9293c47749a750505149a87499aa84ab40ee9d25f3d84a8a2a91e2eac4691561ad5f47d3225e43a64d51ecafcd4ab26a4ca92ad898858288fcd478a6248a725fc960e3546b4241f582ab2562f8d21552f47cd688a649a8d6ad0b23a8d64bd823890a1219293c76d7d3234875888f2770eabf80869354309ec9c9828882455a4f97a0e771c479215260d70925e90a3aafa641c6524cc443d43741d0abf3553a4155f24caba6aad053aba3e41559a89ea9914a3890a8295624d39494ab416a307588bd8dc57d62793251d4a421c7983abe829e264878b25aa21c7942a53134bd4e8d0898ddaa4dcee568f229c3aadec1244a5264ad4385aa6e4393e220ef774ee7a4e43ca9213a64dc6225293ca49625293256a563b66e84a1c488d6a7b583c9ac3f28e29a488d325486ee29a9923539564a52e2b10914cc842e95a4caaede7729e5387d50901488a4a85da16521528555ac8d1e5621418aa4b6f568932c44de26ed22aad4ca1e0e222612acc12b4aea52156388da34ac47592cdc0aead9ca0290a92fb1263a9da529592b5622b5422ad1b070574c88d5286b508f218539588b2c55114a55b1327a49ad6ae20e4c9224ec84ad324a51ea5595ab1022b473aa6476a947d07e9d90875264a51e4ab5893d1f0b02e8d23a89a2da14ad88982099085a3889216d7113b6264f1053d10b3549e06f374051f06ead0bf0576a1c44daab7a9c22622bf3d85597c898f63ac44508f256d414c63a8491a20285d7531888fa0f62f8fb5d4c5825950124d5a87ab8559134d6229ed5c11a60ca56d4d6261db138a9ea24cc11d4d58e89a3ea1248c935684f88860aa69a95a2ea9a8d0ea792d456c46028717d5463a8aa0a80889d66222269abb5114a5052655a449dca7978fb2fc7942c6aac5111aa1332f7694a828a54495688a1617529145091e4ab4c5055893d1e4242d64f91cbd314541db0b4ec758aa222b4ed4d50e98c4c5b5da808d24e83a90a41c050946a62bf0a2529da8a8f2079918dd1a4d4d298ac4235355449e3c5414d4851c55176ab214aed09e3e8ba428ca6a9ed5954512176621754e08d215da73224751c54f4c5624ad270583aa41f64283a4aae884a94992da9a91aa6a52c322b5d809514755949420c754c94b214c5da4c41a52f3c91a988caa90909dc57618d22790a32a647d2b2ad49876a7a97a3e2b72f4f52b47e02a54a424a499d616ad9da4f6561c63e2da97c1d1f80a64d6404914ac4a40e71d2a9d50176aa5255f8832651f4aca4a2a54a3f4d09e529332f14a3c4738f823a0e6aa52553aa222569935c041362a88a3a84a3ea78e2428fa9382846a94c94f5374a51d242828d72b4bd4e2131f4dd2b4c4ac90636c44a2a52368a2768eb2524a80a0a4be228d0c91ba560eb23455294152b4445d54890a528882d92a6e8f8aa8d27a2a9b44860e5d4c9cc83a3e4055f1d54990a6229ca98a820d5a9ecee1288857445091652f82a94262d58aa0e84a02929074ca52889a562b7 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
private def bc0_64 : CheckedBlock 0xc0100020000200000000000000000 0x200000000000000000800828823faa8008208000000000000000000 :=
  ⟨chk 10 10 25 0x415f65895678a1c1a49d306224c8937da335728a07db08eda8a326493c2b49e76994852c43891a429523ea127aa744e9352a6023c8c256a2a2aa3224e0a0c2ad849123d562ab89905091498ea449924e933130bea513a852c460bd43e87f097d95d222101b0bb4b13051a49a3264c4cb509e7d9192b22cac3134ca12650ad1d4ae95a88b14b189aac3ea125b63a58823a4c7508e80bb4b115a8296284aa62692b550e17c7a98242c44464d64385582b554f2f0f660a3a439ea78a4a246929da994d4ad17d2c6724cc4ca5808fb8c90184876a6a738285ee8a1f53a28b5f4d60b1303dd16f69abd51926ec347482c262208989c0444bd456c2456c64a797c7c3a9329d89948d3513290bc511439da8c94e4ee0a264ab234c52a4339136a9da8714aa74ec44e9a9d87b529523ea320b54ee26876a93e5f0704d48a0291986212c329280932388fa425054ad1a48a4b45474f18fadc10a878893224df656c2c3b642888b741c399da44a9afb82816efb85d352f0a732a5f05274769f6978a94be0aa5315114963a06d6aa2525444b732482a9cad27439a0ab18489ab54b12943994a295625bc8d0b8088913a2e95664b14a514b55c2c83a461329d548832ae162149d92ac5ea05bac47984a230129e80bd452cad264898286d426023b53a2b58a7ac7d868f1053995f46423467899862d44f0cf453d6d64a50532aa4931231d5ea84a7622788b108f9d5869d4151e0e64491d5f2848d0d2498ea28ec57a9e224e0a23505769124d4fac1274b15582f974ed2b248a341865e937d8711562ac87498ea44c4d012c49d08d1f53a58c25aa0a17a9aaab156222ab7aa126aa3426a4f2451a9d10a438da1c51a2a4ab4e88d2eac43e889b1471438ab48a4c549562028c8cb6f14254c452f3c53b4393a49bb416f33aa55635512ac88d1c4854996b19d63058380dd234a46561a3aa9202ab3c454c1d6ebf (by decide +kernel)⟩

set_option maxHeartbeats 0 in
private def bc0_65 : CheckedBlock 0xc0100020000000000000000000000 0x200000000000000000000820823faa8008208200000000000000000 :=
  ⟨chk 9 9 18 0xfa43b147525295a167fa14b58a6a2b5428626354514ed291d45d464ab5f89b3793e20c9f2942961695a64c31254caaca2bec7533a7478a0a424ff7d9438993b1d450cf294a0a55a2695a34294a655a243ee764f8ea55a1e0227cf13fc5d2ac3a912674e8a5105174ea6f28444952508a69fea509aa152efe92a1c528712846943a0a9299c9d2ae16b51113d536504aec44c321cf13d54d2e48898a4c8ea164d5435112653a16a34d7c994f60209654b55315890eff958d51d4c38282890e82a56b51a44f64a2228d05a873256a3684b82dc6160c243ad475149545094657e9ea742d8bab17da3c27cc93a90e1fe85a74c510e4ed644ec053289a443681946d4397248c7e0a1dd8a4f8a3a4a9f90e95a6413d89d2cd69f808a127c8d2448955837cac2865621d565fdac9f1055593f437f91e31447e423686f44a6699156a1062a7c4051262dadfe37a668d13e2a5128aa9a8f12d4f9564c91a2ea45f6202ff2851f4cc629429127e8f9bcb52aca688d484918f972928659ba0a9f0de0492ea64b52850e29262a7c2fa02ab4a5223e99c3a8439b52d0ca910c7054c86f6a882a1d1a405053156a8f85b044053227c91a57217f92927c2da9699079536430b4884ccac1234dafdfe91464478a1bfc9f9d921559434dc044049147d3d5354f90952a59214ad0d2a4d5405094a60b0b3a880921858da829fe8fa640bf2b23b0b48dfe8d0ba279fe8511f7fa84d629b15415114249dc7c9d88d8fa4688d1562b7 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
private theorem nc0_0 : ClosedState 218 (0xc0100020000000000000000000000, 0x200000000000000000000000823faa8000200000000000000000000) :=
  (br 87 (br 133 (br 130 bc0_37.valid (br 144 bc0_38.valid (br 137 bc0_39.valid bc0_40.valid))) (br 98 bc0_41.valid (br 118 bc0_42.valid (br 128 bc0_43.valid (br 83 bc0_44.valid bc0_45.valid))))) (br 129 (br 133 bc0_46.valid (br 88 bc0_47.valid (br 98 bc0_48.valid (br 118 bc0_49.valid (br 83 bc0_50.valid bc0_51.valid))))) (br 135 (br 133 bc0_52.valid (br 121 bc0_53.valid (br 137 bc0_54.valid (br 149 bc0_55.valid bc0_56.valid)))) (br 75 (br 137 bc0_57.valid (br 121 bc0_58.valid (br 125 bc0_59.valid bc0_60.valid))) (br 69 (br 147 (br 121 bc0_61.valid bc0_62.valid) (br 127 bc0_63.valid bc0_64.valid)) bc0_65.valid)))))

set_option maxHeartbeats 0 in
private theorem nc0_1 : ClosedState 218 (0xc0100020000000000000000000000, 0x200000000000000000000000003faa8000000000000000000000000) :=
  (br 117 (br 106 (br 133 bc0_0.valid (br 118 bc0_1.valid bc0_2.valid)) (br 121 (br 88 bc0_3.valid (br 100 bc0_4.valid (br 136 bc0_5.valid bc0_6.valid))) (br 76 (br 151 bc0_7.valid (br 136 bc0_8.valid (br 131 bc0_9.valid bc0_10.valid))) (br 136 (br 85 bc0_11.valid (br 148 bc0_12.valid (br 78 bc0_13.valid bc0_14.valid))) (br 96 bc0_15.valid (br 86 bc0_16.valid (br 81 bc0_17.valid bc0_18.valid))))))) (br 81 (br 133 (br 87 bc0_19.valid (br 137 bc0_20.valid (br 122 bc0_21.valid bc0_22.valid))) (br 125 bc0_23.valid (br 137 (br 77 bc0_24.valid bc0_25.valid) (br 121 bc0_26.valid (br 145 bc0_27.valid bc0_28.valid))))) (br 123 (br 121 bc0_29.valid (br 91 (br 92 bc0_30.valid bc0_31.valid) (br 136 (br 133 bc0_32.valid bc0_33.valid) (br 96 bc0_34.valid (br 86 bc0_35.valid bc0_36.valid))))) nc0_0)))

end OMA.EndGapSIMD2

open OMA.EndGapSIMD2

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1.H1 := by
  intro r h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 noRed noBlue
  let c (i : Nat) := if h : i < 217 then r ⟨i,h⟩ else false
  have agree (i : Fin 217) : c i.val = r i := by simp [c,i.isLt]
  have he : c 217 = false := by simp [c]
  have e0 : c 108 = false := (agree 108).trans h0
  have e1 : c 114 = true := (agree (Fin.ofNat 217 114)).trans h1
  have e2 (i : Nat) (hl : 108 < i) (hu : i < 114) : c i = false :=
    (agree ⟨i,by omega⟩).trans (h2 ⟨i,by omega⟩ hl hu)
  have e3 : c 103 = false := (agree (Fin.ofNat 217 103)).trans h3
  have e4 : c 101 = false := (agree (Fin.ofNat 217 101)).trans h4
  have e5 : c 107 = false := (agree (Fin.ofNat 217 107)).trans h5
  have e6 : c 105 = false := (agree (Fin.ofNat 217 105)).trans h6
  have e7 : c 99 = false := (agree (Fin.ofNat 217 99)).trans h7
  have e8 : c 104 = true := (agree (Fin.ofNat 217 104)).trans h8
  have e9 : c 115 = true := (agree (Fin.ofNat 217 115)).trans h9
  have e10 : c 89 = true := (agree (Fin.ofNat 217 89)).trans h10
  apply endpoint_blocked_blue r c agree he noRed noBlue
  by_contra hn
  exact nc0_1 c hn
    (by
      have support : ∀ x : Fin 218, Bit 0xc0100020000000000000000000000 x.val → x.val = 114 ∨ x.val = 104 ∨ x.val = 115 ∨ x.val = 89 := by
        dsimp only [Bit]
        decide +kernel
      intro x hx h
      rcases support ⟨x,hx⟩ (by simpa [AtBit] using h) with h | h | h | h
      · exact (show x = 114 from h).symm ▸ e1
      · exact (show x = 104 from h).symm ▸ e8
      · exact (show x = 115 from h).symm ▸ e9
      · exact (show x = 89 from h).symm ▸ e10)
    (by
      have support : ∀ x : Fin 218, Bit 0x200000000000000000000000003faa8000000000000000000000000 x.val → x.val = 108 ∨ (108 < x.val ∧ x.val < 114) ∨ x.val = 103 ∨ x.val = 101 ∨ x.val = 107 ∨ x.val = 105 ∨ x.val = 99 ∨ x.val = 217 := by
        dsimp only [Bit]
        decide +kernel
      intro x hx h
      rcases support ⟨x,hx⟩ (by simpa [AtBit] using h) with h | h | h | h | h | h | h | h
      · exact (show x = 108 from h).symm ▸ e0
      · exact e2 x h.1 h.2
      · exact (show x = 103 from h).symm ▸ e3
      · exact (show x = 101 from h).symm ▸ e4
      · exact (show x = 107 from h).symm ▸ e5
      · exact (show x = 105 from h).symm ▸ e6
      · exact (show x = 99 from h).symm ▸ e7
      · exact (show x = 217 from h).symm ▸ he)
