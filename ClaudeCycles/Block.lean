/-
# Block Lemmas

Following Knuth's proof structure:
1. Characterize when i changes (only at s=0, j=m-1)
2. Show blocks connect: after m² steps, i advances by 1
3. Show each block covers all (j,k) pairs
-/

import ClaudeCycles.Basic
import ClaudeCycles.Segment
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! ### Block entry points -/

def blockEntry (m : ℕ) [NeZero m] (n : ZMod m) : Vertex m :=
  (n, -1, 2 - n)

theorem blockEntry_zero (m : ℕ) [NeZero m] :
    blockEntry m 0 = ((0 : ZMod m), -1, 2) := by
  simp [blockEntry]

/-! ### When does i change? -/

/-- stepCycle0 preserves the first coordinate unless s=0 and j=m-1. -/
theorem stepCycle0_fst {m : ℕ} [NeZero m] (v : Vertex m) :
    (stepCycle0 m v).1 =
      if (fiberIndex v).val = 0 ∧ v.2.1.val = m - 1 then v.1 + 1 else v.1 := by
  simp only [stepCycle0, fiberIndex]
  split_ifs with h1 h2 h3 h4 h5 <;> simp_all [bumpI, bumpJ, bumpK] <;> omega

/-- i is preserved when fiberIndex ≠ 0. -/
theorem stepCycle0_fst_of_fib_ne_zero {m : ℕ} [NeZero m] (v : Vertex m)
    (h : (fiberIndex v).val ≠ 0) : (stepCycle0 m v).1 = v.1 := by
  rw [stepCycle0_fst]; simp [h]

/-- i is preserved when j ≠ m-1 at s=0. -/
theorem stepCycle0_fst_of_j_ne {m : ℕ} [NeZero m] (v : Vertex m)
    (hj : v.2.1.val ≠ m - 1) : (stepCycle0 m v).1 = v.1 := by
  rw [stepCycle0_fst]; split_ifs with h <;> [exact absurd h.2 hj; rfl]

/-! ### Pre-segments and segment chaining -/

/-- Pre-segment for middle i: from blockEntry to first s=0 vertex. -/
private theorem pre_segment_middle {m : ℕ} [NeZero m] (hm : m ≥ 3)
    (n : ZMod m) (hn_pos : n.val > 0) (hn_lt : n.val < m - 1) :
    iterStep (stepCycle0 m) (blockEntry m n) (m - 1) = (n, -2, 2 - n) := by
  show iterStep (stepCycle0 m) (n, -1, 2 - n) (m - 1) = (n, -2, 2 - n)
  have h := middle_phase hm n (-1) (1 - n) (by ring) hn_pos hn_lt (m - 1) le_rfl
  simp only [show (1 : ZMod m) - n + 1 = 2 - n from by ring] at h
  rw [h]; congr 1; rw [natCast_m_sub_one (by omega)]; ring

/-- Helper: -2 - r ≠ -1 in ZMod m when r < m - 1. -/
private theorem neg_two_sub_ne_neg_one {m : ℕ} [NeZero m] (hm : m ≥ 3)
    (r : ℕ) (hr : r < m - 1) : (-2 - (r : ZMod m)).val ≠ m - 1 := by
  intro h
  have h1 : -2 - (r : ZMod m) = -1 :=
    ZMod.val_injective m (by rw [h, val_neg_one (by omega)])
  have h2 : (r : ZMod m) = -1 := by linear_combination -h1
  have h3 := congr_arg ZMod.val h2
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), val_neg_one (by omega)] at h3
  omega

/-- Segment chaining for middle i: after r segments, state is (n, -2-r, 2-n+r). -/
private theorem segment_chain_middle {m : ℕ} [NeZero m] (hm : m ≥ 3)
    (n : ZMod m) (hn_pos : n.val > 0) (hn_lt : n.val < m - 1)
    (r : ℕ) (hr : r ≤ m - 1) :
    iterStep (stepCycle0 m) (n, -2, 2 - n) (r * m) =
      (n, -2 - (r : ZMod m), 2 - n + (r : ZMod m)) := by
  induction r with
  | zero => simp [iterStep]
  | succ r ih =>
    have ihr := ih (by omega)
    rw [show (r + 1) * m = r * m + m from by ring, ← iterStep_append, ihr]
    have hj := neg_two_sub_ne_neg_one hm r (by omega)
    have hs : (n + (-2 - (r : ZMod m)) + (2 - n + (r : ZMod m))).val = 0 := by
      have : n + (-2 - (r : ZMod m)) + (2 - n + (r : ZMod m)) = 0 := by ring
      rw [this]; exact ZMod.val_zero
    rw [segment_middle hm n (-2 - ↑r) (2 - n + ↑r) hs hj hn_pos hn_lt]
    congr 1 <;> push_cast <;> ring_nf

/-! ### Pre-segments and segment chaining for i=0 -/

/-- Pre-segment for i=0: from (0, -1, 2) to (0, -3, 3) in m-1 steps. -/
private theorem pre_segment_first {m : ℕ} [NeZero m] (hm : m ≥ 3) :
    iterStep (stepCycle0 m) (blockEntry m 0) (m - 1) = ((0 : ZMod m), -3, 3) := by
  show iterStep (stepCycle0 m) (blockEntry m 0) (m - 1) = (0, -3, 3)
  have : blockEntry m (0 : ZMod m) = ((0 : ZMod m), -1, 2) := by simp [blockEntry]
  rw [this]
  -- Split: m-1 = (m-2) + 1
  have hsplit : iterStep (stepCycle0 m) ((0 : ZMod m), -1, 2) (m - 1) =
      iterStep (stepCycle0 m) (iterStep (stepCycle0 m) ((0 : ZMod m), -1, 2) (m - 2)) 1 := by
    rw [iterStep_append]; congr 1; omega
  rw [hsplit]
  -- Phase 1: m-2 bumpJ steps
  have hph : iterStep (stepCycle0 m) ((0 : ZMod m), -1, 2) (m - 2) =
      ((0 : ZMod m), -1 + ((m - 2 : ℕ) : ZMod m), 2) := by
    have := first_phase_bumpJ hm (-1) 1 (show (-1 : ZMod m) + 1 = 0 from by ring) (m - 2) le_rfl
    simp only [show (1 : ZMod m) + 1 = 2 from by ring] at this
    exact this
  rw [hph]
  -- Phase 2: s=m-1, i=0 → bumpK
  simp only [iterStep]
  have hfib : (fiberIndex ((0 : ZMod m), -1 + ((m - 2 : ℕ) : ZMod m), 2)).val = m - 1 := by
    have hm2 : ((m - 2 : ℕ) : ZMod m) = -2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ m)]; simp [ZMod.natCast_self]
    have : fiberIndex ((0 : ZMod m), -1 + ((m - 2 : ℕ) : ZMod m), 2) = -1 := by
      simp only [fiberIndex, zero_add, hm2]; ring
    rw [this, val_neg_one (by omega)]
  rw [step_sm1_bumpK (by omega) _ hfib (show (0 : ZMod m).val = 0 from ZMod.val_zero)]
  simp only [bumpK]; congr 1
  rw [show ((m - 2 : ℕ) : ZMod m) = -2 from by
    rw [Nat.cast_sub (by omega : 2 ≤ m)]; simp [ZMod.natCast_self]]
  ring

/-- j = -3 - 2r ≠ -1 in ZMod m when m is odd and r < m-1. -/
private theorem neg_three_sub_two_ne_neg_one {m : ℕ} [NeZero m] (hm : m ≥ 3)
    (hm_odd : m % 2 = 1) (r : ℕ) (hr : r < m - 1) :
    (-3 - 2 * (r : ZMod m)).val ≠ m - 1 := by
  intro h
  have h1 : -3 - 2 * (r : ZMod m) = -1 :=
    ZMod.val_injective m (by rw [h, val_neg_one (by omega)])
  have h2 : 2 * (r : ZMod m) = -2 := by linear_combination -h1
  have h3 : (2 : ZMod m) * ((r : ZMod m) + 1) = 0 := by linear_combination h2
  have hunit := (ZMod.isUnit_iff_coprime 2 m).mpr (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hm_odd))
  have h4 : (r : ZMod m) + 1 = 0 := by
    rw [mul_comm] at h3
    exact_mod_cast hunit.mul_left_eq_zero.mp h3
  have h5 : (r : ZMod m) = -1 := by linear_combination h4
  have h6 := congr_arg ZMod.val h5
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), val_neg_one (by omega)] at h6
  omega

/-- Segment chain for i=0: after r segments from (0,-3,3), state is (0, -3-2r, 3+2r). -/
private theorem segment_chain_first {m : ℕ} [NeZero m] (hm : m ≥ 3) (hm_odd : m % 2 = 1)
    (r : ℕ) (hr : r ≤ m - 1) :
    iterStep (stepCycle0 m) ((0 : ZMod m), -3, 3) (r * m) =
      ((0 : ZMod m), -3 - 2 * (r : ZMod m), 3 + 2 * (r : ZMod m)) := by
  induction r with
  | zero => simp [iterStep]
  | succ r ih =>
    have ihr := ih (by omega)
    rw [show (r + 1) * m = r * m + m from by ring, ← iterStep_append, ihr]
    have hj := neg_three_sub_two_ne_neg_one hm hm_odd r (by omega)
    have hs : ((0 : ZMod m) + (-3 - 2 * (r : ZMod m)) + (3 + 2 * (r : ZMod m))).val = 0 := by
      have : (0 : ZMod m) + (-3 - 2 * (r : ZMod m)) + (3 + 2 * (r : ZMod m)) = 0 := by ring
      rw [this]; exact ZMod.val_zero
    have hs' : ((-3 - 2 * (r : ZMod m)) + (3 + 2 * (r : ZMod m))).val = 0 := by
      have : (-3 - 2 * (r : ZMod m)) + (3 + 2 * (r : ZMod m)) = 0 := by ring
      rw [this]; exact ZMod.val_zero
    rw [segment_first hm (-3 - 2 * ↑r) (3 + 2 * ↑r) hs' hj]
    congr 1 <;> push_cast <;> ring_nf

/-! ### Pre-segments and segment chaining for i=m-1 -/

/-- Pre-segment for i=m-1: from (-1, -1, 3) to (-1, 0, 1) in m-1 steps. -/
private theorem pre_segment_last {m : ℕ} [NeZero m] (hm : m ≥ 3) :
    iterStep (stepCycle0 m) (blockEntry m (-1)) (m - 1) = ((-1 : ZMod m), 0, 1) := by
  show iterStep (stepCycle0 m) (blockEntry m (-1)) (m - 1) = (-1, 0, 1)
  have : blockEntry m (-1 : ZMod m) = ((-1 : ZMod m), -1, 3) := by
    simp [blockEntry]; ring
  rw [this]
  -- Split: m-1 = (m-2) + 1
  have hsplit : iterStep (stepCycle0 m) ((-1 : ZMod m), -1, 3) (m - 1) =
      iterStep (stepCycle0 m) (iterStep (stepCycle0 m) ((-1 : ZMod m), -1, 3) (m - 2)) 1 := by
    rw [iterStep_append]; congr 1; omega
  rw [hsplit]
  -- Phase 1: m-2 bumpK steps
  have hijk : (-1 : ZMod m) + (-1) + 2 = 0 := by ring
  rw [show (3 : ZMod m) = 2 + 1 from by ring]
  rw [last_phase_bumpK hm (-1) 2 hijk (m - 2) le_rfl]
  -- Phase 2: s=m-1, i=m-1>0 → bumpJ
  simp only [iterStep]
  have hfib : (fiberIndex ((-1 : ZMod m), -1, 2 + 1 + ((m - 2 : ℕ) : ZMod m))).val = m - 1 := by
    have : fiberIndex ((-1 : ZMod m), -1, 2 + 1 + ((m - 2 : ℕ) : ZMod m)) = ((m - 1 : ℕ) : ZMod m) := by
      simp only [fiberIndex]
      rw [show (-1 : ZMod m) + -1 + (2 + 1 + ((m - 2 : ℕ) : ZMod m)) =
        ((m - 2 : ℕ) : ZMod m) + 1 from by ring,
        ← Nat.cast_one, ← Nat.cast_add]; congr 1; omega
    rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hi_pos : ((-1 : ZMod m), -1, 2 + 1 + ((m - 2 : ℕ) : ZMod m)).1.val > 0 := by
    show (-1 : ZMod m).val > 0; rw [val_neg_one (by omega)]; omega
  rw [step_sm1_bumpJ (by omega) _ hfib hi_pos, bumpJ]
  congr 1
  rw [show ((m - 2 : ℕ) : ZMod m) = -2 from by
    rw [Nat.cast_sub (by omega : 2 ≤ m)]; simp [ZMod.natCast_self]]
  ring

/-- Helper: r ≠ m-1 as ZMod val when r < m-1. -/
private theorem nat_val_ne_m_sub_one {m : ℕ} [NeZero m] (hm : m ≥ 2)
    (r : ℕ) (hr : r < m - 1) : (r : ZMod m).val ≠ m - 1 := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]; omega

/-- Segment chain for i=m-1: after r segments from (-1, 0, 1), state is (-1, r, 1-r). -/
private theorem segment_chain_last {m : ℕ} [NeZero m] (hm : m ≥ 3)
    (r : ℕ) (hr : r ≤ m - 1) :
    iterStep (stepCycle0 m) ((-1 : ZMod m), 0, 1) (r * m) =
      ((-1 : ZMod m), (r : ZMod m), 1 - (r : ZMod m)) := by
  induction r with
  | zero => simp [iterStep]
  | succ r ih =>
    have ihr := ih (by omega)
    rw [show (r + 1) * m = r * m + m from by ring, ← iterStep_append, ihr]
    have hj := @nat_val_ne_m_sub_one m _ (by omega) r (by omega)
    have hs : ((-1 : ZMod m) + (r : ZMod m) + (1 - (r : ZMod m))).val = 0 := by
      have : (-1 : ZMod m) + (r : ZMod m) + (1 - (r : ZMod m)) = 0 := by ring
      rw [this]; exact ZMod.val_zero
    rw [segment_last hm (↑r) (1 - ↑r) hs hj]
    congr 1 <;> push_cast <;> ring_nf

/-! ### block_exit: blocks connect -/

/-- block_exit for middle i (0 < n < m-1). -/
private theorem block_exit_middle {m : ℕ} [NeZero m] (hm : m ≥ 3)
    (n : ZMod m) (hn_pos : n.val > 0) (hn_lt : n.val < m - 1) :
    iterStep (stepCycle0 m) (blockEntry m n) (m ^ 2) = blockEntry m (n + 1) := by
  -- m² = (m-1) + (m-1)*m + 1
  have hsplit : iterStep (stepCycle0 m) (blockEntry m n) (m ^ 2) =
      iterStep (stepCycle0 m)
        (iterStep (stepCycle0 m)
          (iterStep (stepCycle0 m) (blockEntry m n) (m - 1))
          ((m - 1) * m))
        1 := by
    have hm2 : m ^ 2 = (m - 1) + ((m - 1) * m + 1) := by
      cases m with
      | zero => exact absurd hm (by omega)
      | succ n => simp; ring
    rw [hm2, iterStep_append, iterStep_append]
  rw [hsplit, pre_segment_middle hm n hn_pos hn_lt,
      segment_chain_middle hm n hn_pos hn_lt (m - 1) le_rfl]
  -- At (n, -2-(m-1), 2-n+(m-1)) = (n, -1, 1-n), s=0, j=m-1 → bumpI
  simp only [iterStep]
  have hj : (-2 - ((m - 1 : ℕ) : ZMod m)) = -1 := by
    rw [natCast_m_sub_one (by omega)]; ring
  have hfib : (fiberIndex (n, -2 - ((m - 1 : ℕ) : ZMod m),
      2 - n + ((m - 1 : ℕ) : ZMod m))).val = 0 := by
    have : fiberIndex (n, -2 - ((m - 1 : ℕ) : ZMod m),
        2 - n + ((m - 1 : ℕ) : ZMod m)) = 0 := by
      simp only [fiberIndex]; ring
    rw [this]; exact ZMod.val_zero
  have hjval : (n, -2 - ((m - 1 : ℕ) : ZMod m),
      2 - n + ((m - 1 : ℕ) : ZMod m)).2.1.val = m - 1 := by
    simp only [hj]; exact val_neg_one (by omega)
  rw [step_s0_bumpI _ hfib hjval]
  simp only [blockEntry, bumpI]; congr 1
  rw [natCast_m_sub_one (by omega)]; ring

/-- block_exit for i=0. -/
private theorem block_exit_first {m : ℕ} [NeZero m] (hm : m ≥ 3) (hm_odd : m % 2 = 1) :
    iterStep (stepCycle0 m) (blockEntry m 0) (m ^ 2) = blockEntry m 1 := by
  have hsplit : iterStep (stepCycle0 m) (blockEntry m 0) (m ^ 2) =
      iterStep (stepCycle0 m)
        (iterStep (stepCycle0 m)
          (iterStep (stepCycle0 m) (blockEntry m 0) (m - 1))
          ((m - 1) * m))
        1 := by
    have hm2 : m ^ 2 = (m - 1) + ((m - 1) * m + 1) := by
      cases m with
      | zero => exact absurd hm (by omega)
      | succ n => simp; ring
    rw [hm2, iterStep_append, iterStep_append]
  rw [hsplit, pre_segment_first hm,
      segment_chain_first hm hm_odd (m - 1) le_rfl]
  simp only [iterStep]
  have hj : (-3 - 2 * ((m - 1 : ℕ) : ZMod m)) = -1 := by
    rw [natCast_m_sub_one (by omega)]; ring
  have hfib : (fiberIndex ((0 : ZMod m), -3 - 2 * ((m - 1 : ℕ) : ZMod m),
      3 + 2 * ((m - 1 : ℕ) : ZMod m))).val = 0 := by
    have : fiberIndex ((0 : ZMod m), -3 - 2 * ((m - 1 : ℕ) : ZMod m),
        3 + 2 * ((m - 1 : ℕ) : ZMod m)) = 0 := by
      simp only [fiberIndex]; ring
    rw [this]; exact ZMod.val_zero
  have hjval : ((0 : ZMod m), -3 - 2 * ((m - 1 : ℕ) : ZMod m),
      3 + 2 * ((m - 1 : ℕ) : ZMod m)).2.1.val = m - 1 := by
    simp only [hj]; exact val_neg_one (by omega)
  rw [step_s0_bumpI _ hfib hjval]
  simp only [blockEntry, bumpI]
  have hm1 : ((m - 1 : ℕ) : ZMod m) = -1 := natCast_m_sub_one (by omega)
  ext <;> simp [hm1] <;> ring

/-- block_exit for i=m-1. -/
private theorem block_exit_last {m : ℕ} [NeZero m] (hm : m ≥ 3) :
    iterStep (stepCycle0 m) (blockEntry m (-1)) (m ^ 2) = blockEntry m 0 := by
  have hsplit : iterStep (stepCycle0 m) (blockEntry m (-1)) (m ^ 2) =
      iterStep (stepCycle0 m)
        (iterStep (stepCycle0 m)
          (iterStep (stepCycle0 m) (blockEntry m (-1)) (m - 1))
          ((m - 1) * m))
        1 := by
    have hm2 : m ^ 2 = (m - 1) + ((m - 1) * m + 1) := by
      cases m with
      | zero => exact absurd hm (by omega)
      | succ n => simp; ring
    rw [hm2, iterStep_append, iterStep_append]
  rw [hsplit, pre_segment_last hm,
      segment_chain_last hm (m - 1) le_rfl]
  simp only [iterStep]
  have hj : ((m - 1 : ℕ) : ZMod m) = -1 := natCast_m_sub_one (by omega)
  have hfib : (fiberIndex ((-1 : ZMod m), ((m - 1 : ℕ) : ZMod m),
      1 - ((m - 1 : ℕ) : ZMod m))).val = 0 := by
    have : fiberIndex ((-1 : ZMod m), ((m - 1 : ℕ) : ZMod m),
        1 - ((m - 1 : ℕ) : ZMod m)) = 0 := by
      simp only [fiberIndex]; ring
    rw [this]; exact ZMod.val_zero
  have hjval : ((-1 : ZMod m), ((m - 1 : ℕ) : ZMod m),
      1 - ((m - 1 : ℕ) : ZMod m)).2.1.val = m - 1 := by
    simp only [hj]; exact val_neg_one (by omega)
  rw [step_s0_bumpI _ hfib hjval]
  simp only [blockEntry, bumpI]
  have hm1 : ((m - 1 : ℕ) : ZMod m) = -1 := natCast_m_sub_one (by omega)
  ext <;> simp [hm1] <;> ring

theorem block_exit {m : ℕ} [NeZero m] (hm : m ≥ 3) (hm_odd : m % 2 = 1)
    (n : ZMod m) :
    iterStep (stepCycle0 m) (blockEntry m n) (m ^ 2) = blockEntry m (n + 1) := by
  by_cases hn_zero : n.val = 0
  · have hn : n = 0 := zmod_val_zero_eq _ hn_zero
    subst hn; convert block_exit_first hm hm_odd using 2; simp
  by_cases hn_last : n.val = m - 1
  · have hn : n = -1 := by
      rw [← natCast_m_sub_one (by omega), ← ZMod.natCast_zmod_val n, hn_last]
    rw [hn]; convert block_exit_last hm using 2; simp
  · have hlt := ZMod.val_lt n
    exact block_exit_middle hm n (Nat.pos_of_ne_zero hn_zero) (by omega)

/-! ### Block covers all (j,k) pairs -/

/-- The fiberIndex at step t from blockEntry is 1+t. -/
private theorem blockEntry_fiberIndex {m : ℕ} [NeZero m] (n : ZMod m) (t : ℕ) :
    fiberIndex (iterStep (stepCycle0 m) (blockEntry m n) t) = 1 + (t : ZMod m) := by
  rw [fiberIndex_iterStep]; simp [blockEntry, fiberIndex]; ring

/-- At s=0 positions within a block (before the exit), j ≠ m-1. -/
private theorem j_ne_at_s0 {m : ℕ} [NeZero m] (hm : m ≥ 3) (hm_odd : m % 2 = 1)
    (n : ZMod m) (t : ℕ) (ht : t + 1 < m ^ 2)
    (hfib : (fiberIndex (iterStep (stepCycle0 m) (blockEntry m n) t)).val = 0) :
    (iterStep (stepCycle0 m) (blockEntry m n) t).2.1.val ≠ m - 1 := by
  have hfib_eq : ((1 + t : ℕ) : ZMod m).val = 0 := by
    rwa [show ((1 + t : ℕ) : ZMod m) = 1 + (t : ZMod m) from by push_cast; ring,
         ← blockEntry_fiberIndex n t]
  rw [ZMod.val_natCast] at hfib_eq
  have hdvd : m ∣ (1 + t) := Nat.dvd_of_mod_eq_zero hfib_eq
  set q := (1 + t) / m with hq_def
  have hqm : q * m = 1 + t := Nat.div_mul_cancel hdvd
  have hq_pos : q ≥ 1 := by
    rcases Nat.eq_zero_or_pos q with h | h
    · simp [h] at hqm; omega
    · exact h
  have hq_lt : q ≤ m - 1 := by
    suffices q < m by omega
    by_contra hge; push_neg at hge
    have := Nat.mul_le_mul_right m hge
    linarith [hqm]
  have ht_eq : t = (m - 1) + (q - 1) * m := by
    have : q * m = (q - 1) * m + m := by
      conv_lhs => rw [← Nat.succ_pred_eq_of_pos hq_pos, Nat.succ_mul]
      simp [Nat.pred_eq_sub_one]
    omega
  rw [show iterStep (stepCycle0 m) (blockEntry m n) t =
      iterStep (stepCycle0 m)
        (iterStep (stepCycle0 m) (blockEntry m n) (m - 1))
        ((q - 1) * m) from by rw [ht_eq, iterStep_append]]
  by_cases hn_zero : n.val = 0
  · rw [zmod_val_zero_eq _ hn_zero, pre_segment_first hm,
        segment_chain_first hm hm_odd (q - 1) (by omega)]
    exact neg_three_sub_two_ne_neg_one hm hm_odd (q - 1) (by omega)
  by_cases hn_last : n.val = m - 1
  · have hn : n = -1 := by
      rw [← natCast_m_sub_one (by omega), ← ZMod.natCast_zmod_val n, hn_last]
    rw [hn, pre_segment_last hm, segment_chain_last hm (q - 1) (by omega)]
    exact @nat_val_ne_m_sub_one m _ (by omega) (q - 1) (by omega)
  · have hn_pos := Nat.pos_of_ne_zero hn_zero
    have hn_lt : n.val < m - 1 := by have := ZMod.val_lt n; omega
    rw [pre_segment_middle hm n hn_pos hn_lt,
        segment_chain_middle hm n hn_pos hn_lt (q - 1) (by omega)]
    exact neg_two_sub_ne_neg_one hm (q - 1) (by omega)

/-- block_i_constant: within a block, i stays constant. -/
theorem block_i_constant {m : ℕ} [NeZero m] (hm : m ≥ 3) (hm_odd : m % 2 = 1)
    (n : ZMod m) (t : ℕ) (ht : t < m ^ 2) :
    (iterStep (stepCycle0 m) (blockEntry m n) t).1 = n := by
  induction t with
  | zero => simp [iterStep, blockEntry]
  | succ t ih =>
    have ih_t := ih (by omega)
    change (stepCycle0 m (iterStep (stepCycle0 m) (blockEntry m n) t)).1 = n
    set w := iterStep (stepCycle0 m) (blockEntry m n) t with hw
    by_cases hfib : (fiberIndex w).val = 0
    · rw [stepCycle0_fst_of_j_ne w (j_ne_at_s0 hm hm_odd n t (by omega) hfib)]
      exact ih_t
    · exact (stepCycle0_fst_of_fib_ne_zero w hfib) ▸ ih_t

/-- No two distinct orbit positions in a block give the same vertex. -/
private theorem block_no_collision {m : ℕ} [NeZero m] (hm : m ≥ 3) (hm_odd : m % 2 = 1)
    (n : ZMod m) (t₁ t₂ : ℕ) (ht₁ : t₁ < m ^ 2) (ht₂ : t₂ < m ^ 2) (hlt : t₁ < t₂)
    (hv : iterStep (stepCycle0 m) (blockEntry m n) t₁ =
          iterStep (stepCycle0 m) (blockEntry m n) t₂) : False := by
  -- By determinism: f(t₁ + s) = f(t₂ + s) for all s
  have hperiod : iterStep (stepCycle0 m) (blockEntry m n) (m ^ 2 - (t₂ - t₁)) =
      iterStep (stepCycle0 m) (blockEntry m n) (m ^ 2) := by
    have step : ∀ s, iterStep (stepCycle0 m) (blockEntry m n) (t₁ + s) =
        iterStep (stepCycle0 m) (blockEntry m n) (t₂ + s) := fun s => by
      rw [← iterStep_append, ← iterStep_append, hv]
    have := step (m ^ 2 - t₂)
    rwa [show t₁ + (m ^ 2 - t₂) = m ^ 2 - (t₂ - t₁) from by omega,
         show t₂ + (m ^ 2 - t₂) = m ^ 2 from by omega] at this
  -- LHS has i = n, RHS has i = n + 1
  have h1 := block_i_constant hm hm_odd n _ (show m ^ 2 - (t₂ - t₁) < m ^ 2 by omega)
  rw [hperiod, block_exit hm hm_odd] at h1
  -- n + 1 = n → 1 = 0 → contradiction
  haveI : Fact (1 < m) := ⟨by omega⟩
  simp only [blockEntry] at h1
  exact one_ne_zero (show (1 : ZMod m) = 0 by linear_combination h1)

/-- Every vertex (n, j, k) appears in block n. -/
theorem block_surjective {m : ℕ} [NeZero m] (hm : m ≥ 3) (hm_odd : m % 2 = 1)
    (n j k : ZMod m) :
    ∃ t : ℕ, t < m ^ 2 ∧
      iterStep (stepCycle0 m) (blockEntry m n) t = (n, j, k) := by
  -- The (j,k)-projection of the orbit map
  set g : Fin (m ^ 2) → ZMod m × ZMod m :=
    fun t => (iterStep (stepCycle0 m) (blockEntry m n) t.val).2
  -- g is injective (if g(a) = g(b), full vertices match, then block_no_collision)
  have hinj : Function.Injective g := by
    intro a b heq
    by_contra hne
    have hab : a.val ≠ b.val := fun h => hne (Fin.ext h)
    have hv : iterStep (stepCycle0 m) (blockEntry m n) a.val =
              iterStep (stepCycle0 m) (blockEntry m n) b.val :=
      Prod.ext (by rw [block_i_constant hm hm_odd n _ a.isLt,
                        block_i_constant hm hm_odd n _ b.isLt]) heq
    rcases Nat.lt_or_gt_of_ne hab with h | h
    · exact block_no_collision hm hm_odd n _ _ a.isLt b.isLt h hv
    · exact block_no_collision hm hm_odd n _ _ b.isLt a.isLt h hv.symm
  -- g is surjective by cardinality
  have hcard : Fintype.card (Fin (m ^ 2)) = Fintype.card (ZMod m × ZMod m) := by
    simp [Fintype.card_fin, Fintype.card_prod, ZMod.card, sq]
  have hsurj : Function.Surjective g :=
    hinj.surjective_of_finite (Fintype.equivOfCardEq hcard)
  obtain ⟨⟨t, ht⟩, htv⟩ := hsurj (j, k)
  exact ⟨t, ht, Prod.ext (block_i_constant hm hm_odd n t ht) htv⟩
