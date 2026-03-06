/-
# Proof that Cycle 2 is Hamiltonian

Cycle 2 step function:
- s = 0, j < m−1: bump i
- s = 0, j = m−1: bump k
- 0 < s < m−1, i < m−1: bump k
- 0 < s < m−1, i = m−1: bump j
- s = m−1: bump i

Key structure: Within m steps from an s=0 vertex, i advances by +2 (normal)
or +1 (when j=m−1). A block of m segments gives (0,j₀,−j₀) → (0,j₀−2,−j₀+2).
Since gcd(2,m) = 1 for odd m, the orbit visits all m³ vertices.
-/

import ClaudeCycles.Basic
import Mathlib.Tactic

/-! ### Fiber index for cycle 2 iterates -/

theorem fiberIndex_iterStep_cycle2 {m : ℕ} [NeZero m] (v : Vertex m) (t : ℕ) :
    fiberIndex (iterStep (stepCycle2 m) v t) = fiberIndex v + (t : ZMod m) := by
  induction t with
  | zero => simp [iterStep]
  | succ t ih =>
    change fiberIndex (stepCycle2 m (iterStep (stepCycle2 m) v t)) = _
    rw [fiberIndex_stepCycle2, ih]; push_cast; ring

/-! ### Single-step characterizations for cycle 2 -/

theorem stepCycle2_s0_bumpI {m : ℕ} [NeZero m] (v : Vertex m)
    (hs : (fiberIndex v).val = 0) (hj : v.2.1.val < m - 1) :
    stepCycle2 m v = bumpI v := by
  simp only [stepCycle2]; split_ifs <;> (first | rfl | omega)

theorem stepCycle2_s0_bumpK {m : ℕ} [NeZero m] (hm : m ≥ 2) (v : Vertex m)
    (hs : (fiberIndex v).val = 0) (hj : ¬ v.2.1.val < m - 1) :
    stepCycle2 m v = bumpK v := by
  simp only [stepCycle2]; split_ifs <;> (first | rfl | omega)

theorem stepCycle2_mid_bumpK {m : ℕ} [NeZero m] (v : Vertex m)
    (hs_pos : (fiberIndex v).val > 0) (hs_lt : (fiberIndex v).val < m - 1)
    (hi : v.1.val < m - 1) :
    stepCycle2 m v = bumpK v := by
  simp only [stepCycle2]; split_ifs <;> (first | rfl | omega)

theorem stepCycle2_mid_bumpJ {m : ℕ} [NeZero m] (v : Vertex m)
    (hs_pos : (fiberIndex v).val > 0) (hs_lt : (fiberIndex v).val < m - 1)
    (hi : ¬ v.1.val < m - 1) :
    stepCycle2 m v = bumpJ v := by
  simp only [stepCycle2]; split_ifs <;> (first | rfl | omega)

theorem stepCycle2_sm1 {m : ℕ} [NeZero m] (hm : m ≥ 2) (v : Vertex m)
    (hs : (fiberIndex v).val = m - 1) :
    stepCycle2 m v = bumpI v := by
  simp only [stepCycle2]; split_ifs <;> (first | rfl | omega)

/-! ### Iterated bumpI (duplicated from Cycle1 to avoid import) -/

private theorem iterStep_bumpI {m : ℕ} (i j k : ZMod m) (n : ℕ) :
    iterStep bumpI (i, j, k) n = (i + (n : ZMod m), j, k) := by
  induction n with
  | zero => simp [iterStep]
  | succ n ih => simp only [iterStep, ih, bumpI]; congr 1; push_cast; ring

/-! ### Mid phase: bumpK (normal) and bumpJ (exception) -/

/-- Normal mid phase: i stays constant and < m-1, all steps are bumpK. -/
theorem cycle2_mid_bumpK {m : ℕ} [NeZero m] (hm : m ≥ 3)
    (i j k : ZMod m) (hijk : i + j + k = 0)
    (hi_lt : (i + 1 : ZMod m).val < m - 1)
    (t : ℕ) (ht : t ≤ m - 2) :
    iterStep (stepCycle2 m) (i + 1, j, k) t = (i + 1, j, k + (t : ZMod m)) := by
  induction t with
  | zero => simp [iterStep]
  | succ t ih =>
    have iht := ih (by omega)
    simp only [iterStep]; rw [iht]
    have hfib : fiberIndex (i + 1, j, k + (t : ZMod m)) = ((t + 1 : ℕ) : ZMod m) := by
      simp only [fiberIndex]; push_cast; linear_combination hijk
    have hfib_pos : (fiberIndex (i + 1, j, k + (t : ZMod m))).val > 0 := by
      rw [hfib, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]; omega
    have hfib_lt : (fiberIndex (i + 1, j, k + (t : ZMod m))).val < m - 1 := by
      rw [hfib, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]; omega
    have hi_still : (i + 1 : ZMod m).val < m - 1 := hi_lt
    rw [stepCycle2_mid_bumpK _ hfib_pos hfib_lt (by exact hi_still), bumpK]
    congr 1; push_cast; ring

/-- Exception mid phase: i = m-1, all steps are bumpJ. -/
theorem cycle2_mid_bumpJ {m : ℕ} [NeZero m] (hm : m ≥ 3)
    (i j k : ZMod m) (hijk : i + j + k = 0)
    (hi_eq : (i + 1 : ZMod m).val = m - 1)
    (t : ℕ) (ht : t ≤ m - 2) :
    iterStep (stepCycle2 m) (i + 1, j, k) t = (i + 1, j + (t : ZMod m), k) := by
  induction t with
  | zero => simp [iterStep]
  | succ t ih =>
    have iht := ih (by omega)
    simp only [iterStep]; rw [iht]
    have hfib : fiberIndex (i + 1, j + (t : ZMod m), k) = ((t + 1 : ℕ) : ZMod m) := by
      simp only [fiberIndex]; push_cast; linear_combination hijk
    have hfib_pos : (fiberIndex (i + 1, j + (t : ZMod m), k)).val > 0 := by
      rw [hfib, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]; omega
    have hfib_lt : (fiberIndex (i + 1, j + (t : ZMod m), k)).val < m - 1 := by
      rw [hfib, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]; omega
    have hi_still : ¬ (i + 1 : ZMod m).val < m - 1 := by omega
    rw [stepCycle2_mid_bumpJ _ hfib_pos hfib_lt hi_still, bumpJ]
    congr 1; push_cast; ring

/-! ### Segment lemmas for cycle 2 -/

private theorem fib_val_zero_of_sum {m : ℕ} [NeZero m] (i j k : ZMod m)
    (h : i + j + k = 0) : (fiberIndex (i, j, k)).val = 0 := by
  rw [show fiberIndex (i, j, k) = i + j + k from by simp [fiberIndex], h]
  exact ZMod.val_zero

private theorem fib_val_m_sub_one_after_mid_K {m : ℕ} [NeZero m] (hm : m ≥ 3)
    (i j k : ZMod m) (hijk : i + j + k = 0) :
    (fiberIndex (i + 1, j, k + ((m - 2 : ℕ) : ZMod m))).val = m - 1 := by
  have : fiberIndex (i + 1, j, k + ((m - 2 : ℕ) : ZMod m)) = ((m - 1 : ℕ) : ZMod m) := by
    simp only [fiberIndex]
    rw [show (i + 1) + j + (k + ((m - 2 : ℕ) : ZMod m)) =
      (i + j + k) + (1 + ((m - 2 : ℕ) : ZMod m)) from by ring, hijk, zero_add,
      ← Nat.cast_one, ← Nat.cast_add]; congr 1; omega
  rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

private theorem fib_val_m_sub_one_after_mid_J {m : ℕ} [NeZero m] (hm : m ≥ 3)
    (i j k : ZMod m) (hijk : i + j + k = 0) :
    (fiberIndex (i + 1, j + ((m - 2 : ℕ) : ZMod m), k)).val = m - 1 := by
  have : fiberIndex (i + 1, j + ((m - 2 : ℕ) : ZMod m), k) = ((m - 1 : ℕ) : ZMod m) := by
    simp only [fiberIndex]
    rw [show (i + 1) + (j + ((m - 2 : ℕ) : ZMod m)) + k =
      (i + j + k) + (1 + ((m - 2 : ℕ) : ZMod m)) from by ring, hijk, zero_add,
      ← Nat.cast_one, ← Nat.cast_add]; congr 1; omega
  rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

private theorem m_sub_2_eq_neg_2 {m : ℕ} [NeZero m] (hm : m ≥ 3) :
    ((m - 2 : ℕ) : ZMod m) = -2 := by
  rw [Nat.cast_sub (by omega : 2 ≤ m)]; simp

/-- Case A: Normal segment. s=0 bumpI, mid bumpK, s=m-1 bumpI.
    Result: i+2, j unchanged, k-2. -/
theorem cycle2_segment_normal {m : ℕ} [NeZero m] (hm : m ≥ 3)
    (i j k : ZMod m) (hijk : (i + j + k).val = 0)
    (hj : j.val < m - 1) (hi1 : (i + 1 : ZMod m).val < m - 1) :
    iterStep (stepCycle2 m) (i, j, k) m = (i + 2, j, k - 2) := by
  have hijk' : i + j + k = 0 := zmod_val_zero_eq _ hijk
  have hsplit : iterStep (stepCycle2 m) (i, j, k) m =
      iterStep (stepCycle2 m)
        (iterStep (stepCycle2 m)
          (iterStep (stepCycle2 m) (i, j, k) 1) (m - 2)) 1 := by
    rw [iterStep_append, iterStep_append]; congr 1; omega
  rw [hsplit]
  have h1 : iterStep (stepCycle2 m) (i, j, k) 1 = (i + 1, j, k) := by
    simp only [iterStep]
    rw [stepCycle2_s0_bumpI _ (fib_val_zero_of_sum i j k hijk') hj, bumpI]
  rw [h1, cycle2_mid_bumpK hm i j k hijk' hi1 (m - 2) le_rfl]
  simp only [iterStep]
  rw [stepCycle2_sm1 (by omega) _ (fib_val_m_sub_one_after_mid_K hm i j k hijk'), bumpI]
  ext <;> simp [m_sub_2_eq_neg_2 hm] <;> ring

/-- Case B: Mid-exception segment. s=0 bumpI, mid bumpJ (i+1=m-1), s=m-1 bumpI.
    Result: i+2, j-2, k unchanged. -/
theorem cycle2_segment_mid_exc {m : ℕ} [NeZero m] (hm : m ≥ 3)
    (i j k : ZMod m) (hijk : (i + j + k).val = 0)
    (hj : j.val < m - 1) (hi1 : (i + 1 : ZMod m).val = m - 1) :
    iterStep (stepCycle2 m) (i, j, k) m = (i + 2, j - 2, k) := by
  have hijk' : i + j + k = 0 := zmod_val_zero_eq _ hijk
  have hsplit : iterStep (stepCycle2 m) (i, j, k) m =
      iterStep (stepCycle2 m)
        (iterStep (stepCycle2 m)
          (iterStep (stepCycle2 m) (i, j, k) 1) (m - 2)) 1 := by
    rw [iterStep_append, iterStep_append]; congr 1; omega
  rw [hsplit]
  have h1 : iterStep (stepCycle2 m) (i, j, k) 1 = (i + 1, j, k) := by
    simp only [iterStep]
    rw [stepCycle2_s0_bumpI _ (fib_val_zero_of_sum i j k hijk') hj, bumpI]
  rw [h1, cycle2_mid_bumpJ hm i j k hijk' hi1 (m - 2) le_rfl]
  simp only [iterStep]
  rw [stepCycle2_sm1 (by omega) _ (fib_val_m_sub_one_after_mid_J hm i j k hijk'), bumpI]
  have hm2 := m_sub_2_eq_neg_2 hm
  ext <;> simp [hm2] <;> ring

/-- Case C: s=0-exception segment. s=0 bumpK, mid bumpK (i<m-1), s=m-1 bumpI.
    Result: i+1, j unchanged, k-1. -/
theorem cycle2_segment_s0_exc {m : ℕ} [NeZero m] (hm : m ≥ 3)
    (i j k : ZMod m) (hijk : (i + j + k).val = 0)
    (hj : ¬ j.val < m - 1) (hi : i.val < m - 1) :
    iterStep (stepCycle2 m) (i, j, k) m = (i + 1, j, k - 1) := by
  have hijk' : i + j + k = 0 := zmod_val_zero_eq _ hijk
  have hsplit : iterStep (stepCycle2 m) (i, j, k) m =
      iterStep (stepCycle2 m)
        (iterStep (stepCycle2 m)
          (iterStep (stepCycle2 m) (i, j, k) 1) (m - 2)) 1 := by
    rw [iterStep_append, iterStep_append]; congr 1; omega
  rw [hsplit]
  have h1 : iterStep (stepCycle2 m) (i, j, k) 1 = (i, j, k + 1) := by
    simp only [iterStep]
    rw [stepCycle2_s0_bumpK (by omega) _ (fib_val_zero_of_sum i j k hijk') hj, bumpK]
  rw [h1]
  -- After bumpK, vertex is (i, j, k+1) with fiberIndex = 1
  -- i hasn't changed. We need to show i.val < m-1 for mid bumpK.
  -- The fiberIndex of (i, j, k+1) = i+j+k+1 = 1.
  -- We need to use cycle2_mid_bumpK but with the starting vertex (i, j, k+1).
  -- However, i hasn't been incremented, so the condition is on i.val not (i+1).val.
  -- Let me reformulate: the mid phase starts at (i, j, k+1).
  -- We use iterStep_bumpK directly since i.val < m-1.
  have hfib1 : i + j + (k + 1) = 1 := by
    have : i + j + (k + 1) = (i + j + k) + 1 := by ring
    rw [this, hijk']; simp
  -- For mid steps: fiberIndex is 1, 2, ..., m-2. All mid. i.val < m-1.
  have hmid : ∀ t, t ≤ m - 2 →
      iterStep (stepCycle2 m) (i, j, k + 1) t = (i, j, k + 1 + (t : ZMod m)) := by
    intro t ht
    induction t with
    | zero => simp [iterStep]
    | succ t ih =>
      have iht := ih (by omega)
      simp only [iterStep]; rw [iht]
      have hfib : fiberIndex (i, j, k + 1 + (t : ZMod m)) = ((t + 1 : ℕ) : ZMod m) := by
        simp only [fiberIndex]; push_cast; linear_combination hijk'
      have hfib_pos : (fiberIndex (i, j, k + 1 + (t : ZMod m))).val > 0 := by
        rw [hfib, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]; omega
      have hfib_lt : (fiberIndex (i, j, k + 1 + (t : ZMod m))).val < m - 1 := by
        rw [hfib, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]; omega
      rw [stepCycle2_mid_bumpK _ hfib_pos hfib_lt (by exact hi), bumpK]
      congr 1; push_cast; ring
  rw [hmid (m - 2) le_rfl]
  simp only [iterStep]
  have hfib_last : (fiberIndex (i, j, k + 1 + ((m - 2 : ℕ) : ZMod m))).val = m - 1 := by
    have : fiberIndex (i, j, k + 1 + ((m - 2 : ℕ) : ZMod m)) = ((m - 1 : ℕ) : ZMod m) := by
      simp only [fiberIndex]
      rw [show i + j + (k + 1 + ((m - 2 : ℕ) : ZMod m)) =
        (i + j + k) + (1 + ((m - 2 : ℕ) : ZMod m)) from by ring, hijk', zero_add,
        ← Nat.cast_one, ← Nat.cast_add]; congr 1; omega
    rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  rw [stepCycle2_sm1 (by omega) _ hfib_last, bumpI]
  congr 1; rw [m_sub_2_eq_neg_2 hm]; ring

/-- Case D: Both exceptions. s=0 bumpK, mid bumpJ (i=m-1), s=m-1 bumpI.
    Result: i+1, j+(m-2), k+1. But i=m-1 so i+1=0. -/
theorem cycle2_segment_both_exc {m : ℕ} [NeZero m] (hm : m ≥ 3)
    (i j k : ZMod m) (hijk : (i + j + k).val = 0)
    (hj : ¬ j.val < m - 1) (hi : ¬ i.val < m - 1) :
    iterStep (stepCycle2 m) (i, j, k) m = (i + 1, j - 2, k + 1) := by
  have hijk' : i + j + k = 0 := zmod_val_zero_eq _ hijk
  have hsplit : iterStep (stepCycle2 m) (i, j, k) m =
      iterStep (stepCycle2 m)
        (iterStep (stepCycle2 m)
          (iterStep (stepCycle2 m) (i, j, k) 1) (m - 2)) 1 := by
    rw [iterStep_append, iterStep_append]; congr 1; omega
  rw [hsplit]
  have h1 : iterStep (stepCycle2 m) (i, j, k) 1 = (i, j, k + 1) := by
    simp only [iterStep]
    rw [stepCycle2_s0_bumpK (by omega) _ (fib_val_zero_of_sum i j k hijk') hj, bumpK]
  rw [h1]
  -- After bumpK: (i, j, k+1). i.val = m-1 (from ¬ i.val < m-1 and i.val < m).
  -- Mid steps are bumpJ.
  have hi_eq : i.val = m - 1 := by
    have := ZMod.val_lt i; omega
  have hmid : ∀ t, t ≤ m - 2 →
      iterStep (stepCycle2 m) (i, j, k + 1) t = (i, j + (t : ZMod m), k + 1) := by
    intro t ht
    induction t with
    | zero => simp [iterStep]
    | succ t ih =>
      have iht := ih (by omega)
      simp only [iterStep]; rw [iht]
      have hfib : fiberIndex (i, j + (t : ZMod m), k + 1) = ((t + 1 : ℕ) : ZMod m) := by
        simp only [fiberIndex]; push_cast; linear_combination hijk'
      have hfib_pos : (fiberIndex (i, j + (t : ZMod m), k + 1)).val > 0 := by
        rw [hfib, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]; omega
      have hfib_lt : (fiberIndex (i, j + (t : ZMod m), k + 1)).val < m - 1 := by
        rw [hfib, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]; omega
      have : ¬ i.val < m - 1 := by omega
      rw [stepCycle2_mid_bumpJ _ hfib_pos hfib_lt this, bumpJ]
      congr 1; push_cast; ring
  rw [hmid (m - 2) le_rfl]
  simp only [iterStep]
  have hfib_last : (fiberIndex (i, j + ((m - 2 : ℕ) : ZMod m), k + 1)).val = m - 1 := by
    have : fiberIndex (i, j + ((m - 2 : ℕ) : ZMod m), k + 1) = ((m - 1 : ℕ) : ZMod m) := by
      simp only [fiberIndex]
      rw [show i + (j + ((m - 2 : ℕ) : ZMod m)) + (k + 1) =
        (i + j + k) + (1 + ((m - 2 : ℕ) : ZMod m)) from by ring, hijk', zero_add,
        ← Nat.cast_one, ← Nat.cast_add]; congr 1; omega
    rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  rw [stepCycle2_sm1 (by omega) _ hfib_last, bumpI]
  have hm2 := m_sub_2_eq_neg_2 hm
  ext <;> simp [hm2] <;> ring

/-! ### Normal block: j₀ < m-1 throughout -/

private theorem val_two_mul_lt {m : ℕ} [NeZero m] (hm : m ≥ 3) (hm_odd : m % 2 = 1)
    (d : ℕ) (hd : d < m - 1) :
    ((2 * (d : ZMod m) + 1 : ZMod m)).val < m - 1 := by
  rw [show (2 : ZMod m) * (d : ZMod m) + 1 = ((2 * d + 1 : ℕ) : ZMod m) from by push_cast; ring]
  rw [ZMod.val_natCast]
  rcases Nat.lt_or_ge (2 * d + 1) m with h | h
  · rw [Nat.mod_eq_of_lt h]; omega
  · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]; omega

private theorem val_two_mul_m1 {m : ℕ} [NeZero m] (hm : m ≥ 3)
    (hm_odd : m % 2 = 1) :
    ((2 * ((m - 1 : ℕ) : ZMod m) + 1 : ZMod m)).val = m - 1 := by
  rw [show (2 : ZMod m) * ((m - 1 : ℕ) : ZMod m) + 1 = ((2 * (m - 1) + 1 : ℕ) : ZMod m) from
    by push_cast; ring]
  rw [show 2 * (m - 1) + 1 = 2 * m - 1 from by omega]
  rw [ZMod.val_natCast, Nat.mod_eq_sub_mod (by omega),
      show 2 * m - 1 - m = m - 1 from by omega, Nat.mod_eq_of_lt (by omega)]

/-- Chain normal segments: r segments where i=2d, all with j₀<m-1 and (2d+1)<m-1. -/
theorem cycle2_segments_normal {m : ℕ} [NeZero m] (hm : m ≥ 3)
    (i₀ j₀ k₀ : ZMod m) (hijk : (i₀ + j₀ + k₀).val = 0)
    (hj : j₀.val < m - 1)
    (r : ℕ) (hr : r ≤ m - 1)
    (hnorm : ∀ t : ℕ, t < r → (i₀ + 2 * (t : ZMod m) + 1 : ZMod m).val < m - 1) :
    iterStep (stepCycle2 m) (i₀, j₀, k₀) (r * m) =
      (i₀ + 2 * (r : ZMod m), j₀, k₀ - 2 * (r : ZMod m)) := by
  induction r with
  | zero => simp [iterStep]
  | succ r ih =>
    have ihr := ih (by omega) (fun t ht => hnorm t (by omega))
    rw [show (r + 1) * m = r * m + m from by ring, ← iterStep_append, ihr]
    have hs : (i₀ + 2 * (r : ZMod m) + j₀ + (k₀ - 2 * (r : ZMod m))).val = 0 := by
      have : i₀ + 2 * (r : ZMod m) + j₀ + (k₀ - 2 * (r : ZMod m)) = i₀ + j₀ + k₀ := by ring
      rw [this]; exact hijk
    rw [cycle2_segment_normal hm _ _ _ hs hj (hnorm r (by omega))]
    congr 1 <;> push_cast <;> ring

/-! ### Exception block (j=m-1): chain case C segments + case D at end -/

/-- Chain case C segments (j=m-1, i goes 0,1,...,r-1). -/
theorem cycle2_segments_s0_exc {m : ℕ} [NeZero m] (hm : m ≥ 3)
    (i₀ j₀ k₀ : ZMod m) (hijk : (i₀ + j₀ + k₀).val = 0)
    (hj : ¬ j₀.val < m - 1)
    (r : ℕ) (hr : r ≤ m - 1)
    (hi_lt : ∀ t : ℕ, t < r → (i₀ + (t : ZMod m)).val < m - 1) :
    iterStep (stepCycle2 m) (i₀, j₀, k₀) (r * m) =
      (i₀ + (r : ZMod m), j₀, k₀ - (r : ZMod m)) := by
  induction r with
  | zero => simp [iterStep]
  | succ r ih =>
    have ihr := ih (by omega) (fun t ht => hi_lt t (by omega))
    rw [show (r + 1) * m = r * m + m from by ring, ← iterStep_append, ihr]
    have hs : (i₀ + (r : ZMod m) + j₀ + (k₀ - (r : ZMod m))).val = 0 := by
      have : i₀ + (r : ZMod m) + j₀ + (k₀ - (r : ZMod m)) = i₀ + j₀ + k₀ := by ring
      rw [this]; exact hijk
    have hj' : ¬ j₀.val < m - 1 := hj
    rw [cycle2_segment_s0_exc hm _ _ _ hs hj' (hi_lt r (by omega))]
    congr 1 <;> push_cast <;> ring

/-! ### Block structure: m² steps -/

/-- Normal block: starting at (0, j₀, -j₀) with j₀ < m-1. -/
theorem cycle2_block_normal {m : ℕ} [NeZero m] (hm : m ≥ 3) (hm_odd : m % 2 = 1)
    (j₀ k₀ : ZMod m) (hjk : (j₀ + k₀).val = 0) (hj : j₀.val < m - 1) :
    iterStep (stepCycle2 m) ((0 : ZMod m), j₀, k₀) (m ^ 2) =
      ((0 : ZMod m), j₀ - 2, k₀ + 2) := by
  have hjk' : j₀ + k₀ = 0 := zmod_val_zero_eq _ hjk
  have hsplit : m ^ 2 = (m - 1) * m + m := by
    cases m with | zero => exact absurd hm (by omega) | succ n => simp; ring
  rw [hsplit, ← iterStep_append]
  have hs0 : ((0 : ZMod m) + j₀ + k₀).val = 0 := by
    have : (0 : ZMod m) + j₀ + k₀ = j₀ + k₀ := by ring
    rw [this]; exact hjk
  rw [cycle2_segments_normal hm _ _ _ hs0 hj (m - 1) le_rfl
    (fun t ht => by
      rw [show (0 : ZMod m) + 2 * (t : ZMod m) + 1 = 2 * (t : ZMod m) + 1 from by ring]
      exact val_two_mul_lt hm hm_odd t ht)]
  -- Now at segment m-1: i = 2*(m-1), mid exception triggers
  have hs : ((0 : ZMod m) + 2 * ((m - 1 : ℕ) : ZMod m) + j₀ +
      (k₀ - 2 * ((m - 1 : ℕ) : ZMod m))).val = 0 := by
    have : (0 : ZMod m) + 2 * ((m - 1 : ℕ) : ZMod m) + j₀ +
      (k₀ - 2 * ((m - 1 : ℕ) : ZMod m)) = j₀ + k₀ := by ring
    rw [this, hjk']; exact ZMod.val_zero
  have hi1 : ((0 : ZMod m) + 2 * ((m - 1 : ℕ) : ZMod m) + 1 : ZMod m).val = m - 1 := by
    rw [show (0 : ZMod m) + 2 * ((m - 1 : ℕ) : ZMod m) + 1 =
      2 * ((m - 1 : ℕ) : ZMod m) + 1 from by ring]
    exact val_two_mul_m1 hm hm_odd
  rw [cycle2_segment_mid_exc hm _ _ _ hs hj hi1]
  congr 1 <;> rw [natCast_m_sub_one (by omega)] <;> ring

/-- Exception block: starting at (0, j₀, -j₀) with j₀.val = m-1. -/
theorem cycle2_block_exc {m : ℕ} [NeZero m] (hm : m ≥ 3) (hm_odd : m % 2 = 1)
    (j₀ k₀ : ZMod m) (hjk : (j₀ + k₀).val = 0) (hj : ¬ j₀.val < m - 1) :
    iterStep (stepCycle2 m) ((0 : ZMod m), j₀, k₀) (m ^ 2) =
      ((0 : ZMod m), j₀ - 2, k₀ + 2) := by
  have hjk' : j₀ + k₀ = 0 := zmod_val_zero_eq _ hjk
  have hj_val : j₀.val = m - 1 := by have := ZMod.val_lt j₀; omega
  have hsplit : m ^ 2 = (m - 1) * m + m := by
    cases m with | zero => exact absurd hm (by omega) | succ n => simp; ring
  rw [hsplit, ← iterStep_append]
  have hs0 : ((0 : ZMod m) + j₀ + k₀).val = 0 := by
    have : (0 : ZMod m) + j₀ + k₀ = j₀ + k₀ := by ring
    rw [this]; exact hjk
  rw [cycle2_segments_s0_exc hm _ _ _ hs0 hj (m - 1) le_rfl
    (fun t ht => by
      rw [show (0 : ZMod m) + (t : ZMod m) = (t : ZMod m) from by ring]
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]; omega)]
  -- Now at (m-1, j₀, k₀-(m-1)). Both exceptions trigger.
  have hs : ((0 : ZMod m) + ((m - 1 : ℕ) : ZMod m) + j₀ +
      (k₀ - ((m - 1 : ℕ) : ZMod m))).val = 0 := by
    have : (0 : ZMod m) + ((m - 1 : ℕ) : ZMod m) + j₀ +
      (k₀ - ((m - 1 : ℕ) : ZMod m)) = j₀ + k₀ := by ring
    rw [this, hjk']; exact ZMod.val_zero
  have hi : ¬ ((0 : ZMod m) + ((m - 1 : ℕ) : ZMod m)).val < m - 1 := by
    rw [show (0 : ZMod m) + ((m - 1 : ℕ) : ZMod m) = ((m - 1 : ℕ) : ZMod m) from by ring]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]; omega
  rw [cycle2_segment_both_exc hm _ _ _ hs hj hi]
  congr 1 <;> rw [natCast_m_sub_one (by omega)] <;> ring

/-- Unified block formula: works regardless of j₀. -/
theorem cycle2_block {m : ℕ} [NeZero m] (hm : m ≥ 3) (hm_odd : m % 2 = 1)
    (j₀ k₀ : ZMod m) (hjk : (j₀ + k₀).val = 0) :
    iterStep (stepCycle2 m) ((0 : ZMod m), j₀, k₀) (m ^ 2) =
      ((0 : ZMod m), j₀ - 2, k₀ + 2) := by
  by_cases hj : j₀.val < m - 1
  · exact cycle2_block_normal hm hm_odd j₀ k₀ hjk hj
  · exact cycle2_block_exc hm hm_odd j₀ k₀ hjk hj

/-! ### Chaining blocks -/

theorem cycle2_orbit_block_entry {m : ℕ} [NeZero m] (hm : m ≥ 3) (hm_odd : m % 2 = 1)
    (n : ℕ) :
    iterStep (stepCycle2 m) (0 : Vertex m) (n * m ^ 2) =
      ((0 : ZMod m), -(2 * (n : ZMod m)), 2 * (n : ZMod m)) := by
  induction n with
  | zero => simp [iterStep]; rfl
  | succ n ih =>
    rw [show (n + 1) * m ^ 2 = n * m ^ 2 + m ^ 2 from by ring, ← iterStep_append, ih]
    have hjk : (-(2 * (n : ZMod m)) + 2 * (n : ZMod m)).val = 0 := by
      have : -(2 * (n : ZMod m)) + 2 * (n : ZMod m) = 0 := by ring
      rw [this]; exact ZMod.val_zero
    rw [cycle2_block hm hm_odd _ _ hjk]
    congr 1 <;> push_cast <;> ring

theorem cycle2_period {m : ℕ} [NeZero m] (hm : m ≥ 3) (hm_odd : m % 2 = 1) :
    iterStep (stepCycle2 m) (0 : Vertex m) (m ^ 3) = (0 : Vertex m) := by
  rw [show m ^ 3 = m * m ^ 2 from by ring, cycle2_orbit_block_entry hm hm_odd]
  simp

/-! ### No collision -/

private theorem zmod_cast_eq_zero_imp_dvd {m : ℕ} [NeZero m] (n : ℕ) (h : (n : ZMod m) = 0) :
    m ∣ n := by
  have := congr_arg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_zero] at this
  exact Nat.dvd_of_mod_eq_zero this

/-- Within a normal block, after d segments, i = 2d. If 2d = 0 then d = 0 (mod m). -/
private theorem cycle2_normal_segments_i_ne_zero {m : ℕ} [NeZero m] (hm : m ≥ 3)
    (hm_odd : m % 2 = 1) (j₀ k₀ : ZMod m) (hjk : (j₀ + k₀).val = 0)
    (hj : j₀.val < m - 1) (d : ℕ) (hd_pos : d > 0) (hd_lt : d < m) :
    (iterStep (stepCycle2 m) ((0 : ZMod m), j₀, k₀) (d * m)).1 ≠ 0 := by
  have hs0 : ((0 : ZMod m) + j₀ + k₀).val = 0 := by
    have : (0 : ZMod m) + j₀ + k₀ = j₀ + k₀ := by ring
    rw [this]; exact hjk
  -- For d < m, all segments are normal (since d ≤ m-1 and the condition holds)
  by_cases hd_lt2 : d ≤ m - 1
  · rw [cycle2_segments_normal hm _ _ _ hs0 hj d hd_lt2
      (fun t ht => by
        rw [show (0 : ZMod m) + 2 * (t : ZMod m) + 1 = 2 * (t : ZMod m) + 1 from by ring]
        exact val_two_mul_lt hm hm_odd t (by omega))]
    simp only
    intro h
    have h2d : (2 : ZMod m) * (d : ZMod m) = 0 := by linear_combination h
    have hunit := (ZMod.isUnit_iff_coprime 2 m).mpr
      (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hm_odd))
    have hd0 : (d : ZMod m) = 0 := by
      rw [mul_comm] at h2d; exact_mod_cast hunit.mul_left_eq_zero.mp h2d
    have := congr_arg ZMod.val hd0
    rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at this
    omega
  · omega

/-- Within an exception block, after d segments, i = d. If d = 0 then trivially. -/
private theorem cycle2_exc_segments_i_ne_zero {m : ℕ} [NeZero m] (hm : m ≥ 3)
    (j₀ k₀ : ZMod m) (hjk : (j₀ + k₀).val = 0)
    (hj : ¬ j₀.val < m - 1) (d : ℕ) (hd_pos : d > 0) (hd_lt : d < m) :
    (iterStep (stepCycle2 m) ((0 : ZMod m), j₀, k₀) (d * m)).1 ≠ 0 := by
  have hs0 : ((0 : ZMod m) + j₀ + k₀).val = 0 := by
    have : (0 : ZMod m) + j₀ + k₀ = j₀ + k₀ := by ring
    rw [this]; exact hjk
  rw [cycle2_segments_s0_exc hm _ _ _ hs0 hj d (by omega)
    (fun t ht => by
      rw [show (0 : ZMod m) + (t : ZMod m) = (t : ZMod m) from by ring]
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]; omega)]
  simp only
  intro h
  have : (0 : ZMod m) + (d : ZMod m) = 0 := h
  rw [zero_add] at this
  have := congr_arg ZMod.val this
  rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at this
  omega

/-- Unified: within any block, i ≠ 0 at segment d for 0 < d < m. -/
private theorem cycle2_segments_i_ne_zero {m : ℕ} [NeZero m] (hm : m ≥ 3)
    (hm_odd : m % 2 = 1) (j₀ k₀ : ZMod m) (hjk : (j₀ + k₀).val = 0)
    (d : ℕ) (hd_pos : d > 0) (hd_lt : d < m) :
    (iterStep (stepCycle2 m) ((0 : ZMod m), j₀, k₀) (d * m)).1 ≠ 0 := by
  by_cases hj : j₀.val < m - 1
  · exact cycle2_normal_segments_i_ne_zero hm hm_odd j₀ k₀ hjk hj d hd_pos hd_lt
  · exact cycle2_exc_segments_i_ne_zero hm j₀ k₀ hjk hj d hd_pos hd_lt

private theorem cycle2_block_no_collision {m : ℕ} [NeZero m] (hm : m ≥ 3)
    (hm_odd : m % 2 = 1) (n : ℕ) (t₁ t₂ : ℕ)
    (ht₁ : t₁ < m ^ 2) (ht₂ : t₂ < m ^ 2) (hlt : t₁ < t₂)
    (hv : iterStep (stepCycle2 m) ((0 : ZMod m), -(2 * (n : ZMod m)), 2 * (n : ZMod m)) t₁ =
          iterStep (stepCycle2 m) ((0 : ZMod m), -(2 * (n : ZMod m)), 2 * (n : ZMod m)) t₂) :
    False := by
  have hperiod : iterStep (stepCycle2 m) ((0 : ZMod m), -(2 * (n : ZMod m)), 2 * (n : ZMod m))
      (m ^ 2 - (t₂ - t₁)) =
    iterStep (stepCycle2 m) ((0 : ZMod m), -(2 * (n : ZMod m)), 2 * (n : ZMod m)) (m ^ 2) := by
    have step : ∀ s, iterStep (stepCycle2 m)
        ((0 : ZMod m), -(2 * (n : ZMod m)), 2 * (n : ZMod m)) (t₁ + s) =
      iterStep (stepCycle2 m)
        ((0 : ZMod m), -(2 * (n : ZMod m)), 2 * (n : ZMod m)) (t₂ + s) := fun s => by
      rw [← iterStep_append, ← iterStep_append, hv]
    have := step (m ^ 2 - t₂)
    rwa [show t₁ + (m ^ 2 - t₂) = m ^ 2 - (t₂ - t₁) from by omega,
         show t₂ + (m ^ 2 - t₂) = m ^ 2 from by omega] at this
  have hjk : (-(2 * (n : ZMod m)) + 2 * (n : ZMod m)).val = 0 := by
    have : -(2 * (n : ZMod m)) + 2 * (n : ZMod m) = 0 := by ring
    rw [this]; exact ZMod.val_zero
  rw [cycle2_block hm hm_odd _ _ hjk] at hperiod
  set p := m ^ 2 - (t₂ - t₁)
  have hfib_p : (p : ZMod m) = 0 := by
    have hfl : fiberIndex (iterStep (stepCycle2 m)
        ((0 : ZMod m), -(2 * (n : ZMod m)), 2 * (n : ZMod m)) p) = (p : ZMod m) := by
      rw [fiberIndex_iterStep_cycle2]; simp [fiberIndex]
    have hfr : fiberIndex ((0 : ZMod m), -(2 * (n : ZMod m)) - 2, 2 * (n : ZMod m) + 2) = 0 := by
      simp [fiberIndex]
    rw [hperiod, hfr] at hfl; exact hfl.symm
  have hp_dvd : m ∣ p := zmod_cast_eq_zero_imp_dvd p hfib_p
  obtain ⟨q, hqm⟩ := hp_dvd
  rw [mul_comm] at hqm
  have hq_pos : q > 0 := by
    rcases Nat.eq_zero_or_pos q with h | h
    · simp [h] at hqm; omega
    · exact h
  have hp_lt : p < m ^ 2 := by omega
  have hq_lt : q < m := by
    by_contra hge; push_neg at hge
    have h1 := Nat.mul_le_mul_right m hge
    have : m * m = m ^ 2 := by ring
    linarith
  have hi_ne := cycle2_segments_i_ne_zero hm hm_odd _ _ hjk q hq_pos hq_lt
  rw [hqm] at hperiod
  rw [hperiod] at hi_ne
  simp at hi_ne

/-! ### Global no-collision -/

private theorem cycle2_no_collision {m : ℕ} [NeZero m] (hm : m ≥ 3) (hm_odd : m % 2 = 1)
    (a b : ℕ) (ha : a < m ^ 3) (hb : b < m ^ 3) (hlt : a < b)
    (hv : iterStep (stepCycle2 m) (0 : Vertex m) a =
          iterStep (stepCycle2 m) (0 : Vertex m) b) : False := by
  have hm2_pos : (0 : ℕ) < m ^ 2 := by positivity
  set ba := a / (m ^ 2)
  set ra := a % (m ^ 2)
  set bb := b / (m ^ 2)
  set rb := b % (m ^ 2)
  have ha_eq : a = ba * m ^ 2 + ra := by
    rw [mul_comm]; exact (Nat.div_add_mod a (m ^ 2)).symm
  have hb_eq : b = bb * m ^ 2 + rb := by
    rw [mul_comm]; exact (Nat.div_add_mod b (m ^ 2)).symm
  have hra_lt : ra < m ^ 2 := Nat.mod_lt _ hm2_pos
  have hrb_lt : rb < m ^ 2 := Nat.mod_lt _ hm2_pos
  have hba_lt : ba < m := by
    by_contra hge; push_neg at hge
    have h1 := Nat.mul_le_mul_right (m ^ 2) hge
    have : m * m ^ 2 = m ^ 3 := by ring
    linarith
  have hbb_lt : bb < m := by
    by_contra hge; push_neg at hge
    have h1 := Nat.mul_le_mul_right (m ^ 2) hge
    have : m * m ^ 2 = m ^ 3 := by ring
    linarith
  rw [ha_eq, ← iterStep_append, cycle2_orbit_block_entry hm hm_odd] at hv
  rw [hb_eq, ← iterStep_append, cycle2_orbit_block_entry hm hm_odd] at hv
  by_cases hblock : ba = bb
  · rw [hblock] at hv
    have hra_ne : ra ≠ rb := by intro h; rw [ha_eq, hb_eq, hblock, h] at hlt; omega
    rcases Nat.lt_or_gt_of_ne hra_ne with hr | hr
    · exact cycle2_block_no_collision hm hm_odd bb ra rb hra_lt hrb_lt hr hv
    · exact cycle2_block_no_collision hm hm_odd bb rb ra hrb_lt hra_lt hr hv.symm
  · have step : ∀ s, iterStep (stepCycle2 m)
        ((0 : ZMod m), -(2 * (ba : ZMod m)), 2 * (ba : ZMod m)) (ra + s) =
      iterStep (stepCycle2 m)
        ((0 : ZMod m), -(2 * (bb : ZMod m)), 2 * (bb : ZMod m)) (rb + s) := fun s => by
      rw [← iterStep_append, ← iterStep_append, hv]
    have hshift : iterStep (stepCycle2 m)
        ((0 : ZMod m), -(2 * (ba : ZMod m)), 2 * (ba : ZMod m)) (ra + (m ^ 2 - rb)) =
      ((0 : ZMod m), -(2 * (bb : ZMod m)) - 2, 2 * (bb : ZMod m) + 2) := by
      have h := step (m ^ 2 - rb)
      rw [show rb + (m ^ 2 - rb) = m ^ 2 from by omega] at h
      have hjk_bb : (-(2 * (bb : ZMod m)) + 2 * (bb : ZMod m)).val = 0 := by
        have : -(2 * (bb : ZMod m)) + 2 * (bb : ZMod m) = 0 := by ring
        rw [this]; exact ZMod.val_zero
      rwa [cycle2_block hm hm_odd _ _ hjk_bb] at h
    set ofs := ra + (m ^ 2 - rb)
    have hfib_ofs : (ofs : ZMod m) = 0 := by
      have hfl : fiberIndex (iterStep (stepCycle2 m)
          ((0 : ZMod m), -(2 * (ba : ZMod m)), 2 * (ba : ZMod m)) ofs) = (ofs : ZMod m) := by
        rw [fiberIndex_iterStep_cycle2]; simp [fiberIndex]
      have hfr : fiberIndex
          ((0 : ZMod m), -(2 * (bb : ZMod m)) - 2, 2 * (bb : ZMod m) + 2) = 0 := by
        simp [fiberIndex]
      rw [hshift, hfr] at hfl; exact hfl.symm
    have hofs_dvd : m ∣ ofs := zmod_cast_eq_zero_imp_dvd ofs hfib_ofs
    obtain ⟨d, hd_eq⟩ := hofs_dvd
    rw [mul_comm] at hd_eq
    have hofs_pos : ofs > 0 := Nat.add_pos_right ra (Nat.sub_pos_of_lt hrb_lt)
    by_cases hofs_lt : ofs < m ^ 2
    · have hd_pos : d > 0 := by
        rcases Nat.eq_zero_or_pos d with h | h
        · simp [h] at hd_eq; omega
        · exact h
      have hd_lt : d < m := by
        by_contra hge; push_neg at hge
        have := Nat.mul_le_mul_right m hge; rw [← sq] at this; omega
      have hjk_ba : (-(2 * (ba : ZMod m)) + 2 * (ba : ZMod m)).val = 0 := by
        have : -(2 * (ba : ZMod m)) + 2 * (ba : ZMod m) = 0 := by ring
        rw [this]; exact ZMod.val_zero
      have hi_ne := cycle2_segments_i_ne_zero hm hm_odd _ _ hjk_ba d hd_pos hd_lt
      rw [hd_eq] at hshift
      rw [hshift] at hi_ne
      simp at hi_ne
    · push_neg at hofs_lt
      have hofs_lt2 : ofs < 2 * m ^ 2 := by
        have : ofs = ra + (m ^ 2 - rb) := rfl
        linarith [Nat.sub_le (m ^ 2) rb]
      rw [show ofs = m ^ 2 + (ofs - m ^ 2) from by omega, ← iterStep_append] at hshift
      have hjk_ba : (-(2 * (ba : ZMod m)) + 2 * (ba : ZMod m)).val = 0 := by
        have : -(2 * (ba : ZMod m)) + 2 * (ba : ZMod m) = 0 := by ring
        rw [this]; exact ZMod.val_zero
      rw [cycle2_block hm hm_odd _ _ hjk_ba] at hshift
      set ofs2 := ofs - m ^ 2
      have hofs2_lt : ofs2 < m ^ 2 := by omega
      by_cases hofs2_zero : ofs2 = 0
      · rw [hofs2_zero, iterStep] at hshift
        have hk : (2 : ZMod m) * (ba : ZMod m) + 2 = 2 * (bb : ZMod m) + 2 :=
          congr_arg (fun v => v.2.2) hshift
        have h2 : (2 : ZMod m) * ((ba : ZMod m) - (bb : ZMod m)) = 0 := by
          linear_combination hk
        have hunit := (ZMod.isUnit_iff_coprime 2 m).mpr
          (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hm_odd))
        have h3 : (ba : ZMod m) - (bb : ZMod m) = 0 := by
          rw [mul_comm] at h2; exact_mod_cast hunit.mul_left_eq_zero.mp h2
        have h4 : (ba : ZMod m) = (bb : ZMod m) := sub_eq_zero.mp h3
        have := congr_arg ZMod.val h4
        rw [ZMod.val_natCast, ZMod.val_natCast,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
        exact hblock this
      · have hofs2_pos : ofs2 > 0 := Nat.pos_of_ne_zero hofs2_zero
        have hofs2_dvd : m ∣ ofs2 := by
          exact Nat.dvd_sub ⟨d, by rw [hd_eq]; ring⟩ (dvd_pow_self m (by omega))
        obtain ⟨d2, hd2_eq⟩ := hofs2_dvd
        rw [mul_comm] at hd2_eq
        have hd2_pos : d2 > 0 := by
          rcases Nat.eq_zero_or_pos d2 with h | h
          · simp [h] at hd2_eq; omega
          · exact h
        have hd2_lt : d2 < m := by
          by_contra hge; push_neg at hge
          have := Nat.mul_le_mul_right m hge; rw [← sq] at this; omega
        have hjk_ba1 : ((-(2 * (ba : ZMod m)) - 2) + (2 * (ba : ZMod m) + 2)).val = 0 := by
          have : (-(2 * (ba : ZMod m)) - 2) + (2 * (ba : ZMod m) + 2) = 0 := by ring
          rw [this]; exact ZMod.val_zero
        have hi_ne := cycle2_segments_i_ne_zero hm hm_odd _ _ hjk_ba1 d2 hd2_pos hd2_lt
        rw [hd2_eq] at hshift
        rw [hshift] at hi_ne
        simp at hi_ne

/-! ### Cycle 2 surjectivity and bijectivity -/

theorem cycle2_surjective (m : ℕ) [NeZero m] (hm : m ≥ 3) (hm_odd : m % 2 = 1) :
    Function.Surjective (fun (t : Fin (m ^ 3)) =>
      iterStep (stepCycle2 m) (0 : Vertex m) t.val) := by
  have hinj : Function.Injective (fun (t : Fin (m ^ 3)) =>
      iterStep (stepCycle2 m) (0 : Vertex m) t.val) := by
    intro ⟨a, ha⟩ ⟨b, hb⟩ heq
    simp only at heq
    by_contra hne
    have hab : a ≠ b := fun h => hne (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hab with hlt | hlt
    · exact cycle2_no_collision hm hm_odd a b ha hb hlt heq
    · exact cycle2_no_collision hm hm_odd b a hb ha hlt heq.symm
  exact hinj.surjective_of_finite (Fintype.equivOfCardEq (by
    simp [Fintype.card_fin, Fintype.card_prod, ZMod.card, pow_succ, mul_assoc]))

theorem cycle2_bijective (m : ℕ) [NeZero m] (hm : m ≥ 3) (hm_odd : m % 2 = 1) :
    Function.Bijective (fun (t : Fin (m ^ 3)) =>
      iterStep (stepCycle2 m) (0 : Vertex m) t.val) := by
  have hsurj := cycle2_surjective m hm hm_odd
  exact ⟨hsurj.injective_of_finite (Fintype.equivOfCardEq (by
    simp [Fintype.card_fin, Fintype.card_prod, ZMod.card, pow_succ, mul_assoc])), hsurj⟩
