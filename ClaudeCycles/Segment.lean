/-
# Segment Lemmas

A "segment" is m consecutive steps within one i-block, taking us from
one s=0 vertex to the next s=0 vertex.

Knuth's proof identifies three regimes based on i:
- i = 0: bump k at s=0, bump j for 0<s<m-1, bump k at s=m-1
  → net effect: Δj = -2, Δk = +2
- 0 < i < m-1: bump k at s=0, bump j for all other s
  → net effect: Δj = -1, Δk = +1
- i = m-1: bump k at s=0, bump k for 0<s<m-1, bump j at s=m-1
  → net effect: Δj = +1, Δk = -1
-/

import ClaudeCycles.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! ### Single-step characterizations -/

/-- For 0 < i < m-1 and any s ≠ 0, stepCycle0 bumps j. -/
theorem step_nonzero_bumpJ {m : ℕ} [NeZero m] (hm : m ≥ 2) (v : Vertex m)
    (hs : (fiberIndex v).val ≠ 0) (hi_pos : v.1.val > 0) (hi_lt : v.1.val < m - 1) :
    stepCycle0 m v = bumpJ v := by
  simp only [stepCycle0]; split_ifs <;> first | rfl | omega

/-- At s = 0 with j ≠ m-1, stepCycle0 bumps k. -/
theorem step_s0_bumpK {m : ℕ} [NeZero m] (v : Vertex m)
    (hs : (fiberIndex v).val = 0) (hj : v.2.1.val ≠ m - 1) :
    stepCycle0 m v = bumpK v := by
  simp only [stepCycle0]; split_ifs <;> first | rfl | omega

/-- At s = 0 with j = m-1, stepCycle0 bumps i. -/
theorem step_s0_bumpI {m : ℕ} [NeZero m] (v : Vertex m)
    (hs : (fiberIndex v).val = 0) (hj : v.2.1.val = m - 1) :
    stepCycle0 m v = bumpI v := by
  simp only [stepCycle0]; split_ifs <;> first | rfl | omega

/-- At s = m-1 with i > 0, stepCycle0 bumps j. -/
theorem step_sm1_bumpJ {m : ℕ} [NeZero m] (hm : m ≥ 2) (v : Vertex m)
    (hs : (fiberIndex v).val = m - 1) (hi : v.1.val > 0) :
    stepCycle0 m v = bumpJ v := by
  simp only [stepCycle0]; split_ifs <;> first | rfl | omega

/-- At s = m-1 with i = 0, stepCycle0 bumps k. -/
theorem step_sm1_bumpK {m : ℕ} [NeZero m] (hm : m ≥ 2) (v : Vertex m)
    (hs : (fiberIndex v).val = m - 1) (hi : v.1.val = 0) :
    stepCycle0 m v = bumpK v := by
  simp only [stepCycle0]; split_ifs <;> first | rfl | omega

/-- For i = m-1 and 0 < s < m-1, stepCycle0 bumps k. -/
theorem step_last_mid_bumpK {m : ℕ} [NeZero m] (v : Vertex m)
    (hs_pos : (fiberIndex v).val > 0) (hs_lt : (fiberIndex v).val < m - 1)
    (hi : v.1.val = m - 1) :
    stepCycle0 m v = bumpK v := by
  simp only [stepCycle0]; split_ifs <;> first | rfl | omega

/-- For i = 0 and 0 < s < m-1, stepCycle0 bumps j. -/
theorem step_first_mid_bumpJ {m : ℕ} [NeZero m] (v : Vertex m)
    (hs_pos : (fiberIndex v).val > 0) (hs_lt : (fiberIndex v).val < m - 1)
    (hi : v.1.val = 0) :
    stepCycle0 m v = bumpJ v := by
  simp only [stepCycle0]; split_ifs <;> first | rfl | omega

/-! ### Segment lemmas: m consecutive steps from an s=0 vertex

These are the core computational lemmas. Each traces m steps of stepCycle0
starting from an s=0 vertex, using the single-step characterizations above
and the fiber_periodic theorem from Basic.lean.

The proofs are purely mechanical: at each step, determine the fiber index
(it advances by 1 mod m), check which branch of stepCycle0 applies, and
apply the corresponding single-step lemma. -/

-- zmod_val_zero_eq, natCast_m_sub_one, val_neg_one are now in Basic.lean

/-! ### Phase invariants for segment proofs -/

/-- After the first bumpK step in a middle segment, t steps of stepCycle0
    from (i, j, k+1) all bump j, giving (i, j+t, k+1). -/
theorem middle_phase {m : ℕ} [NeZero m] (hm : m ≥ 3)
    (i j k : ZMod m) (hijk : i + j + k = 0)
    (hi_pos : i.val > 0) (hi_lt : i.val < m - 1)
    (t : ℕ) (ht : t ≤ m - 1) :
    iterStep (stepCycle0 m) (i, j, k + 1) t = (i, j + (t : ZMod m), k + 1) := by
  induction t with
  | zero => simp [iterStep]
  | succ t ih =>
    have iht := ih (by omega)
    simp only [iterStep]
    rw [iht]
    -- stepCycle0 m (i, j + ↑t, k + 1) = bumpJ (i, j + ↑t, k + 1)
    -- fiberIndex = i + (j + t) + (k + 1) = (i+j+k) + (t+1) = t+1
    have hfib_ne : (fiberIndex (i, j + (t : ZMod m), k + 1)).val ≠ 0 := by
      have : fiberIndex (i, j + (t : ZMod m), k + 1) = ((t + 1 : ℕ) : ZMod m) := by
        simp only [fiberIndex]; push_cast; linear_combination hijk
      rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      omega
    have hstep := step_nonzero_bumpJ (by omega : m ≥ 2) (i, j + (t : ZMod m), k + 1)
      hfib_ne hi_pos hi_lt
    rw [hstep, bumpJ]
    congr 1; push_cast; ring_nf

/-- Middle segment (0 < i < m-1): bump k, then bump j (m-1 times).
    Net: (i, j, k) → (i, j-1, k+1). -/
theorem segment_middle {m : ℕ} [NeZero m] (hm : m ≥ 3)
    (i j k : ZMod m)
    (hs : (i + j + k).val = 0)
    (hj : j.val ≠ m - 1)
    (hi_pos : i.val > 0)
    (hi_lt : i.val < m - 1) :
    iterStep (stepCycle0 m) (i, j, k) m = (i, j - 1, k + 1) := by
  have hijk : i + j + k = 0 := zmod_val_zero_eq _ hs
  -- Split: m steps = 1 step + (m-1) steps
  have hsplit : iterStep (stepCycle0 m) (i, j, k) m =
      iterStep (stepCycle0 m) (iterStep (stepCycle0 m) (i, j, k) 1) (m - 1) := by
    rw [iterStep_append]; congr 1; omega
  rw [hsplit]
  -- First step: s=0, j ≠ m-1 → bumpK
  have h1 : iterStep (stepCycle0 m) (i, j, k) 1 = (i, j, k + 1) := by
    simp only [iterStep]
    exact step_s0_bumpK (i, j, k) hs hj
  rw [h1]
  -- Remaining m-1 steps: all bumpJ
  rw [middle_phase hm i j k hijk hi_pos hi_lt (m - 1) le_rfl]
  -- j + (m - 1 : ℕ) = j - 1
  congr 1
  rw [natCast_m_sub_one (by omega)]; ring_nf

/-- Phase helper for i=0: bumpJ runs for t steps (1 ≤ fiber ≤ m-2). -/
theorem first_phase_bumpJ {m : ℕ} [NeZero m] (hm : m ≥ 3)
    (j k : ZMod m) (hjk : j + k = 0)
    (t : ℕ) (ht : t ≤ m - 2) :
    iterStep (stepCycle0 m) ((0 : ZMod m), j, k + 1) t =
      ((0 : ZMod m), j + (t : ZMod m), k + 1) := by
  induction t with
  | zero => simp [iterStep]
  | succ t ih =>
    have iht := ih (by omega)
    simp only [iterStep]; rw [iht]
    have hfib : fiberIndex ((0 : ZMod m), j + (t : ZMod m), k + 1) = ((t + 1 : ℕ) : ZMod m) := by
      simp only [fiberIndex]; push_cast; linear_combination hjk
    have hfib_pos : (fiberIndex ((0 : ZMod m), j + (t : ZMod m), k + 1)).val > 0 := by
      rw [hfib, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]; omega
    have hfib_lt : (fiberIndex ((0 : ZMod m), j + (t : ZMod m), k + 1)).val < m - 1 := by
      rw [hfib, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]; omega
    have hstep := step_first_mid_bumpJ ((0 : ZMod m), j + (t : ZMod m), k + 1) hfib_pos hfib_lt
      (show ((0 : ZMod m), j + (t : ZMod m), k + 1).1.val = 0 from ZMod.val_zero)
    rw [hstep, bumpJ]; congr 1; push_cast; ring_nf

/-- First segment (i = 0): bump k, bump j (m-2 times), bump k at s=m-1.
    Net: (0, j, k) → (0, j-2, k+2). -/
theorem segment_first {m : ℕ} [NeZero m] (hm : m ≥ 3)
    (j k : ZMod m)
    (hs : (j + k).val = 0)
    (hj : j.val ≠ m - 1) :
    iterStep (stepCycle0 m) ((0 : ZMod m), j, k) m = (0, j - 2, k + 2) := by
  have hjk : j + k = 0 := by rw [← ZMod.natCast_zmod_val (j + k), hs]; simp
  -- Split: m = 1 + (m-2) + 1
  have hsplit1 : iterStep (stepCycle0 m) ((0 : ZMod m), j, k) m =
      iterStep (stepCycle0 m) (iterStep (stepCycle0 m) ((0 : ZMod m), j, k) 1) (m - 1) := by
    rw [iterStep_append]; congr 1; omega
  rw [hsplit1]
  -- First step: bumpK
  have h1 : iterStep (stepCycle0 m) ((0 : ZMod m), j, k) 1 = ((0 : ZMod m), j, k + 1) := by
    simp only [iterStep]
    exact step_s0_bumpK _ (show (fiberIndex ((0 : ZMod m), j, k)).val = 0 by
      simp only [fiberIndex, zero_add]; exact hs) hj
  rw [h1]
  -- Split remaining: (m-1) = (m-2) + 1
  have hsplit2 : iterStep (stepCycle0 m) ((0 : ZMod m), j, k + 1) (m - 1) =
      iterStep (stepCycle0 m) (iterStep (stepCycle0 m) ((0 : ZMod m), j, k + 1) (m - 2)) 1 := by
    rw [iterStep_append]; congr 1; omega
  rw [hsplit2]
  -- Middle phase: (m-2) bumpJ steps
  rw [first_phase_bumpJ hm j k hjk (m - 2) le_rfl]
  -- Last step: s=m-1, i=0 → bumpK
  simp only [iterStep]
  have hfib_last : (fiberIndex ((0 : ZMod m), j + ((m - 2 : ℕ) : ZMod m), k + 1)).val = m - 1 := by
    have : fiberIndex ((0 : ZMod m), j + ((m - 2 : ℕ) : ZMod m), k + 1) = ((m - 1 : ℕ) : ZMod m) := by
      simp only [fiberIndex]
      rw [show (0 : ZMod m) + (j + ((m - 2 : ℕ) : ZMod m)) + (k + 1) =
        (j + k) + (((m - 2 : ℕ) : ZMod m) + 1) from by ring, hjk, zero_add,
        ← Nat.cast_one, ← Nat.cast_add]
      congr 1; omega
    rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hstep := step_sm1_bumpK (by omega : m ≥ 2)
    ((0 : ZMod m), j + ((m - 2 : ℕ) : ZMod m), k + 1) hfib_last
    (show ((0 : ZMod m), j + ((m - 2 : ℕ) : ZMod m), k + 1).1.val = 0 from ZMod.val_zero)
  rw [hstep, bumpK]
  ext <;> simp
  · show j + ((m - 2 : ℕ) : ZMod m) = j - 2
    rw [Nat.cast_sub (by omega : 2 ≤ m)]
    simp only [ZMod.natCast_self, zero_sub]; ring_nf
  · ring_nf

/-- Phase helper for i=m-1: bumpK runs for t steps (1 ≤ fiber ≤ m-2). -/
theorem last_phase_bumpK {m : ℕ} [NeZero m] (hm : m ≥ 3)
    (j k : ZMod m) (hijk : (-1 : ZMod m) + j + k = 0)
    (t : ℕ) (ht : t ≤ m - 2) :
    iterStep (stepCycle0 m) ((-1 : ZMod m), j, k + 1) t =
      ((-1 : ZMod m), j, k + 1 + (t : ZMod m)) := by
  induction t with
  | zero => simp [iterStep]
  | succ t ih =>
    have iht := ih (by omega)
    simp only [iterStep]; rw [iht]
    have hfib : fiberIndex ((-1 : ZMod m), j, k + 1 + (t : ZMod m)) = ((t + 1 : ℕ) : ZMod m) := by
      simp only [fiberIndex]; push_cast; linear_combination hijk
    have hfib_pos : (fiberIndex ((-1 : ZMod m), j, k + 1 + (t : ZMod m))).val > 0 := by
      rw [hfib, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]; omega
    have hfib_lt : (fiberIndex ((-1 : ZMod m), j, k + 1 + (t : ZMod m))).val < m - 1 := by
      rw [hfib, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]; omega
    have hi_val : ((-1 : ZMod m), j, k + 1 + (t : ZMod m)).1.val = m - 1 :=
      val_neg_one (by omega)
    have hstep := step_last_mid_bumpK ((-1 : ZMod m), j, k + 1 + (t : ZMod m)) hfib_pos hfib_lt hi_val
    rw [hstep, bumpK]; congr 1; push_cast; ring_nf

/-- Last segment (i = m-1): bump k, bump k (m-2 times), bump j at s=m-1.
    Net: (m-1, j, k) → (m-1, j+1, k-1). -/
theorem segment_last {m : ℕ} [NeZero m] (hm : m ≥ 3)
    (j k : ZMod m)
    (hs : ((-1 : ZMod m) + j + k).val = 0)
    (hj : j.val ≠ m - 1) :
    iterStep (stepCycle0 m) ((-1 : ZMod m), j, k) m = (-1, j + 1, k - 1) := by
  have hijk : (-1 : ZMod m) + j + k = 0 := zmod_val_zero_eq _ hs
  -- Split: m = 1 + (m-2) + 1
  have hsplit1 : iterStep (stepCycle0 m) ((-1 : ZMod m), j, k) m =
      iterStep (stepCycle0 m) (iterStep (stepCycle0 m) ((-1 : ZMod m), j, k) 1) (m - 1) := by
    rw [iterStep_append]; congr 1; omega
  rw [hsplit1]
  -- First step: s=0, j ≠ m-1 → bumpK
  have h1 : iterStep (stepCycle0 m) ((-1 : ZMod m), j, k) 1 = ((-1 : ZMod m), j, k + 1) := by
    simp only [iterStep]; exact step_s0_bumpK _ hs hj
  rw [h1]
  -- Split remaining: (m-1) = (m-2) + 1
  have hsplit2 : iterStep (stepCycle0 m) ((-1 : ZMod m), j, k + 1) (m - 1) =
      iterStep (stepCycle0 m) (iterStep (stepCycle0 m) ((-1 : ZMod m), j, k + 1) (m - 2)) 1 := by
    rw [iterStep_append]; congr 1; omega
  rw [hsplit2]
  -- Middle phase: (m-2) bumpK steps
  rw [last_phase_bumpK hm j k hijk (m - 2) le_rfl]
  -- Last step: s=m-1, i=m-1 > 0 → bumpJ
  simp only [iterStep]
  have hfib_last : (fiberIndex ((-1 : ZMod m), j, k + 1 + ((m - 2 : ℕ) : ZMod m))).val = m - 1 := by
    have : fiberIndex ((-1 : ZMod m), j, k + 1 + ((m - 2 : ℕ) : ZMod m)) = ((m - 1 : ℕ) : ZMod m) := by
      simp only [fiberIndex]
      rw [show (-1 : ZMod m) + j + (k + 1 + ((m - 2 : ℕ) : ZMod m)) =
        ((-1 : ZMod m) + j + k) + (1 + ((m - 2 : ℕ) : ZMod m)) from by ring, hijk, zero_add,
        ← Nat.cast_one, ← Nat.cast_add, add_comm]; congr 1; omega
    rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hi_pos : ((-1 : ZMod m), j, k + 1 + ((m - 2 : ℕ) : ZMod m)).1.val > 0 := by
    show (-1 : ZMod m).val > 0; rw [val_neg_one (by omega)]; omega
  have hstep := step_sm1_bumpJ (by omega : m ≥ 2)
    ((-1 : ZMod m), j, k + 1 + ((m - 2 : ℕ) : ZMod m)) hfib_last hi_pos
  rw [hstep, bumpJ]
  show ((-1 : ZMod m), j + 1, k + 1 + ((m - 2 : ℕ) : ZMod m)) = (-1, j + 1, k - 1)
  congr 1
  rw [Nat.cast_sub (by omega : 2 ≤ m)]
  simp only [ZMod.natCast_self, zero_sub]; ring_nf

/-! ### Within a segment, all vertices are distinct -/

/-- Within any m consecutive steps, all visited vertices are pairwise distinct.
    They have pairwise distinct fiber indices (by fiber_periodic), and since
    i is constant and s = i+j+k determines j+k, knowing (s, j) uniquely
    determines the vertex. Within a segment j changes monotonically (or k does),
    so different fiber positions give different j (or k) values. -/
theorem segment_injective {m : ℕ} [NeZero m] (hm : m ≥ 3)
    (v : Vertex m)
    (t₁ t₂ : Fin m) (hne : t₁ ≠ t₂) :
    iterStep (stepCycle0 m) v t₁.val ≠ iterStep (stepCycle0 m) v t₂.val := by
  intro heq
  apply hne
  have hfib := congr_arg fiberIndex heq
  rw [fiberIndex_iterStep, fiberIndex_iterStep] at hfib
  have hcast : (t₁.val : ZMod m) = (t₂.val : ZMod m) := add_left_cancel hfib
  have hval : t₁.val = t₂.val := by
    have := congr_arg ZMod.val hcast
    rwa [ZMod.val_natCast, ZMod.val_natCast,
         Nat.mod_eq_of_lt t₁.isLt, Nat.mod_eq_of_lt t₂.isLt] at this
  exact Fin.ext hval
