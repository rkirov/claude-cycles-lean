/-
# Arc Decomposition Theorem

The three cycles partition all arcs: at each vertex, cycles 0, 1, 2
use distinct directions (bumpI, bumpJ, bumpK), forming a permutation of {0,1,2}.

This is the "easy" part of the proof — it follows directly from case analysis
on the fiber index s and the boundary conditions for i and j.
-/

import ClaudeCycles.Basic
import Mathlib.Tactic

/-! ### The direction assignments form a permutation at each vertex -/

/-- Helper: ZMod m values have .val < m -/
private theorem zmod_val_bound {m : ℕ} [NeZero m] (x : ZMod m) : x.val < m :=
  ZMod.val_lt x

/-- At every vertex, the three cycles use three different arc directions.
    This means the arcs are perfectly partitioned among the three cycles.

    The proof proceeds by case analysis on the fiber index s and boundary values
    of i and j. In each of the 12 cases (3 fiber classes × 2-4 boundary combos),
    the three direction functions return {bI, bJ, bK} in some order. -/
theorem arcs_form_permutation {m : ℕ} [NeZero m] (hm : m ≥ 3)
    (v : Vertex m) :
    cycleDir m 0 v ≠ cycleDir m 1 v ∧
    cycleDir m 0 v ≠ cycleDir m 2 v ∧
    cycleDir m 1 v ≠ cycleDir m 2 v := by
  obtain ⟨i, j, k⟩ := v
  simp only [cycleDir, fiberIndex]
  have hi := zmod_val_bound i
  have hj := zmod_val_bound j
  -- Split on s = 0
  constructor
  · -- cycle 0 ≠ cycle 1: always distinct
    split <;> split <;> simp_all (config := { decide := true }) [ArcDir.noConfusion]
    · split <;> simp [ArcDir.noConfusion]
    · split <;> simp [ArcDir.noConfusion]
  constructor
  · -- cycle 0 ≠ cycle 2
    split
    · -- s.val = 0
      split
      · -- j.val = m-1
        split
        · omega -- j.val < m-1 contradicts j.val = m-1
        · simp [ArcDir.noConfusion]
      · -- j.val ≠ m-1
        split
        · simp [ArcDir.noConfusion]
        · omega -- j.val ≥ m-1 contradicts j.val < m
    · split
      · -- s.val = m-1
        split <;> simp [ArcDir.noConfusion]
      · -- 0 < s < m-1
        split
        · -- i.val = m-1
          split
          · omega -- i.val < m-1 contradicts i.val = m-1
          · simp [ArcDir.noConfusion]
        · -- i.val ≠ m-1
          split
          · simp [ArcDir.noConfusion]
          · omega -- i.val ≥ m-1 contradicts i.val < m
  · -- cycle 1 ≠ cycle 2
    split
    · split <;> simp [ArcDir.noConfusion]
    · split
      · split <;> simp [ArcDir.noConfusion]
      · split <;> simp [ArcDir.noConfusion]

/-- **Arc Decomposition**: For all m ≥ 3, at every vertex the three cycles
    take three distinct arc directions, perfectly partitioning all 3m³ arcs. -/
theorem claude_decomposition (m : ℕ) [NeZero m] (hm : m ≥ 3) :
    ∀ v : Vertex m,
      cycleDir m 0 v ≠ cycleDir m 1 v ∧
      cycleDir m 0 v ≠ cycleDir m 2 v ∧
      cycleDir m 1 v ≠ cycleDir m 2 v :=
  fun v => arcs_form_permutation hm v
