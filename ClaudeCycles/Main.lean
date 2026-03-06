/-
# Main Theorem: Claude's Cycles

For all odd m ≥ 3, the digraph on m³ vertices (i,j,k) ∈ (ZMod m)³ with arcs
to (i+1,j,k), (i,j+1,k), (i,j,k+1) admits a decomposition of all 3m³ arcs
into three directed Hamiltonian m³-cycles.

This is the main result from Don Knuth's "Claude's Cycles" (2026).
-/

import ClaudeCycles.Cycle0
import ClaudeCycles.Decomposition

/-! ### Cycle 1 is Hamiltonian -/

/-- Cycle 1 is surjective (visits all m³ vertices). -/
theorem cycle1_surjective (m : ℕ) [NeZero m] (hm : m ≥ 3) (hm_odd : m % 2 = 1) :
    Function.Surjective (fun (t : Fin (m ^ 3)) =>
      iterStep (stepCycle1 m) (0 : Vertex m) t.val) := by
  sorry

/-- Cycle 1 is bijective. -/
theorem cycle1_bijective (m : ℕ) [NeZero m] (hm : m ≥ 3) (hm_odd : m % 2 = 1) :
    Function.Bijective (fun (t : Fin (m ^ 3)) =>
      iterStep (stepCycle1 m) (0 : Vertex m) t.val) := by
  sorry

/-! ### Cycle 2 is Hamiltonian -/

/-- Cycle 2 is surjective (visits all m³ vertices). -/
theorem cycle2_surjective (m : ℕ) [NeZero m] (hm : m ≥ 3) (hm_odd : m % 2 = 1) :
    Function.Surjective (fun (t : Fin (m ^ 3)) =>
      iterStep (stepCycle2 m) (0 : Vertex m) t.val) := by
  sorry

/-- Cycle 2 is bijective. -/
theorem cycle2_bijective (m : ℕ) [NeZero m] (hm : m ≥ 3) (hm_odd : m % 2 = 1) :
    Function.Bijective (fun (t : Fin (m ^ 3)) =>
      iterStep (stepCycle2 m) (0 : Vertex m) t.val) := by
  sorry

/-! ### Main Theorem -/

/-- **Main Theorem (Claude's Cycles)**: For all odd m ≥ 3, the digraph on m³ vertices
    admits a decomposition of all 3m³ arcs into three directed Hamiltonian cycles.

    The three cycles are defined by `stepCycle0`, `stepCycle1`, `stepCycle2` in Basic.lean,
    following Claude Opus 4.6's construction as described in Knuth (2026).

    The proof has two parts:
    1. Each cycle visits all m³ vertices (bijectivity of the orbit map).
    2. At each vertex, the three cycles use distinct arc directions (arc partition).
-/
theorem claude_cycles (m : ℕ) [NeZero m] (hm : m ≥ 3) (hm_odd : m % 2 = 1) :
    Function.Bijective (fun (t : Fin (m ^ 3)) =>
      iterStep (stepCycle0 m) (blockEntry m 0) t.val) ∧
    Function.Bijective (fun (t : Fin (m ^ 3)) =>
      iterStep (stepCycle1 m) (0 : Vertex m) t.val) ∧
    Function.Bijective (fun (t : Fin (m ^ 3)) =>
      iterStep (stepCycle2 m) (0 : Vertex m) t.val) ∧
    (∀ v : Vertex m,
      cycleDir m 0 v ≠ cycleDir m 1 v ∧
      cycleDir m 0 v ≠ cycleDir m 2 v ∧
      cycleDir m 1 v ≠ cycleDir m 2 v) :=
  ⟨cycle0_bijective m hm hm_odd,
   cycle1_bijective m hm hm_odd,
   cycle2_bijective m hm hm_odd,
   claude_decomposition m hm⟩
