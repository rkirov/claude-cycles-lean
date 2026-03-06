/-
# Decidable verification for small cases

We verify computationally that the cycle decomposition works for m = 3, 5, and 7.
This serves as a sanity check and also proves the base cases.
-/

import ClaudeCycles.Basic
import Mathlib.Tactic

set_option maxRecDepth 4096

/-! ### Computational verification for m = 3 -/

section M3

/-- The cycle 0 starting point for m = 3: vertex (0, 2, 2) i.e. (0, m−1, 2) -/
def start3_c0 : Vertex 3 := (0, 2, 2)

/-- Verify: cycle 0 for m = 3 returns to start after 27 steps. -/
example : iterStep (stepCycle0 3) start3_c0 27 = start3_c0 := by native_decide

/-- Verify: all 27 vertices in cycle 0 for m = 3 are distinct. -/
example : (List.range 27).map (iterStep (stepCycle0 3) start3_c0) |>.Nodup := by
  native_decide

/-- Verify: cycle 1 for m = 3 returns to start after 27 steps. -/
example : iterStep (stepCycle1 3) (0 : Vertex 3) 27 = (0 : Vertex 3) := by native_decide

/-- Verify: all 27 vertices in cycle 1 for m = 3 are distinct. -/
example : (List.range 27).map (iterStep (stepCycle1 3) (0 : Vertex 3)) |>.Nodup := by
  native_decide

/-- Verify: cycle 2 for m = 3 returns to start after 27 steps. -/
example : iterStep (stepCycle2 3) (0 : Vertex 3) 27 = (0 : Vertex 3) := by native_decide

/-- Verify: all 27 vertices in cycle 2 for m = 3 are distinct. -/
example : (List.range 27).map (iterStep (stepCycle2 3) (0 : Vertex 3)) |>.Nodup := by
  native_decide

/-- Verify: at every vertex for m = 3, the three cycles use different directions. -/
example : ∀ v : Vertex 3,
    cycleDir 3 0 v ≠ cycleDir 3 1 v ∧
    cycleDir 3 0 v ≠ cycleDir 3 2 v ∧
    cycleDir 3 1 v ≠ cycleDir 3 2 v := by decide

end M3

section M5

/-- The cycle 0 starting point for m = 5: vertex (0, 4, 2) -/
def start5_c0 : Vertex 5 := (0, 4, 2)

/-- Verify: cycle 0 for m = 5 returns to start after 125 steps. -/
example : iterStep (stepCycle0 5) start5_c0 125 = start5_c0 := by native_decide

/-- Verify: all 125 vertices in cycle 0 for m = 5 are distinct. -/
example : (List.range 125).map (iterStep (stepCycle0 5) start5_c0) |>.Nodup := by
  native_decide

/-- Verify: cycle 1 for m = 5 returns to start after 125 steps. -/
example : iterStep (stepCycle1 5) (0 : Vertex 5) 125 = (0 : Vertex 5) := by native_decide

/-- Verify: all 125 vertices in cycle 1 for m = 5 are distinct. -/
example : (List.range 125).map (iterStep (stepCycle1 5) (0 : Vertex 5)) |>.Nodup := by
  native_decide

/-- Verify: cycle 2 for m = 5 returns to start after 125 steps. -/
example : iterStep (stepCycle2 5) (0 : Vertex 5) 125 = (0 : Vertex 5) := by native_decide

/-- Verify: all 125 vertices in cycle 2 for m = 5 are distinct. -/
example : (List.range 125).map (iterStep (stepCycle2 5) (0 : Vertex 5)) |>.Nodup := by
  native_decide

/-- Verify: arc decomposition for m = 5. -/
example : ∀ v : Vertex 5,
    cycleDir 5 0 v ≠ cycleDir 5 1 v ∧
    cycleDir 5 0 v ≠ cycleDir 5 2 v ∧
    cycleDir 5 1 v ≠ cycleDir 5 2 v := by native_decide

end M5

section M7

/-- Verify: cycle 0 for m = 7 returns to start after 343 steps. -/
example : iterStep (stepCycle0 7) ((0 : ZMod 7), 6, 2) 343 =
    ((0 : ZMod 7), 6, 2) := by native_decide

/-- Verify: all 343 vertices in cycle 0 for m = 7 are distinct. -/
example : (List.range 343).map (iterStep (stepCycle0 7) ((0 : ZMod 7), 6, 2))
    |>.Nodup := by native_decide

/-- Verify: cycle 1 for m = 7 returns to start after 343 steps. -/
example : iterStep (stepCycle1 7) (0 : Vertex 7) 343 = (0 : Vertex 7) := by native_decide

/-- Verify: all 343 vertices in cycle 1 for m = 7 are distinct. -/
example : (List.range 343).map (iterStep (stepCycle1 7) (0 : Vertex 7))
    |>.Nodup := by native_decide

/-- Verify: cycle 2 for m = 7 returns to start after 343 steps. -/
example : iterStep (stepCycle2 7) (0 : Vertex 7) 343 = (0 : Vertex 7) := by native_decide

/-- Verify: all 343 vertices in cycle 2 for m = 7 are distinct. -/
example : (List.range 343).map (iterStep (stepCycle2 7) (0 : Vertex 7))
    |>.Nodup := by native_decide

/-- Verify: arc decomposition for m = 7. -/
example : ∀ v : Vertex 7,
    cycleDir 7 0 v ≠ cycleDir 7 1 v ∧
    cycleDir 7 0 v ≠ cycleDir 7 2 v ∧
    cycleDir 7 1 v ≠ cycleDir 7 2 v := by native_decide

end M7
