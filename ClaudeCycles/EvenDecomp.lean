/-
# Even m ≥ 8 — Arc Decomposition

Proof that dEven always returns a bijective permutation, hence the three
cycles use distinct arcs at every vertex.
-/

import ClaudeCycles.EvenBasic
import ClaudeCycles.EvenArith

/-! ### dEven always returns a bijective permutation -/

/-- Helper: bijectivity is preserved through if-then-else. -/
private theorem bij_ite {p : Prop} [Decidable p] {f g : Perm3}
    (hf : Function.Bijective f) (hg : Function.Bijective g) :
    Function.Bijective (if p then f else g) := by
  split <;> assumption

/-- Every branch of dLayerM2 returns a bijective function. -/
theorem dLayerM2_bijective (m i j : ℕ) :
    Function.Bijective (dLayerM2 m i j) := by
  simp only [dLayerM2]
  repeat (any_goals apply bij_ite)
  all_goals first
    | exact perm012_bij | exact perm021_bij | exact perm102_bij
    | exact perm120_bij | exact perm201_bij | exact perm210_bij

/-- dEven always returns a bijective permutation. -/
theorem dEven_bijective (m i j k : ℕ) :
    Function.Bijective (dEven m i j k) := by
  simp only [dEven]
  repeat (any_goals apply bij_ite)
  all_goals first
    | exact perm012_bij | exact perm021_bij | exact perm102_bij
    | exact perm120_bij | exact perm201_bij | exact perm210_bij

/-! ### The three cycles use distinct arcs at every vertex -/

/-- At every vertex, the three cycles bump distinct coordinates.
    This follows immediately from injectivity of the permutation. -/
theorem even_arcs_distinct (m i j k : ℕ) :
    let d := dEven m i j k
    d 0 ≠ d 1 ∧ d 0 ≠ d 2 ∧ d 1 ≠ d 2 := by
  have hinj := (dEven_bijective m i j k).1
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (hinj h) (by decide)
  · exact absurd (hinj h) (by decide)
  · exact absurd (hinj h) (by decide)
