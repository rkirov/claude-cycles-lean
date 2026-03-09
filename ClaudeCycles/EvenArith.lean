/-
# Even m ≥ 8 — Arithmetic Lemmas

Key structural fact: every step increments s = (i+j+k) mod m by exactly 1.
This is the central simplification shared with the odd-m proof.
-/

import ClaudeCycles.EvenBasic

/-! ### Every permutation bumps exactly one coordinate -/

private theorem perm012_val : ∀ c : Fin 3, (perm012 c).val < 3 := by decide
private theorem perm021_val : ∀ c : Fin 3, (perm021 c).val < 3 := by decide
private theorem perm102_val : ∀ c : Fin 3, (perm102 c).val < 3 := by decide
private theorem perm120_val : ∀ c : Fin 3, (perm120 c).val < 3 := by decide
private theorem perm201_val : ∀ c : Fin 3, (perm201 c).val < 3 := by decide
private theorem perm210_val : ∀ c : Fin 3, (perm210 c).val < 3 := by decide

/-- Each of the six permutations is bijective. -/
theorem perm012_bij : Function.Bijective perm012 := by native_decide
theorem perm021_bij : Function.Bijective perm021 := by native_decide
theorem perm102_bij : Function.Bijective perm102 := by native_decide
theorem perm120_bij : Function.Bijective perm120 := by native_decide
theorem perm201_bij : Function.Bijective perm201 := by native_decide
theorem perm210_bij : Function.Bijective perm210 := by native_decide

/-! ### Bumping any single coordinate increases sum by 1 mod m -/

private theorem bump_i_sum (m i j k : ℕ) :
    ((i + 1) % m + j + k) % m = (i + j + k + 1) % m := by
  conv_lhs => rw [show (i + 1) % m + j + k = (i + 1) % m + (j + k) by omega]
  rw [Nat.mod_add_mod]
  congr 1; omega

private theorem bump_j_sum (m i j k : ℕ) :
    (i + (j + 1) % m + k) % m = (i + j + k + 1) % m := by
  conv_lhs => rw [show i + (j + 1) % m + k = (j + 1) % m + (i + k) by omega]
  rw [Nat.mod_add_mod]
  congr 1; omega

private theorem bump_k_sum (m i j k : ℕ) :
    (i + j + (k + 1) % m) % m = (i + j + k + 1) % m := by
  conv_lhs => rw [show i + j + (k + 1) % m = (k + 1) % m + (i + j) by omega]
  rw [Nat.mod_add_mod]
  congr 1; omega

/-! ### s increments by 1 at each step -/

/-- The sum i+j+k increases by exactly 1 mod m after one step of any cycle.
    This holds because exactly one coordinate is bumped by 1.
    We avoid unfolding dEven/dLayerM2 — the proof only needs the structure
    of evenStep's match on coord.val ∈ {0, 1, 2}. -/
theorem even_s_increments (m : ℕ) (cIdx : Fin 3) (i j k : ℕ) :
    let (i', j', k') := evenStep m cIdx i j k
    (i' + j' + k') % m = (i + j + k + 1) % m := by
  simp only [evenStep]
  split
  · exact bump_i_sum m i j k
  · exact bump_j_sum m i j k
  · exact bump_k_sum m i j k
