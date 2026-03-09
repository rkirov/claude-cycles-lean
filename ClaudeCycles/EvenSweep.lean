/-
# Even m ≥ 8 — Sweep Structure

The s-value (i+j+k) % m increments by 1 at each step, so m consecutive
steps form a "sweep" visiting all s-values 0, ..., m-1. Vertices within
a single sweep are automatically distinct.
-/

import ClaudeCycles.EvenBasic
import ClaudeCycles.EvenArith

/-! ### Successor as a function on triples -/

/-- The successor function on triples for cycle cIdx. -/
def evenSucc (m : ℕ) (cIdx : Fin 3) (v : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  evenStep m cIdx v.1 v.2.1 v.2.2

/-- Sum of coordinates of a vertex. -/
def vsum (v : ℕ × ℕ × ℕ) : ℕ := v.1 + v.2.1 + v.2.2

/-! ### s increments by 1 at each step (triple version) -/

theorem evenSucc_s (m : ℕ) (cIdx : Fin 3) (v : ℕ × ℕ × ℕ) :
    vsum (evenSucc m cIdx v) % m = (vsum v + 1) % m := by
  simp only [evenSucc, vsum]
  exact even_s_increments m cIdx v.1 v.2.1 v.2.2

/-! ### s-value after t iterations -/

theorem even_s_after_iter (m : ℕ) (cIdx : Fin 3) (v : ℕ × ℕ × ℕ) (t : ℕ) :
    vsum ((evenSucc m cIdx)^[t] v) % m = (vsum v + t) % m := by
  induction t with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ', Function.comp_apply, evenSucc_s]
    rw [← Nat.mod_add_mod _ m 1, ih, Nat.mod_add_mod]; congr 1

/-! ### Vertices within a sweep have distinct s-values -/

/-- Two vertices in the same sweep at different step counts have different
    s-values, hence are different vertices. -/
theorem even_sweep_distinct (m : ℕ) (cIdx : Fin 3)
    (v : ℕ × ℕ × ℕ) (t₁ t₂ : ℕ) (ht₁ : t₁ < m) (ht₂ : t₂ < m)
    (hne : t₁ ≠ t₂) :
    (evenSucc m cIdx)^[t₁] v ≠ (evenSucc m cIdx)^[t₂] v := by
  intro heq
  apply hne
  have h₁ := even_s_after_iter m cIdx v t₁
  have h₂ := even_s_after_iter m cIdx v t₂
  have hv : vsum ((evenSucc m cIdx)^[t₁] v) = vsum ((evenSucc m cIdx)^[t₂] v) :=
    congrArg vsum heq
  have hmod : (vsum v + t₁) % m = (vsum v + t₂) % m := by rw [← h₁, ← h₂, hv]
  have hme : t₁ ≡ t₂ [MOD m] := Nat.ModEq.add_left_cancel' (vsum v) hmod
  rw [Nat.ModEq] at hme
  rwa [Nat.mod_eq_of_lt ht₁, Nat.mod_eq_of_lt ht₂] at hme

/-! ### Macro-successor: m steps, returning to s = s₀ -/

/-- The macro-successor: apply m steps (one full sweep). -/
def evenMacro (m : ℕ) (cIdx : Fin 3) : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ :=
  (evenSucc m cIdx)^[m]

/-- After one full sweep, the s-value returns to its original value. -/
theorem evenMacro_s (m : ℕ) (cIdx : Fin 3) (v : ℕ × ℕ × ℕ) :
    vsum (evenMacro m cIdx v) % m = vsum v % m := by
  simp only [evenMacro, even_s_after_iter]
  rw [Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod]
