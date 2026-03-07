/-
# Claude's Cycles — Core Definitions

Formalization of the arc decomposition problem from Don Knuth's "Claude's Cycles" (2026).

## The Problem

Consider the digraph with m³ vertices (i,j,k) for 0 ≤ i,j,k < m, with three arcs from
each vertex: to (i⁺,j,k), (i,j⁺,k), and (i,j,k⁺), where i⁺ = (i+1) mod m.
Find a decomposition of all arcs into three directed Hamiltonian m³-cycles, for all odd m > 1.

## Contents

- Vertex type, bump functions (bumpI, bumpJ, bumpK)
- Step functions for all three cycles (stepCycle0, stepCycle1, stepCycle2)
- Arc direction function (cycleDir) and consistency with step functions
- iterStep, fiberIndex, and ZMod helpers
-/

import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic

open Finset

/-! ### Vertex type and basic definitions -/

/-- A vertex in the digraph is a triple (i, j, k) with coordinates in ZMod m. -/
abbrev Vertex (m : ℕ) := ZMod m × ZMod m × ZMod m

/-- The fiber index s = (i + j + k) in ZMod m. -/
def fiberIndex {m : ℕ} (v : Vertex m) : ZMod m :=
  v.1 + v.2.1 + v.2.2

/-- Bump the first coordinate: (i,j,k) ↦ (i+1,j,k). -/
def bumpI {m : ℕ} (v : Vertex m) : Vertex m := (v.1 + 1, v.2.1, v.2.2)

/-- Bump the second coordinate: (i,j,k) ↦ (i,j+1,k). -/
def bumpJ {m : ℕ} (v : Vertex m) : Vertex m := (v.1, v.2.1 + 1, v.2.2)

/-- Bump the third coordinate: (i,j,k) ↦ (i,j,k+1). -/
def bumpK {m : ℕ} (v : Vertex m) : Vertex m := (v.1, v.2.1, v.2.2 + 1)

/-! ### The three cycle step functions

We use `.val` comparisons for the boundary conditions.
In ZMod m (for m > 0), `.val` gives the canonical representative in {0, ..., m-1}.
-/

/-- Step function for cycle c = 0 (Claude's first cycle).
    Let s = (i + j + k) mod m.
    - s = 0: bump i if j = m−1, else bump k
    - 0 < s < m−1: bump k if i = m−1, else bump j
    - s = m−1: bump j if i > 0, else bump k -/
def stepCycle0 (m : ℕ) [NeZero m] (v : Vertex m) : Vertex m :=
  let s := fiberIndex v
  if s.val = 0 then
    if v.2.1.val = m - 1 then bumpI v else bumpK v
  else if s.val = m - 1 then
    if v.1.val > 0 then bumpJ v else bumpK v
  else
    if v.1.val = m - 1 then bumpK v else bumpJ v

/-- Step function for cycle c = 1.
    - s = 0: bump j
    - 0 < s < m−1: bump i
    - s = m−1 and i > 0: bump k
    - s = m−1 and i = 0: bump j -/
def stepCycle1 (m : ℕ) [NeZero m] (v : Vertex m) : Vertex m :=
  let s := fiberIndex v
  if s.val = 0 then bumpJ v
  else if s.val = m - 1 then
    if v.1.val > 0 then bumpK v else bumpJ v
  else bumpI v

/-- Step function for cycle c = 2.
    - s = 0 and j < m−1: bump i
    - s = 0 and j = m−1: bump k
    - 0 < s < m−1 and i < m−1: bump k
    - 0 < s < m−1 and i = m−1: bump j
    - s = m−1: bump i -/
def stepCycle2 (m : ℕ) [NeZero m] (v : Vertex m) : Vertex m :=
  let s := fiberIndex v
  if s.val = 0 then
    if v.2.1.val < m - 1 then bumpI v else bumpK v
  else if s.val = m - 1 then bumpI v
  else
    if v.1.val < m - 1 then bumpK v else bumpJ v

/-! ### Arc types and decomposition -/

/-- The three arc types from a vertex. -/
inductive ArcDir | bI | bJ | bK
  deriving DecidableEq, Repr

/-- Which arc direction does each cycle take from a given vertex? -/
def cycleDir (m : ℕ) [NeZero m] (c : Fin 3) (v : Vertex m) : ArcDir :=
  match c with
  | ⟨0, _⟩ =>
    let s := fiberIndex v
    if s.val = 0 then (if v.2.1.val = m - 1 then .bI else .bK)
    else if s.val = m - 1 then (if v.1.val > 0 then .bJ else .bK)
    else (if v.1.val = m - 1 then .bK else .bJ)
  | ⟨1, _⟩ =>
    let s := fiberIndex v
    if s.val = 0 then .bJ
    else if s.val = m - 1 then (if v.1.val > 0 then .bK else .bJ)
    else .bI
  | ⟨2, _⟩ =>
    let s := fiberIndex v
    if s.val = 0 then (if v.2.1.val < m - 1 then .bI else .bK)
    else if s.val = m - 1 then .bI
    else (if v.1.val < m - 1 then .bK else .bJ)
  | ⟨n + 3, h⟩ => absurd h (by omega)

/-! ### Consistency: step functions match arc directions -/

theorem stepCycle0_cycleDir {m : ℕ} [NeZero m] (v : Vertex m) :
    stepCycle0 m v = match cycleDir m 0 v with
      | .bI => bumpI v | .bJ => bumpJ v | .bK => bumpK v := by
  simp only [stepCycle0, cycleDir]; split_ifs <;> rfl

theorem stepCycle1_cycleDir {m : ℕ} [NeZero m] (v : Vertex m) :
    stepCycle1 m v = match cycleDir m 1 v with
      | .bI => bumpI v | .bJ => bumpJ v | .bK => bumpK v := by
  simp only [stepCycle1, cycleDir]; split_ifs <;> rfl

theorem stepCycle2_cycleDir {m : ℕ} [NeZero m] (v : Vertex m) :
    stepCycle2 m v = match cycleDir m 2 v with
      | .bI => bumpI v | .bJ => bumpJ v | .bK => bumpK v := by
  simp only [stepCycle2, cycleDir]; split_ifs <;> rfl

/-- Iterated application of a step function. -/
def iterStep {α : Type*} (step : α → α) (v : α) : ℕ → α
  | 0 => v
  | n + 1 => step (iterStep step v n)

/-! ### Key property: each bump advances the fiber index by 1 -/

theorem fiberIndex_bumpI {m : ℕ} (v : Vertex m) :
    fiberIndex (bumpI v) = fiberIndex v + 1 := by
  simp [fiberIndex, bumpI]; ring

theorem fiberIndex_bumpJ {m : ℕ} (v : Vertex m) :
    fiberIndex (bumpJ v) = fiberIndex v + 1 := by
  simp [fiberIndex, bumpJ]; ring

theorem fiberIndex_bumpK {m : ℕ} (v : Vertex m) :
    fiberIndex (bumpK v) = fiberIndex v + 1 := by
  simp [fiberIndex, bumpK]; ring

/-! ### iterStep utilities -/

/-- iterStep can be split at a boundary. -/
theorem iterStep_append {α : Type*} (f : α → α) (v : α) (a b : ℕ) :
    iterStep f (iterStep f v a) b = iterStep f v (a + b) := by
  induction b with
  | zero => simp [iterStep]
  | succ b ih =>
    change f (iterStep f (iterStep f v a) b) = f (iterStep f v (a + b))
    rw [ih]

/-- Iterated bumpJ on a vertex. -/
theorem iterStep_bumpJ {m : ℕ} (i j k : ZMod m) (n : ℕ) :
    iterStep bumpJ (i, j, k) n = (i, j + (n : ZMod m), k) := by
  induction n with
  | zero => simp [iterStep]
  | succ n ih => simp only [iterStep, ih, bumpJ]; congr 1; push_cast; ring_nf

/-- Iterated bumpK on a vertex. -/
theorem iterStep_bumpK {m : ℕ} (i j k : ZMod m) (n : ℕ) :
    iterStep bumpK (i, j, k) n = (i, j, k + (n : ZMod m)) := by
  induction n with
  | zero => simp [iterStep]
  | succ n ih => simp only [iterStep, ih, bumpK]; congr 1; push_cast; ring_nf

/-- Every step of cycle 0 advances the fiber index s by 1 (mod m).
    This is the "layered" structure of the digraph. -/
theorem fiberIndex_stepCycle0 {m : ℕ} [NeZero m] (v : Vertex m) :
    fiberIndex (stepCycle0 m v) = fiberIndex v + 1 := by
  simp only [stepCycle0]
  split
  · split <;> simp_all [fiberIndex_bumpI, fiberIndex_bumpK]
  · split
    · split <;> simp_all [fiberIndex_bumpJ, fiberIndex_bumpK]
    · split <;> simp_all [fiberIndex_bumpK, fiberIndex_bumpJ]

/-- Fiber index after t steps of stepCycle0. -/
theorem fiberIndex_iterStep {m : ℕ} [NeZero m] (v : Vertex m) (t : ℕ) :
    fiberIndex (iterStep (stepCycle0 m) v t) = fiberIndex v + (t : ZMod m) := by
  induction t with
  | zero => simp [iterStep]
  | succ t ih =>
    change fiberIndex (stepCycle0 m (iterStep (stepCycle0 m) v t)) = _
    rw [fiberIndex_stepCycle0, ih]; push_cast; ring

/-- Every step of cycle 1 advances the fiber index by 1. -/
theorem fiberIndex_stepCycle1 {m : ℕ} [NeZero m] (v : Vertex m) :
    fiberIndex (stepCycle1 m v) = fiberIndex v + 1 := by
  simp only [stepCycle1]
  split
  · simp [fiberIndex_bumpJ]
  · split
    · split <;> simp_all [fiberIndex_bumpK, fiberIndex_bumpJ]
    · simp [fiberIndex_bumpI]

/-- Every step of cycle 2 advances the fiber index by 1. -/
theorem fiberIndex_stepCycle2 {m : ℕ} [NeZero m] (v : Vertex m) :
    fiberIndex (stepCycle2 m v) = fiberIndex v + 1 := by
  simp only [stepCycle2]
  split
  · split <;> simp_all [fiberIndex_bumpI, fiberIndex_bumpK]
  · split
    · simp [fiberIndex_bumpI]
    · split <;> simp_all [fiberIndex_bumpK, fiberIndex_bumpJ]

/-! ### ZMod helpers -/

theorem zmod_val_zero_eq {m : ℕ} [NeZero m] (a : ZMod m) (h : a.val = 0) :
    a = 0 := by
  rw [← ZMod.natCast_zmod_val a, h]; simp

theorem natCast_m_sub_one {m : ℕ} [NeZero m] (hm : m ≥ 1) :
    ((m - 1 : ℕ) : ZMod m) = -1 := by
  have h : ((m - 1 : ℕ) : ZMod m) + 1 = 0 := by
    have : ((m - 1 + 1 : ℕ) : ZMod m) = 0 := by
      rw [Nat.sub_add_cancel hm]; exact_mod_cast ZMod.natCast_self m
    rwa [Nat.cast_add, Nat.cast_one] at this
  exact eq_neg_of_add_eq_zero_left h

theorem val_neg_one {m : ℕ} [NeZero m] (hm : m ≥ 1) :
    (-1 : ZMod m).val = m - 1 := by
  rw [show (-1 : ZMod m) = ((m - 1 : ℕ) : ZMod m) from (natCast_m_sub_one hm).symm,
      ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
