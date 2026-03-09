/-
# Even m ≥ 8 — Core Definitions

Formalization of the closed-form even-m construction from Ho Boon Suan's
`even_closed_form.c`, referenced in Knuth's "Claude's Cycles" (2026).

The rule assigns a permutation of {0,1,2} at each vertex (i,j,k),
determining which coordinate each of the three cycles bumps.
-/

import Mathlib.Data.Fin.Basic
import Mathlib.Tactic

/-! ### Permutation type -/

/-- A permutation of cycle indices {0,1,2}. -/
abbrev Perm3 := Fin 3 → Fin 3

/-- The six permutations of {0,1,2}. -/
def perm012 : Perm3 := ![0, 1, 2]
def perm021 : Perm3 := ![0, 2, 1]
def perm102 : Perm3 := ![1, 0, 2]
def perm120 : Perm3 := ![1, 2, 0]
def perm201 : Perm3 := ![2, 0, 1]
def perm210 : Perm3 := ![2, 1, 0]

/-! ### The s = m-2 layer (complex zone-based rule) -/

/-- The s = m-2 layer rule, matching `d_layer_m2` in even_closed_form.c.
    Precondition: m ≥ 8, m even, i < m, j < m. -/
def dLayerM2 (m i j : ℕ) : Perm3 :=
  let c := m / 2
  let mod0 := decide (m % 4 = 0)
  if i = 0 then
    if j = m - 2 then perm210
    else if j = m - 1 then perm102
    else perm012
  else if i = 1 then
    if j = m - 2 then perm201
    else if j = m - 1 then perm210
    else perm012
  else if i + 3 ≤ c then
    -- far_lo zone: 2 ≤ i ≤ c - 3
    if j + i = m - 1 then perm102
    else if j = m - 1 then perm210
    else perm012
  else if c + 2 ≤ i then
    -- far_hi zone: c + 2 ≤ i ≤ m - 1
    if j + i = m - 1 then perm102
    else if j = m - 2 then perm210
    else perm012
  else if i = c - 2 then
    -- center band row c - 2
    if j ≤ c then perm021
    else if j = c + 1 then perm120
    else if j + 3 ≤ m then perm012
    else if j = m - 2 then if mod0 then perm012 else perm102
    else if mod0 then perm201 else perm021
  else if i = c - 1 then
    -- center band row c - 1
    if j ≤ c - 1 then perm021
    else if j = c then perm120
    else if j + 3 ≤ m then perm021
    else if j = m - 2 then if mod0 then perm021 else perm201
    else if mod0 then perm201 else perm021
  else if i = c then
    -- center band row c
    if j ≤ c - 2 then perm021
    else if j = c - 1 then perm120
    else if j + 3 ≤ m then perm021
    else if j = m - 2 then if mod0 then perm021 else perm201
    else if mod0 then perm201 else perm021
  else
    -- center band row c + 1 (fallthrough: i = c + 1)
    if j + 3 ≤ c then perm012
    else if j + 2 = c then perm102
    else if j + 3 ≤ m then perm021
    else if j = m - 2 then if mod0 then perm120 else perm210
    else perm012

/-! ### Full permutation rule -/

/-- The full permutation rule for even m ≥ 8, matching `d_even_ge8` in even_closed_form.c.
    Returns a permutation d such that cycle c uses coordinate d(c) to advance. -/
def dEven (m i j k : ℕ) : Perm3 :=
  let s := (i + j + k) % m
  let c := m / 2
  if s + 3 ≤ m then
    perm012
  else if s + 1 = m then
    if i = c - 1 ∨ i = c then perm210 else perm120
  else
    dLayerM2 m i j

/-! ### Successor and verification (using ℕ for native_decide) -/

/-- The successor vertex for cycle cIdx ∈ {0,1,2}, using plain ℕ coords. -/
def evenStep (m : ℕ) (cIdx : Fin 3) (i j k : ℕ) : ℕ × ℕ × ℕ :=
  let coord := (dEven m i j k) cIdx
  match coord.val with
  | 0 => ((i + 1) % m, j, k)
  | 1 => (i, (j + 1) % m, k)
  | _ => (i, j, (k + 1) % m)

/-- Encode a vertex as a single ℕ index. -/
def evenEncode (m i j k : ℕ) : ℕ := (i * m + j) * m + k

/-- Check that cycle cIdx for given m is a single Hamiltonian cycle of length m³.
    Iterates from (0,0,0), tracking visited vertices. -/
def evenVerifyCycle (m : ℕ) (cIdx : Fin 3) : Bool :=
  let n := m * m * m
  Id.run do
    let mut vis := Array.replicate n false
    let mut i := 0
    let mut j := 0
    let mut k := 0
    for _ in [:n] do
      let idx := evenEncode m i j k
      if idx ≥ n then return false
      if vis[idx]! then return false
      vis := vis.set! idx true
      let (i', j', k') := evenStep m cIdx i j k
      i := i'; j := j'; k := k'
    return i = 0 ∧ j = 0 ∧ k = 0

/-- Verify the full 3-cycle decomposition for a given m. -/
def evenVerifyDecomp (m : ℕ) : Bool :=
  evenVerifyCycle m 0 ∧ evenVerifyCycle m 1 ∧ evenVerifyCycle m 2
