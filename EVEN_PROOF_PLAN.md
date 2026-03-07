# Lean Formalization Guide: Even m ≥ 8 Hamiltonian Decomposition

## Overview

This guide is for formalizing in Lean 4 / Mathlib that the construction
`d_even_ge8` from Knuth's `even_closed_form.c` produces a valid 3-cycle
Hamiltonian decomposition of the Cayley digraph on ℤₘ³ for all even m ≥ 8.

The odd-m proof relies on a single algebraic key: gcd(2, m) = 1 → stride
generates ℤₘ. The even-m proof has no such clean algebraic spine. Instead
the argument is **geometric and zone-based**: for m ≥ 8 the zones of the rule
are non-overlapping, and a fixed 4-row center band performs the parity repair
that compensates for gcd(2, m) = 2.

Verified correct for m = 8, 10, 12, 14, 16, 18, 20, 22, 24.

---

## Full Lean Definition

```lean
import Mathlib

/-- The half-point c = m / 2 -/
def halfM (m : ℕ) : ℕ := m / 2

/-- A permutation of cycle indices {0,1,2}, represented as Fin 3 → Fin 3 -/
abbrev Perm3 := Fin 3 → Fin 3

/-- The six permutations of {0,1,2} as explicit functions -/
def perm012 : Perm3 := fun x => x
def perm021 : Perm3 := ![⟨0,by omega⟩, ⟨2,by omega⟩, ⟨1,by omega⟩]
def perm102 : Perm3 := ![⟨1,by omega⟩, ⟨0,by omega⟩, ⟨2,by omega⟩]
def perm120 : Perm3 := ![⟨1,by omega⟩, ⟨2,by omega⟩, ⟨0,by omega⟩]
def perm201 : Perm3 := ![⟨2,by omega⟩, ⟨0,by omega⟩, ⟨1,by omega⟩]
def perm210 : Perm3 := ![⟨2,by omega⟩, ⟨1,by omega⟩, ⟨0,by omega⟩]

/-- The s = m-2 layer. This is the complex zone-based rule.
    Precondition: m ≥ 8, m even, i < m, j < m. -/
def dLayerM2 (m i j : ℕ) : Perm3 :=
  let c := halfM m
  let mod0 := m % 4 == 0
  if i == 0 then
    if j == m - 2 then perm210
    else if j == m - 1 then perm102
    else perm012
  else if i == 1 then
    if j == m - 2 then perm201
    else if j == m - 1 then perm210
    else perm012
  else if i + 3 ≤ c then
    -- far_lo zone: 2 ≤ i ≤ c - 3
    -- written as i + 3 ≤ c to avoid underflow when c < 3
    if j + i == m - 1 then perm102     -- j = m - 1 - i
    else if j == m - 1 then perm210
    else perm012
  else if c + 2 ≤ i then
    -- far_hi zone: c + 2 ≤ i ≤ m - 1
    if j + i == m - 1 then perm102     -- j = m - 1 - i
    else if j == m - 2 then perm210
    else perm012
  else if i == c - 1 then
    -- center band row c - 1
    -- cusp at j = c, left boundary j ≤ c - 1
    if j ≤ c - 1 then perm021
    else if j == c then perm120
    else if j + 3 ≤ m then perm021    -- c + 1 ≤ j ≤ m - 3
    else if j == m - 2 then if mod0 then perm021 else perm201
    else if mod0 then perm201 else perm021   -- j = m - 1
  else if i == c then
    -- center band row c
    -- cusp at j = c - 1, left boundary j ≤ c - 2
    if c ≥ 2 && j ≤ c - 2 then perm021
    else if j == c - 1 then perm120
    else if j + 3 ≤ m then perm021    -- c ≤ j ≤ m - 3
    else if j == m - 2 then if mod0 then perm021 else perm201
    else if mod0 then perm201 else perm021   -- j = m - 1
  else if i == c + 1 then
    -- center band row c + 1
    -- cusp at j = c - 2
    if c ≥ 3 && j + 3 ≤ c then perm012   -- j ≤ c - 3
    else if j + 2 == c then perm102       -- j = c - 2
    else if j + 3 ≤ m then perm021        -- c - 1 ≤ j ≤ m - 3
    else if j == m - 2 then if mod0 then perm120 else perm210
    else perm012                           -- j = m - 1
  else
    -- center band row c - 2
    -- i == c - 2 is the fallthrough:
    -- far_lo ends at i ≤ c-3 (i.e. i+3 ≤ c)
    -- center band starts at c-2; the above arms handle c-1, c, c+1
    -- cusp at j = c + 1, left boundary j ≤ c
    if j ≤ c then perm021
    else if j == c + 1 then perm120
    else if j + 3 ≤ m then perm012        -- c + 2 ≤ j ≤ m - 3
    else if j == m - 2 then if mod0 then perm012 else perm102
    else if mod0 then perm201 else perm021 -- j = m - 1

/-- The full permutation rule for even m ≥ 8.
    Returns a permutation d such that cycle c uses coordinate d(c) to advance. -/
def dEven (m i j k : ℕ) : Perm3 :=
  let s := (i + j + k) % m
  let c := halfM m
  if s + 3 ≤ m then
    perm012                    -- uniform zone: s ≤ m - 3, d = "012" always
  else if s + 1 == m then
    -- s = m - 1
    if i == c - 1 ∨ i == c then perm210 else perm120
  else
    dLayerM2 m i j             -- s = m - 2

/-- The successor vertex for cycle cIdx ∈ {0,1,2} -/
def successor (m cIdx : ℕ) (ijk : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let (i, j, k) := ijk
  let coord := (dEven m i j k) ⟨cIdx % 3, by omega⟩
  match coord.val with
  | 0 => ((i + 1) % m, j, k)
  | 1 => (i, (j + 1) % m, k)
  | _ => (i, j, (k + 1) % m)

/-- Encode a vertex as a single ℕ index in 0 .. m³-1 -/
def encode (m : ℕ) (ijk : ℕ × ℕ × ℕ) : ℕ :=
  let (i, j, k) := ijk
  (i * m + j) * m + k

/-- Verify that cycle cIdx for given m is a single Hamiltonian cycle.
    Iterates successor m³ times from (0,0,0), checking no revisits and
    that the path closes. -/
def verifyHamiltonian (m cIdx : ℕ) : Bool :=
  let n := m * m * m
  let rec go (v : ℕ × ℕ × ℕ) (vis : Array Bool) (steps : ℕ) : Bool :=
    if steps == n then v == (0, 0, 0)
    else
      let idx := encode m v
      if h : idx < vis.size then
        if vis[idx] then false
        else go (successor m cIdx v) (vis.set ⟨idx, h⟩ true) (steps + 1)
      else false
  termination_by n - steps
  go (0, 0, 0) (Array.mkArray n false) 0

/-- Verify the full 3-cycle decomposition for a given m -/
def verifyDecomposition (m : ℕ) : Bool :=
  verifyHamiltonian m 0 && verifyHamiltonian m 1 && verifyHamiltonian m 2
```

---

## Base Case Verification with native_decide

Use `native_decide` to verify small cases. Do NOT use plain `decide` —
the inner loop over m³ vertices requires native compilation to be tractable.

```lean
-- Sanity check: definition matches the C code for all base cases
theorem decomposition_m8  : verifyDecomposition 8  = true := by native_decide
theorem decomposition_m10 : verifyDecomposition 10 = true := by native_decide
theorem decomposition_m12 : verifyDecomposition 12 = true := by native_decide
theorem decomposition_m14 : verifyDecomposition 14 = true := by native_decide
theorem decomposition_m16 : verifyDecomposition 16 = true := by native_decide
```

These serve three purposes:
1. **Correctness check** — confirm the Lean definition matches the C code before
   attempting the parametric proof.
2. **m = 8 special case** — m = 8 has an empty far_lo zone (i + 3 ≤ c is never
   satisfied since c = 4, so i + 3 ≤ 4 only for i = 0, 1 which are handled
   earlier). The parametric proof needs a separate case for m = 8 or a guard in
   the far_lo lemma; `native_decide` covers it directly.
3. **Induction base** — if the parametric proof uses strong induction starting
   from m ≥ 10, cover m = 8 with `native_decide`.

Performance estimates: m = 8 checks 512 vertices × 3 cycles = 1536 steps,
m = 16 checks 4096 × 3 = 12288 steps. Both should complete in under a second.
For m ≥ 20 (8000+ vertices/cycle) `native_decide` may be slow; use the
parametric proof.

Additional targeted `native_decide` uses:

```lean
-- Verify d_even is always a permutation for the two mod-4 representative cases
lemma dEven_bij_m8 : ∀ i j k : Fin 8,
    Function.Bijective (dEven 8 i.val j.val k.val) := by native_decide

lemma dEven_bij_m10 : ∀ i j k : Fin 10,
    Function.Bijective (dEven 10 i.val j.val k.val) := by native_decide

-- Zone non-overlap for m = 8 (the critical small case)
lemma zones_exhaustive_m8 :
    ∀ i : Fin 8, classifyI 8 i.val ≠ .invalid := by native_decide

-- Center band is correct for both mod-4 representatives
lemma center_band_m8 :
    ∀ j : Fin 8, Function.Bijective (dLayerM2 8 (halfM 8 - 2) j) := by native_decide

lemma center_band_m10 :
    ∀ j : Fin 10, Function.Bijective (dLayerM2 10 (halfM 10 - 2) j) := by native_decide
```

---

## Proof Strategy

### Key structural fact: s increments by exactly 1 at every step

This is the central simplification. Since `dEven` always returns a permutation,
exactly one coordinate is bumped, increasing i+j+k by 1 mod m.

```lean
lemma s_increments (m cIdx : ℕ) (hm : 0 < m) (ijk : ℕ × ℕ × ℕ) :
    let (i', j', k') := successor m cIdx ijk
    (i' + j' + k') % m = (ijk.1 + ijk.2.1 + ijk.2.2 + 1) % m := by
  simp [successor, dEven, dLayerM2]
  split_ifs <;> omega

/-- Corollary: after t steps from a vertex with s-value s₀,
    the s-value is (s₀ + t) % m -/
lemma s_after_steps (m cIdx t : ℕ) (hm : 0 < m) (ijk : ℕ × ℕ × ℕ) :
    let v := (successor m cIdx)^[t] ijk
    (v.1 + v.2.1 + v.2.2) % m =
    (ijk.1 + ijk.2.1 + ijk.2.2 + t) % m := by
  induction t with
  | zero => simp
  | succ n ih => simp [Function.iterate_succ', ih, s_increments]; omega
```

**Immediate consequence**: the m vertices in any sweep all have distinct
s-values 0, 1, ..., m-1, hence are automatically distinct:

```lean
lemma sweep_vertices_distinct (m cIdx : ℕ) (hm : m ≥ 2)
    (ijk : ℕ × ℕ × ℕ) (hs : (ijk.1 + ijk.2.1 + ijk.2.2) % m = 0) :
    ∀ t₁ t₂ : Fin m, t₁ ≠ t₂ →
    (successor m cIdx)^[t₁] ijk ≠ (successor m cIdx)^[t₂] ijk := by
  intro ⟨n₁, h₁⟩ ⟨n₂, h₂⟩ hne heq
  apply hne ∘ Fin.val_injective
  have h := congr_arg (fun v => (v.1 + v.2.1 + v.2.2) % m) heq
  simp [s_after_steps, hs] at h
  omega
```

### Step 1: Arc partition

```lean
lemma dEven_is_bijective (m i j k : ℕ) (hm : m ≥ 8) (heven : Even m) :
    Function.Bijective (dEven m i j k) := by
  simp [dEven, dLayerM2]
  -- Case split by zone (s-value, then i-zone, then j conditions)
  -- Each arm returns one of the 6 permutations, all of which are bijective
  split_ifs <;> simp [perm012, perm021, perm102, perm120, perm201, perm210,
                      Function.Bijective, Function.Injective, Function.Surjective] <;>
    decide

theorem arcs_partitioned (m : ℕ) (hm : m ≥ 8) (heven : Even m)
    (ijk : ℕ × ℕ × ℕ) :
    let s₀ := successor m 0 ijk
    let s₁ := successor m 1 ijk
    let s₂ := successor m 2 ijk
    {s₀, s₁, s₂} = {((ijk.1+1)%m, ijk.2.1, ijk.2.2),
                     (ijk.1, (ijk.2.1+1)%m, ijk.2.2),
                     (ijk.1, ijk.2.1, (ijk.2.2+1)%m)} := by
  simp [successor]
  exact Set.eq_of_bijective_perm (dEven_is_bijective m ijk.1 ijk.2.1 ijk.2.2 hm heven)
```

### Step 2: Sweep structure

```lean
/-- Within a sweep from an s=0 vertex, s strictly increases and
    returns to 0 only after exactly m steps -/
lemma sweep_returns_at_m (m cIdx : ℕ) (hm : m ≥ 2)
    (ijk : ℕ × ℕ × ℕ) (hs : (ijk.1 + ijk.2.1 + ijk.2.2) % m = 0) :
    ((successor m cIdx)^[m] ijk).1 + ((successor m cIdx)^[m] ijk).2.1 +
    ((successor m cIdx)^[m] ijk).2.2 ≡ 0 [MOD m] := by
  simp [s_after_steps, hs]

lemma sweep_no_early_return (m cIdx : ℕ) (hm : m ≥ 2)
    (ijk : ℕ × ℕ × ℕ) (hs : (ijk.1 + ijk.2.1 + ijk.2.2) % m = 0) :
    ∀ t : Fin m, t.val > 0 →
    ((successor m cIdx)^[t] ijk).1 + ... % m ≠ 0 := by
  intro ⟨t, ht⟩ hpos
  simp [s_after_steps, hs]
  omega  -- (0 + t) % m = t % m ≠ 0 since 0 < t < m
```

### Step 3: Macro-path injectivity on F₀

The fiber F₀ = {(i,j,k) | (i+j+k) % m = 0} has m² elements.
The macro-successor sends v ∈ F₀ to the start of the next sweep.

```lean
def macroSuccessor (m cIdx : ℕ) : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ :=
  (successor m cIdx)^[m]

/-- Macro-successor maps F₀ to F₀ -/
lemma macroSuccessor_maps_F0 (m cIdx : ℕ) (hm : m ≥ 2)
    (ijk : ℕ × ℕ × ℕ) (hs : (ijk.1 + ijk.2.1 + ijk.2.2) % m = 0) :
    (macroSuccessor m cIdx ijk).1 + ... % m = 0 :=
  sweep_returns_at_m m cIdx hm ijk hs

/-- The key lemma: macro-successor is injective on F₀.
    Proof: successor is injective on all vertices (it's a permutation of ℤₘ³).
    Iterating m times preserves injectivity. Sweeps from different F₀ points
    are disjoint (distinct s-profiles), so different F₀ starts can't converge. -/
lemma macroSuccessor_injective (m cIdx : ℕ) (hm : m ≥ 8) (heven : Even m) :
    Function.Injective (macroSuccessor m cIdx) := by
  intro v₁ v₂ hv₁ hv₂ heq
  -- The sweeps from v₁ and v₂ each visit m distinct vertices
  -- with s-values 0,...,m-1. If v₁ ≠ v₂ then the sweep from v₁
  -- and the sweep from v₂ are disjoint (both start at s=0 but
  -- different F₀ vertices). So the m-th step of each sweep lands
  -- at a different F₀ vertex — contradiction.
  sorry

/-- Since F₀ is finite and macro-successor is injective,
    it is also surjective (bijective) -/
lemma macroSuccessor_surjective (m cIdx : ℕ) (hm : m ≥ 8) (heven : Even m) :
    Function.Surjective (fun v : {v : ℕ × ℕ × ℕ // (v.1+v.2.1+v.2.2)%m=0} =>
      ⟨macroSuccessor m cIdx v.val, macroSuccessor_maps_F0 ...⟩) :=
  Fintype.injective_iff_surjective.mp (macroSuccessor_injective ...)
```

**Note on `macroSuccessor_injective`**: the `sorry` above is where the
non-trivial combinatorial argument lives. The recommended proof strategy:

1. Show `successor m cIdx` is injective on all of ℤₘ³ (it's a functional
   graph with in-degree 1 everywhere, since `dEven_is_bijective` implies
   each vertex has exactly one predecessor).
2. Injectivity of a function implies injectivity of all its iterates.
3. Restrict to F₀: if `(successor)^[m] v₁ = (successor)^[m] v₂` for
   v₁, v₂ ∈ F₀, then the path from v₁ and the path from v₂ meet at
   step m. But the path from v₁ visits s-values 0,...,m-1 at steps 0,...,m-1.
   The path from v₂ visits s=0 only at step 0 (within the sweep). So
   they can only meet at step m, and meeting at the same s=0 vertex forces
   v₁ = v₂ by injectivity of `(successor)^[m]`.

### Step 4: Main theorem

```lean
theorem cycle_hamiltonian (m cIdx : ℕ) (hm : m ≥ 8) (heven : Even m) :
    ∀ v : ℕ × ℕ × ℕ, (∀ c, c < 3 → c = cIdx → True) →
    ∃! t : Fin (m^3),
    (successor m cIdx)^[t] (0,0,0) = v := by
  intro v _
  -- (0,0,0) ∈ F₀
  have h0 : (0+0+0) % m = 0 := by simp
  -- v is in some sweep: find e ∈ F₀ and t_inner < m such that
  -- (successor)^[t_inner] e = v
  obtain ⟨e, he, t_inner, ht_inner, ht_inner_bound⟩ :=
    exists_sweep_containing m cIdx hm v
  -- e is visited by the macro-path starting from (0,0,0)
  obtain ⟨t_outer, ht_outer⟩ :=
    macroSuccessor_surjective m cIdx hm heven ⟨e, he⟩
  -- Global step = t_outer * m + t_inner
  refine ⟨⟨t_outer * m + t_inner, ?_⟩, ?_, ?_⟩
  · -- bound: t_outer < m², t_inner < m
    have : t_outer < m^2 := t_outer.isLt
    nlinarith [ht_inner_bound]
  · -- existence
    simp [Function.iterate_add, ht_outer, ht_inner]
  · -- uniqueness: follows from sweep_vertices_distinct + macro injectivity
    intro ⟨t', ht'_bound⟩ ht'
    sorry

theorem claude_even_decomposition (m : ℕ) (hm : m ≥ 8) (heven : Even m) :
    ∀ cIdx : Fin 3, cycle_hamiltonian m cIdx.val hm heven := by
  intro ⟨c, hc⟩; fin_cases hc <;> exact cycle_hamiltonian m _ hm heven
```

---

## The Mod-4 Split

The `dLayerM2` function branches on `m % 4 = 0`. For the full parametric proof
this becomes a case split at the top level:

```lean
theorem macro_injective_mod4_zero (m : ℕ) (hm : m ≥ 8) (h4 : m % 4 = 0)
    (cIdx : Fin 3) : Function.Injective (macroSuccessor m cIdx) := by
  sorry -- center band exits via bump k when i ∈ {c-1, c}

theorem macro_injective_mod4_two (m : ℕ) (hm : m ≥ 10) (h4 : m % 4 = 2)
    (cIdx : Fin 3) : Function.Injective (macroSuccessor m cIdx) := by
  sorry -- same structure, different j = m-2 / m-1 exits in center band

theorem macroSuccessor_injective (m cIdx : ℕ) (hm : m ≥ 8) (heven : Even m)
    (cIdx : Fin 3) : Function.Injective (macroSuccessor m cIdx) := by
  rcases Nat.dvd_or_not 4 m with h | h
  · exact macro_injective_mod4_zero m hm (by omega) cIdx
  · have hm10 : m ≥ 10 := by omega  -- m=8 covered by native_decide base case
    exact macro_injective_mod4_two m hm10 (by omega) cIdx
```

---

## Suggested Lean File Layout

```lean
-- EvenCycles.lean
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card

namespace EvenCycles

section Definitions
  def halfM; def perm012 .. perm210
  def dLayerM2; def dEven; def successor
  def encode; def verifyHamiltonian; def verifyDecomposition
end Definitions

section BaseVerification
  -- All via native_decide
  theorem decomposition_m8  : verifyDecomposition 8  = true := by native_decide
  theorem decomposition_m10 : verifyDecomposition 10 = true := by native_decide
  theorem decomposition_m12 : verifyDecomposition 12 = true := by native_decide
  theorem decomposition_m14 : verifyDecomposition 14 = true := by native_decide
  theorem decomposition_m16 : verifyDecomposition 16 = true := by native_decide
end BaseVerification

section Arithmetic
  lemma s_increments        -- s goes up by 1 each step
  lemma s_after_steps       -- s at step t is (s₀ + t) % m
  lemma sweep_vertices_distinct  -- m vertices in a sweep are all distinct
  lemma sweep_returns_at_m  -- sweep is exactly m steps
  lemma sweep_no_early_return
end Arithmetic

section ZoneAnalysis
  inductive Zone; def classifyI
  lemma zone_covers_m8      -- via native_decide
  lemma zones_nonoverlap    -- parametric, by omega on the boundary conditions
  lemma dEven_is_bijective  -- case split + decide for each perm
end ZoneAnalysis

section MacroPath
  def macroSuccessor
  lemma macroSuccessor_maps_F0
  lemma successor_injective      -- dEven bijective → in-degree 1 → injective
  lemma macroSuccessor_injective -- mod4 split
  lemma macroSuccessor_surjective
end MacroPath

section MainTheorem
  theorem cycle_hamiltonian
  theorem arcs_partitioned
  theorem claude_even_decomposition
end MainTheorem

end EvenCycles
```

---

## Appendix: Explicit Center Band Tables (s = m-2 layer)

Verified correct for m = 8, 10, 12. In all tables c = m/2.
The "cusp" (the unique j-position returning "120") slides left by 1 as i
increases from c-2 to c+1. This is the structural pattern enabling parity repair.

### m ≡ 0 mod 4

| i    | j ≤ c   | j=c+1  | c+2 ≤ j ≤ m-3 | j=m-2  | j=m-1  |
|------|---------|--------|----------------|--------|--------|
| c-2  | "021"   | "120"  | "012"          | "012"  | "201"  |
| c-1  | j≤c-1:"021", j=c:"120" | — | "021"     | "021"  | "201"  |
| c    | j≤c-2:"021", j=c-1:"120" | — | "021"   | "021"  | "201"  |
| c+1  | j≤c-3:"012", j=c-2:"102" | — | "021"  | "120"  | "012"  |

### m ≡ 2 mod 4

Same cusp structure; only j=m-2 and j=m-1 differ:

| i    | j=m-2  | j=m-1  |
|------|--------|--------|
| c-2  | "102"  | "021"  |
| c-1  | "201"  | "021"  |
| c    | "201"  | "021"  |
| c+1  | "210"  | "012"  |

### Why m = 8 needs special handling

For m = 8, c = 4, so i + 3 ≤ c iff i ≤ 1. The far_lo branch
(`i + 3 ≤ c`) is therefore never reached for i ≥ 2 — it is vacuously covered
by the i = 0 and i = 1 boundary arms. The parametric far_lo lemma should
carry a hypothesis `c ≥ 5` (i.e. `m ≥ 10`) to avoid a vacuous/ill-formed
range. Use the `native_decide` base case for m = 8 to close the gap.
