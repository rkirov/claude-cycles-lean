# Claude's Cycles — Lean 4 Formalization

A formal proof in Lean 4 + Mathlib of the main theorem from Don Knuth's
**"Claude's Cycles"** (2026):

> For all odd m ≥ 3, the digraph on m³ vertices (i,j,k) with arcs to
> (i+1,j,k), (i,j+1,k), (i,j,k+1) (all mod m) admits a decomposition
> of all 3m³ arcs into three directed Hamiltonian m³-cycles.

The three cycle step functions were discovered by Claude Opus 4.6 in a session
with Filip Stappers, as described in Knuth's paper.

## Status

| Component | Status |
|-----------|--------|
| Definitions (vertices, step functions, arc directions) | ✅ Complete |
| Arc decomposition (3 cycles use distinct arcs at each vertex) | ✅ Complete |
| Cycle 0 is Hamiltonian | ✅ Complete |
| Cycle 1 is Hamiltonian | 🔲 In progress |
| Cycle 2 is Hamiltonian | 🔲 In progress |
| Computational verification (m = 3, 5, 7) | ✅ Complete |
| **Final theorem** | ⏳ **Stated, 4 sorry remaining** |

## File Structure

```
ClaudeCycles/
  Basic.lean          -- Core definitions: Vertex, step functions, iterStep, fiberIndex
  Segment.lean        -- Single-segment lemmas (m steps between s=0 returns)
  Block.lean          -- Block-level lemmas (m² steps with constant i-coordinate)
  Cycle0.lean         -- Cycle 0 Hamiltonian proof
  Decomposition.lean  -- Arc partition proof (case analysis)
  Decide.lean         -- Computational verification for m = 3, 5, 7
  Main.lean           -- Final combined theorem
```

## The Three Cycles

Let s = (i + j + k) mod m.

**Cycle 0:**
- s = 0: bump i if j = m−1, else bump k
- 0 < s < m−1: bump k if i = m−1, else bump j
- s = m−1: bump j if i > 0, else bump k

**Cycle 1:**
- s = 0: bump j
- 0 < s < m−1: bump i
- s = m−1: bump k if i > 0, else bump j

**Cycle 2:**
- s = 0: bump i if j < m−1, else bump k
- 0 < s < m−1: bump k if i < m−1, else bump j
- s = m−1: bump i

## Building

Requires Lean 4 and Mathlib. Run:

```bash
lake build
```

## References

- Don Knuth, "Claude's Cycles" (2026).
  https://www-cs-faculty.stanford.edu/~knuth/papers/claude-cycles.pdf
