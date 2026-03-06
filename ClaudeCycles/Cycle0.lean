/-
# Proof that Cycle 0 is Hamiltonian

Assembly of the main theorem from block-level and segment-level lemmas.
Following Knuth's proof from "Claude's Cycles" (2026).
-/

import ClaudeCycles.Basic
import ClaudeCycles.Block
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic

/-! ### Coprimality (used by Block for i=0 case) -/

/-- Since m is odd, 2 is coprime to m. -/
theorem two_coprime_odd (m : ℕ) (hm_odd : m % 2 = 1) :
    Nat.Coprime 2 m :=
  Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hm_odd)

/-- When m is odd, 2 is a unit in ZMod m. -/
theorem two_isUnit_of_odd (m : ℕ) [NeZero m] (hm_odd : m % 2 = 1) :
    IsUnit (2 : ZMod m) :=
  (ZMod.isUnit_iff_coprime 2 m).mpr (two_coprime_odd m hm_odd)

/-! ### Chaining blocks: the orbit visits all m blocks -/

/-- After n blocks of m² steps each, we arrive at blockEntry(n).
    By induction using block_exit. -/
theorem orbit_block_entry {m : ℕ} [NeZero m] (hm : m ≥ 3) (hm_odd : m % 2 = 1)
    (n : ℕ) :
    iterStep (stepCycle0 m) (blockEntry m 0) (n * m ^ 2) = blockEntry m (n : ZMod m) := by
  induction n with
  | zero => simp [iterStep]
  | succ n ih =>
    rw [show (n + 1) * m ^ 2 = n * m ^ 2 + m ^ 2 from by ring]
    rw [← iterStep_append]
    rw [ih, block_exit hm hm_odd]
    congr 1; push_cast; ring

/-! ### Main theorem: Cycle 0 is Hamiltonian -/

/-- **Main Theorem (Cycle 0)**: For all odd m ≥ 3, the step function `stepCycle0`
    generates a Hamiltonian cycle visiting all m³ vertices.

    Proof: We show surjectivity of the orbit map. Since domain Fin(m³) and
    codomain Vertex m both have cardinality m³, surjectivity implies bijectivity.

    For any target vertex (i, j, k):
    1. By orbit_block_entry, position i.val * m² in the orbit equals blockEntry(i)
    2. By block_surjective, some offset t < m² within block i hits (i, j, k)
    3. So position i.val * m² + t in the orbit equals (i, j, k)
    4. Since i.val * m² + t < m * m² = m³, this position is in range -/
theorem cycle0_surjective (m : ℕ) [NeZero m] (hm : m ≥ 3) (hm_odd : m % 2 = 1) :
    Function.Surjective (fun (t : Fin (m ^ 3)) =>
      iterStep (stepCycle0 m) (blockEntry m (0 : ZMod m)) t.val) := by
  intro ⟨i, j, k⟩
  obtain ⟨t_block, ht_block, hv⟩ := block_surjective hm hm_odd i j k
  refine ⟨⟨i.val * m ^ 2 + t_block, ?_⟩, ?_⟩
  · have hi := ZMod.val_lt i
    nlinarith [sq_nonneg m]
  · simp only
    rw [← iterStep_append, orbit_block_entry hm hm_odd i.val]
    rw [ZMod.natCast_zmod_val i]
    exact hv

/-- Corollary: the orbit map is bijective. -/
theorem cycle0_bijective (m : ℕ) [NeZero m] (hm : m ≥ 3) (hm_odd : m % 2 = 1) :
    Function.Bijective (fun (t : Fin (m ^ 3)) =>
      iterStep (stepCycle0 m) (blockEntry m (0 : ZMod m)) t.val) := by
  have hsurj := cycle0_surjective m hm hm_odd
  refine ⟨?_, hsurj⟩
  have : Fintype.card (Fin (m ^ 3)) = Fintype.card (Vertex m) := by
    simp [Fintype.card_fin, Fintype.card_prod, ZMod.card, pow_succ, mul_assoc]
  have e : Fin (m ^ 3) ≃ Vertex m :=
    Fintype.equivOfCardEq this
  exact (Function.Surjective.injective_of_finite e) hsurj
