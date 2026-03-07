/-
# Proof that Cycle 1 is Hamiltonian

Cycle 1 step function:
- s = 0: bump j
- 0 < s < m−1: bump i
- s = m−1, i > 0: bump k
- s = m−1, i = 0: bump j

Key structure: Within m steps from an s=0 vertex, i advances by −2 (mod m).
Since gcd(2,m) = 1 for odd m, the orbit visits all m³ vertices.
-/

import ClaudeCycles.Basic
import Mathlib.Tactic

/-! ### Fiber index for cycle 1 iterates -/

theorem fiberIndex_iterStep_cycle1 {m : ℕ} [NeZero m] (v : Vertex m) (t : ℕ) :
    fiberIndex (iterStep (stepCycle1 m) v t) = fiberIndex v + (t : ZMod m) := by
  induction t with
  | zero => simp [iterStep]
  | succ t ih =>
    change fiberIndex (stepCycle1 m (iterStep (stepCycle1 m) v t)) = _
    rw [fiberIndex_stepCycle1, ih]; push_cast; ring

/-! ### Single-step characterizations for cycle 1 -/

theorem stepCycle1_s0 {m : ℕ} [NeZero m] (v : Vertex m)
    (hs : (fiberIndex v).val = 0) :
    stepCycle1 m v = bumpJ v := by
  simp only [stepCycle1]; split_ifs; rfl

theorem stepCycle1_mid {m : ℕ} [NeZero m] (v : Vertex m)
    (hs_pos : (fiberIndex v).val > 0) (hs_lt : (fiberIndex v).val < m - 1) :
    stepCycle1 m v = bumpI v := by
  simp only [stepCycle1]; split_ifs <;> (first | rfl | omega)

theorem stepCycle1_sm1_bumpK {m : ℕ} [NeZero m] (hm : m ≥ 2) (v : Vertex m)
    (hs : (fiberIndex v).val = m - 1) (hi : v.1.val > 0) :
    stepCycle1 m v = bumpK v := by
  simp only [stepCycle1]; split_ifs <;> (first | rfl | omega)

theorem stepCycle1_sm1_bumpJ {m : ℕ} [NeZero m] (_hm : m ≥ 2) (v : Vertex m)
    (hs : (fiberIndex v).val = m - 1) (hi : v.1.val = 0) :
    stepCycle1 m v = bumpJ v := by
  simp only [stepCycle1]; split_ifs <;> (first | rfl | omega)

/-! ### Iterated bumpI -/

theorem iterStep_bumpI {m : ℕ} (i j k : ZMod m) (n : ℕ) :
    iterStep bumpI (i, j, k) n = (i + (n : ZMod m), j, k) := by
  induction n with
  | zero => simp [iterStep]
  | succ n ih => simp only [iterStep, ih, bumpI]; congr 1; push_cast; ring

/-! ### Phase analysis for cycle 1 segments -/

theorem cycle1_mid_phase {m : ℕ} [NeZero m] (hm : m ≥ 3)
    (i j k : ZMod m) (hijk : i + j + k = 0)
    (t : ℕ) (ht : t ≤ m - 2) :
    iterStep (stepCycle1 m) (i, j + 1, k) t = (i + (t : ZMod m), j + 1, k) := by
  induction t with
  | zero => simp [iterStep]
  | succ t ih =>
    have iht := ih (by omega)
    simp only [iterStep]; rw [iht]
    have hfib : fiberIndex (i + (t : ZMod m), j + 1, k) = ((t + 1 : ℕ) : ZMod m) := by
      simp only [fiberIndex]; push_cast; linear_combination hijk
    have hfib_pos : (fiberIndex (i + (t : ZMod m), j + 1, k)).val > 0 := by
      rw [hfib, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]; omega
    have hfib_lt : (fiberIndex (i + (t : ZMod m), j + 1, k)).val < m - 1 := by
      rw [hfib, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]; omega
    rw [stepCycle1_mid _ hfib_pos hfib_lt, bumpI]
    congr 1; push_cast; ring

/-! ### Segment lemmas for cycle 1 -/

private theorem fib_val_zero_of_sum {m : ℕ} [NeZero m] (i j k : ZMod m)
    (h : i + j + k = 0) : (fiberIndex (i, j, k)).val = 0 := by
  rw [show fiberIndex (i, j, k) = i + j + k from by simp [fiberIndex], h]
  exact ZMod.val_zero

private theorem fib_val_m_sub_one_after_mid {m : ℕ} [NeZero m] (hm : m ≥ 3)
    (i j k : ZMod m) (hijk : i + j + k = 0) :
    (fiberIndex (i + ((m - 2 : ℕ) : ZMod m), j + 1, k)).val = m - 1 := by
  have : fiberIndex (i + ((m - 2 : ℕ) : ZMod m), j + 1, k) = ((m - 1 : ℕ) : ZMod m) := by
    simp only [fiberIndex]
    rw [show i + ((m - 2 : ℕ) : ZMod m) + (j + 1) + k =
      (i + j + k) + (((m - 2 : ℕ) : ZMod m) + 1) from by ring, hijk, zero_add,
      ← Nat.cast_one, ← Nat.cast_add]; congr 1; omega
  rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

private theorem m_sub_2_eq_neg_2 {m : ℕ} [NeZero m] (hm : m ≥ 3) :
    ((m - 2 : ℕ) : ZMod m) = -2 := by
  rw [Nat.cast_sub (by omega : 2 ≤ m)]; simp

theorem cycle1_segment_bumpK {m : ℕ} [NeZero m] (hm : m ≥ 3)
    (i j k : ZMod m) (hijk : (i + j + k).val = 0)
    (hi : (i + ((m - 2 : ℕ) : ZMod m)).val > 0) :
    iterStep (stepCycle1 m) (i, j, k) m = (i - 2, j + 1, k + 1) := by
  have hijk' : i + j + k = 0 := zmod_val_zero_eq _ hijk
  have hsplit : iterStep (stepCycle1 m) (i, j, k) m =
      iterStep (stepCycle1 m)
        (iterStep (stepCycle1 m)
          (iterStep (stepCycle1 m) (i, j, k) 1) (m - 2)) 1 := by
    rw [iterStep_append, iterStep_append]; congr 1; omega
  rw [hsplit]
  have h1 : iterStep (stepCycle1 m) (i, j, k) 1 = (i, j + 1, k) := by
    simp only [iterStep]
    rw [stepCycle1_s0 _ (fib_val_zero_of_sum i j k hijk'), bumpJ]
  rw [h1, cycle1_mid_phase hm i j k hijk' (m - 2) le_rfl]
  simp only [iterStep]
  rw [stepCycle1_sm1_bumpK (by omega) _ (fib_val_m_sub_one_after_mid hm i j k hijk') hi, bumpK]
  congr 1; rw [m_sub_2_eq_neg_2 hm]; ring

theorem cycle1_segment_bumpJ {m : ℕ} [NeZero m] (hm : m ≥ 3)
    (i j k : ZMod m) (hijk : (i + j + k).val = 0)
    (hi : (i + ((m - 2 : ℕ) : ZMod m)).val = 0) :
    iterStep (stepCycle1 m) (i, j, k) m = (i - 2, j + 2, k) := by
  have hijk' : i + j + k = 0 := zmod_val_zero_eq _ hijk
  have hsplit : iterStep (stepCycle1 m) (i, j, k) m =
      iterStep (stepCycle1 m)
        (iterStep (stepCycle1 m)
          (iterStep (stepCycle1 m) (i, j, k) 1) (m - 2)) 1 := by
    rw [iterStep_append, iterStep_append]; congr 1; omega
  rw [hsplit]
  have h1 : iterStep (stepCycle1 m) (i, j, k) 1 = (i, j + 1, k) := by
    simp only [iterStep]
    rw [stepCycle1_s0 _ (fib_val_zero_of_sum i j k hijk'), bumpJ]
  rw [h1, cycle1_mid_phase hm i j k hijk' (m - 2) le_rfl]
  simp only [iterStep]
  rw [stepCycle1_sm1_bumpJ (by omega) _ (fib_val_m_sub_one_after_mid hm i j k hijk') hi, bumpJ]
  have hm2 := m_sub_2_eq_neg_2 hm
  ext <;> simp [hm2] <;> ring

/-! ### Helper: -2*(t+1) ≠ 0 in ZMod m for 0 ≤ t < m-1 and m odd -/

private theorem no_exception_cond {m : ℕ} [NeZero m] (hm : m ≥ 3) (hm_odd : m % 2 = 1)
    (t : ℕ) (ht : t < m - 1) :
    ((0 : ZMod m) - 2 * (t : ZMod m) + ((m - 2 : ℕ) : ZMod m)).val > 0 := by
  rw [show (0 : ZMod m) - 2 * (t : ZMod m) + ((m - 2 : ℕ) : ZMod m) =
      -2 * ((t : ZMod m) + 1) from by rw [m_sub_2_eq_neg_2 hm]; ring]
  by_contra h; push_neg at h
  have hval := Nat.eq_zero_of_le_zero h
  have hz := zmod_val_zero_eq _ hval
  have h3 : (2 : ZMod m) * ((t : ZMod m) + 1) = 0 := by linear_combination -hz
  have hunit := (ZMod.isUnit_iff_coprime 2 m).mpr
    (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hm_odd))
  have h4 : (t : ZMod m) + 1 = 0 := by
    rw [mul_comm] at h3; exact_mod_cast hunit.mul_left_eq_zero.mp h3
  have h5 : (t : ZMod m) = -1 := by linear_combination h4
  have h6 := congr_arg ZMod.val h5
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), val_neg_one (by omega)] at h6
  omega

/-! ### ZMod divisibility helper -/

private theorem zmod_cast_eq_zero_imp_dvd {m : ℕ} [NeZero m] (n : ℕ) (h : (n : ZMod m) = 0) :
    m ∣ n := by
  have := congr_arg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_zero] at this
  exact Nat.dvd_of_mod_eq_zero this

/-! ### 2q = 0 in ZMod m with m odd implies q = 0 mod m -/

private theorem two_mul_eq_zero_imp {m : ℕ} [NeZero m] (hm_odd : m % 2 = 1)
    (q : ℕ) (hq_lt : q < m) (h2q : (2 : ZMod m) * (q : ZMod m) = 0) :
    q = 0 := by
  have hunit := (ZMod.isUnit_iff_coprime 2 m).mpr
    (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hm_odd))
  have hq0 : (q : ZMod m) = 0 := by
    rw [mul_comm] at h2q; exact_mod_cast hunit.mul_left_eq_zero.mp h2q
  have := congr_arg ZMod.val hq0
  rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at this
  exact this

/-! ### Segment chaining -/

theorem cycle1_segments_no_exception {m : ℕ} [NeZero m] (hm : m ≥ 3)
    (i₀ j₀ k₀ : ZMod m) (hijk : (i₀ + j₀ + k₀).val = 0)
    (r : ℕ) (hr : r ≤ m)
    (hno_exc : ∀ t : ℕ, t < r →
      (i₀ - 2 * (t : ZMod m) + ((m - 2 : ℕ) : ZMod m)).val > 0) :
    iterStep (stepCycle1 m) (i₀, j₀, k₀) (r * m) =
      (i₀ - 2 * (r : ZMod m), j₀ + (r : ZMod m), k₀ + (r : ZMod m)) := by
  induction r with
  | zero => simp [iterStep]
  | succ r ih =>
    have ihr := ih (by omega) (fun t ht => hno_exc t (by omega))
    rw [show (r + 1) * m = r * m + m from by ring, ← iterStep_append, ihr]
    have hs : (i₀ - 2 * (r : ZMod m) + (j₀ + (r : ZMod m)) +
        (k₀ + (r : ZMod m))).val = 0 := by
      have : i₀ - 2 * (r : ZMod m) + (j₀ + (r : ZMod m)) + (k₀ + (r : ZMod m)) =
        i₀ + j₀ + k₀ := by ring
      rw [this]; exact hijk
    rw [cycle1_segment_bumpK hm _ _ _ hs (hno_exc r (by omega))]
    congr 1 <;> push_cast <;> ring_nf

/-! ### Block structure: m² steps -/

theorem cycle1_block {m : ℕ} [NeZero m] (hm : m ≥ 3) (hm_odd : m % 2 = 1)
    (j₀ k₀ : ZMod m) (hjk : (j₀ + k₀).val = 0) :
    iterStep (stepCycle1 m) ((0 : ZMod m), j₀, k₀) (m ^ 2) =
      ((0 : ZMod m), j₀ + 1, k₀ - 1) := by
  have hjk' : j₀ + k₀ = 0 := zmod_val_zero_eq _ hjk
  have hsplit : m ^ 2 = (m - 1) * m + m := by
    cases m with
    | zero => exact absurd hm (by omega)
    | succ n => simp; ring
  rw [hsplit, ← iterStep_append]
  have hs0 : ((0 : ZMod m) + j₀ + k₀).val = 0 := by
    have : (0 : ZMod m) + j₀ + k₀ = j₀ + k₀ := by ring
    rw [this]; exact hjk
  rw [cycle1_segments_no_exception hm _ _ _ hs0 (m - 1) (by omega)
    (fun t ht => no_exception_cond hm hm_odd t ht)]
  have hs : ((0 : ZMod m) - 2 * ((m - 1 : ℕ) : ZMod m) +
      (j₀ + ((m - 1 : ℕ) : ZMod m)) + (k₀ + ((m - 1 : ℕ) : ZMod m))).val = 0 := by
    have : (0 : ZMod m) - 2 * ((m - 1 : ℕ) : ZMod m) +
      (j₀ + ((m - 1 : ℕ) : ZMod m)) + (k₀ + ((m - 1 : ℕ) : ZMod m)) = j₀ + k₀ := by ring
    rw [this, hjk']; exact ZMod.val_zero
  have hi_exc : ((0 : ZMod m) - 2 * ((m - 1 : ℕ) : ZMod m) +
      ((m - 2 : ℕ) : ZMod m)).val = 0 := by
    have : (0 : ZMod m) - 2 * ((m - 1 : ℕ) : ZMod m) + ((m - 2 : ℕ) : ZMod m) = 0 := by
      rw [m_sub_2_eq_neg_2 hm, natCast_m_sub_one (by omega)]; ring
    rw [this]; exact ZMod.val_zero
  rw [cycle1_segment_bumpJ hm _ _ _ hs hi_exc]
  congr 1 <;> rw [natCast_m_sub_one (by omega)] <;> ring_nf

/-! ### Chaining blocks -/

theorem cycle1_orbit_block_entry {m : ℕ} [NeZero m] (hm : m ≥ 3) (hm_odd : m % 2 = 1)
    (n : ℕ) :
    iterStep (stepCycle1 m) (0 : Vertex m) (n * m ^ 2) =
      ((0 : ZMod m), (n : ZMod m), -(n : ZMod m)) := by
  induction n with
  | zero => simp [iterStep]; rfl
  | succ n ih =>
    rw [show (n + 1) * m ^ 2 = n * m ^ 2 + m ^ 2 from by ring, ← iterStep_append, ih]
    have hjk : ((n : ZMod m) + -(n : ZMod m)).val = 0 := by
      have : (n : ZMod m) + -(n : ZMod m) = 0 := by ring
      rw [this]; exact ZMod.val_zero
    rw [cycle1_block hm hm_odd _ _ hjk]
    congr 1; push_cast; ring_nf

theorem cycle1_period {m : ℕ} [NeZero m] (hm : m ≥ 3) (hm_odd : m % 2 = 1) :
    iterStep (stepCycle1 m) (0 : Vertex m) (m ^ 3) = (0 : Vertex m) := by
  rw [show m ^ 3 = m * m ^ 2 from by ring, cycle1_orbit_block_entry hm hm_odd]
  simp

/-! ### No collision within a block -/

/-- Core contradiction: if d*m steps from an s=0 vertex with i=0 gives
    back an s=0 vertex with i=0, then 2d ≡ 0 (mod m), so d ≡ 0. -/
private theorem cycle1_segments_i_ne_zero {m : ℕ} [NeZero m] (hm : m ≥ 3)
    (hm_odd : m % 2 = 1) (j₀ k₀ : ZMod m) (hjk : (j₀ + k₀).val = 0)
    (d : ℕ) (hd_pos : d > 0) (hd_lt : d < m) :
    (iterStep (stepCycle1 m) ((0 : ZMod m), j₀, k₀) (d * m)).1 ≠ 0 := by
  have hs0 : ((0 : ZMod m) + j₀ + k₀).val = 0 := by
    have : (0 : ZMod m) + j₀ + k₀ = j₀ + k₀ := by ring
    rw [this]; exact hjk
  rw [cycle1_segments_no_exception hm _ _ _ hs0 d (by omega)
    (fun t ht => no_exception_cond hm hm_odd t (by omega))]
  simp only
  intro h
  have h2d : (2 : ZMod m) * (d : ZMod m) = 0 := by linear_combination -h
  exact absurd (two_mul_eq_zero_imp hm_odd d hd_lt h2d) (by omega)

private theorem cycle1_block_no_collision {m : ℕ} [NeZero m] (hm : m ≥ 3)
    (hm_odd : m % 2 = 1) (n : ℕ) (t₁ t₂ : ℕ)
    (ht₁ : t₁ < m ^ 2) (ht₂ : t₂ < m ^ 2) (hlt : t₁ < t₂)
    (hv : iterStep (stepCycle1 m) ((0 : ZMod m), (n : ZMod m), -(n : ZMod m)) t₁ =
          iterStep (stepCycle1 m) ((0 : ZMod m), (n : ZMod m), -(n : ZMod m)) t₂) :
    False := by
  -- By determinism: shift to block boundary
  have hperiod : iterStep (stepCycle1 m) ((0 : ZMod m), (n : ZMod m), -(n : ZMod m))
      (m ^ 2 - (t₂ - t₁)) =
    iterStep (stepCycle1 m) ((0 : ZMod m), (n : ZMod m), -(n : ZMod m)) (m ^ 2) := by
    have step : ∀ s, iterStep (stepCycle1 m)
        ((0 : ZMod m), (n : ZMod m), -(n : ZMod m)) (t₁ + s) =
      iterStep (stepCycle1 m)
        ((0 : ZMod m), (n : ZMod m), -(n : ZMod m)) (t₂ + s) := fun s => by
      rw [← iterStep_append, ← iterStep_append, hv]
    have := step (m ^ 2 - t₂)
    rwa [show t₁ + (m ^ 2 - t₂) = m ^ 2 - (t₂ - t₁) from by omega,
         show t₂ + (m ^ 2 - t₂) = m ^ 2 from by omega] at this
  have hjk : ((n : ZMod m) + -(n : ZMod m)).val = 0 := by
    have : (n : ZMod m) + -(n : ZMod m) = 0 := by ring
    rw [this]; exact ZMod.val_zero
  rw [cycle1_block hm hm_odd _ _ hjk] at hperiod
  -- p = m² - (t₂ - t₁), with 0 < p < m²
  set p := m ^ 2 - (t₂ - t₁)
  -- fiberIndex at p must equal fiberIndex at m² (which is 0)
  have hfib_p : (p : ZMod m) = 0 := by
    have hfl : fiberIndex (iterStep (stepCycle1 m)
        ((0 : ZMod m), (n : ZMod m), -(n : ZMod m)) p) = (p : ZMod m) := by
      rw [fiberIndex_iterStep_cycle1]; simp [fiberIndex]
    have hfr : fiberIndex ((0 : ZMod m), (n : ZMod m) + 1, -(n : ZMod m) - 1) = 0 := by
      simp [fiberIndex]
    rw [hperiod, hfr] at hfl; exact hfl.symm
  have hp_dvd : m ∣ p := zmod_cast_eq_zero_imp_dvd p hfib_p
  obtain ⟨q, hqm⟩ := hp_dvd
  rw [mul_comm] at hqm
  have hq_pos : q > 0 := by
    rcases Nat.eq_zero_or_pos q with h | h
    · simp [h] at hqm; omega
    · exact h
  have hq_lt : q < m := by
    by_contra hge; push_neg at hge
    have : q * m ≥ m * m := Nat.mul_le_mul_right m hge
    rw [← sq] at this; omega
  -- At q*m, the i-coordinate is -2q ≠ 0 (since 0 < q < m, m odd)
  -- But from hperiod, the vertex at q*m equals (0, n+1, -(n+1)), so i = 0.
  -- This contradicts -2q ≠ 0.
  have hi_ne := cycle1_segments_i_ne_zero hm hm_odd _ _ hjk q hq_pos hq_lt
  rw [hqm] at hperiod
  rw [hperiod] at hi_ne
  simp at hi_ne

/-! ### Global no-collision -/

private theorem cycle1_no_collision {m : ℕ} [NeZero m] (hm : m ≥ 3) (hm_odd : m % 2 = 1)
    (a b : ℕ) (_ha : a < m ^ 3) (hb : b < m ^ 3) (hlt : a < b)
    (hv : iterStep (stepCycle1 m) (0 : Vertex m) a =
          iterStep (stepCycle1 m) (0 : Vertex m) b) : False := by
  -- Decompose into blocks: a = ba*m² + ra, b = bb*m² + rb
  have hm2_pos : (0 : ℕ) < m ^ 2 := by positivity
  set ba := a / (m ^ 2)
  set ra := a % (m ^ 2)
  set bb := b / (m ^ 2)
  set rb := b % (m ^ 2)
  have ha_eq : a = ba * m ^ 2 + ra := by
    rw [mul_comm]; exact (Nat.div_add_mod a (m ^ 2)).symm
  have hb_eq : b = bb * m ^ 2 + rb := by
    rw [mul_comm]; exact (Nat.div_add_mod b (m ^ 2)).symm
  have hra_lt : ra < m ^ 2 := Nat.mod_lt _ hm2_pos
  have hrb_lt : rb < m ^ 2 := Nat.mod_lt _ hm2_pos
  have hba_lt : ba < m := by
    by_contra hge; push_neg at hge
    have h1 := Nat.mul_le_mul_right (m ^ 2) hge
    have : m * m ^ 2 = m ^ 3 := by ring
    linarith
  have hbb_lt : bb < m := by
    by_contra hge; push_neg at hge
    have h1 := Nat.mul_le_mul_right (m ^ 2) hge
    have : m * m ^ 2 = m ^ 3 := by ring
    linarith
  -- Rewrite using block decomposition
  rw [ha_eq, ← iterStep_append, cycle1_orbit_block_entry hm hm_odd] at hv
  rw [hb_eq, ← iterStep_append, cycle1_orbit_block_entry hm hm_odd] at hv
  -- Same block?
  by_cases hblock : ba = bb
  · rw [hblock] at hv
    have hra_ne : ra ≠ rb := by intro h; rw [ha_eq, hb_eq, hblock, h] at hlt; omega
    rcases Nat.lt_or_gt_of_ne hra_ne with hr | hr
    · exact cycle1_block_no_collision hm hm_odd bb ra rb hra_lt hrb_lt hr hv
    · exact cycle1_block_no_collision hm hm_odd bb rb ra hrb_lt hra_lt hr hv.symm
  · -- Different blocks: use determinism to shift to block boundary
    have step : ∀ s, iterStep (stepCycle1 m)
        ((0 : ZMod m), (ba : ZMod m), -(ba : ZMod m)) (ra + s) =
      iterStep (stepCycle1 m)
        ((0 : ZMod m), (bb : ZMod m), -(bb : ZMod m)) (rb + s) := fun s => by
      rw [← iterStep_append, ← iterStep_append, hv]
    -- Shift to bb's block boundary: s = m² - rb
    have hshift : iterStep (stepCycle1 m)
        ((0 : ZMod m), (ba : ZMod m), -(ba : ZMod m)) (ra + (m ^ 2 - rb)) =
      ((0 : ZMod m), (bb : ZMod m) + 1, -(bb : ZMod m) - 1) := by
      have h := step (m ^ 2 - rb)
      rw [show rb + (m ^ 2 - rb) = m ^ 2 from by omega] at h
      have hjk_bb : ((bb : ZMod m) + -(bb : ZMod m)).val = 0 := by
        have : (bb : ZMod m) + -(bb : ZMod m) = 0 := by ring
        rw [this]; exact ZMod.val_zero
      rwa [cycle1_block hm hm_odd _ _ hjk_bb] at h
    -- The offset ra + (m² - rb) from block ba gives a vertex with i = 0.
    -- fiberIndex at offset = offset mod m. For i = 0 from our formulas,
    -- we need the offset to be a multiple of m.
    -- Also, the vertex has i = 0, which can only happen at segment boundaries.
    -- Let's use fiberIndex to show m | offset.
    set ofs := ra + (m ^ 2 - rb)
    have hfib_ofs : (ofs : ZMod m) = 0 := by
      have hfl : fiberIndex (iterStep (stepCycle1 m)
          ((0 : ZMod m), (ba : ZMod m), -(ba : ZMod m)) ofs) = (ofs : ZMod m) := by
        rw [fiberIndex_iterStep_cycle1]; simp [fiberIndex]
      have hfr : fiberIndex
          ((0 : ZMod m), (bb : ZMod m) + 1, -(bb : ZMod m) - 1) = 0 := by
        simp [fiberIndex]
      rw [hshift, hfr] at hfl; exact hfl.symm
    have hofs_dvd : m ∣ ofs := zmod_cast_eq_zero_imp_dvd ofs hfib_ofs
    obtain ⟨d, hd_eq⟩ := hofs_dvd
    rw [mul_comm] at hd_eq
    have hofs_pos : ofs > 0 := Nat.add_pos_right ra (Nat.sub_pos_of_lt hrb_lt)
    -- ofs < 2*m², so d < 2m
    -- Split: ofs < m² (within block ba) or ofs ≥ m² (crosses into block ba+1)
    by_cases hofs_lt : ofs < m ^ 2
    · -- Within block ba
      have hd_pos : d > 0 := by
        rcases Nat.eq_zero_or_pos d with h | h
        · simp [h] at hd_eq; omega
        · exact h
      have hd_lt : d < m := by
        by_contra hge; push_neg at hge
        have := Nat.mul_le_mul_right m hge; rw [← sq] at this; omega
      -- i-coordinate at d*m from block ba is -2d ≠ 0
      have hjk_ba : ((ba : ZMod m) + -(ba : ZMod m)).val = 0 := by
        have : (ba : ZMod m) + -(ba : ZMod m) = 0 := by ring
        rw [this]; exact ZMod.val_zero
      have hi_ne := cycle1_segments_i_ne_zero hm hm_odd _ _ hjk_ba d hd_pos hd_lt
      -- But from hshift, vertex at ofs = d*m has i = 0
      rw [hd_eq] at hshift
      rw [hshift] at hi_ne
      simp at hi_ne
    · -- Crosses into block ba+1: ofs = m² + (ofs - m²)
      push_neg at hofs_lt
      have hofs_lt2 : ofs < 2 * m ^ 2 := by
        have : ofs = ra + (m ^ 2 - rb) := rfl
        linarith [Nat.sub_le (m ^ 2) rb]
      rw [show ofs = m ^ 2 + (ofs - m ^ 2) from by omega, ← iterStep_append] at hshift
      have hjk_ba : ((ba : ZMod m) + -(ba : ZMod m)).val = 0 := by
        have : (ba : ZMod m) + -(ba : ZMod m) = 0 := by ring
        rw [this]; exact ZMod.val_zero
      rw [cycle1_block hm hm_odd _ _ hjk_ba] at hshift
      -- Now at block ba+1 with offset2 = ofs - m²
      set ofs2 := ofs - m ^ 2
      have hofs2_lt : ofs2 < m ^ 2 := by omega
      by_cases hofs2_zero : ofs2 = 0
      · -- block_entry(ba+1) = block_entry(bb+1) → ba = bb
        rw [hofs2_zero, iterStep] at hshift
        have hj : (ba : ZMod m) + 1 = (bb : ZMod m) + 1 :=
          congr_arg (fun v => v.2.1) hshift
        have : (ba : ZMod m) = (bb : ZMod m) := add_right_cancel hj
        have := congr_arg ZMod.val this
        rw [ZMod.val_natCast, ZMod.val_natCast,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
        exact hblock this
      · -- ofs2 > 0: same i-coordinate argument
        have hofs2_pos : ofs2 > 0 := Nat.pos_of_ne_zero hofs2_zero
        -- m | ofs2 (since m | ofs and m | m²)
        have hofs2_dvd : m ∣ ofs2 := by
          exact Nat.dvd_sub ⟨d, by rw [hd_eq]; ring⟩ (dvd_pow_self m (by omega))
        obtain ⟨d2, hd2_eq⟩ := hofs2_dvd
        rw [mul_comm] at hd2_eq
        have hd2_pos : d2 > 0 := by
          rcases Nat.eq_zero_or_pos d2 with h | h
          · simp [h] at hd2_eq; omega
          · exact h
        have hd2_lt : d2 < m := by
          by_contra hge; push_neg at hge
          have := Nat.mul_le_mul_right m hge; rw [← sq] at this; omega
        have hjk_ba1 : (((ba : ZMod m) + 1) + (-(ba : ZMod m) - 1)).val = 0 := by
          have : ((ba : ZMod m) + 1) + (-(ba : ZMod m) - 1) = 0 := by ring
          rw [this]; exact ZMod.val_zero
        have hi_ne := cycle1_segments_i_ne_zero hm hm_odd _ _ hjk_ba1 d2 hd2_pos hd2_lt
        rw [hd2_eq] at hshift
        rw [hshift] at hi_ne
        simp at hi_ne

/-! ### Cycle 1 surjectivity and bijectivity -/

theorem cycle1_surjective (m : ℕ) [NeZero m] (hm : m ≥ 3) (hm_odd : m % 2 = 1) :
    Function.Surjective (fun (t : Fin (m ^ 3)) =>
      iterStep (stepCycle1 m) (0 : Vertex m) t.val) := by
  have hinj : Function.Injective (fun (t : Fin (m ^ 3)) =>
      iterStep (stepCycle1 m) (0 : Vertex m) t.val) := by
    intro ⟨a, ha⟩ ⟨b, hb⟩ heq
    simp only at heq
    by_contra hne
    have hab : a ≠ b := fun h => hne (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hab with hlt | hlt
    · exact cycle1_no_collision hm hm_odd a b ha hb hlt heq
    · exact cycle1_no_collision hm hm_odd b a hb ha hlt heq.symm
  exact hinj.surjective_of_finite (Fintype.equivOfCardEq (by
    simp [Fintype.card_fin, Fintype.card_prod, ZMod.card, pow_succ, mul_assoc]))

theorem cycle1_bijective (m : ℕ) [NeZero m] (hm : m ≥ 3) (hm_odd : m % 2 = 1) :
    Function.Bijective (fun (t : Fin (m ^ 3)) =>
      iterStep (stepCycle1 m) (0 : Vertex m) t.val) := by
  have hsurj := cycle1_surjective m hm hm_odd
  exact ⟨hsurj.injective_of_finite (Fintype.equivOfCardEq (by
    simp [Fintype.card_fin, Fintype.card_prod, ZMod.card, pow_succ, mul_assoc])), hsurj⟩
