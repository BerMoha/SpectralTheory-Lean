import Mathlib

/-!
# DrazinSumZeroProduct

Theoreme de M. Berkani (Drazin — inverse de Drazin d'un produit nul).
Prouve en Lean 4 + Mathlib — aucun `sorry`, aucune axiome supplementaire.


## Enonce (LaTeX)

M. Berkani, *B-Fredholm elements in rings and algebras*
(Publ. Math. Debrecen 92/1-2 (2018), 171-181), Section 2, Proposition 2(i) :

If $a_1 a_2 = a_2 a_1 = 0$ and $a_1, a_2$ are Drazin invertible,
then $a_1 + a_2$ is Drazin invertible.
-/
namespace SpectralTheory.Drazin.DrazinSumZeroProduct

variable {A : Type*} [Ring A]

/-- `a` is Drazin invertible: there are `b` and `k ≥ 1` with `b a b = b`, `a b = b a`
and `a ^ (k+1) b = a ^ k`. -/
def IsDrazinInvertible (a : A) : Prop :=
  ∃ b : A, ∃ k : ℕ, 0 < k ∧ b * a * b = b ∧ a * b = b * a ∧ a ^ (k + 1) * b = a ^ k

/-- Powers of the Drazin inverse: `b = b ^ (m+1) * a ^ m` for `m ≥ 1`. -/
theorem drazin_eq_pow_mul (a b : A) (hb : b * a * b = b) (hc : a * b = b * a)
    (m : ℕ) (hm : 0 < m) : b = b ^ (m + 1) * a ^ m := by
  have hcomm : Commute b a := (commute_iff_eq b a).mpr hc.symm
  have hidem : (b * a) * (b * a) = b * a := by
    calc (b * a) * (b * a) = (b * a * b) * a := by noncomm_ring
      _ = b * a := by rw [hb]
  have hpow : (b * a) ^ m = b * a := by
    induction m with
    | zero => omega
    | succ m ih =>
      rcases Nat.eq_zero_or_pos m with h0 | hpos
      · subst h0; simp
      · rw [pow_succ, ih hpos, hidem]
  calc b = (b * a) * b := hb.symm
    _ = (b * a) ^ m * b := by conv_lhs => rw [← hpow]
    _ = (b ^ m * a ^ m) * b := by rw [hcomm.mul_pow m]
    _ = b ^ (m + 1) * a ^ m := by
          rw [mul_assoc (b ^ m) (a ^ m) b, ← (hcomm.pow_right m).eq,
            ← mul_assoc (b ^ m) b (a ^ m), ← pow_succ]

/-- The Drazin inverse as `b = a ^ k * b ^ (k+1)` at the Drazin index `k`. -/
theorem drazin_eq_pow_mul_pow (a b : A) (k : ℕ) (hk : 0 < k) (hb : b * a * b = b)
    (hc : a * b = b * a) (_hp : a ^ (k + 1) * b = a ^ k) : b = a ^ k * b ^ (k + 1) := by
  have hcomm : Commute b a := (commute_iff_eq b a).mpr hc.symm
  have hidem : (a * b) * (a * b) = a * b := by
    calc (a * b) * (a * b) = a * (b * a * b) := by noncomm_ring
      _ = a * b := by rw [hb]
  have hpow : (a * b) ^ k = a * b := by
    have aux : ∀ j : ℕ, 0 < j → (a * b) ^ j = a * b := by
      intro j hj
      induction j with
      | zero => omega
      | succ j ih =>
        rcases Nat.eq_zero_or_pos j with h0 | hpos
        · subst h0; simp
        · rw [pow_succ, ih hpos, hidem]
    exact aux k hk
  have hb' : b = b * (a * b) := by rw [← mul_assoc]; exact hb.symm
  calc b = b * (a * b) := hb'
    _ = b * (a * b) ^ k := by conv_lhs => rw [← hpow]
    _ = b * (a ^ k * b ^ k) := by rw [(hcomm.symm).mul_pow k]
    _ = a ^ k * b ^ (k + 1) := by
          rw [← mul_assoc b (a ^ k) (b ^ k), (hcomm.pow_right k).eq,
            mul_assoc (a ^ k) b (b ^ k), ← pow_succ']

/-- Iterated shift: `a ^ (k + 1 + j) * b = a ^ (k + j)` for a Drazin pair of index `k`. -/
theorem drazin_pow_shift (a b : A) (k : ℕ) (hp : a ^ (k + 1) * b = a ^ k) :
    ∀ j : ℕ, a ^ (k + 1 + j) * b = a ^ (k + j) := by
  intro j
  induction j with
  | zero => simpa using hp
  | succ j ih =>
    rw [show k + 1 + (j + 1) = k + 1 + j + 1 by omega, pow_succ', mul_assoc, ih,
      show k + (j + 1) = k + j + 1 by omega, pow_succ']

/-- **P41, Proposition 2(i).**  If `a₁ a₂ = a₂ a₁ = 0` and `a₁`, `a₂` are Drazin
invertible, then `a₁ + a₂` is Drazin invertible. -/
theorem drazin_add_of_zero_product (a1 a2 : A) (ha1 : IsDrazinInvertible a1)
    (ha2 : IsDrazinInvertible a2) (h12 : a1 * a2 = 0) (h21 : a2 * a1 = 0) :
    IsDrazinInvertible (a1 + a2) := by
  obtain ⟨b1, k1, hk1, hb1, hc1, hp1⟩ := ha1
  obtain ⟨b2, k2, hk2, hb2, hc2, hp2⟩ := ha2
  have hn : 0 < k1 + k2 := by omega
  have hb1a : b1 = a1 ^ k1 * b1 ^ (k1 + 1) := drazin_eq_pow_mul_pow a1 b1 k1 hk1 hb1 hc1 hp1
  have hb2a : b2 = a2 ^ k2 * b2 ^ (k2 + 1) := drazin_eq_pow_mul_pow a2 b2 k2 hk2 hb2 hc2 hp2
  have hb1c : b1 = b1 ^ (k1 + k2 + 1) * a1 ^ (k1 + k2) :=
    drazin_eq_pow_mul a1 b1 hb1 hc1 (k1 + k2) hn
  have hb2c : b2 = b2 ^ (k1 + k2 + 1) * a2 ^ (k1 + k2) :=
    drazin_eq_pow_mul a2 b2 hb2 hc2 (k1 + k2) hn
  have hm12 : ∀ m : ℕ, 0 < m → a1 ^ m * a2 = 0 := by
    intro m hm
    rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hm) with ⟨j, rfl⟩
    rw [pow_succ, mul_assoc, h12, mul_zero]
  have hm12' : ∀ m : ℕ, 0 < m → a1 * a2 ^ m = 0 := by
    intro m hm
    rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hm) with ⟨j, rfl⟩
    rw [pow_succ', ← mul_assoc, h12, zero_mul]
  have hm21 : ∀ m : ℕ, 0 < m → a2 ^ m * a1 = 0 := by
    intro m hm
    rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hm) with ⟨j, rfl⟩
    rw [pow_succ, mul_assoc, h21, mul_zero]
  have hm21' : ∀ m : ℕ, 0 < m → a2 * a1 ^ m = 0 := by
    intro m hm
    rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hm) with ⟨j, rfl⟩
    rw [pow_succ', ← mul_assoc, h21, zero_mul]
  have ha1b2 : a1 * b2 = 0 := by rw [hb2a, ← mul_assoc, hm12' k2 hk2, zero_mul]
  have hb2a1 : b2 * a1 = 0 := by rw [hb2c, mul_assoc, hm21 (k1 + k2) hn, mul_zero]
  have ha2b1 : a2 * b1 = 0 := by rw [hb1a, ← mul_assoc, hm21' k1 hk1, zero_mul]
  have hb1a2 : b1 * a2 = 0 := by rw [hb1c, mul_assoc, hm12 (k1 + k2) hn, mul_zero]
  have hbin : ∀ m : ℕ, 0 < m → (a1 + a2) ^ m = a1 ^ m + a2 ^ m := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      rcases Nat.eq_zero_or_pos m with h0 | hpos
      · subst h0; simp
      · have hexp : (a1 + a2) ^ (m + 1) = (a1 ^ m + a2 ^ m) * (a1 + a2) := by
          rw [pow_succ, ih hpos]
        rw [hexp]
        have h3 : (a1 ^ m + a2 ^ m) * (a1 + a2) = a1 ^ m * a1 + a2 ^ m * a2 := by
          have h4 : (a1 ^ m + a2 ^ m) * (a1 + a2)
              = a1 ^ m * a1 + a1 ^ m * a2 + (a2 ^ m * a1 + a2 ^ m * a2) := by noncomm_ring
          rw [h4, hm12 m hpos, hm21 m hpos]; abel
        rw [h3, ← pow_succ, ← pow_succ]
  have hs1 : a1 ^ (k1 + k2 + 1) * b1 = a1 ^ (k1 + k2) := by
    have h := drazin_pow_shift a1 b1 k1 hp1 k2
    simpa [show k1 + 1 + k2 = k1 + k2 + 1 by omega] using h
  have hs2 : a2 ^ (k1 + k2 + 1) * b2 = a2 ^ (k1 + k2) := by
    have h := drazin_pow_shift a2 b2 k2 hp2 k1
    simpa [show k2 + 1 + k1 = k1 + k2 + 1 by omega,
      show k2 + k1 = k1 + k2 by omega] using h
  refine ⟨b1 + b2, k1 + k2, hn, ?_, ?_, ?_⟩
  · have hexp : (b1 + b2) * (a1 + a2) * (b1 + b2)
        = b1 * a1 * b1 + b1 * a1 * b2 + b1 * a2 * b1 + b1 * a2 * b2
          + (b2 * a1 * b1 + b2 * a1 * b2 + b2 * a2 * b1 + b2 * a2 * b2) := by
      noncomm_ring
    rw [hexp,
      show b1 * a1 * b2 = 0 by rw [mul_assoc, ha1b2, mul_zero],
      show b1 * a2 * b1 = 0 by rw [hb1a2, zero_mul],
      show b1 * a2 * b2 = 0 by rw [hb1a2, zero_mul],
      show b2 * a1 * b1 = 0 by rw [hb2a1, zero_mul],
      show b2 * a1 * b2 = 0 by rw [hb2a1, zero_mul],
      show b2 * a2 * b1 = 0 by rw [mul_assoc, ha2b1, mul_zero],
      hb1, hb2]
    abel
  · have hexp1 : (a1 + a2) * (b1 + b2) = a1 * b1 + a2 * b2 := by
      have h : (a1 + a2) * (b1 + b2) = a1 * b1 + a1 * b2 + (a2 * b1 + a2 * b2) := by
        noncomm_ring
      rw [h, ha1b2, ha2b1]; abel
    have hexp2 : (b1 + b2) * (a1 + a2) = b1 * a1 + b2 * a2 := by
      have h : (b1 + b2) * (a1 + a2) = b1 * a1 + b1 * a2 + (b2 * a1 + b2 * a2) := by
        noncomm_ring
      rw [h, hb1a2, hb2a1]; abel
    rw [hexp1, hexp2, hc1, hc2]
  · have hpown : (a1 + a2) ^ (k1 + k2) = a1 ^ (k1 + k2) + a2 ^ (k1 + k2) := hbin _ hn
    have hpp : (a1 + a2) ^ (k1 + k2 + 1) = a1 ^ (k1 + k2 + 1) + a2 ^ (k1 + k2 + 1) :=
      hbin _ (by omega)
    rw [hpp, hpown]
    have h3 : (a1 ^ (k1 + k2 + 1) + a2 ^ (k1 + k2 + 1)) * (b1 + b2)
        = a1 ^ (k1 + k2 + 1) * b1 + a2 ^ (k1 + k2 + 1) * b2 := by
      have h4 : (a1 ^ (k1 + k2 + 1) + a2 ^ (k1 + k2 + 1)) * (b1 + b2)
          = a1 ^ (k1 + k2 + 1) * b1 + a1 ^ (k1 + k2 + 1) * b2
            + (a2 ^ (k1 + k2 + 1) * b1 + a2 ^ (k1 + k2 + 1) * b2) := by noncomm_ring
      rw [h4,
        show a1 ^ (k1 + k2 + 1) * b2 = 0 by rw [pow_succ, mul_assoc, ha1b2, mul_zero],
        show a2 ^ (k1 + k2 + 1) * b1 = 0 by rw [pow_succ, mul_assoc, ha2b1, mul_zero]]
      abel
    rw [h3, hs1, hs2]

end SpectralTheory.Drazin.DrazinSumZeroProduct
