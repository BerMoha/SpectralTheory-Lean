import Mathlib

/-!
# DrazinPowersForward

Theoreme de M. Berkani (Drazin — puissances de l'inverse de Drazin).
Prouve en Lean 4 + Mathlib — aucun `sorry`, aucune axiome supplementaire.


## Enonce (LaTeX)

M. Berkani, *B-Fredholm elements in rings and algebras*, Theorem 3 :

The set of B-Fredholm elements in $A$ modulo $J$ is a regularity
(in the sense of Mueller): $a$ belongs to the set if and only if $a^n$
belongs to it for every $n \ge 1$.
-/
namespace SpectralTheory.Drazin.DrazinPowersForward

variable {A : Type*} [Ring A]

/-- `a` is Drazin invertible: there are `b` and `k ≥ 1` with `b a b = b`, `a b = b a`
and `a ^ (k+1) b = a ^ k`. -/
def IsDrazinInvertible (a : A) : Prop :=
  ∃ b : A, ∃ k : ℕ, 0 < k ∧ b * a * b = b ∧ a * b = b * a ∧ a ^ (k + 1) * b = a ^ k

/-- The shift of a Drazin pair: `a ^ t * b = a ^ (t - 1)` for `t ≥ k + 1`. -/
theorem drazin_pow_shift (a b : A) (k : ℕ) (hp : a ^ (k + 1) * b = a ^ k) :
    ∀ t : ℕ, k + 1 ≤ t → a ^ t * b = a ^ (t - 1) := by
  intro t ht
  have h : a ^ t = a ^ (t - (k + 1)) * a ^ (k + 1) := by
    rw [← pow_add, Nat.sub_add_cancel ht]
  rw [h, mul_assoc, hp, ← pow_add, show t - (k + 1) + k = t - 1 by omega]

/-- `a ^ t * b ^ j = a ^ (t - j)` when `k + j ≤ t`. -/
theorem drazin_pow_mul_pow (a b : A) (k : ℕ) (hp : a ^ (k + 1) * b = a ^ k) :
    ∀ j t : ℕ, k + j ≤ t → a ^ t * b ^ j = a ^ (t - j) := by
  intro j
  induction j with
  | zero => intro t _; simp
  | succ j ih =>
    intro t ht
    calc a ^ t * b ^ (j + 1) = (a ^ t * b ^ j) * b := by rw [pow_succ, mul_assoc]
      _ = a ^ (t - j) * b := by rw [ih t (by omega)]
      _ = a ^ (t - j - 1) := drazin_pow_shift a b k hp (t - j) (by omega)
      _ = a ^ (t - (j + 1)) := by rw [show t - j - 1 = t - (j + 1) by omega]

/-- **P41, Theorem 3, axiom (i), forward implication.**  Every positive power of a Drazin
invertible element is Drazin invertible; a Drazin inverse of `a ^ n` is the `n`-th power of a
Drazin inverse of `a`, with the same Drazin index. -/
theorem drazin_powers_of_drazin (a : A) (n : ℕ) (hn : 0 < n) (ha : IsDrazinInvertible a) :
    IsDrazinInvertible (a ^ n) := by
  obtain ⟨b, k, hk, hb1, hb2, hb3⟩ := ha
  have hba : Commute b a := (commute_iff_eq b a).mpr hb2.symm
  have hab : Commute a b := hba.symm
  have h2 : (b * a) * (b * a) = b * a := by rw [← mul_assoc, hb1]
  have hidem : ∀ m : ℕ, 0 < m → (b * a) ^ m = b * a := by
    intro m hm
    rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hm) with ⟨j, rfl⟩
    clear hm
    induction j with
    | zero => rw [pow_one]
    | succ j ih => rw [pow_succ, ih, h2]
  have habn : a * b ^ n = b ^ n * a := hab.pow_right n |>.eq
  have hkey : ∀ m : ℕ, 0 < m → b ^ m * a * b = b ^ m := by
    intro m hm
    rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hm) with ⟨j, rfl⟩
    clear hm
    calc b ^ (j + 1) * a * b = (b ^ j * b) * a * b := by rw [pow_succ]
      _ = b ^ j * (b * a * b) := by noncomm_ring
      _ = b ^ j * b := by rw [hb1]
      _ = b ^ (j + 1) := by rw [pow_succ]
  have hbpow : b ^ (n + 1) * a = b ^ n := by
    rw [pow_succ, mul_assoc, ← hb2, ← mul_assoc]
    exact hkey n hn
  refine ⟨b ^ n, k, hk, ?_, ?_, ?_⟩
  · calc b ^ n * a ^ n * (b ^ n) = (b * a) ^ n * (b ^ n) := by rw [← hba.mul_pow n]
      _ = (b * a) * (b ^ n) := by rw [hidem n hn]
      _ = b * (a * b ^ n) := by rw [mul_assoc]
      _ = b * (b ^ n * a) := by rw [habn]
      _ = b ^ (n + 1) * a := by rw [← mul_assoc, ← pow_succ']
      _ = b ^ n := hbpow
  · exact ((hab.pow_left n).pow_right n).eq
  · calc (a ^ n) ^ (k + 1) * b ^ n = a ^ (n * (k + 1)) * b ^ n := by rw [← pow_mul]
      _ = a ^ (n * (k + 1) - n) :=
            drazin_pow_mul_pow a b k hb3 n (n * (k + 1)) (by
              have h1 : 1 * k ≤ n * k := Nat.mul_le_mul_right k hn
              rw [Nat.mul_succ]
              omega)
      _ = a ^ (n * k) := by rw [show n * (k + 1) - n = n * k by rw [Nat.mul_succ]; omega]
      _ = (a ^ n) ^ k := by rw [pow_mul]

end SpectralTheory.Drazin.DrazinPowersForward
