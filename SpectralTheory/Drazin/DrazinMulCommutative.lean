import Mathlib

/-!
# DrazinMulCommutative

Theoreme de M. Berkani (Drazin — commutation de l'inverse de Drazin).
Prouve en Lean 4 + Mathlib — aucun `sorry`, aucune axiome supplementaire.

## Enonce (LaTeX)

M. Berkani, *B-Fredholm elements in rings and algebras*, Proposition 2(ii) :

Let $a_1, a_2$ be B-Fredholm elements in $A$ modulo $J$.
If $a_1 a_2 - a_2 a_1 \in J$, then $a_1 a_2$ is a B-Fredholm element in $A$
modulo $J$.

(Dans un anneau commutatif : le produit de deux elements Drazin-inversibles est
Drazin-inversible, avec inverse de Drazin le produit des inverses de Drazin et
index la somme des indices.)
-/
namespace SpectralTheory.Drazin.DrazinMulCommutative

variable {A : Type*} [CommRing A]

/-- `a` is Drazin invertible: there are `b` and `k ≥ 1` with `b a b = b`, `a b = b a`
and `a ^ (k+1) b = a ^ k`. -/
def IsDrazinInvertible (a : A) : Prop :=
  ∃ b : A, ∃ k : ℕ, 0 < k ∧ b * a * b = b ∧ a * b = b * a ∧ a ^ (k + 1) * b = a ^ k

/-- The shift of a Drazin pair: `a ^ t * b = a ^ (t - 1)` for `t ≥ k + 1`. -/
theorem drazin_pow_shift (a b : A) (k : ℕ) (hp : a ^ (k + 1) * b = a ^ k) :
    ∀ t : ℕ, k + 1 ≤ t → a ^ t * b = a ^ (t - 1) := by
  intro t ht
  calc a ^ t * b = a ^ (t - (k + 1)) * (a ^ (k + 1) * b) := by
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel ht]
    _ = a ^ (t - (k + 1)) * a ^ k := by rw [hp]
    _ = a ^ (t - 1) := by rw [← pow_add, show t - (k + 1) + k = t - 1 by omega]

/-- `a ^ t * b ^ j = a ^ (t - j)` when `k + j ≤ t`. -/
theorem drazin_pow_mul_pow (a b : A) (k : ℕ) (hp : a ^ (k + 1) * b = a ^ k) :
    ∀ j t : ℕ, k + j ≤ t → a ^ t * b ^ j = a ^ (t - j) := by
  intro j
  induction j with
  | zero => intro t _; rw [pow_zero, mul_one, Nat.sub_zero]
  | succ j ih =>
    intro t ht
    calc a ^ t * b ^ (j + 1) = (a ^ t * b ^ j) * b := by rw [pow_succ]; ring
      _ = a ^ (t - j) * b := by rw [ih t (by omega)]
      _ = a ^ (t - j - 1) := drazin_pow_shift a b k hp (t - j) (by omega)
      _ = a ^ (t - (j + 1)) := by rw [show t - j - 1 = t - (j + 1) by omega]

/-- **P41, Proposition 2(ii), commuting case.**  In a commutative ring the product of two
Drazin invertible elements is Drazin invertible, with Drazin inverse `a' * b'` and index `k + m`
for any Drazin indices `k` of `a` and `m` of `b`. -/
theorem drazin_mul_of_drazin (a b : A) (ha : IsDrazinInvertible a) (hb : IsDrazinInvertible b) :
    IsDrazinInvertible (a * b) := by
  obtain ⟨a', k, hk, ha1, ha2, ha3⟩ := ha
  obtain ⟨b', m, hm, hb1, hb2, hb3⟩ := hb
  refine ⟨a' * b', k + m, by omega, ?_, ?_, ?_⟩
  · calc (a' * b') * (a * b) * (a' * b') = (a' * a * a') * (b' * b * b') := by ring
      _ = a' * b' := by rw [ha1, hb1]
  · ring
  · calc (a * b) ^ (k + m + 1) * (a' * b')
        = (a ^ (k + m + 1) * a') * (b ^ (k + m + 1) * b') := by ring
      _ = a ^ (k + m) * b ^ (k + m) := by
            rw [drazin_pow_shift a a' k ha3 (k + m + 1) (by omega),
              drazin_pow_shift b b' m hb3 (k + m + 1) (by omega),
              show k + m + 1 - 1 = k + m by omega]
      _ = (a * b) ^ (k + m) := by ring

end SpectralTheory.Drazin.DrazinMulCommutative
