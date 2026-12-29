import Mathlib

/-!
# NilpotentQuasinilpotent

Theoreme de M. Berkani (Drazin — nilpotent / quasinilpotent).
Prouve en Lean 4 + Mathlib — aucun `sorry`, aucune axiome supplementaire.


## Enonce (LaTeX)

M. Berkani, *On the p-invertibility in rings and Banach algebras*
(Aequationes Math. 96 (2022), 1125-1140), Section 2, Definition 2.4 :

$N(A) \subset QN(A)$: a nilpotent element is quasinilpotent.
-/
namespace SpectralTheory.Drazin.NilpotentQuasinilpotent

variable {A : Type*} [Ring A]

/-- `a` is nilpotent: some positive power of `a` vanishes. -/
def IsNilpotentElem (a : A) : Prop := ∃ n : ℕ, 0 < n ∧ a ^ n = 0

/-- `a` is quasinilpotent (in the sense of Aupetit): every `x` commuting with `a`
makes `1 - x * a` a unit of `A`. -/
def IsQuasinilpotent (a : A) : Prop := ∀ x : A, x * a = a * x → IsUnit (1 - x * a)

/-- **Every nilpotent element is quasinilpotent.** -/
theorem nilpotent_isQuasinilpotent (a : A) (ha : IsNilpotentElem a) : IsQuasinilpotent a := by
  obtain ⟨n, _hn, ha0⟩ := ha
  intro x hx
  have hcomm : Commute x a := (commute_iff_eq x a).mpr hx
  have hpow : (x * a) ^ n = 0 := by rw [hcomm.mul_pow n, ha0, mul_zero]
  refine ⟨⟨1 - x * a, Finset.sum (Finset.range n) fun k => (x * a) ^ k, ?_, ?_⟩, rfl⟩
  · rw [mul_neg_geom_sum, hpow, sub_zero]
  · rw [geom_sum_mul_neg, hpow, sub_zero]

/-- The inverse of `1 - x * a` is the finite geometric sum `∑_{k<n} (x*a)^k`. -/
theorem nilpotent_geometric (_ha : IsNilpotentElem a) {x : A} (hx : x * a = a * x)
    {n : ℕ} (h0 : a ^ n = 0) :
    (1 - x * a) * (Finset.sum (Finset.range n) fun k => (x * a) ^ k) = 1 := by
  have hcomm : Commute x a := (commute_iff_eq x a).mpr hx
  have hpow : (x * a) ^ n = 0 := by rw [hcomm.mul_pow n, h0, mul_zero]
  rw [mul_neg_geom_sum, hpow, sub_zero]

end SpectralTheory.Drazin.NilpotentQuasinilpotent
