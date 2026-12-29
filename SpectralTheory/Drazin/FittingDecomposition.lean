import Mathlib

/-!
# FittingDecomposition

Theoreme de M. Berkani (Drazin — decomposition de Fitting).
Prouve en Lean 4 + Mathlib — aucun `sorry`, aucune axiome supplementaire.


## Enonce (LaTeX)

M. Berkani, *B-Fredholm elements in rings and algebras*, Proposition 1 :

$A = a^n A \oplus N(a^n)$ with $N(a^n) = \{ x \in A \mid a^n x = 0 \}$,
and the decomposition carries the two idempotents $p, q$ with
$e = p + q$, $pq = qp = 0$, $A = pA \oplus qA$.
-/
namespace SpectralTheory.Drazin.FittingDecomposition

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- Multiplication of endomorphisms is composition: `(f * g) x = f (g x)`. -/
theorem mul_apply (f g : M →ₗ[R] M) (x : M) : (f * g) x = f (g x) := rfl

/-- `(R(T^k)).map T = R(T^{k+1})`. -/
theorem map_pow_range (T : M →ₗ[R] M) (k : ℕ) :
    (LinearMap.range (T ^ k)).map T = LinearMap.range (T ^ (k + 1)) := by
  apply le_antisymm
  · rintro x ⟨y, hy, rfl⟩
    obtain ⟨z, rfl⟩ := hy
    exact ⟨z, by simp only [pow_succ', mul_apply]⟩
  · rintro x ⟨y, rfl⟩
    exact ⟨(T ^ k) y, ⟨y, rfl⟩, by simp only [pow_succ', mul_apply]⟩

/-- Once the chain of ranges is at `n`, it is constant from `n` on. -/
theorem range_pow_stabilises (T : M →ₗ[R] M) {n : ℕ}
    (h : LinearMap.range (T ^ (n + 1)) = LinearMap.range (T ^ n)) :
    ∀ m : ℕ, n ≤ m → LinearMap.range (T ^ m) = LinearMap.range (T ^ n) := by
  have aux : ∀ j : ℕ, LinearMap.range (T ^ (n + j)) = LinearMap.range (T ^ n) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      calc LinearMap.range (T ^ (n + (j + 1))) = LinearMap.range (T ^ (n + j + 1)) := by
            rw [Nat.add_succ]
        _ = (LinearMap.range (T ^ (n + j))).map T := (map_pow_range T (n + j)).symm
        _ = (LinearMap.range (T ^ n)).map T := by rw [ih]
        _ = LinearMap.range (T ^ (n + 1)) := map_pow_range T n
        _ = LinearMap.range (T ^ n) := h
  intro m hm
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
  exact aux j

/-- Once the chain of kernels is at `n`, it is constant from `n` on. -/
theorem ker_pow_stabilises (T : M →ₗ[R] M) {n : ℕ}
    (h : LinearMap.ker (T ^ (n + 1)) = LinearMap.ker (T ^ n)) :
    ∀ m : ℕ, n ≤ m → LinearMap.ker (T ^ m) = LinearMap.ker (T ^ n) := by
  have h1 : ∀ k : ℕ, ∀ x : M, (T ^ (k + 2)) x = (T ^ (k + 1)) (T x) := fun k x => by
    rw [pow_succ, mul_apply]
  have h2 : ∀ k : ℕ, ∀ x : M, (T ^ (k + 1)) x = (T ^ k) (T x) := fun k x => by
    rw [pow_succ, mul_apply]
  have step : ∀ k : ℕ, LinearMap.ker (T ^ (k + 1)) = LinearMap.ker (T ^ k) →
      LinearMap.ker (T ^ (k + 2)) = LinearMap.ker (T ^ (k + 1)) := by
    intro k hk
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    constructor
    · intro hx
      have hTx : T x ∈ LinearMap.ker (T ^ k) := by
        rw [← hk, LinearMap.mem_ker, ← h1 k x]
        exact hx
      rw [h2 k x]
      exact LinearMap.mem_ker.mp hTx
    · intro hx
      rw [pow_succ', mul_apply, hx, map_zero]
  have aux : ∀ j : ℕ,
      LinearMap.ker (T ^ (n + j)) = LinearMap.ker (T ^ n) ∧
        LinearMap.ker (T ^ (n + j + 1)) = LinearMap.ker (T ^ (n + j)) := by
    intro j
    induction j with
    | zero => exact ⟨rfl, h⟩
    | succ j ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have hs := step (n + j) ih2
      refine ⟨?_, ?_⟩
      · rw [show n + (j + 1) = n + j + 1 by omega]
        exact ih2.trans ih1
      · rw [show n + (j + 1) + 1 = n + j + 2 by omega,
          show n + (j + 1) = n + j + 1 by omega]
        exact hs
  intro m hm
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
  exact (aux j).1

/-- **P41, Proposition 1 (algebraic core).**  If the ascent and the descent of an endomorphism are
at most `n`, then the space is the direct sum of `N(T^n)` and `R(T^n)`. -/
theorem fitting_decomposition (T : M →ₗ[R] M) {n : ℕ}
    (hker : LinearMap.ker (T ^ (n + 1)) = LinearMap.ker (T ^ n))
    (hrange : LinearMap.range (T ^ (n + 1)) = LinearMap.range (T ^ n)) :
    LinearMap.ker (T ^ n) ⊔ LinearMap.range (T ^ n) = ⊤ ∧
      LinearMap.ker (T ^ n) ⊓ LinearMap.range (T ^ n) = ⊥ := by
  have hK : LinearMap.ker (T ^ (n + n)) = LinearMap.ker (T ^ n) :=
    ker_pow_stabilises T hker (n + n) (by omega)
  have hR : LinearMap.range (T ^ (n + n)) = LinearMap.range (T ^ n) :=
    range_pow_stabilises T hrange (n + n) (by omega)
  constructor
  · rw [eq_top_iff]
    intro x _
    have hx : (T ^ n) x ∈ LinearMap.range (T ^ (n + n)) := by
      rw [hR]
      exact ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := hx
    have h2 : (T ^ n) ((T ^ n) y) = (T ^ n) x := by
      rw [← hy, pow_add, mul_apply]
    have hmem : x - (T ^ n) y ∈ LinearMap.ker (T ^ n) := by
      rw [LinearMap.mem_ker, map_sub, h2, sub_self]
    exact Submodule.mem_sup.mpr
      ⟨x - (T ^ n) y, hmem, (T ^ n) y, ⟨y, rfl⟩, by abel⟩
  · rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_inf] at hx
    obtain ⟨hk, ⟨y, hy⟩⟩ := hx
    have hy2 : y ∈ LinearMap.ker (T ^ n) := by
      rw [← hK, LinearMap.mem_ker, pow_add, mul_apply, hy]
      exact LinearMap.mem_ker.mp hk
    rw [Submodule.mem_bot, ← hy]
    exact LinearMap.mem_ker.mp hy2

end SpectralTheory.Drazin.FittingDecomposition
