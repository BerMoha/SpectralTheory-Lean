import Mathlib

/-!
# PowerRangeStabilisation

Theoreme de M. Berkani (Drazin — stabilisation des images des puissances).
Prouve en Lean 4 + Mathlib — aucun `sorry`, aucune axiome supplementaire.


## Enonce (LaTeX)

M. Berkani, *Restriction of an operator to the range of its powers*
(Studia Mathematica, 2000) :

The chain $R(T^{n+1}) \subseteq R(T^n)$ stabilises at $n$ if and only if
the restriction $T_n$ of $T$ to $R(T^n)$ is onto; the degree of stable
iteration $\operatorname{dis}(T)$ is the least $n$ such that
$R(T^n) \cap N(T) \subseteq R(T^m) \cap N(T)$ (for $m \ge n$).
-/
namespace SpectralTheory.Drazin.PowerRangeStabilisation

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- Multiplication of endomorphisms is composition: `(f * g) x = f (g x)`. -/
theorem mul_apply (f g : M →ₗ[R] M) (x : M) : (f * g) x = f (g x) := rfl

/-- Powers of a same endomorphism commute on elements: `(T^n) (T y) = T ((T^n) y)`. -/
theorem pow_mul_apply (T : M →ₗ[R] M) (n : ℕ) (y : M) : (T ^ n) (T y) = T ((T ^ n) y) := by
  rw [← mul_apply, ← mul_apply, ((Commute.refl T).pow_right n).eq]

/-- `R(T^n)`, the range of the `n`-th power of `T`. -/
def powRange (T : M →ₗ[R] M) (n : ℕ) : Submodule R M := LinearMap.range (T ^ n)

/-- `R(T^{n+1}) = T (R(T^n))`. -/
theorem map_powRange (T : M →ₗ[R] M) (n : ℕ) : (powRange T n).map T = powRange T (n + 1) := by
  apply le_antisymm
  · rintro x ⟨y, hy, rfl⟩
    obtain ⟨z, rfl⟩ := hy
    exact ⟨z, by simp only [pow_succ, mul_apply, pow_mul_apply]⟩
  · rintro x ⟨y, rfl⟩
    exact ⟨(T ^ n) y, ⟨y, rfl⟩, by simp only [pow_succ, mul_apply, pow_mul_apply]⟩

/-- The ranges of the powers of `T` form a descending chain. -/
theorem powRange_succ_le (T : M →ₗ[R] M) (n : ℕ) : powRange T (n + 1) ≤ powRange T n := by
  intro x hx
  obtain ⟨y, rfl⟩ := hx
  exact ⟨T y, by simp only [pow_succ, mul_apply, pow_mul_apply]⟩

/-- The restriction of `T` to `R(T^n)`, as an endomorphism of `R(T^n)`. -/
def rangeRestrict (T : M →ₗ[R] M) (n : ℕ) : powRange T n →ₗ[R] powRange T n where
  toFun x :=
    ⟨T x, powRange_succ_le T n (by
      rw [← map_powRange T n]
      exact ⟨(x : M), x.2, rfl⟩)⟩
  map_add' x y := by ext; simp
  map_smul' r x := by ext; simp

/-- **Stabilisation criterion.**  The restriction of `T` to `R(T^n)` is onto if and only if
the chain of ranges stabilises at `n`, i.e. `R(T^{n+1}) = R(T^n)`. -/
theorem powRange_eq_succ_iff_surjective (T : M →ₗ[R] M) (n : ℕ) :
    Function.Surjective (rangeRestrict T n) ↔ powRange T (n + 1) = powRange T n := by
  constructor
  · intro h
    rw [eq_comm]
    apply le_antisymm ?_ (powRange_succ_le T n)
    intro x hx
    rw [← map_powRange T n]
    obtain ⟨y, hy⟩ := h ⟨x, hx⟩
    exact ⟨(y : M), y.2, Subtype.ext_iff.mp hy⟩
  · intro h x
    have hx : (x : M) ∈ (powRange T n).map T := by
      rw [map_powRange T n, h]
      exact x.2
    obtain ⟨y, hy, hyx⟩ := hx
    exact ⟨⟨y, hy⟩, Subtype.ext hyx⟩

/-- **Stabilisation propagates** (the descent of `T` is `n`): if `R(T^{n+1}) = R(T^n)` then
`R(T^m) = R(T^n)` for every `m ≥ n`. -/
theorem powRange_stabilises (T : M →ₗ[R] M) {n : ℕ} (h : powRange T (n + 1) = powRange T n) :
    ∀ m : ℕ, n ≤ m → powRange T m = powRange T n := by
  have aux : ∀ j : ℕ, powRange T (n + j) = powRange T n := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      calc powRange T (n + (j + 1)) = powRange T (n + j + 1) := by rw [Nat.add_succ]
        _ = (powRange T (n + j)).map T := (map_powRange T (n + j)).symm
        _ = (powRange T n).map T := by rw [ih]
        _ = powRange T (n + 1) := map_powRange T n
        _ = powRange T n := h
  intro m hm
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
  exact aux j

/-- **Stable iteration.**  Once the ranges stabilise at `n`, the kernel of `T` meets every
later range in the same subspace. -/
theorem ker_inf_powRange_eq (T : M →ₗ[R] M) {n : ℕ}
    (h : powRange T (n + 1) = powRange T n) :
    ∀ m : ℕ, n ≤ m → LinearMap.ker T ⊓ powRange T m = LinearMap.ker T ⊓ powRange T n := by
  intro m hm
  rw [powRange_stabilises T h m hm]

end SpectralTheory.Drazin.PowerRangeStabilisation
