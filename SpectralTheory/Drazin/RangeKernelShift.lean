import Mathlib

/-!
# RangeKernelShift

Theoreme de M. Berkani (Drazin — decalage image/noyau).
Prouve en Lean 4 + Mathlib — aucun `sorry`, aucune axiome supplementaire.


## Enonce (LaTeX)

M. Berkani, *On semi-B-Fredholm operators* / *Topological uniform descent* :

$T^k\bigl(N(T^{n+k})\bigr) = R(T^k) \cap N(T^n)$.
-/
set_option maxHeartbeats 1000000

namespace SpectralTheory.Drazin.RangeKernelShift

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- Multiplication of endomorphisms is composition: `(f * g) x = f (g x)`. -/
theorem mul_apply (f g : M →ₗ[R] M) (x : M) : (f * g) x = f (g x) := rfl

/-- **Base case of the kernel-range identity.**  The image of `N(T^{n+1})` under `T` is
`R(T) ∩ N(T^n)`. -/
theorem map_ker_pow_succ (T : M →ₗ[R] M) (n : ℕ) :
    (LinearMap.ker (T ^ (n + 1))).map T = LinearMap.range T ⊓ LinearMap.ker (T ^ n) := by
  ext y
  constructor
  · intro hy
    obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp hy
    have hz0 : (T ^ (n + 1)) z = 0 := LinearMap.mem_ker.mp hz
    refine Submodule.mem_inf.mpr ⟨⟨z, rfl⟩, ?_⟩
    rw [LinearMap.mem_ker,
      show (T ^ n) (T z) = (T ^ (n + 1)) z by rw [pow_succ, mul_apply]]
    exact hz0
  · intro hy
    obtain ⟨hy1, hy2⟩ := Submodule.mem_inf.mp hy
    obtain ⟨z, rfl⟩ := hy1
    have hy0 : (T ^ n) (T z) = 0 := LinearMap.mem_ker.mp hy2
    refine Submodule.mem_map.mpr ⟨z, ?_, rfl⟩
    rw [LinearMap.mem_ker,
      show (T ^ (n + 1)) z = (T ^ n) (T z) by rw [pow_succ, mul_apply]]
    exact hy0

/-- **Kernel-range identity.**  The image of `N(T^{n+k})` under `T^k` is `R(T^k) ∩ N(T^n)`: the
kernel of the `k`-th power is mapped exactly onto the range of the `k`-th power meeting the
kernel of `T^n`. -/
theorem map_pow_ker_pow (T : M →ₗ[R] M) (k n : ℕ) :
    (LinearMap.ker (T ^ (n + k))).map (T ^ k)
      = LinearMap.range (T ^ k) ⊓ LinearMap.ker (T ^ n) := by
  ext y
  constructor
  · intro hy
    obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp hy
    have hz0 : (T ^ (n + k)) z = 0 := LinearMap.mem_ker.mp hz
    refine Submodule.mem_inf.mpr ⟨⟨z, rfl⟩, ?_⟩
    rw [LinearMap.mem_ker,
      show (T ^ n) ((T ^ k) z) = (T ^ (n + k)) z by rw [pow_add, mul_apply]]
    exact hz0
  · intro hy
    obtain ⟨hy1, hy2⟩ := Submodule.mem_inf.mp hy
    obtain ⟨z, rfl⟩ := hy1
    have hy0 : (T ^ n) ((T ^ k) z) = 0 := LinearMap.mem_ker.mp hy2
    refine Submodule.mem_map.mpr ⟨z, ?_, rfl⟩
    rw [LinearMap.mem_ker,
      show (T ^ (n + k)) z = (T ^ n) ((T ^ k) z) by rw [pow_add, mul_apply]]
    exact hy0

/-- The kernel-range identity is compatible with the chain of kernels: applying `T^k` to
`N(T^{n+k})` lands in `N(T^n)`. -/
theorem map_ker_pow_le (T : M →ₗ[R] M) (k n : ℕ) :
    (LinearMap.ker (T ^ (n + k))).map (T ^ k) ≤ LinearMap.ker (T ^ n) := by
  rw [map_pow_ker_pow]
  exact inf_le_right

end SpectralTheory.Drazin.RangeKernelShift
