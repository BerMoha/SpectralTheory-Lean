import Mathlib

/-!
# UnitAddNilpotent

Theoreme de M. Berkani (Drazin — 1 + nilpotent est inversible).
Prouve en Lean 4 + Mathlib — aucun `sorry`, aucune axiome supplementaire.


## Enonce (LaTeX)

Classical ring-theoretic fact, used in
M. Berkani, *On the p-invertibility in rings and Banach algebras*
(Aequationes Math. 96 (2022), 1125-1140), Section 2 :

A unit plus a commuting nilpotent element is a unit.
-/
namespace SpectralTheory.Drazin.UnitAddNilpotent

variable {A : Type*} [Ring A]

/-- `a` is nilpotent: some positive power vanishes. -/
def IsNilpotentElem (a : A) : Prop := ∃ n : ℕ, 0 < n ∧ a ^ n = 0

/-- **A unit plus a commuting nilpotent is a unit.**  If `u` is a unit, `n` is nilpotent and
`u * n = n * u`, then `u + n` is a unit.  Explicitly `u + n = u * (1 + u⁻¹ n)` and `u⁻¹ n` is
nilpotent, so `1 + u⁻¹ n` is invertible with the finite geometric sum as inverse. -/
theorem unit_add_nilpotent (u n : A) (hu : IsUnit u) (hn : IsNilpotentElem n)
    (hcomm : u * n = n * u) : IsUnit (u + n) := by
  obtain ⟨m, hm, h0⟩ := hn
  obtain ⟨v, hv⟩ := hu
  have hvn : (↑v : A) * n = n * ↑v := by rw [hv]; exact hcomm
  have hnv : n * ((v⁻¹ : Aˣ) : A) = ((v⁻¹ : Aˣ) : A) * n := by
    have h3 : n = (((v⁻¹ : Aˣ) : A) * n) * (↑v : A) := by
      calc n = ((v⁻¹ : Aˣ) : A) * ((↑v : A) * n) := by rw [← mul_assoc, Units.inv_mul, one_mul]
        _ = ((v⁻¹ : Aˣ) : A) * (n * ↑v) := by rw [← hvn]
        _ = (((v⁻¹ : Aˣ) : A) * n) * ↑v := by rw [mul_assoc]
    conv_lhs => rw [h3]
    rw [mul_assoc, Units.mul_inv, mul_one]
  set w : A := ((v⁻¹ : Aˣ) : A) * n with hwdef
  have hw : w ^ m = 0 := by
    have hc : Commute ((v⁻¹ : Aˣ) : A) n := (commute_iff_eq _ _).mpr hnv.symm
    rw [hwdef, hc.mul_pow m, h0, mul_zero]
  have hwneg : (-w) ^ m = 0 := by rw [neg_pow, hw, mul_zero]
  have hS1 : (1 + w) * (Finset.sum (Finset.range m) fun k => (-w) ^ k) = 1 := by
    have h := mul_neg_geom_sum (-w) m
    rw [sub_neg_eq_add, hwneg, sub_zero] at h
    exact h
  have hS2 : (Finset.sum (Finset.range m) fun k => (-w) ^ k) * (1 + w) = 1 := by
    have h := geom_sum_mul_neg (-w) m
    rw [sub_neg_eq_add, hwneg, sub_zero] at h
    exact h
  have h1w : IsUnit (1 + w) :=
    ⟨⟨1 + w, Finset.sum (Finset.range m) fun k => (-w) ^ k, hS1, hS2⟩, rfl⟩
  have hfac : u + n = (↑v : A) * (1 + w) := by
    rw [← hv, mul_add, mul_one, hwdef, ← mul_assoc, Units.mul_inv, one_mul]
  rw [hfac]
  exact (Units.isUnit v).mul h1w

end SpectralTheory.Drazin.UnitAddNilpotent
