import Mathlib

/-!
# DrazinFitting

Theoreme de M. Berkani (Drazin — critere de decomposition de Fitting pour l'inversibilite de Drazin).
Prouve en Lean 4 + Mathlib — aucun `sorry`, aucune axiome supplementaire.


## Enonce (LaTeX)

M. Berkani, *B-Fredholm elements in rings and algebras*, Proposition 1 :

Let $A$ be a ring with a unit $e$, and let $a \in A$. Then $a$ is
Drazin invertible in $A$ if and only if there exists a non null positive
integer $n$ such that $A = a^n A \oplus N(a^n)$, where
$N(a^n) = \{ x \in A \mid a^n x = 0 \}$.
In this case there exist two idempotents $p, q$ such that $e = p + q$,
$pq = qp = 0$ and $A = pA \oplus qA$.
-/
/-!
# Fitting criterion for Drazin invertibility (ring level)

Draft module: the capstone states that an element `a` of a ring is Drazin invertible if and only
if, for some `n ≥ 1`, the additive group of the ring is the direct sum of `a ^ n · A` and the
kernel of left multiplication by `a ^ n`.
-/

namespace SpectralTheory.Drazin.DrazinFitting

variable {A : Type*} [Ring A]

/-- `a` is Drazin invertible: there are `b` and `k ≥ 1` with `b * a * b = b`, `a * b = b * a`
and `a ^ (k + 1) * b = a ^ k`. -/
def IsDrazinInvertible (a : A) : Prop :=
  ∃ b : A, ∃ k : ℕ, 0 < k ∧ b * a * b = b ∧ a * b = b * a ∧ a ^ (k + 1) * b = a ^ k

/-- `a ^ n · A`, as an additive subgroup of `A`. -/
def powImage (a : A) (n : ℕ) : AddSubgroup A where
  carrier := Set.range fun x : A => a ^ n * x
  zero_mem' := ⟨0, mul_zero _⟩
  add_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x + y, mul_add (a ^ n) x y⟩
  neg_mem' := by
    rintro _ ⟨x, rfl⟩
    exact ⟨-x, mul_neg (a ^ n) x⟩

/-- `N(a ^ n)`, the kernel of left multiplication by `a ^ n`, as an additive subgroup. -/
def powKernel (a : A) (n : ℕ) : AddSubgroup A where
  carrier := {x : A | a ^ n * x = 0}
  zero_mem' := mul_zero _
  add_mem' := by
    intro x y hx hy
    have hx' : a ^ n * x = 0 := hx
    have hy' : a ^ n * y = 0 := hy
    show a ^ n * (x + y) = 0
    rw [mul_add, hx', hy', add_zero]
  neg_mem' := by
    intro x hx
    have hx' : a ^ n * x = 0 := hx
    show a ^ n * (-x) = 0
    rw [mul_neg, hx', neg_zero]

/-- Membership in `a ^ n · A`, with the multiplication spelled out, so that rewriting does not
have to see through the `Set.range` beta-redex. -/
theorem mem_powImage_iff (a : A) (n : ℕ) (x : A) :
    x ∈ powImage a n ↔ ∃ w : A, a ^ n * w = x := Iff.rfl

/-- Membership in `N(a ^ n)`, spelled out. -/
theorem mem_powKernel_iff (a : A) (n : ℕ) (x : A) :
    x ∈ powKernel a n ↔ a ^ n * x = 0 := Iff.rfl

/-- Shift of a Drazin pair: for `t ≥ k + 1`, `a ^ t * b = a ^ (t - 1)`. -/
theorem drazin_pow_shift (a b : A) (k : ℕ) (hp : a ^ (k + 1) * b = a ^ k) :
    ∀ t : ℕ, k + 1 ≤ t → a ^ t * b = a ^ (t - 1) := by
  intro t ht
  have h : a ^ t = a ^ (t - (k + 1)) * a ^ (k + 1) := by
    rw [← pow_add, Nat.sub_add_cancel ht]
  rw [h, mul_assoc, hp, ← pow_add, show t - (k + 1) + k = t - 1 by omega]

/-- `a ^ t * b ^ j = a ^ (t - j)` when `k + j ≤ t`: all the index bookkeeping of a Drazin pair. -/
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

/-- **Forward direction.**  A Drazin pair `(b, k)` of `a` exhibits the ring as the direct sum of
`a ^ k · A` and `N(a ^ k)`: the idempotent `e = a ^ k * b ^ k` projects onto the first summand. -/
theorem fitting_of_drazin (a : A) (ha : IsDrazinInvertible a) :
    ∃ n : ℕ, 0 < n ∧ powImage a n ⊔ powKernel a n = ⊤ ∧ powImage a n ⊓ powKernel a n = ⊥ := by
  obtain ⟨b, k, hk, hb1, hb2, hb3⟩ := ha
  have hab : Commute a b := (commute_iff_eq a b).mpr hb2
  have hbk : Commute (b ^ k) (a ^ k) := ((hab.pow_left k).pow_right k).symm
  have hshift := drazin_pow_mul_pow a b k hb3
  -- `a ^ k = a ^ (2k) * b ^ k`, the index fact that runs the whole proof
  have hke : a ^ (2 * k) * b ^ k = a ^ k := by
    have h := hshift k (2 * k) (by omega)
    rwa [show 2 * k - k = k by omega] at h
  -- `a ^ k` absorbs `e = a ^ k * b ^ k` on both sides
  have hleft : a ^ k * (a ^ k * b ^ k) = a ^ k := by
    rw [← mul_assoc, ← pow_add, show k + k = 2 * k by omega, hke]
  have hright : a ^ k * b ^ k * a ^ k = a ^ k := by
    rw [mul_assoc, hbk.eq, hleft]
  refine ⟨k, hk, ?_, ?_⟩
  · apply le_antisymm le_top
    intro x _
    have h1 : a ^ k * (b ^ k * x) ∈ powImage a k := ⟨b ^ k * x, rfl⟩
    have h2 : x - a ^ k * (b ^ k * x) ∈ powKernel a k := by
      show a ^ k * (x - a ^ k * (b ^ k * x)) = 0
      have hkey : a ^ k * (a ^ k * (b ^ k * x)) = a ^ k * x := by
        rw [← mul_assoc (a ^ k) (a ^ k) (b ^ k * x), ← pow_add,
          show k + k = 2 * k by omega, ← mul_assoc (a ^ (2 * k)) (b ^ k) x, hke]
      rw [mul_sub, hkey, sub_self]
    have hx : x = a ^ k * (b ^ k * x) + (x - a ^ k * (b ^ k * x)) := by abel
    rw [hx]
    exact add_mem ((le_sup_left : powImage a k ≤ powImage a k ⊔ powKernel a k) h1)
      ((le_sup_right : powKernel a k ≤ powImage a k ⊔ powKernel a k) h2)
  · apply le_antisymm _ bot_le
    intro x hx
    have h1 : x ∈ powImage a k := (inf_le_left : powImage a k ⊓ powKernel a k ≤ powImage a k) hx
    have h2 : x ∈ powKernel a k := (inf_le_right : powImage a k ⊓ powKernel a k ≤ powKernel a k) hx
    obtain ⟨y, hy⟩ := h1
    have hy' : a ^ k * y = x := hy
    have h2' : a ^ k * (a ^ k * y) = 0 := by rw [hy']; exact h2
    rw [AddSubgroup.mem_bot, ← hy']
    calc a ^ k * y = a ^ (2 * k) * b ^ k * y := by rw [← hke]
      _ = a ^ k * (a ^ k * (b ^ k * y)) := by
            rw [show a ^ (2 * k) = a ^ k * a ^ k by rw [← pow_add]; congr 1; omega,
              mul_assoc (a ^ k * a ^ k) (b ^ k) y, mul_assoc (a ^ k) (a ^ k) (b ^ k * y)]
      _ = a ^ k * (b ^ k * (a ^ k * y)) := by
            rw [← mul_assoc (a ^ k) (b ^ k) y, ← hbk.eq, mul_assoc (b ^ k) (a ^ k) y]
      _ = b ^ k * (a ^ k * (a ^ k * y)) := by
            rw [← mul_assoc (a ^ k) (b ^ k) (a ^ k * y), ← hbk.eq,
              mul_assoc (b ^ k) (a ^ k) (a ^ k * y)]
      _ = 0 := by rw [h2', mul_zero]

/-- **Statement of the capstone.**  `a` is Drazin invertible if and only if `a ^ n · A` and
`N(a ^ n)` are supplementary in `A` for some `n ≥ 1`. -/
def FittingCriterion (a : A) : Prop :=
  IsDrazinInvertible a ↔
    ∃ n : ℕ, 0 < n ∧ powImage a n ⊔ powKernel a n = ⊤ ∧ powImage a n ⊓ powKernel a n = ⊥

/-- **Reverse direction.**  If `a ^ n · A` and `N(a ^ n)` are supplementary for some `n ≥ 1`, then
`a` is Drazin invertible, with index `n`: the inverse is built on `a ^ n · A`. -/
theorem drazin_of_fitting (a : A)
    (h : ∃ n : ℕ, 0 < n ∧ powImage a n ⊔ powKernel a n = ⊤ ∧ powImage a n ⊓ powKernel a n = ⊥) :
    IsDrazinInvertible a := by
  obtain ⟨n, hn, hsup, hinf⟩ := h
  -- the idempotent `e` carried by the summand `a ^ n · A`
  have hmem1 : (1 : A) ∈ powImage a n ⊔ powKernel a n := by rw [hsup]; trivial
  obtain ⟨e, he, f, hf, hef⟩ := AddSubgroup.mem_sup.mp hmem1
  obtain ⟨u, hu⟩ := (mem_powImage_iff a n e).mp he
  have heH : e ∈ powImage a n := (mem_powImage_iff a n e).mpr ⟨u, hu⟩
  have hf1 : f = 1 - e := by rw [← hef]; abel
  have h1f : 1 - f = e := by rw [← hef]; abel
  have hf0 : a ^ n * f = 0 := hf
  -- `a ^ n` and `a ^ (n + 1)` are absorbed by `e`
  have han_e : a ^ n * e = a ^ n := by
    have h : a ^ n * (1 - e) = 0 := by rw [← hf1]; exact hf0
    calc a ^ n * e = a ^ n - a ^ n * (1 - e) := by rw [mul_sub, mul_one]; abel
      _ = a ^ n := by rw [h, sub_zero]
  have han1_e : a ^ (n + 1) * e = a ^ (n + 1) := by
    have hf' : a ^ (n + 1) * f = 0 := by
      have hp : a ^ (n + 1) = a * a ^ n := by rw [pow_succ, ((Commute.refl a).pow_right n).eq]
      rw [hp, mul_assoc, hf0, mul_zero]
    have h : a ^ (n + 1) * (1 - e) = 0 := by rw [← hf1]; exact hf'
    calc a ^ (n + 1) * e = a ^ (n + 1) - a ^ (n + 1) * (1 - e) := by rw [mul_sub, mul_one]; abel
      _ = a ^ (n + 1) := by rw [h, sub_zero]
  -- `e` is idempotent and orthogonal to `f`
  have hef0 : e * f = 0 := by
    have hH : e * f ∈ powImage a n :=
      (mem_powImage_iff a n (e * f)).mpr ⟨u * f, by rw [← mul_assoc, hu]⟩
    have hK : e * f ∈ powKernel a n := by
      show a ^ n * (e * f) = 0
      rw [← mul_assoc, han_e, hf0]
    have hmem : e * f ∈ powImage a n ⊓ powKernel a n := AddSubgroup.mem_inf.mpr ⟨hH, hK⟩
    rw [hinf] at hmem
    exact AddSubgroup.mem_bot.mp hmem
  have hee : e * e = e := by
    calc e * e = e * (1 - f) := by rw [h1f]
      _ = e * 1 - e * f := by rw [mul_sub]
      _ = e := by rw [mul_one, hef0, sub_zero]
  -- `e` commutes with `a`
  have haeH : a * e ∈ powImage a n := by
    refine (mem_powImage_iff a n (a * e)).mpr ⟨a * u, ?_⟩
    calc a ^ n * (a * u) = a ^ (n + 1) * u := by rw [← mul_assoc, ← pow_succ]
      _ = a * (a ^ n * u) := by rw [pow_succ', mul_assoc]
      _ = a * e := by rw [hu]
  have heaH : e * a ∈ powImage a n :=
    (mem_powImage_iff a n (e * a)).mpr ⟨u * a, by rw [← mul_assoc, hu]⟩
  have hcomm : a * e = e * a := by
    have hH : a * e - e * a ∈ powImage a n := sub_mem haeH heaH
    have hK : a * e - e * a ∈ powKernel a n := by
      show a ^ n * (a * e - e * a) = 0
      rw [mul_sub]
      have h1 : a ^ n * (a * e) = a ^ (n + 1) := by rw [← mul_assoc, ← pow_succ, han1_e]
      have h2 : a ^ n * (e * a) = a ^ (n + 1) := by
        calc a ^ n * (e * a) = a ^ n * e * a := by rw [← mul_assoc]
          _ = a ^ n * a := by rw [han_e]
          _ = a ^ (n + 1) := by rw [← pow_succ]
      rw [h1, h2, sub_self]
    have hmem : a * e - e * a ∈ powImage a n ⊓ powKernel a n := AddSubgroup.mem_inf.mpr ⟨hH, hK⟩
    rw [hinf] at hmem
    exact sub_eq_zero.mp (AddSubgroup.mem_bot.mp hmem)
  have hean : e * a ^ n = a ^ n := by
    have hc : Commute a e := (commute_iff_eq a e).mpr hcomm
    rw [← (hc.pow_left n).eq, han_e]
  -- `a` is injective on `a ^ n · A`
  have hinj : ∀ w₁ w₂ : A, w₁ ∈ powImage a n → w₂ ∈ powImage a n → a * w₁ = a * w₂ → w₁ = w₂ := by
    intro w₁ w₂ h₁ h₂ heq
    have hH : w₁ - w₂ ∈ powImage a n := sub_mem h₁ h₂
    have hK : w₁ - w₂ ∈ powKernel a n := by
      show a ^ n * (w₁ - w₂) = 0
      have hn1 : a ^ n = a ^ (n - 1) * a := by
        rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ n by omega)]
      have hw : a ^ n * w₁ = a ^ n * w₂ := by
        calc a ^ n * w₁ = a ^ (n - 1) * (a * w₁) := by rw [hn1, mul_assoc]
          _ = a ^ (n - 1) * (a * w₂) := by rw [heq]
          _ = a ^ n * w₂ := by rw [hn1, mul_assoc]
      rw [mul_sub, hw, sub_self]
    have hmem : w₁ - w₂ ∈ powImage a n ⊓ powKernel a n := AddSubgroup.mem_inf.mpr ⟨hH, hK⟩
    rw [hinf] at hmem
    exact sub_eq_zero.mp (AddSubgroup.mem_bot.mp hmem)
  -- Every element of the summand has a preimage inside it.  No dimensions are available here,
  -- so this is where the ring case differs from the linear one: `a ^ n` is absorbed by the
  -- idempotent, and `2n ≥ n + 1` for `n ≥ 1`.
  have hsurj : ∀ y ∈ powImage a n, ∃ w ∈ powImage a n, a * w = y := by
    intro y hy
    obtain ⟨t, ht⟩ := (mem_powImage_iff a n y).mp hy
    obtain ⟨u', hu', v', hv', huv⟩ :=
      AddSubgroup.mem_sup.mp (show t ∈ powImage a n ⊔ powKernel a n by rw [hsup]; trivial)
    have hvy : a ^ n * v' = 0 := hv'
    obtain ⟨s, hs⟩ := (mem_powImage_iff a n u').mp hu'
    have hy2 : y = a ^ (2 * n) * s := by
      calc y = a ^ n * t := ht.symm
        _ = a ^ n * (u' + v') := by rw [huv]
        _ = a ^ n * u' + a ^ n * v' := by rw [mul_add]
        _ = a ^ n * u' := by rw [hvy, add_zero]
        _ = a ^ n * (a ^ n * s) := by rw [hs]
        _ = a ^ (2 * n) * s := by rw [← mul_assoc, ← pow_add, show n + n = 2 * n by omega]
    refine ⟨a ^ (2 * n - 1) * s, ?_, ?_⟩
    · refine (mem_powImage_iff a n (a ^ (2 * n - 1) * s)).mpr ⟨a ^ (2 * n - 1 - n) * s, ?_⟩
      calc a ^ n * (a ^ (2 * n - 1 - n) * s) = a ^ n * a ^ (2 * n - 1 - n) * s := by
            rw [← mul_assoc]
        _ = a ^ (n + (2 * n - 1 - n)) * s := by rw [← pow_add]
        _ = a ^ (2 * n - 1) * s := by
              rw [show n + (2 * n - 1 - n) = 2 * n - 1 by omega]
    · rw [hy2]
      calc a * (a ^ (2 * n - 1) * s) = a * a ^ (2 * n - 1) * s := by rw [← mul_assoc]
        _ = a ^ (2 * n) * s := by rw [← pow_succ', show 2 * n - 1 + 1 = 2 * n by omega]
  -- The Drazin inverse: on `a ^ n · A` it inverts `a`, and it is 0 there is no `0` -- the
  -- element is pinned down by `a * b = e` and by `b ∈ a ^ n · A`.
  have hex : ∀ x : A, ∃ w : A, w ∈ powImage a n ∧ a * w = e * x := by
    intro x
    exact hsurj (e * x) ((mem_powImage_iff a n (e * x)).mpr ⟨u * x, by rw [← mul_assoc, hu]⟩)
  let bf : A → A := fun x => Classical.choose (hex x)
  have hbf_spec : ∀ x : A, a * bf x = e * x := fun x => (Classical.choose_spec (hex x)).2
  have hbf_mem : ∀ x : A, bf x ∈ powImage a n := fun x => (Classical.choose_spec (hex x)).1
  let b : A := bf 1
  have hb_spec : a * b = e := by
    have h := hbf_spec 1
    rwa [mul_one] at h
  have hb_mem : b ∈ powImage a n := hbf_mem 1
  obtain ⟨ub, hub⟩ := (mem_powImage_iff a n b).mp hb_mem
  have hbH : b ∈ powImage a n := (mem_powImage_iff a n b).mpr ⟨ub, hub⟩
  have hbab : b * a * b = b := by
    have hmem : b * a * b ∈ powImage a n :=
      (mem_powImage_iff a n (b * a * b)).mpr
        ⟨ub * a * b, by rw [← mul_assoc, ← mul_assoc, hub]⟩
    have himg : a * (b * a * b) = a * b := by
      have h1 : a * (b * a * b) = a * b * (a * b) :=
        by rw [mul_assoc b a b, ← mul_assoc a b (a * b)]
      rw [h1, hb_spec, hee]
    exact hinj (b * a * b) b hmem hbH himg
  have hba : b * a = e := by
    have hmem : b * a ∈ powImage a n :=
      (mem_powImage_iff a n (b * a)).mpr ⟨ub * a, by rw [← mul_assoc, hub]⟩
    have himg : a * (b * a) = a * e := by rw [← mul_assoc, hb_spec, ← hcomm]
    exact hinj (b * a) e hmem heH himg
  exact ⟨b, n, hn, hbab, by rw [hb_spec, hba], by rw [pow_succ, mul_assoc, hb_spec, han_e]⟩

theorem drazin_iff_fitting (a : A) : FittingCriterion a :=
  ⟨fitting_of_drazin a, drazin_of_fitting a⟩

end SpectralTheory.Drazin.DrazinFitting
