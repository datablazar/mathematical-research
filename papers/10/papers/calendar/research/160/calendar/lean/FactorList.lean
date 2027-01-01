module

public import Spectrum
public import TailOrder
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FieldSimp

/-!
# From the finite product to the kernel

Each pair contributes the same positive scale and a factor evaluated at a
common argument. The scale appears once per pair, including unit cosines.
-/

@[expose] public section
noncomputable section

namespace CalendarLaw
open Polynomial

theorem valid_ofFn {k : ℕ} {a : Fin k → ℝ} (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1) :
    Valid (List.ofFn a) := by
  intro t ht
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
  exact ha i

theorem eval_spectrum_ofFn {k : ℕ} (a : Fin k → ℝ) (x : ℝ) :
    (spectrum (List.ofFn a)).eval x = ∏ i, (1 + (1 - (a i)^2) * x) := by
  rw [spectrum, List.map_ofFn, Fin.prod_ofFn, eval_prod]
  simp

theorem factor_list {k : ℕ} {a : Fin k → ℝ} (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1)
    {s : ℝ} (hs : 0 < s) (v : ℝ) :
    (∏ i, (1 / Real.sqrt (1 + 2*s + (1 - (a i)^2)*s^2*(1 + v^2)) : ℝ)) =
      (1 / Real.sqrt (1 + 2*s))^k * kernel (spectrum (List.ofFn a)) s v := by
  have hscale : 0 < 1 + 2*s := by positivity
  have harg : 0 ≤ argument s v := by unfold argument; positivity
  have hfactor (i : Fin k) : 0 ≤ 1 + (1 - (a i)^2) * argument s v :=
    add_nonneg zero_le_one (mul_nonneg
      (sub_nonneg.mpr (pow_le_one₀ (ha i).1 (ha i).2)) harg)
  have split (i : Fin k) :
      1 + 2*s + (1 - (a i)^2)*s^2*(1 + v^2) =
        (1 + 2*s) * (1 + (1 - (a i)^2) * argument s v) := by
    unfold argument
    field_simp
  rw [kernel, eval_spectrum_ofFn, Real.sqrt_prod _ (fun i _ => hfactor i)]
  simp_rw [split, Real.sqrt_mul hscale.le, one_div, mul_inv]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_inv_distrib]

end CalendarLaw
