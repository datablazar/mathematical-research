module
public import BlueSkies.CoverageNextBundle

/-! A weighted square bound within one bundle. Integral multiplicities
give the sharp first term in the expansion after summing. -/
@[expose] public section
noncomputable section
namespace BlueSkies.CoverageScales.Triples.OddCycle
open Finset Duality Laws
open scoped Classical

variable {d p k s : ℕ} {J : Type} [Fintype J]


theorem integer_gap (pk : k=p+1 ∨ p=k+1) (n : ℕ) {c : ℝ} (hc : 0 < c) :
    diff p k*((n:ℝ)-p) / (k+c) ≤ ((n:ℝ)-p)^2 / (n+c) := by
  have product : 0 ≤ ((n:ℝ)-p)*(n-k) := by
    rcases le_or_gt n p with h|h
    · by_cases hn : n=p
      · simp [hn]
      exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (by exact_mod_cast h))
        (sub_nonpos.mpr (by exact_mod_cast (by omega : n ≤ k)))
    exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast h.le))
      (sub_nonneg.mpr (by exact_mod_cast (by omega : k ≤ n)))
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  unfold diff
  linarith only [mul_nonneg product (by positivity : 0 ≤ p+c)]

theorem single_bundle (f : J → Fin d) (v : J → ℝ) (b : ℝ) (p : ℕ)
    {c : ℝ} (hc : 0 < c) (i : Fin d) :
    ((count f i:ℝ)-p)^2/(count f i+c)*b^2 ≤ (wt f v i-p*b)^2/c + err f v i b := by
  set x := wt f v i-p*b
  set n := (count f i:ℝ)
  let u := (n-p)*b/(n+c)
  have nn : 0 ≤ n := Nat.cast_nonneg _
  have first : 2*u*x - c*u^2 ≤ x^2/c := by
    apply (le_div_iff₀ hc).mpr
    linarith only [sq_nonneg (x-c*u)]
  have second : 2*u*(n*b-wt f v i) - n*u^2 ≤ err f v i b := by
    have h := err_nn f v i (b-u)
    rw [err_value] at h ⊢
    unfold n
    linarith only [h]
  have eq : (n-p)^2/(n+c)*b^2 = 2*u*x - c*u^2 + (2*u*(n*b-wt f v i) - n*u^2) := by
    unfold u x
    field_simp
    ring
  exact eq.le.trans (add_le_add first second)

theorem sum_bundles (pk : k=p+1 ∨ p=k+1) (f : J → Fin d) (v : J → ℝ)
    {c : ℝ} (hc : 0 < c) :
    diff p k*((Fintype.card J:ℝ)-d*p)/(k+c)*(b p)^2 ≤
      (∑ i, (wt f v i - p*b p)^2)/c + ∑ j, (v j-b p)^2 := by
  have single (i : Fin d) :=
    (mul_le_mul_of_nonneg_right (integer_gap pk (count f i) hc) (sq_nonneg (b p))).trans
      (single_bundle f v (b p) p hc i)
  have he : ∑ i, err f v i (b p) = ∑ j, (v j-b p)^2 := by
    unfold err
    rw [sum_comm]
    simp
  have count_eq : ∑ i, (count f i:ℝ) = Fintype.card J := by exact_mod_cast count_sum f
  have h := sum_le_sum (s:=univ) (fun i _ => single i)
  simpa only [←sum_mul,←sum_div,←mul_sum,sum_sub_distrib,count_eq,sum_add_distrib,
    he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using h


end BlueSkies.CoverageScales.Triples.OddCycle
