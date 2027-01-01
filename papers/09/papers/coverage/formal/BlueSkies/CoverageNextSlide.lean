module
public import BlueSkies.CoverageNextCycleLower

/-! Dual prices on successive edge bundles. The recurrence is a strict
contraction on a compact interval preserved by both multiplicities. -/
@[expose] public section
noncomputable section
namespace BlueSkies.CoverageScales.Triples.OddCycle
open Finset Duality Laws
open scoped Classical

variable {d p k s : ℕ} {J : Type} [Fintype J]


def size (p k s : ℕ) (i : Fin d) := if i.val<s then k else p

def active (d s : ℕ) := univ.filter (fun i : Fin d => i.val<s)

theorem active_card (hs : s < d) : (active d s).card = s := by
  have mask : active d s = Iio (⟨s,hs⟩ : Fin d) := by ext; simp [active,Fin.lt_def]
  rw [mask, Fin.card_Iio]

theorem size_sum (h : Band d p k s) : ∑ i : Fin d, size p k s i = rows d p k s := by
  have hs : s < d := by have := h.small; omega
  have aux : ∑ i : Fin d, (size p k s i:ℝ) = rows d p k s := by
    have e (i : Fin d) : (size p k s i:ℝ) = p + (if i.val<s then (1:ℝ) else 0)*diff p k := by
      by_cases t : i.val<s <;> simp [t,size,diff]
    have seen : ∑ i : Fin d, (if i.val < s then (1:ℝ) else 0) = (s:ℝ) := by
      simp only [sum_boole]
      exact_mod_cast active_card hs
    simp only [e,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      ←sum_mul,seen,rows_eq h]
    ring
  exact_mod_cast aux

theorem size_range (h : Band d p k s) (i : Fin d) :
    (min p k:ℝ) ≤ size p k s i ∧ (size p k s i:ℝ) ≤ (min p k:ℝ)+1 := by
  have hk := h.near
  rw [size]
  split <;> constructor <;> norm_cast <;> omega

theorem min_bound (h : Band d p k s) : 1 ≤ (min p k:ℝ) := by
  have hp := h.positive
  have hk := h.active
  norm_cast
  omega

variable [NeZero d]

def slide (n : Fin d → ℕ) (v : Fin d → ℝ) (i : Fin d) :=
  ((n i:ℝ)/(n i+1))*(1-v (i-1))

theorem shrink (n : Fin d → ℕ) {x y : Fin d → ℝ} (hne : x ≠ y) :
    ∑ i, |slide n x i-slide n y i| < ∑ i, |x i-y i| := by
  have point (i : Fin d) : |slide n x i-slide n y i| =
      (n i:ℝ)/(n i+1)*|x (i-1)-y (i-1)| := by
    rw [slide,slide,←mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (n i:ℝ)/(n i+1)),
      sub_sub_sub_cancel_left,abs_sub_comm]
  have frac (i : Fin d) : (n i:ℝ)/(n i+1)<1 := by rw [div_lt_one (by positivity)];linarith
  conv_rhs => rw [←Equiv.sum_comp (Equiv.subRight (1:Fin d)) (fun i => |x i-y i|)]
  simp only [point,Equiv.subRight_apply]
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hne
  apply sum_lt_sum (fun i _ => mul_le_of_le_one_left (abs_nonneg _) (frac i).le)
  refine ⟨j+1,mem_univ _,?_⟩
  rw [add_sub_cancel_right]
  exact mul_lt_of_lt_one_left (abs_pos.mpr (sub_ne_zero.mpr hj)) (frac _)

structure Orbit (d p k s : ℕ) [NeZero d] where
  band : Band d p k s
  T : Fin d → ℝ
  lower : ∀ i, min (p:ℝ) k / (2*(min (p:ℝ) k+1)) ≤ T i
  upper : ∀ i, T i ≤ 1/2
  equation : ∀ i, T i = size p k s i * (1-T i-T (i-1))

theorem has_orbit (h : Band d p k s) : Nonempty (Orbit d p k s) := by
  let N := min (p:ℝ) k
  let n := size p k s (d:=d)
  have hp : 0 < N := zero_lt_one.trans_le (min_bound h)
  let l := N/(2*(N+1))
  let S := Set.Icc (fun _ : Fin d => l) (fun _ => (1:ℝ)/2)
  have sn : S.Nonempty := by
    refine ⟨_,le_refl _,fun _ => ?_⟩
    change l ≤ 1/2
    rw [show l = N/(2*(N+1)) from rfl,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have keep {v : Fin d → ℝ} (hv : v ∈ S) : slide n v ∈ S := by
    have bounds (i : Fin d) : l ≤ slide n v i ∧ slide n v i ≤ 1/2 := by
      have lo : N ≤ n i := (size_range h i).1
      have hi : (n i:ℝ) ≤ N+1 := (size_range h i).2
      have le : v (i-1) ≤ 1/2 := hv.2 _
      have ge : l ≤ v (i-1) := hv.1 _
      have hf : 0 ≤ (n i:ℝ)/(n i+1) := by positivity
      constructor
      · refine le_trans ?_ (mul_le_mul_of_nonneg_left
          (show 1/2 ≤ 1-v (i-1) by linarith) hf)
        unfold l
        field_simp
        linarith
      refine (mul_le_mul_of_nonneg_left (sub_le_sub_left ge 1) hf).trans ?_
      unfold l
      field_simp
      linarith
    exact ⟨fun i => (bounds i).1,fun i => (bounds i).2⟩
  have cont : Continuous (fun v => ∑ i, |slide n v i - v i|) := by
    unfold slide
    fun_prop
  obtain ⟨v,hv,hm⟩ := isCompact_Icc.exists_isMinOn sn cont.continuousOn
  have eq : slide n v = v := by
    by_contra e
    exact (shrink n e).not_ge (hm (keep hv))
  refine ⟨⟨h,v,hv.1,hv.2,fun i => ?_⟩⟩
  have e := congrFun eq i
  change v i = n i * _
  rw [slide,div_mul_eq_mul_div,div_eq_iff (by positivity)] at e
  linarith


end BlueSkies.CoverageScales.Triples.OddCycle
