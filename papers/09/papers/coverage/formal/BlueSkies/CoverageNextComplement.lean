module
public import BlueSkies.CoverageNextMinimum

/-! Elementary existence and uniqueness for the nonnegative linear
complementarity problem used for triples. Minimise the distance to the
projected update on a cube and apply strict contraction. -/
@[expose] public section
noncomputable section
namespace BlueSkies.CoverageScales.Triples
open Finset Duality Laws
open scoped Classical

variable {J : Type} [Fintype J]

def mul (A : J → J → ℝ) (v : J → ℝ) (j : J) := ∑ k, A j k * v k

def ss (v : J → ℝ) := ∑ j, v j ^ 2

def step (A : J → J → ℝ) (e : ℝ) (v : J → ℝ) (j : J) :=
  max 0 (v j + e * (1-mul A v j))

def Solves (A : J → J → ℝ) (v : J → ℝ) :=
  ∀ j, 0 ≤ v j ∧ 1 ≤ mul A v j ∧ (0 < v j → mul A v j = 1)

theorem solves_iff {A : J → J → ℝ} {v : J → ℝ} {e : ℝ} (he : 0 < e) :
    Solves A v ↔ step A e v = v := by
  constructor
  · intro h
    funext j
    obtain ⟨hn,hl,hp⟩ := h j
    unfold step
    rcases hn.eq_or_lt with hv|hv
    · rw [←hv,zero_add]
      exact max_eq_left (mul_nonpos_of_nonneg_of_nonpos he.le (sub_nonpos.mpr hl))
    · rw [hp hv,sub_self,mul_zero,add_zero,max_eq_right hn]
  intro h j
  have x := congrFun h j
  unfold step at x
  have hn := (le_max_left _ _).trans_eq x
  have hl := (le_max_right _ _).trans_eq x
  refine ⟨hn,?_,?_⟩
  · by_contra! h
    linarith [mul_pos he (sub_pos.mpr h)]
  intro hv
  have p := (max_choice _ _).resolve_left (show ¬ max 0 (v j + e * (1-mul A v j)) = 0 by
    rw [x]; exact hv.ne')
  have aux : e * (1-mul A v j) = 0 := by linarith
  exact (sub_eq_zero.mp ((mul_eq_zero.mp aux).resolve_left he.ne')).symm

private theorem clip (a b : ℝ) : (max 0 a - max 0 b)^2 ≤ (a-b)^2 := by
  rcases le_total 0 a with h|h <;> rcases le_total 0 b with g|g
  · rw [max_eq_right h,max_eq_right g]
  · rw [max_eq_right h,max_eq_left g]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos h g]
  · rw [max_eq_left h,max_eq_right g]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h g]
  · rw [max_eq_left h,max_eq_left g]
    nlinarith

theorem shrink {A : J → J → ℝ}
    (strong : ∀ v, ss v ≤ ∑ j, v j * mul A v j) {e : ℝ}
    (he : 0 < e) (hb : e * (∑ j, ss (A j)) ≤ 1)
    {x y : J → ℝ} (hne : x ≠ y) : ss (step A e x-step A e y) < ss (x-y) := by
  let v := x-y
  have pos : 0 < ss v := by
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hne
    exact (sq_pos_of_ne_zero (sub_ne_zero.mpr hj)).trans_le
      (single_le_sum (f:=fun j => v j ^ 2) (fun i _ => sq_nonneg _) (mem_univ j))
  have norm : e * ss (mul A v) ≤ ss v := by
    calc
      _ ≤ e * ((∑ j, ss (A j)) * ss v) := by
        apply mul_le_mul_of_nonneg_left _ he.le
        rw [sum_mul]
        exact sum_le_sum fun j _ => sum_mul_sq_le_sq_mul_sq univ (A j) v
      _ ≤ _ := by rw [←mul_assoc]; exact mul_le_of_le_one_left pos.le hb
  calc
    _ ≤ ∑ j, (v j - e * mul A v j)^2 := by
      apply sum_le_sum
      intro j _
      have m : mul A v j = mul A x j - mul A y j := by
        simp only [v,mul,Pi.sub_apply,mul_sub,sum_sub_distrib]
      exact (clip _ _).trans_eq (by simp only [m,v,Pi.sub_apply]; ring)
    _ = ss v - 2*e*(∑ j, v j * mul A v j) + e*(e * ss (mul A v)) := by
      unfold ss
      simp only [mul_sum,←sum_sub_distrib,←sum_add_distrib]
      exact sum_congr rfl fun j _ => by ring
    _ < _ := by
      change _ < ss v
      linarith [mul_pos he pos,mul_le_mul_of_nonneg_left (strong v) he.le,
        mul_le_mul_of_nonneg_left norm he.le]

theorem complement {A : J → J → ℝ} (nn : ∀ i j, 0 ≤ A i j)
    (diag : ∀ i, 1 ≤ A i i) (strong : ∀ v, ss v ≤ ∑ j, v j * mul A v j) :
    ∃! v, Solves A v := by
  let b := ∑ j, ss (A j)
  let e := 1 / (1+b)
  have bn : 0 ≤ b := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have he : 0 < e := by unfold e; positivity
  have he1 : e ≤ 1 := by rw [show e = 1/(1+b) from rfl,div_le_iff₀ (by linarith : 0 < 1+b)]; linarith
  have hb : e * b ≤ 1 := by
    unfold e
    rw [div_mul_eq_mul_div,div_le_iff₀ (by linarith : 0 < 1+b)]
    linarith
  let S := Set.Icc (0 : J → ℝ) 1
  have keep {x : J → ℝ} (hx : x ∈ S) : step A e x ∈ S := by
    refine ⟨fun j => le_max_left _ _,fun j => max_le zero_le_one ?_⟩
    have lo : 0 ≤ x j := hx.1 j
    have hi : x j ≤ 1 := hx.2 j
    have le : x j ≤ mul A x j := by
      exact (le_mul_of_one_le_left lo (diag j)).trans
        (single_le_sum (f:=fun k => A j k * x k)
          (fun k _ => mul_nonneg (nn _ _) (hx.1 k)) (mem_univ j))
    change _ ≤ (1 : ℝ)
    nlinarith
  have cont : Continuous (fun x => ss (step A e x-x)) := by
    simp only [step,ss,mul,Pi.sub_apply]
    fun_prop
  have sn : S.Nonempty := ⟨0,le_rfl,zero_le_one⟩
  obtain ⟨v,hv,hmin⟩ := isCompact_Icc.exists_isMinOn sn cont.continuousOn
  have f : step A e v = v := by
    by_contra h
    exact (shrink strong he hb h).not_ge (hmin (keep hv))
  refine ⟨v,(solves_iff he).mpr f,?_⟩
  intro u hu
  by_contra h
  have a := shrink strong he hb h
  rw [(solves_iff he).mp hu,f] at a
  exact (lt_irrefl _ a)

end BlueSkies.CoverageScales.Triples
