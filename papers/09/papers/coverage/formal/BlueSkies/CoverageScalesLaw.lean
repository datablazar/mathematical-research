module
public import BlueSkies.CoverageScales
public import Mathlib.Algebra.BigOperators.Field

/-! A common finite simplex law. Only cyclic successor pairs are needed.
The proof counts all the draws on which each Hall test can fail. -/
@[expose] public section
noncomputable section
namespace BlueSkies.CoverageScales
open Finset Duality Laws
open scoped Classical

variable {d w a M : ℕ} [NeZero d]

def Hit (A : Finset (Fin d)) (s x : Fin d → ℝ) := ∃ i ∈ A, s i < x i

structure Scales (h : Fin M → ℝ) : Prop where
  pos : ∀ j, 0 < h j
  half : ∀ j, h j ≤ 1/2
  sorted : StrictMono h

/-- The scale list may also contain levels belonging to other rows. -/
structure Row (w : ℕ) (h : Fin M → ℝ) (J : Finset (Fin d)) (s : Fin d → ℝ) : Prop where
  width : (boundary J).card ≤ w
  nn : ∀ i ∈ J, 0 ≤ s i
  sep : ∀ i ∈ J, ∀ k ∈ J, i ≠ k → 1 ≤ s i + s k
  level : 2 ≤ J.card → (∀ i ∈ J, 0 < s i) →
    ∃ l, (∀ i ∈ J, h l ≤ s i) ∧ (h l = 1/2 ∨ ∃ i ∈ J, h l = s i)

def Hall {X : Type} [Fintype X] (μ : Law X) (f : X → Fin d → ℝ)
    (J : Finset (Fin d)) (s : Fin d → ℝ) (L : ℝ) :=
  ∀ A ⊆ J, prob μ (fun x => Hit A s (f x)) ≤ L * (boundary A).card

def vertex (i k : Fin d) : ℝ := if i=k then 1 else 0

def splitPoint (t : ℝ) (i k : Fin d) : ℝ :=
  t * vertex i k + (1-t)*vertex (i+1) k

abbrev Draw (d M : ℕ) := Fin d ⊕ (Fin M × Fin d)

def draw (h : Fin M → ℝ) : Draw d M → Fin d → ℝ :=
  Sum.elim vertex fun z => splitPoint (h z.1) z.2

omit [NeZero d] in
theorem vertex_mem (i : Fin d) : vertex i ∈ simplex (Fin d) := point_mem i

theorem draw_mem {h : Fin M → ℝ} (t : Scales h) (z : Draw d M) :
    draw h z ∈ simplex (Fin d) := by
  rcases z with i|⟨j,i⟩
  · exact vertex_mem i
  · exact convex_simplex _ (vertex_mem i) (vertex_mem (i+1))
      (t.pos j).le (by linarith [t.half j]) (by ring)

def mass (w a : ℕ) : Draw d M → ℝ :=
  Sum.elim (fun _ => U w a M) (fun z => V w a * W a z.1)

omit [NeZero d] in
theorem mass_sum (d w a M : ℕ) :
    (∑ z : Draw d M, mass w a z) = D d w a M := by
  simp only [Draw,Fintype.sum_sum_type,Fintype.sum_prod_type,mass,Sum.elim_inl,Sum.elim_inr,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum]
  unfold U D V Z
  ring

def mixture (sz : Size d w a) (M : ℕ) : Law (Draw d M) where
  p z := mass w a z / D d w a M
  ok := by
    refine ⟨fun z => div_nonneg ?_ (D_pos sz M).le,?_⟩
    · rcases z with i|⟨j,i⟩
      · exact U_nonneg sz
      · exact mul_nonneg (V_nonneg sz) (W_pos sz.lower j).le
    · rw [← sum_div,mass_sum,div_self (D_pos sz M).ne']

omit [NeZero d] in
theorem raw_mass (w a : ℕ) (P : Draw d M → Prop) :
    (∑ z, mass w a z * bit (P z)) =
      U w a M * (∑ i, bit (P (.inl i))) +
      V w a * (∑ j, W a j * (∑ i, bit (P (.inr (j,i))))) := by
  simp only [Draw,Fintype.sum_sum_type,Fintype.sum_prod_type,mass,Sum.elim_inl,Sum.elim_inr,
    mul_assoc,← mul_sum]

omit [NeZero d] in
theorem mixture_bound (sz : Size d w a) (P : Draw d M → Prop) {u v x : ℝ}
    (hu : (∑ i, bit (P (.inl i))) ≤ u)
    (hv : (∑ j, W a j * (∑ i, bit (P (.inr (j,i))))) ≤ v)
    (hb : U w a M * u + V w a * v ≤ T a M * x) :
    prob (mixture sz M) P ≤ rate d w a M * x := by
  simp only [prob,mixture,rate,div_mul_eq_mul_div,← sum_div]
  apply (div_le_div_iff_of_pos_right (D_pos sz M)).mpr
  rw [raw_mass]
  exact (add_le_add (mul_le_mul_of_nonneg_left hu (U_nonneg sz))
    (mul_le_mul_of_nonneg_left hv (V_nonneg sz))).trans hb

omit [NeZero d] in
theorem count_bound (A : Finset (Fin d)) (P : Fin d → Prop) (f : Equiv.Perm (Fin d))
    (hp : ∀ i, P i → f i ∈ A) :
    (∑ i, bit (P i)) ≤ (A.card:ℝ) := by
  have e : (∑ i, bit (i ∈ A)) = (A.card:ℝ) := by
    calc
      _ = ∑ i ∈ (univ.filter (fun i => i ∈ A)), (1:ℝ) := by
        rw [sum_filter]
        refine sum_congr rfl ?_
        intro i _
        by_cases h : i ∈ A <;> simp [h]
      _ = _ := by simp
  rw [← e,← Equiv.sum_comp f (fun i => bit (i ∈ A))]
  apply sum_le_sum
  intro i _
  by_cases hi : P i
  · rw [yes hi,yes (hp i hi)]
  · rw [no hi]
    exact nn _

theorem count_pair (k : Fin d) (P : Fin d → Prop)
    (hp : ∀ i, P i → k = i ∨ k = i+1) :
    (∑ i, bit (P i)) ≤ 2 := by
  have h : ({k,k-1} : Finset (Fin d)).card ≤ 2 := by
    exact (card_insert_le _ _).trans (by simp)
  refine (count_bound {k,k-1} P (Equiv.refl _) ?_).trans (by exact_mod_cast h)
  intro i hi
  rcases hp i hi with e|e <;> simp [e]

omit [NeZero d] in
theorem vertex_hits {i : Fin d} {A : Finset (Fin d)} {s : Fin d → ℝ}
    (hs : ∀ k ∈ A, 0 ≤ s k) (hit : Hit A s (vertex i)) : i ∈ A := by
  obtain ⟨k,hk,e⟩ := hit
  by_cases h : i = k
  · rwa [h]
  · simp [vertex,h] at e
    exact (e.not_ge (hs _ hk)).elim

theorem succ_ne (hd : 3 ≤ d) (i : Fin d) : i+1 ≠ i := by
  intro h
  have e : (1 : Fin d) = 0 := add_left_cancel (show i+1 = i+0 by simpa using h)
  have h1 := congrArg Fin.val e
  rw [Fin.val_one',Nat.mod_eq_of_lt (by omega),Fin.val_zero] at h1
  omega

theorem split_cases (hd : 3 ≤ d) (t : ℝ) (i k : Fin d) :
    (k = i ∧ splitPoint t i k = t) ∨ (k = i+1 ∧ splitPoint t i k = 1-t) ∨
      splitPoint t i k = 0 := by
  by_cases e : k=i
  · exact .inl ⟨e,by simp [splitPoint,vertex,e,succ_ne hd i]⟩
  by_cases b : k=i+1
  · exact .inr (.inl ⟨b,by simp [splitPoint,vertex,b,(succ_ne hd i).symm]⟩)
  · exact .inr (.inr (by simp [splitPoint,vertex,Ne.symm e,Ne.symm b]))

theorem axis (sz : Size d w a) (h : Fin M → ℝ) (k : Fin d) :
    prob (mixture sz M) (fun z => 0 < draw h z k) ≤ rate d w a M * 2 := by
  apply mixture_bound sz _ (u:=1) (v:=Z a M*2)
  · refine (count_bound {k} _ (Equiv.refl _) ?_).trans (by simp)
    intro i hi
    by_contra hn
    have e : i ≠ k := by simpa using hn
    simp [draw,vertex,e] at hi
  · rw [Z,sum_mul]
    refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (W_pos sz.lower j).le
    apply count_pair k
    intro i hi
    change 0 < splitPoint (h j) i k at hi
    rcases split_cases sz.dim (h j) i k with h₁|h₁|h₁
    · exact .inl h₁.1
    · exact .inr h₁.1
    · exact (hi.ne' h₁).elim
  · unfold U V T
    exact le_of_eq (by ring)

end BlueSkies.CoverageScales
