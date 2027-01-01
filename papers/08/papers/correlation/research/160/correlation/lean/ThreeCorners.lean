import FaceDegree

/-! Five records forcing three distinct added corners. The two retained
pairs are (-5,4), (-3,6), followed by three independent unit squares. -/
noncomputable section
namespace PearsonCorners
open PearsonFace

abbrev Column := Fin 5 → ℝ

def D : Intervals (Fin 5) where
  lo := ![-5, -3, 0, 0, 0]
  hi := ![-5, -3, 1, 1, 1]
  valid i := by fin_cases i <;> norm_num
  fixed := ⟨0, 1, rfl, rfl, by norm_num⟩

def E : Intervals (Fin 5) where
  lo := ![4, 6, 0, 0, 0]
  hi := ![4, 6, 1, 1, 1]
  valid i := by fin_cases i <;> norm_num
  fixed := ⟨0, 1, rfl, rfl, by norm_num⟩

def additions (x y : Column) : List (ℝ × ℝ) :=
  [(x 2,y 2), (x 3,y 3), (x 4,y 4)]

def corners : List (ℝ × ℝ) := [(0,0), (0,1), (1,1)]

private def P (a b c : ℝ) := 5*(34+a^2+b^2+c^2)-(-8+a+b+c)^2
private def Q (d e f : ℝ) := 5*(52+d^2+e^2+f^2)-(10+d+e+f)^2
private def F (a b c d e f : ℝ) :=
  5*(-38+a*d+b*e+c*f)-(-8+a+b+c)*(10+d+e+f)

variable {x y : Column}

private theorem moments (hx : D.Allows x) (hy : E.Allows y) :
    bil (K (Fin 5)) x y = F (x 2) (x 3) (x 4) (y 2) (y 3) (y 4) ∧
    bil (K (Fin 5)) x x = P (x 2) (x 3) (x 4) ∧
    bil (K (Fin 5)) y y = Q (y 2) (y 3) (y 4) := by
  have h₀ := hx 0
  have h₁ := hx 1
  have g₀ := hy 0
  have g₁ := hy 1
  norm_num [D,E] at h₀ h₁ g₀ g₁
  have x₀ : x 0 = -5 := by linarith
  have x₁ : x 1 = -3 := by linarith
  have y₀ : y 0 = 4 := by linarith
  have y₁ : y 1 = 6 := by linarith
  simp [K_formula,Fin.sum_univ_succ,x₀,x₁,y₀,y₁,F,P,Q]
  constructor
  · ring
  constructor <;> ring

/-- The sign holds on the entire product, including every interior point. -/
theorem numerator (hx : D.Allows x) (hy : E.Allows y) :
    bil (K (Fin 5)) x y ≤ -86 := by
  have a := hx 2
  have b := hx 3
  have c := hx 4
  have d := hy 2
  have e := hy 3
  have f := hy 4
  norm_num [D,E] at a b c d e f
  rw [(moments hx hy).1,F]
  have nn := mul_nonneg (add_nonneg (add_nonneg a.1 b.1) c.1)
    (add_nonneg (add_nonneg d.1 e.1) f.1)
  linarith only [nn, a.1, b.1, c.1, d.2, e.2, f.2,
    mul_le_of_le_one_right a.1 d.2, mul_le_of_le_one_right b.1 e.2,
    mul_le_of_le_one_right c.1 f.2]

private theorem corners_value (hx : D.Allows x) (hy : E.Allows y)
    (h : (additions x y).Perm corners) : pearson x y = -101/126 := by
  have sx := (h.map Prod.fst).sum_eq
  have sy := (h.map Prod.snd).sum_eq
  have xx := (h.map (fun p => p.1^2)).sum_eq
  have yy := (h.map (fun p => p.2^2)).sum_eq
  have xy := (h.map (fun p => p.1*p.2)).sum_eq
  norm_num [additions,corners] at sx sy xx yy xy
  obtain ⟨hf,hp,hq⟩ := moments hx hy
  have f : bil (K (Fin 5)) x y = -101 := by
    rw [hf,F,show -38+x 2*y 2+x 3*y 3+x 4*y 4 = -37 by linarith only [xy],
      show -8+x 2+x 3+x 4 = -7 by linarith only [sx],
      show 10+y 2+y 3+y 4 = 12 by linarith only [sy]]
    norm_num
  have p : bil (K (Fin 5)) x x = 126 := by
    rw [hp,P,show -8+x 2+x 3+x 4 = -7 by linarith only [sx]]
    linarith only [xx]
  have q : bil (K (Fin 5)) y y = 126 := by
    rw [hq,Q,show 10+y 2+y 3+y 4 = 12 by linarith only [sy]]
    linarith only [yy]
  rw [pearson,ratio,f,p,q,←sq,Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 126)]

theorem witness : (-101/126 : ℝ) ∈ values D E := by
  let u : Column := ![-5,-3,0,0,1]
  let v : Column := ![4,6,0,1,1]
  have hu : D.Allows u := by intro i; fin_cases i <;> norm_num [D,u]
  have hv : E.Allows v := by intro i; fin_cases i <;> norm_num [E,v]
  exact ⟨u,v,hu,hv,(corners_value hu hv (List.Perm.refl _)).symm⟩

private theorem at_bound {A : Intervals (Fin 5)} (hx : A.Allows x)
    (h : IsEmpty (A.Free x)) (i : Fin 5) :
    x i = (A.lo i : ℝ) ∨ x i = (A.hi i : ℝ) := by
  rcases (hx i).1.eq_or_lt with eq | lo
  · exact .inl eq.symm
  rcases (hx i).2.eq_or_lt with eq | hi
  · exact .inr eq
  exact (h.false ⟨i,lo,hi⟩).elim

set_option maxHeartbeats 4000000 in
/-- All 64 labelled corner choices are checked, without assuming that
the columns have been sorted or that the additions are distinct. -/
private theorem classify {a b c d e f : ℝ}
    (ha : a=0 ∨ a=1) (hb : b=0 ∨ b=1) (hc : c=0 ∨ c=1)
    (hd : d=0 ∨ d=1) (he : e=0 ∨ e=1) (hf : f=0 ∨ f=1)
    (cut : 14*F a b c d e f ^ 2 < 9*P a b c*Q d e f) :
    [(a,d),(b,e),(c,f)].Perm corners := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;>
    rcases hd with rfl|rfl <;> rcases he with rfl|rfl <;> rcases hf with rfl|rfl <;>
    norm_num [P,Q,F] at cut
  all_goals
    first
    | exact .refl _
    | exact .swap _ _ _
    | exact .cons _ (.swap _ _ _)
    | exact .trans (.swap _ _ _) (.cons _ (.swap _ _ _))
    | exact .trans (.cons _ (.swap _ _ _)) (.swap _ _ _)
    | exact .trans (.swap _ _ _) (.trans (.cons _ (.swap _ _ _)) (.swap _ _ _))

private theorem maximizer (hx : D.Allows x) (hy : E.Allows y)
    (hm : IsGreatest (values D E) (pearson x y)) :
    (additions x y).Perm corners := by
  have hf : bil (K (Fin 5)) x y < 0 := by linarith only [numerator hx hy]
  have neg : bil (cross (D.design x) (E.design y)) (D.coord x) (E.coord y) < 0 := by
    rw [bil_cross, hx.represent, hy.represent]
    exact hf
  have hl := face_local hx hy hm
  have bx := at_bound hx (hl.no_free neg (D.fixed_base x).positive rfl)
  have by' := at_bound hy (hl.flip.no_free (by rwa [bil_flip]) (E.fixed_base y).positive rfl)
  have pos := mul_pos hx.scatter hy.scatter
  have hr : pearson x y < 0 := div_neg_of_neg_of_pos hf (Real.sqrt_pos.mpr pos)
  have sq : (pearson x y)^2 < 9/14 := by
    have a : 0 ≤ 101/126 - pearson x y := by linarith only [hr]
    linarith only [mul_nonneg (sub_nonneg.mpr (hm.2 witness)) a]
  obtain ⟨f,p,q⟩ := moments hx hy
  rw [pearson,ratio,div_pow,Real.sq_sqrt pos.le,div_lt_iff₀ pos,f,p,q] at sq
  apply classify
  · simpa [D] using bx 2
  · simpa [D] using bx 3
  · simpa [D] using bx 4
  · simpa [E] using by' 2
  · simpa [E] using by' 3
  · simpa [E] using by' 4
  linarith only [sq]

/-- Exact maximum over all independently chosen additions in the closed squares. -/
theorem maximum : IsGreatest (values D E) (-101/126) := by
  obtain ⟨r,hm⟩ := (endpoints D E).2
  obtain ⟨x,y,hx,hy,rfl⟩ := hm.1
  rwa [corners_value hx hy (maximizer hx hy hm)] at hm

/-- The six permutations of the specified three corners are precisely
the maximizers among all feasible pairs of real columns. -/
theorem maximizing_iff (hx : D.Allows x) (hy : E.Allows y) :
    pearson x y = -101/126 ↔ (additions x y).Perm corners := by
  exact ⟨fun e => maximizer hx hy (by rw [e]; exact maximum), corners_value hx hy⟩

#print axioms maximum
#print axioms maximizing_iff

end PearsonCorners
