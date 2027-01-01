module
public import BlueSkies.CoverageNextSharp

/-! The complete equality criterion for finite triple-row tables under
column deletion. Both positive-length and unrestricted cases are covered. -/
@[expose] public section
noncomputable section
namespace BlueSkies.CoverageScales.Triples
open Finset Duality Laws
open scoped Classical

variable {d q r m : ℕ} [NeZero d]

theorem equality (hd : 4 ≤ d) (hr : r < d) (size : 2*m=d*q+r) (strict : Bool) :
    (∃ (R : Type) (_ : Fintype R) (B : Table R d), Fintype.card R ≤ d+m ∧
     (∀ i, (B.E i).card ≤ 3) ∧ B.Local ∧
     (strict = true → ∀ x i, i ∈ B.E x → B.l x i < B.u x i) ∧
     B.optimum = floorQ d q r) ↔ Even d ∨ q=0 ∨ r=0 := by
  constructor
  · rintro ⟨R,fi,B,count,hw,hc,_,eq⟩
    exact (guarantee hd hr size count hw hc).2 eq
  intro h
  obtain ⟨S⟩ := schedule_exists hr size h
  obtain ⟨B,hc,hw,hp,le⟩ := S.witness hd hr
  have count : Fintype.card S.Row = d+m := by
    change Fintype.card (Fin d ⊕ S.Job) = _
    rw [Fintype.card_sum,Fintype.card_fin,S.jobs hr size]
  exact ⟨_,inferInstance,B,count.le,hw,hc,fun _ x i _ => hp x i,
    le.antisymm (guarantee hd hr size count.le hw hc).1⟩

/-! An explicit improvement when equality is impossible. -/

def scale (q : ℕ) : ℝ := ((q:ℝ)+1)*(q+2)

def penalty (q : ℕ) := 1/(4*(scale q)^2)

theorem penalty_le (q : ℕ) : 2*penalty q ≤ 1/scale q := by
  have hn : 0 < scale q := by unfold scale; positivity
  have le : 1 ≤ scale q := by unfold scale; nlinarith [(show 0 ≤ (q:ℝ) by positivity)]
  unfold penalty
  field_simp
  linarith

theorem discrete_gap {t : ℕ} (bad : ¬ (t=q ∨ t=q+1)) :
    2*penalty q ≤ linear q t - f t := by
  have gap : linear q t - f t = (((t:ℝ)-q)*((t:ℝ)-(q+1)))/(((t:ℝ)+1)*scale q) := by
    unfold scale linear f
    field_simp
    ring
  have hn : 0 < scale q := by unfold scale; positivity
  have le : (q:ℝ)+2 ≤ scale q := by unfold scale; nlinarith [(show 0 ≤ (q:ℝ) by positivity)]
  have pos : 0 ≤ (q:ℝ) := by positivity
  have num : (t:ℝ)+1 ≤ scale q * (((t:ℝ)-q)*((t:ℝ)-(q+1))) := by
    by_cases h : t < q
    · have h' : (t:ℝ)+1 ≤ q := by exact_mod_cast h
      have m : 1 ≤ ((t:ℝ)-q)*((t:ℝ)-(q+1)) := by nlinarith [sq_nonneg ((t:ℝ)-q)]
      linarith [le_mul_of_one_le_right hn.le m]
    have h' : (q:ℝ)+2 ≤ t := by exact_mod_cast (show q+2 ≤ t by omega)
    have m : (t:ℝ)-q ≤ ((t:ℝ)-q)*((t:ℝ)-(q+1)) :=
      le_mul_of_one_le_right (by linarith) (by linarith)
    have a := mul_le_mul_of_nonneg_left m hn.le
    have b := mul_le_mul_of_nonneg_right le (show 0 ≤ (t:ℝ)-q by linarith)
    have c := mul_nonneg pos (show 0 ≤ (t:ℝ)-q-2 by linarith)
    nlinarith only [a,b,c,h',pos]
  rw [gap]
  unfold penalty
  field_simp
  linarith

variable {J : Type} [Fintype J] (c a : J → Fin d)

omit [NeZero d] in
theorem err_single (v : J → ℝ) (j : J) (b : ℝ) :
    (v j-b)^2 ≤ err c v (c j) b := by
  simpa only [err,eq_self,↓reduceIte] using single_le_sum
    (f:=fun k => if c k=c j then (v k-b)^2 else 0)
    (fun _ _ => by split; exact sq_nonneg _; exact le_rfl) (mem_univ j)

omit [NeZero d] in
theorem cross_gap (v : J → ℝ) (balanced : ∀ i, deg c a i = q ∨ deg c a i = q+1)
    (j : J) (ne : deg c a (c j) ≠ deg c a (a j)) :
    2*penalty q ≤ ∑ i, deficit c a v i := by
  have sub := sum_le_sum_of_subset_of_nonneg (subset_univ {c j,a j})
    (f:=deficit c a v) (fun i _ _ => deficit_nn c a v i)
  rw [sum_pair (show c j ≠ a j from fun e => ne (congrArg _ e))] at sub
  have save (i : Fin d) (p : J → Fin d) (hp : p = c ∨ p = a) (e : p j=i) :
      (v j-unitPrice (deg c a i))^2 ≤ deficit c a v i := by
    subst i
    apply (err_single p v j _).trans
    unfold deficit
    rcases hp with eq|eq <;> rw [eq]
    · exact (le_add_of_nonneg_left (sq_nonneg _)).trans (le_add_of_nonneg_right (err_nn _ _ _ _))
    exact le_add_of_nonneg_left (add_nonneg (sq_nonneg _) (err_nn _ _ _ _))
  have values := (add_le_add (save (c j) c (.inl rfl) rfl) (save (a j) a (.inr rfl) rfl)).trans sub
  have both : 2*penalty q ≤ (v j-unitPrice q)^2+(v j-unitPrice (q+1))^2 := by
    have id : 2*penalty q = (unitPrice q - unitPrice (q+1))^2/2 := by
      unfold penalty scale unitPrice
      push_cast
      field_simp
      ring
    rw [id]
    nlinarith only [sq_nonneg (2*v j-unitPrice q-unitPrice (q+1))]
  rcases balanced (c j) with e|e <;> rcases balanced (a j) with h|h <;>
    first | exact (ne (e.trans h.symm)).elim | (rw [e,h] at values; linarith only [both,values])

theorem mass_gap [LinearOrder J] (hd : 4 ≤ d) (hr : r < d)
    (size : 2*Fintype.card J ≤ d*q+r) (odd : ¬ Even d) (hq : q ≠ 0) (rem : r ≠ 0)
    (adj : ∀ j, c j+1 = a j ∨ a j+1 = c j)
    {v : J → ℝ} (sol : Solves (entry c a) v) :
    (∑ j, v j) + penalty q ≤ F d q r := by
  have nn : 0 ≤ ∑ i, deficit c a v i := sum_nonneg fun i _ => deficit_nn c a v i
  have le : ∀ i, 0 ≤ linear q (deg c a i)-f (deg c a i) :=
    fun i => sub_nonneg.mpr (smooth q _).1
  have good := sum_nonneg (s:=univ) (fun i _ => le i)
  have den : 0 < scale q := by unfold scale; positivity
  have loss : 0 ≤ ((d:ℝ)*q+r-2*(Fintype.card J:ℝ))/scale q :=
    div_nonneg (sub_nonneg.mpr (by exact_mod_cast size)) den.le
  have eq : 2*(F d q r - ∑ j, v j) =
      ((d:ℝ)*q+r-2*(Fintype.card J:ℝ))/scale q +
      (∑ i, (linear q (deg c a i)-f (deg c a i))) + ∑ i, deficit c a v i := by
    rw [deficit_sum c a sol,sum_sub_distrib,linear_sum c a q r]
    unfold scale
    ring
  rcases size.eq_or_lt with hs|hs
  · by_cases bal : ∀ i, deg c a i = q ∨ deg c a i = q+1
    · have bad : ¬ ∀ j, deg c a (c j) = deg c a (a j) := by
        intro regular
        rcases equality_only c a hd adj hr hs bal regular with e|e|e <;> contradiction
      obtain ⟨j,hj⟩ := not_forall.mp bad
      linarith only [eq,good,loss,cross_gap c a v bal j hj]
    obtain ⟨i,hi⟩ := not_forall.mp bal
    have worse := (discrete_gap hi).trans (single_le_sum (f:=fun i => linear q (deg c a i)-f (deg c a i))
      (fun i _ => le i) (mem_univ i))
    linarith only [nn,eq,loss,worse]
  have better : 1 ≤ (d:ℝ)*q+r-2*(Fintype.card J:ℝ) := by
    rw [le_sub_iff_add_le]
    exact_mod_cast (show 1+2*Fintype.card J ≤ d*q+r by omega)
  have worse := (penalty_le q).trans (div_le_div_of_nonneg_right better den.le)
  linarith only [nn,good,eq,worse]

theorem odd_guarantee {R : Type} [Fintype R] {B : Table R d}
    (hd : 4 ≤ d) (hr : r < d) (size : 2*m = d*q+r)
    (count : Fintype.card R ≤ d+m) (hw : ∀ i, (B.E i).card ≤ 3) (hc : B.Local)
    (odd : ¬ Even d) (hq : q ≠ 0) (rem : r ≠ 0) :
    1-1/(2*(d:ℝ)-F d q r + penalty q) ≤ B.optimum := by
  rw [B.unrestricted.1]
  have pos := add_pos (F_pos_den (q:=q) hr)
    (show 0 < penalty q by unfold penalty scale; positivity)
  by_cases fit : B.Fit
  · exact Table.bound_Q (one_div_pos.mpr pos).le (Table.fit_admits fit (one_div_pos.mpr pos).le)
  obtain ⟨e,⟨C⟩⟩ := Table.cycle_exists (by omega) hc fit
  have width (i : R) : ((B.reorder e).E i).card ≤ 3 := by
    rw [B.reorder_width e]
    exact hw i
  obtain ⟨c,a,v,adj,hv,law⟩ := compress C hd width
  have sz : 2*Fintype.card (Index C) ≤ d*q+r := by have := rows_le C; omega
  have better := mass_gap c a hd hr sz odd hq rem adj hv
  have den : 2*(d:ℝ)-F d q r + penalty q ≤ total d v := by unfold total; linarith
  exact (sub_le_sub_left (one_div_le_one_div_of_le pos den) 1).trans
    (Table.bound_Q (one_div_pos.mpr (total_pos hv)).le (B.unorder e law))

end BlueSkies.CoverageScales.Triples
