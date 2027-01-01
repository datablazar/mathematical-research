module
public import BlueSkies.Intervals

/-! Conflict probabilities in the normalised table. Missing edges have
artificial slack one, so a simplex point can never violate one. -/
@[expose] public section
noncomputable section
namespace BlueSkies.Slacks
open Geometry Intervals Labels Laws
open scoped Classical

variable {R : Type} {E : Mask R} {B : Bands R} {a : Vec}

def slack (E : Mask R) (B : Bands R) (a : Vec) (r : R) (i : Col) :=
  if Pair E r i then (a i - lo B r i) / (∑ j, a j) else 1

theorem nonneg (n : Normal E B a) (r i) : 0 ≤ slack E B a r i := by
  unfold slack
  split
  · rename_i h
    exact div_nonneg (sub_nonneg.mpr (n.test r i h).1) n.pos.le
  · exact zero_le_one

theorem cycle_sum (a : Vec) (i : Col) : ∑ j, a j = a i + a (i+1) + a (i+2) := by
  rw [Fin.sum_univ_three]
  fin_cases i
  · rfl
  · change a 0+a 1+a 2 = a 1+a 2+a 0;ring
  · change a 0+a 1+a 2 = a 2+a 0+a 1;ring

theorem two (n : Normal E B a) (r i) :
    1 ≤ slack E B a r i + slack E B a r (i+1) := by
  by_cases p : Pair E r i
  case neg =>
    rw [slack,ite_eq_right p]
    exact le_add_of_nonneg_right (nonneg n _ _)
  by_cases q : Pair E r (i+1)
  case neg =>
    rw [show slack E B a r (i+1) = 1 by rw [slack,ite_eq_right q]]
    exact le_add_of_nonneg_left (nonneg n _ _)
  have h : Pair E r (i+2) := by rw [Pair,roll',←step i]; exact ⟨q.2,p.1⟩
  have hu := (n.test r _ h).2
  rw [slack,slack,ite_eq_left p,ite_eq_left q,←add_div,one_le_div n.pos,cycle_sum a i]
  unfold lo
  rw [step]
  unfold hi at hu
  rw [roll'] at hu
  linarith [B.ok r (i+1)]

theorem sep (n : Normal E B a) (r i k) (h : i ≠ k) :
    1 ≤ slack E B a r i + slack E B a r k := by
  rcases circle i k with e|e|e
  · exact (h e.symm).elim
  · rw [e]; exact two n _ _
  · rw [e,add_comm]
    simpa only [roll'] using two n r (i+2)

theorem anchor (n : Normal E B a) (i : Col) :
    ∃ r, Pair E r i ∧ slack E B a r i = 0 := by
  obtain ⟨r,h,e⟩ := n.achieves i
  exact ⟨r,h,by rw [slack,ite_eq_left h,e,sub_self,zero_div]⟩

def Core (E : Mask R) (B : Bands R) (a : Vec) (r : R) : Prop :=
  Full E r ∧ ∀ i, 0 < slack E B a r i

def clash (E : Mask R) (B : Bands R) (a : Vec) (r : R) (i : Col) (x : Angle) :=
  slack E B a r i < x.val i

theorem coord_le (x : Angle) (i : Col) : x.val i ≤ 1 :=
  (Finset.single_le_sum (f:=x.val) (fun k _ => x.property.1 k)
    (Finset.mem_univ i)).trans_eq x.property.2

theorem present {r : R} {i : Col} {x : Angle} (h : clash E B a r i x) : Pair E r i := by
  by_contra hn
  rw [clash,slack,ite_eq_right hn] at h
  exact h.not_ge (coord_le x i)

theorem disjoint (n : Normal E B a) (r : R) (x : Angle) (i : Col) :
    ¬ (clash E B a r i x ∧ clash E B a r (i+1) x) := by
  have e := x.property.2
  rw [cycle_sum _ i] at e
  rintro ⟨hi,hj⟩
  exact hj.not_ge (Triangle.single_conflict e (x.property.1 _) (two n r i) hi)

theorem only_one (n : Normal E B a) {r : R} (h : ¬ Core E B a r) :
    ∃ i, ∀ k x, clash E B a r k x → k = i := by
  by_cases f : Full E r
  · have he : ¬ ∀ i, 0 < slack E B a r i := fun e => h ⟨f,e⟩
    obtain ⟨i,hi⟩ := not_forall.mp he
    refine ⟨i,fun k x hc => ?_⟩
    by_contra hn
    unfold clash at hc
    linarith [coord_le x k,sep n r k i hn]
  · by_cases e : ∃ i, Pair E r i
    · obtain ⟨i,p⟩ := e
      refine ⟨i,fun k x hc => ?_⟩
      by_contra hn
      exact f (full_of_two (present hc) p hn)
    · exact ⟨0, fun k x hc => (e ⟨_,present hc⟩).elim⟩

/-- Reduced cost constraints stated directly on the original rows. -/
structure Admissible {I : Type} [Fintype I] (E : Mask R) (B : Bands R) (a : Vec)
    (μ : Law I) (f : I → Angle) (L : ℝ) : Prop where
  coord : ∀ i, prob μ (fun t => 0 < (f t).val i) ≤ 2*L
  row : ∀ r, Core E B a r → prob μ (fun t => ∃ i, clash E B a r i (f t)) ≤ 3*L

variable {I : Type} [Fintype I] {μ : Law I} {f : I → Angle} {L : ℝ}

theorem allocate (n : Normal E B a) (h : Admissible E B a μ f L) (r : R) :
    ∃ c : Coins Col, ∀ i,
      prob μ (fun t => clash E B a r i (f t)) * c.t i +
      prob μ (fun t => clash E B a r (i+2) (f t)) * (1-c.t (i+2)) ≤ L := by
  let F (i : Col) (t : I) := clash E B a r i (f t)
  let all (t : I) := ∃ i, F i t
  have hL : 0 ≤ L := by linarith [Laws.nonneg μ (fun t => 0 < (f t).val 0),h.coord 0]
  apply row_coins (a:=fun i => prob μ (F i)) (fun i => Laws.nonneg _ _)
  · intro i
    exact (Laws.mono μ (fun t e => (nonneg n r i).trans_lt (show F i t from e))).trans (h.coord i)
  · have hu : prob μ all ≤ 3*L := by
      by_cases e : Core E B a r
      · exact h.row r e
      obtain ⟨i,hi⟩ := only_one n e
      have hv : prob μ all ≤ prob μ (fun t => 0 < (f t).val i) := by
        apply Laws.mono
        rintro t ⟨k,hk⟩
        rw [← hi k _ hk]
        exact (nonneg n _ _).trans_lt hk
      linarith [h.coord i]
    apply le_trans _ hu
    apply disjoint_sum μ
    · rintro t (h0|h1|h2)
      · exact ⟨0,h0⟩
      · exact ⟨1,h1⟩
      · exact ⟨2,h2⟩
    · intro t
      exact ⟨disjoint n r (f t) 0,disjoint n r (f t) 1,
        fun e => disjoint n r (f t) 2 ⟨e.2,e.1⟩⟩

/-- Produce column potentials from any simplex draw. -/
theorem draw (n : Normal E B a) (x : Angle) :
    ∃ y : Vec, ∀ r i, Pair E r i → ¬clash E B a r i x →
       lo B r i ≤ diff y i ∧ diff y i ≤ hi B r i := by
  let S := ∑ i, a i
  let d (i) := a i - x.val i * S
  have e : (∑ i, d i) = 0 := by
    unfold d
    rw [Finset.sum_sub_distrib,←Finset.sum_mul,x.property.2,one_mul]
    exact sub_self _
  obtain ⟨y,hy⟩ := integrate e
  refine ⟨y,fun r i h hc => ?_⟩
  rw [hy]
  unfold d S
  rw [clash,slack,ite_eq_left h,not_lt] at hc
  exact ⟨by linarith [(le_div_iff₀ n.pos).mp hc],
    (sub_le_self _ (mul_nonneg (x.property.1 i) n.pos.le)).trans (n.test r i h).2⟩

theorem sufficient [Fintype R] (n : Normal E B a) (h : Admissible E B a μ f L) :
    Covered E B L := by
  choose c hc using allocate n h
  choose y hy using fun t => draw n (f t)
  let C : Coins (R × Col) := ⟨fun p => (c p.1).t p.2, fun p => (c p.1).ok p.2⟩
  let ν := toss C
  let J := I × (R × Col → Bool)
  let drop (t : J) (r : R) (i : Col) :=
    (clash E B a r i (f t.1) ∧ t.2 (r,i) = true) ∨
    (clash E B a r (i+2) (f t.1) ∧ t.2 (r,i+2) = false)
  have ex (t : J) (r : R) : ∃ x, ∀ i, E r i ∧ ¬ drop t r i → Inside B r i x (y t.1) := by
    apply intersect
    rintro i ⟨pi,hi⟩ ⟨pj,hj⟩
    apply hy _ r i ⟨pi,pj⟩
    intro he
    cases hb : t.2 (r,i) with
    | true => exact hi (.inl ⟨he,hb⟩)
    | false => apply hj; apply Or.inr; rw [roll]; exact ⟨he,hb⟩
  choose x hx using ex
  refine ⟨J,inferInstance,extend μ ν,x,fun t => y t.1,fun r i hi => ?_⟩
  have hmiss : prob (extend μ ν) (fun t => ¬ Inside B r i (x t r) (y t.1)) ≤
      prob (extend μ ν) (fun t => drop t r i) :=
    Laws.mono _ (fun t e => by by_contra hn; exact e (hx _ _ _ ⟨hi,hn⟩))
  let F (k : Col) (t : I) := clash E B a r k (f t)
  let G (k : Col) (b : Bool) (g : R × Col → Bool) := g (r,k) = b
  apply hmiss.trans
  apply le_trans (Laws.union (extend μ ν)
    (B:=fun t => F i t.1 ∧ G i true t.2)
    (C:=fun t => F (i+2) t.1 ∧ G (i+2) false t.2) (fun t ht => ht))
  rw [factor μ ν (F i) (G i true),factor μ ν (F (i+2)) (G (i+2) false)]
  unfold G ν
  rw [toss_marginal,toss_marginal]
  exact hc r i

theorem project (n : Normal E B a) (y : Vec) :
    ∃ x : Angle, ∀ r i, clash E B a r i x → diff y i < lo B r i := by
  let v (i) := (a i - diff y i)/(∑ j,a j)
  have hv : v 0 + v 1 + v 2 = 1 := by
    rw [←Fin.sum_univ_three v]
    simp only [v,div_eq_mul_inv,←Finset.sum_mul,Finset.sum_sub_distrib,sum_diff,sub_zero]
    exact mul_inv_cancel₀ n.pos.ne'
  obtain ⟨i,j,k,hi,hj,hk,he,h⟩ := Triangle.project hv
  let x : Angle := ⟨![i,j,k],by
    constructor
    · intro t; fin_cases t
      · exact hi
      · exact hj
      · exact hk
    · rw [Fin.sum_univ_three]; exact he⟩
  have h' (t : Col) (s : ℝ) (hs : 0 ≤ s) (hx : s < x.val t) : s < v t := by
    fin_cases t
    · exact (h s hs).1 hx
    · exact (h s hs).2.1 hx
    · exact (h s hs).2.2 hx
  refine ⟨x,fun r t hc => ?_⟩
  have hd := h' t _ (nonneg n r t) hc
  unfold v at hd; rw [slack,ite_eq_left (present hc),div_lt_div_iff_of_pos_right n.pos] at hd
  linarith

theorem necessary (n : Normal E B a) (h : Covered E B L) :
    ∃ (I : Type) (_ : Fintype I) (μ : Law I) (f : I → Angle), Admissible E B a μ f L := by
  obtain ⟨I,fi,μ,x,y,hx⟩ := h
  choose f hf using fun t => project n (y t)
  let bad (r : R) (k : Col) (t : I) := ¬ Inside B r k (x t r) (y t)
  have hit (r i t) (hc : clash E B a r i (f t)) : bad r i t ∨ bad r (i+1) t := by
    by_contra! hn
    unfold bad at hn
    simp only [not_not] at hn
    exact (hf t r i hc).not_ge (bounds hn.1 hn.2).1
  refine ⟨I,fi,μ,f,?_,?_⟩
  · intro i
    obtain ⟨r,he,hz⟩ := anchor n i
    apply le_trans (Laws.union μ (B:=bad r i) (C:=bad r (i+1)) (fun t ht =>
      hit r i t (by rw [clash,hz]; exact ht)))
    unfold bad
    linarith [hx r i he.1,hx r _ he.2]
  · intro r hr
    apply le_trans (triple_union μ (B:=bad r 0) (C:=bad r 1) (D:=bad r 2) ?_)
    · unfold bad
      linarith [hx r 0 (hr.1 0),hx r 1 (hr.1 1),hx r 2 (hr.1 2)]
    · rintro t ⟨i,hc⟩
      have hb := hit r i t hc
      fin_cases i
      · change bad r 0 t ∨ bad r 1 t at hb; tauto
      · change bad r 1 t ∨ bad r 2 t at hb; tauto
      · change bad r 2 t ∨ bad r 0 t at hb; tauto

/-- An exact, finite-support version of the reduction for any table,
including all repeated pairs and one-cell rows. -/
theorem equivalent [Fintype R] (n : Normal E B a) (L : ℝ) :
    Covered E B L ↔ ∃ (I : Type) (_ : Fintype I) (μ : Law I) (f : I → Angle),
      Admissible E B a μ f L := by
  refine ⟨necessary n,?_⟩
  rintro ⟨_,_,_,_,h⟩
  exact sufficient n h

end BlueSkies.Slacks
