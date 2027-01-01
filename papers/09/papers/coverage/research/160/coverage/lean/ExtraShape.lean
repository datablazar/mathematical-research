module
public import ExtraBase

/-! With two extra incidences, excluding a fork forces one doubled link.
The degree equations determine every link multiplicity on an odd cycle. -/
@[expose] public section
noncomputable section
namespace BlueSkies.CoverageScales.Triples.Extra
open Finset Duality Laws Thin
open scoped Classical

variable {J : Type} [Fintype J] [LinearOrder J] {d : ℕ} [NeZero d]
variable {c a : J → Fin d}

def link (c a : J → Fin d) (i : Fin d) : Finset J := star c a i ∩ star c a (i+1)

omit [Fintype J] [LinearOrder J] in
theorem next_ne (hd : 5 ≤ d) (i : Fin d) : i + 1 ≠ i := by
  apply add_ne_left.mpr
  intro h
  have e := congrArg Fin.val h
  rw [Fin.val_one',Nat.mod_eq_of_lt (by omega),Fin.val_zero] at e
  omega

omit [Fintype J] [LinearOrder J] in
theorem apart (hd : 5 ≤ d) (i : Fin d) : i-1 ≠ i+1 := by
  intro eq
  have h : (1:Fin d) + 1 = 0 := by
    apply add_left_cancel (a := i)
    rw [←add_assoc,←eq,sub_add_cancel,add_zero]
  have e := congrArg Fin.val h
  rw [Fin.val_add,Fin.val_one', Nat.mod_eq_of_lt (show 1 < d by omega),
    Nat.mod_eq_of_lt (show 1+1 < d by omega),Fin.val_zero] at e
  omega

theorem split_star (e : Frame c a) (hd : 5 ≤ d) (i : Fin d) :
    star c a i = link c a (i-1) ∪ link c a i ∧
    Disjoint (link c a (i-1)) (link c a i) := by
  unfold link
  rw [sub_add_cancel]
  constructor
  · ext j
    simp only [mem_union,mem_inter,Frame.ends]
    have h := e.adj j
    constructor
    · rintro (hj | hj)
      · rw [hj] at h
        rcases h with h|h
        · exact .inr ⟨.inl hj,.inr h.symm⟩
        exact .inl ⟨.inr (eq_sub_of_add_eq h),.inl hj⟩
      rw [hj] at h
      rcases h with h|h
      · exact .inl ⟨.inl (eq_sub_of_add_eq h),.inr hj⟩
      exact .inr ⟨.inr hj,.inl h.symm⟩
    rintro (h|h)
    · exact h.2
    exact h.1
  rw [disjoint_left]
  intro j hj hk
  have ne : i ≠ i-1 := fun g => next_ne hd (i-1) ((sub_add_cancel i 1).trans g)
  exact apart hd i (Frame.eq_other j (mem_inter.mp hj).2 (mem_inter.mp hj).1
    (mem_inter.mp hk).2 ne (next_ne hd i).symm)

theorem sum_links (e : Frame c a) (hd : 5 ≤ d) (i : Fin d) :
    (link c a (i-1)).card + (link c a i).card = deg c a i := by
  obtain ⟨s,g⟩ := split_star e hd i
  rw [←card_union_of_disjoint g,←s,e.card]

theorem build_fork (e : Frame c a) {i p k : Fin d} {s t : Finset J}
    (ip : i ≠ p) (ik : i ≠ k) (pk : p ≠ k)
    (hs : s ⊆ star c a p) (ht : t ⊆ star c a k)
    (dp : deg c a p = 2) (dk : deg c a k = 2)
    (hub : star c a i = s ∪ t) (ds : Disjoint s t)
    (two : s.card = 2) (one : t.card = 1) : Nonempty (Fork c a) := by
  have twin := eq_of_subset_of_card_le hs (by rw [e.card,dp,two])
  obtain ⟨u,v,uv,rfl⟩ := card_eq_two.mp two
  obtain ⟨x,rfl⟩ := card_eq_one.mp one
  have ux : u ≠ x := fun h => disjoint_left.mp ds (show u ∈ ({u,v}: Finset J) by simp) (mem_singleton.mpr h)
  have vx : v ≠ x := fun h => disjoint_left.mp ds (show v ∈ ({u,v}: Finset J) by simp) (mem_singleton.mpr h)
  exact ⟨⟨e,i,p,k,u,v,x,ip,ik,pk,uv,ux,vx,by rw [hub,insert_union,singleton_union],
    twin.symm,ht (mem_singleton_self _),.inr dk⟩⟩

theorem isolated_fork (e : Frame c a) (hd : 5 ≤ d) (i : Fin d)
    (hi : deg c a i = 3) (hl : deg c a (i-1) = 2) (hr : deg c a (i+1) = 2) :
    Nonempty (Fork c a) := by
  have ls : link c a (i-1) ⊆ star c a (i-1) := inter_subset_left
  have rs : link c a i ⊆ star c a (i+1) := inter_subset_right
  have l := card_le_card ls
  have r := card_le_card rs
  rw [e.card,hl] at l
  rw [e.card,hr] at r
  have n := sum_links e hd i
  obtain ⟨s,g⟩ := split_star e hd i
  have ne : i ≠ i-1 := fun q => next_ne hd (i-1) ((sub_add_cancel i 1).trans q)
  by_cases left : (link c a (i-1)).card = 2
  · exact build_fork e ne (next_ne hd i).symm (apart hd i) ls rs hl hr s g left (by omega)
  exact build_fork e (next_ne hd i).symm ne (apart hd i).symm rs ls hr hl
    (s.trans (union_comm _ _)) g.symm (by omega) (by omega)

open scoped Fin.NatCast

omit [Fintype J] [LinearOrder J] in
theorem unique_cycle (odd : ¬ Even d) (x y : Fin d → ℕ)
    (eq : ∀ i, x (i-1) + x i = y (i-1) + y i) : x = y := by
  let z (i : Fin d) : ℤ := (x i : ℤ) - y i
  have step (i : Fin d) : z (i+1) = - z i := by
    have h := eq (i+1)
    rw [add_sub_cancel_right] at h
    unfold z
    omega
  funext i
  have loop (n : ℕ) : z (i+(n:Fin d)) = (-1)^n * z i := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ,←add_assoc,step,ih,pow_succ]; ring
  have h := loop d
  rw [Fin.natCast_self,add_zero,(Nat.not_even_iff_odd.mp odd).neg_one_pow,neg_one_mul] at h
  unfold z at h
  omega

/-- Only the two ends of one link have degree three. -/
theorem high_pair (hd : 5 ≤ d) (e : Frame c a) (size : Fintype.card J = d+1)
    (bal : ∀ i, deg c a i = 2 ∨ deg c a i = 3) (nf : ¬ Nonempty (Fork c a)) :
    ∃ g : Fin d, ∀ i, deg c a i = 3 ↔ i = g ∨ i = g+1 := by
  have row (i) : deg c a i = 2 + if deg c a i = 3 then 1 else 0 := by
    rcases bal i with h|h <;> simp [h]
  have total := deg_sum c a
  rw [sum_congr rfl (fun i _ => row i),sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
    smul_eq_mul,sum_boole,Nat.cast_id,size] at total
  have two : #{i | deg c a i = 3} = 2 := by omega
  obtain ⟨p,q,_,set⟩ := card_eq_two.mp two
  have high (i) : deg c a i = 3 ↔ i = p ∨ i = q := by
    have h := congrArg (fun s : Finset (Fin d) => i ∈ s) set
    simpa using h.to_iff
  by_cases l : p-1 = q
  · refine ⟨q,fun i => ?_⟩
    rw [high,←l,sub_add_cancel,or_comm]
  by_cases r : p+1 = q
  · exact ⟨p,fun i => by rw [high,r]⟩
  have left : deg c a (p-1) = 2 := by
    refine (bal _).resolve_right (fun h => ?_)
    have he := ((high _).mp h).resolve_right l
    exact next_ne hd (p-1) ((sub_add_cancel p 1).trans he.symm)
  have right : deg c a (p+1) = 2 := by
    refine (bal _).resolve_right (fun h => ?_)
    exact next_ne hd p (((high _).mp h).resolve_right r)
  exact (nf (isolated_fork e hd p ((high _).mpr (.inl rfl)) left right)).elim

theorem link_counts (hd : 5 ≤ d) (odd : ¬ Even d) (e : Frame c a)
    (bal : ∀ i, deg c a i = 2 ∨ deg c a i = 3)
    {g : Fin d} (high : ∀ i, deg c a i = 3 ↔ i = g ∨ i = g+1) :
    ∀ i, (link c a i).card = if i=g then 2 else 1 := by
  apply congrFun
  apply unique_cycle odd (fun i => (link c a i).card) (fun i => if i=g then 2 else 1)
  intro i
  rw [sum_links e hd i]
  simp only [sub_eq_iff_eq_add]
  by_cases h : i=g
  · subst i
    rw [(high _).mpr (.inl rfl),ite_eq_right (next_ne hd g).symm,ite_eq_left rfl]
  by_cases k : i=g+1
  · rw [(high _).mpr (.inr k),ite_eq_left k,ite_eq_right h]
  rw [(bal i).resolve_right (fun s => ((high _).mp s).elim h k),
    ite_eq_right k,ite_eq_right h]

/-- Start just after the doubled link and walk forward until its other end. -/
theorem shape (hd : 5 ≤ d) (odd : ¬ Even d) (e : Frame c a) (size : Fintype.card J = d+1)
    (bal : ∀ i, deg c a i = 2 ∨ deg c a i = 3) (nf : ¬ Nonempty (Fork c a)) :
    Nonempty (Strip c a) := by
  obtain ⟨g,high⟩ := high_pair hd e size bal nf
  have counts := link_counts hd odd e bal high
  obtain ⟨u,w,sep,twin⟩ := card_eq_two.mp ((counts g).trans (ite_eq_left rfl))
  let p (i : ℕ) := g + 1 + (i : Fin d)
  have step (i : ℕ) : p (i+1) = p i + 1 := by simp [p,add_assoc]
  have first : p 0 = g + 1 := by simp [p]
  have last : p (d-1) = g := by
    apply add_right_cancel (b := (1:Fin d))
    rw [←step,Nat.sub_add_cancel (by omega)]
    simp [p]
  have distinct (i : ℕ) (hi : 1 ≤ i) (lt : i < d) : p i ≠ g + 1 := by
    intro eq
    have nz : (i:Fin d) ≠ 0 := by
      intro h
      have v := congrArg Fin.val h
      rw [Fin.val_cast_of_lt lt,Fin.val_zero] at v
      omega
    exact (add_ne_left.mpr nz) eq
  have single (i : ℕ) : ∃ x : J, 1 ≤ i → i < d → link c a (p i - 1) = {x} := by
    by_cases h : 1 ≤ i ∧ i < d
    · have ne : p i - 1 ≠ g := fun he => distinct i h.1 h.2 (sub_eq_iff_eq_add.mp he)
      obtain ⟨x,hx⟩ := card_eq_one.mp ((counts _).trans (ite_eq_right ne))
      exact ⟨x,fun _ _ => hx⟩
    exact ⟨u,fun hi lt => (h ⟨hi,lt⟩).elim⟩
  choose j edge using single
  have ahead (i : ℕ) (hi : i+1 < d) : link c a (p i) = {j (i+1)} := by
    simpa only [step,add_sub_cancel_right] using edge (i+1) (by omega) hi
  refine ⟨⟨p,j,u,w,sep,?_,?_,?_,?_,?_,?_⟩⟩
  · have eq : (fun i : Fin d => p i.val) = (fun i : Fin d => g + 1 + i) := by
      funext i
      simp [p]
    rw [eq]
    exact (Equiv.addLeft (g+1)).bijective
  · rw [(split_star e hd _).1,ahead 0 (by omega),first,add_sub_cancel_right,twin,
      insert_union,singleton_union]
  · rw [(split_star e hd _).1,edge (d-1) (by omega) (by omega),last,twin,
      union_comm,insert_union,singleton_union]
  · intro i hi lt
    rw [(split_star e hd _).1,edge i hi (by omega),ahead i lt,singleton_union]
  · rw [first,last]
    exact ⟨(high _).mpr (.inr rfl),(high _).mpr (.inl rfl)⟩
  intro i hi lt
  refine (bal _).resolve_right (fun h => ?_)
  rcases (high _).mp h with hg|hg
  · exact distinct (i+1) (by omega) lt (by rw [step,hg])
  exact distinct i hi (by omega) hg

end BlueSkies.CoverageScales.Triples.Extra
