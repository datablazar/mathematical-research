module
public import ExtraBase

/-! The two degree-three positions on a near-optimal strip.
The positional deficits here are the unhalved sums of squares. -/
@[expose] public section
noncomputable section
namespace BlueSkies.CoverageScales.Triples.Extra
open Finset Duality Laws Thin
open scoped Classical

private def hubCost (u w x : ℝ) :=
  (u+w+x-3/4)^2 + (u-1/4)^2 + (w-1/4)^2 + (x-1/4)^2

private def pairCost (x z : ℝ) :=
  (x+z-2/3)^2 + (x-1/3)^2 + (z-1/3)^2

private theorem pair_size {x z : ℝ} (h : pairCost x z < 1/50) :
    1/5 < x := by
  unfold pairCost at h
  linarith only [h, sq_nonneg (x+2*z-1), sq_nonneg (x-1/5)]

private theorem hub_size {u w x : ℝ} (h : hubCost u w x < 1/50) :
    x < 1/2 ∧ u-w < 1/5 ∧ w-u < 1/5 := by
  unfold hubCost at h
  have gap : (u-w)^2 < 1/25 := by
    linarith only [h, sq_nonneg (u+w-1/2), sq_nonneg (u+w+x-3/4), sq_nonneg (x-1/4)]
  refine ⟨?_, ?_, ?_⟩
  · linarith only [h, sq_nonneg (u+w+x-3/4), sq_nonneg (u-1/4), sq_nonneg (w-1/4),
      sq_nonneg (x-1/2)]
  · linarith only [gap, sq_nonneg (u-w-1/5)]
  · linarith only [gap, sq_nonneg (w-u-1/5)]

private theorem hub_end {u w y t : ℝ} (h : hubCost u w y < 1/50)
    (g : pairCost y t < 1/50) : 1 < u+w+y+(t+y) := by
  unfold hubCost at h
  unfold pairCost at g
  have h₁ : 3/4-1/5 < u+w+y := by
    linarith only [h, sq_nonneg (u-1/4), sq_nonneg (w-1/4), sq_nonneg (y-1/4),
      sq_nonneg (u+w+y-3/4+1/5)]
  have h₂ : 2/3-1/5 < y+t := by
    linarith only [g, sq_nonneg (y-1/3), sq_nonneg (t-1/3), sq_nonneg (y+t-2/3+1/5)]
  linarith only [h₁,h₂]

/-- The equations if both singles split the parallel pair, with u first.
The cost at this position alone is at least 1/44 before halving. -/
private theorem split_impossible {u w x : ℝ} (h : hubCost u w x < 1/50)
    (hx : 2*x+u=1) (hw : 2*w+u+x=1) : False := by
  have hu : u = 1-2*x := by linarith only [hx]
  have hw' : w = x/2 := by linarith only [hx,hw]
  rw [hu,hw'] at h
  unfold hubCost at h
  linarith only [h, sq_nonneg (11*x-4)]

set_option maxHeartbeats 1000000 in
private theorem local_close {u w x y z t : ℝ} {P Q R S : Prop}
    (h : hubCost u w x < 1/50) (g : hubCost u w y < 1/50)
    (a : pairCost x z < 1/50) (b : pairCost y t < 1/50)
    (hu : 2*u+w+(if P then x else 0)+(if R then y else 0)=1)
    (hw : 2*w+u+(if Q then x else 0)+(if S then y else 0)=1)
    (hx : 2*x+(if P then 0 else u)+(if Q then 0 else w)=1)
    (_hy : 2*y+(if R then 0 else u)+(if S then 0 else w)+t=1) :
    3*(u+w)+2*y=2 ∧ 2*x+(u+w)=1 ∧
    (if R then 0 else u)+(if S then 0 else w)=0 := by
  obtain ⟨mx, uw, wu⟩ := hub_size h
  have lx := pair_size a
  have ly := pair_size b
  have endsz := hub_end g b
  have h' : hubCost w u x < 1/50 := by
    rw [show hubCost w u x = hubCost u w x by unfold hubCost; ring]
    exact h
  split_ifs at hu hw hx _hy ⊢ <;> simp only [add_zero] at hu hw hx _hy
  all_goals first
    | exact (split_impossible h hx hw).elim
    | exact (split_impossible h' hx hu).elim
    | exact ⟨by linarith only [hu,hw], by linarith only [hx], by simp⟩
    | exfalso; linarith only [mx,uw,wu,lx,ly,endsz,hu,hw,hx,_hy]

variable {J : Type} [Fintype J] [LinearOrder J] {d : ℕ} [NeZero d]
variable {c a : J → Fin d} {v : J → ℝ} {i p : Fin d} {u w x y : J}

private theorem single_budget (h : Near c a v) (i : Fin d) : deficit c a v i < 1/50 :=
  lt_of_le_of_lt (single_le_sum (f := deficit c a v)
    (fun z _ => deficit_nn c a v z) (mem_univ i)) h.small

private theorem hub_budget (h : Near c a v) (hub : star c a i = {u,w,x})
    (high : deg c a i = 3) (uw : u ≠ w) :
    u ≠ x ∧ w ≠ x ∧ hubCost (v u) (v w) (v x) < 1/50 := by
  have hc : ({u,w,x} : Finset J).card = 3 := by rw [←hub,h.toFrame.card,high]
  have bound : ({u,w} : Finset J).card ≤ 2 := card_le_two
  have ux : u ≠ x := by
    intro he
    rw [←he,pair_comm w u,insert_idem] at hc
    omega
  have wx : w ≠ x := by
    intro he
    rw [←he,insert_eq_of_mem (mem_singleton_self w)] at hc
    omega
  refine ⟨ux,wx,?_⟩
  have hc' := single_budget h i
  rw [h.toFrame.local_error,hub,high,
    sum_insert (by simp [uw,ux]),sum_pair wx,
    sum_insert (by simp [uw,ux]),sum_pair wx] at hc'
  unfold f unitPrice at hc'
  unfold hubCost
  push_cast at hc'
  linarith only [hc']

private theorem pair_budget (h : Near c a v) (pair : star c a i = {x,y})
    (low : deg c a i = 2) : pairCost (v x) (v y) < 1/50 := by
  have xy : x ≠ y := by
    intro he
    have hc := h.toFrame.card i
    rw [low,pair,he] at hc
    simp at hc
  have hc' := single_budget h i
  rw [h.toFrame.local_error,pair,low,sum_pair xy,sum_pair xy] at hc'
  unfold f unitPrice at hc'
  unfold pairCost
  push_cast at hc'
  linarith only [hc']

/-- Write a tight saving at the two ends of an edge in either orientation. -/
theorem saving_at (h : Near c a v) (ip : i ≠ p)
    (hi : u ∈ star c a i) (hp : u ∈ star c a p) :
    2*v u + prefixMass c a v i u + prefixMass c a v p u = 1 := by
  have eq := (h.solve u).2.2 (h.pos _)
  rw [h.toFrame.row] at eq
  rcases Frame.adj_pair _ hi hp ip with ⟨r,s⟩|⟨r,s⟩ <;>
    rw [r,s] at eq <;> linarith only [eq]

private theorem parallel_save (h : Near c a v) (ip : i ≠ p)
    (hub : star c a i = {u,w,x}) (endpt : star c a p = {u,w,y})
    (uw : u ≠ w) (ux : u ≠ x) (wx : w ≠ x) (uy : u ≠ y) (wy : w ≠ y) :
    2*v u + v w + (if prior c a i x u then v x else 0) +
      (if prior c a p y u then v y else 0) = 1 := by
  have ui : u ∈ star c a i := by simp [hub]
  have up : u ∈ star c a p := by simp [endpt]
  have eq := saving_at h ip ui up
  have order : prior c a p w u ↔ ¬ prior c a i w u := by
    have eu := Frame.adj_pair u ui up ip
    have ew := Frame.adj_pair (c:=c) (a:=a) w (by simp [hub]) (by simp [endpt]) ip
    rcases eu with ⟨l,r⟩|⟨l,r⟩ <;> rcases ew with ⟨g,t⟩|⟨g,t⟩ <;>
      simp [prior,l,r,g,t,ip,ip.symm] <;> exact (le_iff_lt_or_eq.trans
        (or_iff_left (by first | exact uw | exact uw.symm))).symm
  rw [prefixMass, prefixMass,hub,endpt,sum_insert (by simp [uw,ux]),sum_pair wx,
    sum_insert (by simp [uw,uy]),sum_pair wy] at eq
  by_cases hu : prior c a i w u <;>
    simp only [h.toFrame.irref,order,hu,not_true_eq_false,not_false_eq_true,↓reduceIte] at eq <;>
    linarith only [eq]

private theorem single_prefix (h : Near c a v) (hub : star c a i = {u,w,x})
    (uw : u ≠ w) (ux : u ≠ x) (wx : w ≠ x) :
    prefixMass c a v i x = (if prior c a i x u then 0 else v u) +
      (if prior c a i x w then 0 else v w) := by
  have hu := h.toFrame.reverse (i:=i) (by simp [hub]) (by simp [hub]) ux.symm
  have hw := h.toFrame.reverse (i:=i) (by simp [hub]) (by simp [hub]) wx.symm
  rw [prefixMass,hub,sum_insert (by simp [uw,ux]),sum_pair wx]
  simp [hu,hw,h.toFrame.irref,ite_not]

/-- The double edge closes a coherent simple path. At the two ends the
savings reduce to the double and single recurrence respectively. -/
theorem closing (hd : 5 ≤ d) (h : Near c a v) (s : Strip c a)
    (first : prefixMass c a v (s.p 1) (s.j 1) = 0)
    (last : prefixMass c a v (s.p (d-2)) (s.j (d-1)) = v (s.j (d-2))) :
    3*(v s.u + v s.w) + 2*v (s.j (d-1)) = 2 ∧
    2*v (s.j 1) + (v s.u + v s.w) = 1 ∧
    prefixMass c a v (s.p (d-1)) (s.j (d-1)) = 0 := by
  have diff (i k : ℕ) (hi : i < d) (hk : k < d) (ne : i ≠ k) : s.p i ≠ s.p k := by
    intro eq
    have e := s.perm.injective (a₁:=⟨i,hi⟩) (a₂:=⟨k,hk⟩) eq
    exact ne (congrArg Fin.val e)
  have ip := diff 0 (d-1) (by omega) (by omega) (by omega)
  have start := s.inner 1 le_rfl (by omega)
  have finish := s.inner (d-2) (by omega) (by omega)
  rw [show d-2+1=d-1 by omega] at finish
  obtain ⟨ux,wx,hs⟩ := hub_budget h s.start s.high.1 s.sep
  obtain ⟨uy,wy,he⟩ := hub_budget h s.finish s.high.2 s.sep
  have lo := pair_budget h start (s.low 1 le_rfl (by omega))
  have hi := pair_budget h (finish.trans (pair_comm _ _)) (s.low (d-2) (by omega) (by omega))
  have hu := parallel_save h ip s.start s.finish s.sep ux wx uy wy
  have hw := parallel_save h ip (s.start.trans (insert_comm _ _ _))
    (s.finish.trans (insert_comm _ _ _)) s.sep.symm wx ux wy uy
  have hx := saving_at (u:=s.j 1) h (diff 0 1 (by omega) (by omega) (by omega))
    (by simp [s.start]) (by simp [start])
  have hy := saving_at (u:=s.j (d-1)) h (diff (d-1) (d-2) (by omega) (by omega) (by omega))
    (by simp [s.finish]) (by simp [finish])
  rw [first,add_zero,single_prefix h s.start s.sep ux wx,←add_assoc] at hx
  rw [last,single_prefix h s.finish s.sep uy wy,←add_assoc] at hy
  rw [single_prefix h s.finish s.sep uy wy]
  exact local_close hs he lo hi hu hw hx hy

end BlueSkies.CoverageScales.Triples.Extra
