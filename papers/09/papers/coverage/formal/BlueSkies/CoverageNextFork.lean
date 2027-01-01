module
public import BlueSkies.CoverageNextArrows

/-! The only possible small degree defect consists of one degree-three
position. It has two parallel edges to one neighbour and a single edge
to the other. The formulas include both orientations and every ordering. -/
@[expose] public section
noncomputable section
namespace BlueSkies.CoverageScales.Triples
open Finset Duality Laws
open scoped Classical

namespace Thin
variable {J : Type} [Fintype J] [LinearOrder J] {d m r : ℕ} [NeZero d]
variable {c a : J → Fin d} {v : J → ℝ}

structure Fork (c a : J → Fin d) extends Frame c a where
  i : Fin d
  p : Fin d
  k : Fin d
  u : J
  w : J
  x : J
  ip : i ≠ p
  ik : i ≠ k
  pk : p ≠ k
  uw : u ≠ w
  ux : u ≠ x
  wx : w ≠ x
  hub : star c a i = {u,w,x}
  twin : star c a p = {u,w}
  tip : x ∈ star c a k
  small : deg c a k = 1 ∨ deg c a k = 2

theorem Frame.fork (e : Frame c a) {i : Fin d} (hi : deg c a i = 3)
    (good : ∀ p, p ≠ i → deg c a p = 1 ∨ deg c a p = 2) : Nonempty (Fork c a) := by
  let s := star c a i
  let endpt (j : J) := if c j=i then a j else c j
  have three : s.card = 3 := (e.card _).trans hi
  have other {j : J} (hj : j ∈ s) : i ≠ endpt j ∧ j ∈ star c a (endpt j) := by
    rw [Frame.ends]
    rcases (Frame.ends _ _).mp hj with y|y
    · simp only [endpt,ite_eq_left y]
      exact ⟨fun h => e.distinct _ (y.trans h),.inr trivial⟩
    have ne : c j ≠ i := fun t => e.distinct _ (t.trans y.symm)
    simp only [endpt,ite_eq_right ne]
    exact ⟨ne.symm,.inl trivial⟩
  have maps : Set.MapsTo endpt s ({i+1,i-1} : Finset (Fin d)) := by
    intro j hj
    obtain ⟨ne,mem⟩ := other hj
    have h := e.adj j
    have he : i+1=endpt j ∨ endpt j+1=i := by
      rcases Frame.adj_pair _ hj mem ne with ⟨x,y⟩|⟨x,y⟩ <;> rw [x,y] at h <;> tauto
    rcases he with he|he
    · exact mem_insert.mpr (.inl he.symm)
    exact mem_insert.mpr (.inr (mem_singleton.mpr (eq_sub_of_add_eq he)))
  obtain ⟨u,hu,w,hw,uw,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (card_le_two.trans_lt (by omega : 2 < s.card)) maps
  have hw' : w ∈ s.erase u := mem_erase.mpr ⟨uw.symm,hw⟩
  have one : ((s.erase u).erase w).card = 1 := by
    rw [card_erase_of_mem hw',card_erase_of_mem hu,three]
  obtain ⟨x,hx⟩ := card_eq_one.mp one
  have hub : s = {u,w,x} := by
    conv_lhs => rw [←insert_erase hu,←insert_erase hw',hx]
  have mx : x ∈ (s.erase u).erase w := by simp [hx]
  obtain ⟨xw,hh⟩ := mem_erase.mp mx
  obtain ⟨xu,hx'⟩ := mem_erase.mp hh
  obtain ⟨ip,hup⟩ := other hu
  obtain ⟨ik,hxk⟩ := other hx'
  have hwp : w ∈ star c a (endpt u) := eq.symm ▸ (other hw).2
  have twin : star c a (endpt u) = {u,w} := by
    apply Eq.symm
    apply eq_of_subset_of_card_le
    · exact insert_subset hup (singleton_subset_iff.mpr hwp)
    rw [e.card,card_pair uw]
    rcases good _ ip.symm with h|h <;> omega
  have pk : endpt u ≠ endpt x := by
    intro he
    rw [←he,twin] at hxk
    simp [xu,xw] at hxk
  exact ⟨⟨e,i,_,_,u,w,x,ip,ik,pk,uw,xu.symm,xw.symm,hub,twin,hxk,good _ ik.symm⟩⟩

namespace Fork
variable (E : Fork c a)

theorem three : deg c a E.i = 3 := by
  rw [←E.toFrame.card,E.hub,card_insert_of_notMem (by simp [E.uw,E.ux]),card_pair E.wx]

theorem two : deg c a E.p = 2 := by rw [←E.toFrame.card,E.twin,card_pair E.uw]

def swap : Fork c a where
  toFrame := E.toFrame
  i := E.i
  p := E.p
  k := E.k
  u := E.w
  w := E.u
  x := E.x
  ip := E.ip
  ik := E.ik
  pk := E.pk
  uw := E.uw.symm
  ux := E.wx
  wx := E.ux
  hub := by rw [E.hub,insert_comm]
  twin := by rw [E.twin,pair_comm]
  tip := E.tip
  small := E.small

theorem opposite_order :
    prior c a E.p E.w E.u ↔ ¬ prior c a E.i E.w E.u := by
  have u := Frame.adj_pair (c:=c) (a:=a) E.u (by simp [E.hub]) (by simp [E.twin]) E.ip
  have w := Frame.adj_pair (c:=c) (a:=a) E.w (by simp [E.hub]) (by simp [E.twin]) E.ip
  rcases u with ⟨x,y⟩|⟨x,y⟩ <;> rcases w with ⟨z,t⟩|⟨z,t⟩ <;>
    simp [prior,x,y,z,t,E.ip,E.ip.symm] <;> exact (le_iff_lt_or_eq.trans
      (or_iff_left (by first | exact E.uw | exact E.uw.symm))).symm

theorem u_eq (sol : Solves (entry c a) v) (hu : 0 < v E.u) :
    2*v E.u + v E.w + (if prior c a E.i E.x E.u then v E.x else 0) = 1 := by
  have eq := (sol E.u).2.2 hu
  rw [E.toFrame.row] at eq
  have order := E.opposite_order
  have s : prefixMass c a v E.i E.u + prefixMass c a v E.p E.u =
      v E.w + (if prior c a E.i E.x E.u then v E.x else 0) := by
    rw [prefixMass,prefixMass,E.hub,E.twin,sum_insert (by simp [E.uw,E.ux]),sum_pair E.wx,
      sum_pair E.uw]
    by_cases h : prior c a E.i E.w E.u <;> simp [E.toFrame.irref,order,h,add_comm]
  rcases Frame.adj_pair (c:=c) (a:=a) E.u (by simp [E.hub]) (by simp [E.twin]) E.ip with ⟨x,y⟩|⟨x,y⟩ <;>
    rw [x,y] at eq <;> linarith only [eq,s]

theorem x_eq (sol : Solves (entry c a) v) (hx : 0 < v E.x) :
    2*v E.x + (if prior c a E.i E.x E.u then 0 else v E.u) +
      (if prior c a E.i E.x E.w then 0 else v E.w) + prefixMass c a v E.k E.x = 1 := by
  have eq := (sol E.x).2.2 hx
  rw [E.toFrame.row] at eq
  have hu := E.toFrame.reverse (i:=E.i) (by simp [E.hub]) (by simp [E.hub]) E.ux.symm
  have hw := E.toFrame.reverse (i:=E.i) (by simp [E.hub]) (by simp [E.hub]) E.wx.symm
  have he : prefixMass c a v E.i E.x = (if prior c a E.i E.x E.u then 0 else v E.u) +
      (if prior c a E.i E.x E.w then 0 else v E.w) := by
    rw [prefixMass,E.hub,sum_insert (by simp [E.uw,E.ux]),sum_pair E.wx]
    simp [hu,hw,E.toFrame.irref,ite_not]
  rcases Frame.adj_pair (c:=c) (a:=a) E.x (by simp [E.hub]) E.tip E.ik with ⟨x,y⟩|⟨x,y⟩ <;>
    rw [x,y,he] at eq <;> linarith only [eq]

theorem small_star : star c a E.k = {E.x} ∨ ∃ y, E.x ≠ y ∧ star c a E.k = {E.x,y} := by
  rcases E.small with h|h
  · obtain ⟨y,hy⟩ := card_eq_one.mp ((E.toFrame.card _).trans h)
    have hx := E.tip
    rw [hy,mem_singleton] at hx
    exact .inl (by rw [hx,hy])
  have h1 : ((star c a E.k).erase E.x).card = 1 := by
    rw [card_erase_of_mem E.tip,E.toFrame.card,h]
  obtain ⟨y,hy⟩ := card_eq_one.mp h1
  have ne : E.x ≠ y := fun e => notMem_erase _ _ (by rw [hy,e]; simp)
  exact .inr ⟨y,ne,by conv_lhs => rw [←insert_erase E.tip,hy]⟩

theorem tip_prefix (sol : Solves (entry c a) v) :
    prefixMass c a v E.k E.x ∈ Set.Icc (0:ℝ) (1/2) := by
  rw [prefixMass]
  rcases E.small_star with h|⟨y,ne,h⟩
  · simp [h,E.toFrame.irref]
  rw [h,sum_pair ne,ite_eq_right (E.toFrame.irref _ _),zero_add]
  split
  · exact ⟨(sol y).1,E.toFrame.half sol y⟩
  exact ⟨le_rfl,by norm_num⟩

end Fork

end Thin

end BlueSkies.CoverageScales.Triples
