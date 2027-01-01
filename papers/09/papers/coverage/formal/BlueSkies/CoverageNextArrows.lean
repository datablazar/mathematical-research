module
public import BlueSkies.CoverageNextIncident

/-! Each degree-two position induces an arrow from its earlier to its
later job. Incoming arrows determine the source excess of the next one. -/
@[expose] public section
noncomputable section
namespace BlueSkies.CoverageScales.Triples
open Finset Duality Laws
open scoped Classical

namespace Thin
variable {J : Type} [Fintype J] [LinearOrder J] {d m r : ℕ} [NeZero d]
variable {c a : J → Fin d} {v : J → ℝ}

def active (c a : J → Fin d) := univ.filter fun i => deg c a i = 2

structure Arrows (c a : J → Fin d) extends Frame c a where
  good : ∀ i, deg c a i = 1 ∨ deg c a i = 2
  p : Fin d → J
  t : Fin d → J
  part : ∀ i ∈ active c a, star c a i = {p i,t i}
  ne : ∀ i ∈ active c a, p i ≠ t i
  first : ∀ i ∈ active c a, prior c a i (p i) (t i)

theorem Frame.arrows [Nonempty J] (e : Frame c a)
    (good : ∀ i, deg c a i = 1 ∨ deg c a i = 2) : Nonempty (Arrows c a) := by
  have pair (i : Fin d) : ∃ p t : J, i ∈ active c a →
      star c a i = {p,t} ∧ p ≠ t ∧ prior c a i p t := by
    by_cases hi : i ∈ active c a
    case neg => exact ⟨Classical.arbitrary _,Classical.arbitrary _,fun h => (hi h).elim⟩
    have hc := (e.card i).trans (mem_filter.mp hi).2
    obtain ⟨p,t,ne,eq⟩ := card_eq_two.mp hc
    by_cases h : prior c a i p t
    · exact ⟨p,t,fun _ => ⟨eq,ne,h⟩⟩
    exact ⟨t,p,fun _ => ⟨by rw [eq,pair_comm],ne.symm,
      (e.reverse (by simp [eq]) (by simp [eq]) ne).mpr h⟩⟩
  choose p t h using pair
  exact ⟨⟨e,good,p,t,fun i hi => (h i hi).1,fun i hi => (h i hi).2.1,fun i hi => (h i hi).2.2⟩⟩

namespace Arrows
variable (E : Arrows c a)

def feeds (i k : Fin d) := E.t i = E.p k

def excess (v : J → ℝ) (i : Fin d) := v (E.p i) - 1/3

include E

theorem card (size : 2*Fintype.card J = d+r) : (active c a).card = r := by
  have hs (i : Fin d) : deg c a i = 1 + (if deg c a i = 2 then 1 else 0) := by
    rcases E.good i with h|h <;> simp [h]
  have h := deg_sum c a
  rw [sum_congr rfl (fun i _ => hs i),sum_add_distrib,sum_boole,sum_const,card_univ,
    Fintype.card_fin,smul_eq_mul,mul_one,size] at h
  exact Nat.add_left_cancel h

theorem src {i : Fin d} (hi : i ∈ active c a) : E.p i ∈ star c a i := by simp [E.part _ hi]

theorem dest {i : Fin d} (hi : i ∈ active c a) : E.t i ∈ star c a i := by simp [E.part _ hi]

theorem inactive {i : Fin d} (hi : i ∉ active c a) (v : J → ℝ) (j : J) :
    prefixMass c a v i j = 0 := by
  have hc : (star c a i).card = 1 := E.toFrame.card i |>.trans
    ((E.good i).resolve_right fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩))
  obtain ⟨k,hk⟩ := card_eq_one.mp hc
  rw [prefixMass,hk,sum_singleton]
  apply ite_eq_right
  intro h
  have hj : j ∈ star c a i := by
    rw [Frame.ends]
    rcases h with h|h|h
    · exact .inr h.2
    · exact .inl h.2.1
    exact .inr h.2.1
  rw [hk,mem_singleton] at hj
  subst j
  exact E.toFrame.irref _ _ h

theorem value {i : Fin d} (hi : i ∈ active c a) (v : J → ℝ) (j : J) :
    prefixMass c a v i j = if E.t i=j then v (E.p i) else 0 := by
  rw [prefixMass,E.part i hi,sum_pair (E.ne i hi)]
  by_cases eq : E.t i = j
  · subst j
    simp [E.first _ hi,E.toFrame.irref]
  by_cases eq' : E.p i = j
  · subst j
    have off := (E.toFrame.reverse (E.src hi) (E.dest hi) (E.ne _ hi)).not.mpr
      (not_not.mpr (E.first _ hi))
    simp [off,E.toFrame.irref,eq]
  have hs (k : J) : ¬ prior c a i k j := by
    intro h
    have hj : j ∈ star c a i := by
      rw [Frame.ends]
      rcases h with h|h|h
      · exact .inr h.2
      · exact .inl h.2.1
      exact .inr h.2.1
    simp [E.part _ hi,Ne.symm eq,Ne.symm eq'] at hj
  simp [eq,hs]

theorem prefix_half (sol : Solves (entry c a) v) (i : Fin d) (j : J) :
    prefixMass c a v i j ≤ 1/2 := by
  by_cases hi : i ∈ active c a
  · rw [E.value hi]
    split; exact E.toFrame.half sol _; norm_num
  rw [E.inactive hi]
  norm_num

theorem tight (sol : Solves (entry c a) v) (j : J) : mul (entry c a) v j = 1 := by
  rcases (sol j).1.eq_or_lt with h|h
  · refine le_antisymm ?_ (sol j).2.1
    rw [E.toFrame.row,←h]
    linarith [E.prefix_half sol (c j) j,E.prefix_half sol (a j) j]
  exact (sol j).2.2 h

theorem balance (sol : Solves (entry c a) v) (size : 2*Fintype.card J = d+r) :
    ∑ i ∈ active c a, E.excess v i = 2*(F d 1 r - ∑ j, v j) := by
  have eval (i : Fin d) : ∑ j, prefixMass c a v i j =
      if i ∈ active c a then v (E.p i) else 0 := by
    by_cases h : i ∈ active c a
    · simp [E.value h,h]
    simp [E.inactive h,h]
  have h := E.toFrame.total v
  simp_rw [E.tight sol,eval] at h
  rw [sum_const,card_univ,nsmul_eq_mul,mul_one,←sum_filter,filter_mem_eq_inter,
    univ_inter] at h
  have hy : 2*(Fintype.card J:ℝ) = d+r := by exact_mod_cast size
  rw [show E.excess v = fun i => v (E.p i)-1/3 from rfl,sum_sub_distrib,sum_const,E.card size,
    nsmul_eq_mul]
  unfold F f
  push_cast
  linarith

theorem no_self {i : Fin d} (hi : i ∈ active c a) : ¬ E.feeds i i := (E.ne i hi).symm

theorem other {i : Fin d} (hi : i ∈ active c a) :
    ∃ k : Fin d, i ≠ k ∧ E.p i ∈ star c a k := by
  rcases (Frame.ends _ _).mp (E.src hi) with h|h
  · exact ⟨a (E.p i),fun e => E.distinct _ (h.trans e),(Frame.ends _ _).mpr (.inr rfl)⟩
  exact ⟨c (E.p i),fun e => (E.distinct _).symm (h.trans e),(Frame.ends _ _).mpr (.inl rfl)⟩

theorem relation (sol : Solves (entry c a) v) {i k : Fin d} (hi : i ∈ active c a)
    (ne : i ≠ k) (hk : E.p i ∈ star c a k) :
    E.excess v i = 1/6 - prefixMass c a v k (E.p i) / 2 := by
  have val := E.tight sol (E.p i)
  rw [E.toFrame.row] at val
  have he : prefixMass c a v i (E.p i) = 0 := by
    rw [E.value hi,ite_eq_right (E.ne _ hi).symm]
  unfold excess
  rcases Frame.adj_pair _ (E.src hi) hk ne with ⟨x,y⟩|⟨x,y⟩ <;>
    rw [x,y,he] at val <;> linarith

theorem source (sol : Solves (entry c a) v) (i) (hi : i ∈ active c a)
    (none : ¬ ∃ j ∈ active c a, E.feeds j i) : (1:ℝ)/6 ≤ E.excess v i := by
  obtain ⟨k,ne,hk⟩ := E.other hi
  rw [E.relation sol hi ne hk]
  by_cases h : k ∈ active c a
  · rw [E.value h,ite_eq_right (show E.t k ≠ E.p i from fun he => none ⟨k,h,he⟩)]
    simp
  rw [E.inactive h]
  simp

theorem system (hd : 4 ≤ d) (sol : Solves (entry c a) v)
    (g) (gap : g ∉ active c a) :
    Alternating.System (active c a) (E.excess v) E.feeds (fun i => (i-g-1).val % 2 = 0) := by
  have both {i k : Fin d} (hi : i ∈ active c a) (hk : k ∈ active c a) (h : E.feeds i k) :
      i ≠ k ∧ E.t i ∈ star c a k := by
    exact ⟨fun eq => E.no_self hi (eq ▸ h),h.symm ▸ E.src hk⟩
  refine ⟨?_,?_,?_⟩
  · intro i hi j hj k hk ij ik
    obtain ⟨a,b⟩ := both hi hj ij
    obtain ⟨x,y⟩ := both hi hk ik
    exact Frame.eq_other _ (E.dest hi) b y a x
  · intro i hi j hj ij
    obtain ⟨ne,mem⟩ := both hi hj ij
    have r := E.adj (E.t i)
    have adj : i+1=j ∨ j+1=i := by
      rcases Frame.adj_pair _ (E.dest hi) mem ne with ⟨x,y⟩|⟨x,y⟩ <;> rw [x,y] at r <;> tauto
    have flip : shade g i + shade g j = 0 := by
      rcases adj with u|u
      · rw [←u]; exact opposite hd (fun e => gap (e ▸ hi))
      rw [←u,add_comm]; exact opposite hd (fun e => gap (e ▸ hj))
    unfold shade at flip
    split_ifs at flip <;> norm_num at flip
    all_goals tauto
  intro i hi j hj ij
  obtain ⟨ne,_⟩ := both hi hj ij
  have mem : E.p j ∈ star c a i := ij ▸ E.dest hi
  rw [E.relation sol hj ne.symm mem,E.value hi,ite_eq_left (show E.t i = E.p j from ij)]
  unfold excess
  ring

theorem bound (hd : 4 ≤ d) (hr : r < d) (size : 2*Fintype.card J = d+r)
    (odd : ¬ Even r) (sol : Solves (entry c a) v) :
    ∑ j, v j + oddLoss r ≤ F d 1 r := by
  have he := E.card size
  have gap : ∃ g, g ∉ active c a := by
    by_contra! all
    have hu : active c a = univ := eq_univ_of_forall all
    rw [hu,card_univ,Fintype.card_fin] at he
    omega
  obtain ⟨g,hg⟩ := gap
  have h := ((E.system hd sol g hg).bound (by norm_num : 0 ≤ (1:ℝ)/6) (E.source sol)).2
  rw [he,E.balance sol size] at h
  linarith only [h odd]

end Arrows

end Thin

end BlueSkies.CoverageScales.Triples
