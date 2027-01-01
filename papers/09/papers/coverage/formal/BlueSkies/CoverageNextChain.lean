module
public import BlueSkies.CoverageNextPath

/-! One long path followed by disjoint pairs. Along the path the edge
weights alternate about one third, with deviations halving at each step. -/
@[expose] public section
noncomputable section
namespace BlueSkies.CoverageScales.Triples
open Finset Duality Laws
open scoped Classical

namespace Thin
namespace Chain

def wave (n : ℕ) := 1/3 + (-(1/2:ℝ))^n / 6

theorem wave_zero : wave 0 = 1/2 := by norm_num [wave]

theorem wave_next (n : ℕ) : 2*wave (n+1) + wave n = 1 := by unfold wave; rw [pow_succ]; ring

theorem wave_range (n : ℕ) : wave n ∈ Set.Ioc (0:ℝ) (1/2) := by
  induction n with
  | zero => rw [wave_zero]; exact ⟨by norm_num,le_rfl⟩
  | succ n ih =>
    have h := wave_next n
    obtain ⟨a,b⟩ := ih
    constructor <;> linarith

theorem wave_total (n : ℕ) :
    ∑ i ∈ range n, wave i = (n:ℝ)/3 + (1-(-(1/2:ℝ))^n)/9 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,pow_succ,Nat.cast_succ]
    unfold wave
    ring

def mass (r j : ℕ) := if j ≤ r then wave j else 1/2

theorem mass_range (r j : ℕ) : mass r j ∈ Set.Ioc (0:ℝ) (1/2) := by
  unfold mass
  split
  · exact wave_range _
  exact ⟨by norm_num,le_rfl⟩

variable {m r d : ℕ}

theorem mass_total (hr : r < d) (size : 2*m=d+r) (odd : ¬ Even r) :
    ∑ j : Fin m, mass r j.val = F d 1 r - oddLoss r := by
  have split : m = r+1+(m-(r+1)) := by omega
  have sum : ∑ i ∈ range m, mass r i =
      ∑ i ∈ range (r+1), wave i + (m-(r+1):ℕ)*(1/2:ℝ) := by
    conv_lhs => rw [split,sum_range_add]
    congr 1
    · exact sum_congr rfl fun i hi => ite_eq_left (Nat.le_of_lt_succ (mem_range.mp hi))
    simp [mass,show ∀ i : ℕ, ¬r+1+i ≤ r from fun _ => by omega]
  have cast : 2*(m:ℝ) = d+r := by exact_mod_cast size
  have even : Even (r+1) := by rw [Nat.even_iff] at odd ⊢; omega
  rw [Fin.sum_univ_eq_sum_range,sum,wave_total,even.neg_pow,div_pow,one_pow,pow_succ,
    Nat.cast_sub (by omega : r+1 ≤ m)]
  unfold F f oddLoss
  push_cast
  rw [show 1/((2:ℝ)^r * 2) = (1/2^r)/2 by ring]
  linarith only [cast]

def pos (r j : ℕ) := if j ≤ r then j else 2*j-r

structure Layout (d m r : ℕ) : Prop where
  rem : r < d
  size : 2*m=d+r

namespace Layout
variable (L : Layout d m r)
include L

theorem room (j : Fin m) : pos r j.val + 1 < d := by
  have := L.rem
  have := L.size
  unfold pos
  split <;> omega

def c (_L : Layout d m r) (j : Fin m) : Fin d := ⟨pos r j.val,by have := _L.room j; omega⟩
def a (_L : Layout d m r) (j : Fin m) : Fin d := ⟨pos r j.val+1,_L.room j⟩
def w (_L : Layout d m r) (j : Fin m) := mass r j.val

omit L in
theorem pos_inj {i j : Fin m} (h : pos r i.val = pos r j.val) : i=j := by
  apply Fin.ext
  unfold pos at h
  split_ifs at h <;> omega

theorem cinj : Function.Injective L.c :=
  fun _ _ h => pos_inj (congrArg Fin.val h)

theorem ainj : Function.Injective L.a :=
  fun _ _ h => pos_inj (Nat.add_right_cancel (congrArg Fin.val h : pos r _ + 1 = pos r _ + 1))

theorem prior_edge (j : Fin m) :
    2*L.w j + amount L.a L.w (L.c j) = 1 := by
  by_cases h : ∃ k, L.a k=L.c j
  · obtain ⟨k,eq⟩ := h
    have he : pos r k.val + 1 = pos r j.val := congrArg Fin.val eq
    have hj : j.val ≤ r := by unfold pos at he; split_ifs at he <;> omega
    have next : j.val = k.val+1 := by unfold pos at he; split_ifs at he <;> omega
    rw [←eq,amount_eq _ _ L.ainj,w,w,mass,mass,ite_eq_left hj,ite_eq_left
      (by omega : k.val ≤ r),next]
    exact wave_next k.val
  rw [amount_zero _ _ _ h,w,mass]
  split
  next le =>
    have zero : j.val = 0 := by
      by_contra nz
      let k : Fin m := ⟨j.val-1,by omega⟩
      apply h
      refine ⟨k,Fin.ext ?_⟩
      change pos r (j.val-1) +1 = pos r j.val
      unfold pos; split_ifs <;> omega
    rw [zero,wave_zero]
    norm_num
  norm_num

variable [NeZero d]

def path (L : Layout d m r) : Path d (Fin m) where
  c := L.c
  a := L.a
  w := L.w
  adj := fun j => Fin.ext (Fin.val_add_one_of_lt' (L.room j))
  cinj := L.cinj
  ainj := L.ainj
  pos := fun j => (mass_range r j.val).1
  half := fun j => (mass_range r j.val).2
  node := L.prior_edge

theorem witness (hd : 4 ≤ d) (odd : ¬ Even r) :
    ∃ B : Table (Fin d ⊕ Fin m) d, B.Local ∧ (∀ i, (B.E i).card ≤ 3) ∧
      (∀ x i, B.l x i < B.u x i) ∧ B.optimum ≤ oddQ d r := by
  have eq : 2*(d:ℝ)-∑ j, L.path.pricing.w j = 2*(d:ℝ)-F d 1 r + oddLoss r := by
    change 2*(d:ℝ)-∑ j : Fin m, mass r j.val = _
    rw [mass_total L.rem L.size odd]
    ring
  have pos := add_pos (F_pos_den (q:=1) L.rem) (oddLoss_pos r)
  unfold oddQ
  rw [←eq]
  exact L.path.pricing.witness hd (eq.symm ▸ pos)

end Layout
end Chain

variable {d m r : ℕ} [NeZero d]

/-- The first uneven degree range has a sharp closed form even in odd
dimension. The witness has positive lengths on every observed cell. -/
theorem sharp (hd : 4 ≤ d) (hr : r < d) (size : 2*m=d+r) (odd : ¬ Even d) :
    ∃ B : Table (Fin d ⊕ Fin m) d, B.Local ∧ (∀ i, (B.E i).card ≤ 3) ∧
      (∀ x i, B.l x i < B.u x i) ∧ B.optimum = oddQ d r := by
  have hr' : ¬ Even r := by rw [Nat.even_iff] at odd ⊢; omega
  let L : Chain.Layout d m r := ⟨hr,size⟩
  obtain ⟨B,hc,hw,hp,hi⟩ := L.witness hd hr'
  have count : Fintype.card (Fin d ⊕ Fin m) ≤ d+m := by simp
  exact ⟨B,hc,hw,hp,hi.antisymm (guarantee hd hr size hr' count hw hc)⟩

end Thin

end BlueSkies.CoverageScales.Triples
