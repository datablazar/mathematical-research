module
public import BlueSkies.Labels
public import BlueSkies.Duality
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.Choose

/-! The exact move problem for words on three colours. The indices here follow
counter time, so that "earlier" in the paper means a *larger* index here. -/
@[expose] public section
noncomputable section
namespace BlueSkies.Words
open Growth Labels Duality

variable {m : ℕ}
abbrev Word (m : ℕ) := Fin m → Col
abbrev Price (m : ℕ) := Fin m → ℝ

/-- Value immediately before update t. At t = m the sum is empty. -/
def atTime (c : Word m) (w : Price m) (b : Vec) (t : ℕ) (k : Col) :=
  b k - ∑ j, if t ≤ j.val ∧ c j = k then w j else 0

theorem terminal (c : Word m) (w : Price m) (b : Vec) :
    atTime c w b m = b := by
  funext k
  simp [atTime, show ∀ j : Fin m, ¬m ≤ j.val from fun j => not_le.mpr j.isLt]

theorem increment (c : Word m) (w : Price m) (b : Vec) (j : Fin m) (k : Col) :
    atTime c w b (j.val+1) k =
      atTime c w b j.val k + if c j = k then w j else 0 := by
  have h : (∑ l : Fin m, if j.val ≤ l.val ∧ c l = k then w l else 0) =
      (∑ l : Fin m, if j.val + 1 ≤ l.val ∧ c l = k then w l else 0) +
      (∑ l : Fin m, if j = l then (if c l = k then w l else 0) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rcases lt_trichotomy j l with h|rfl|h
    · simp [show j.val+1 ≤ l.val from h,show j.val ≤ l.val from h.le,h.ne]
    · simp
    · simp [show ¬j.val+1 ≤ l.val by omega,show ¬j.val ≤ l.val from not_le.mpr h,h.ne']
  unfold atTime
  rw [h]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

theorem initial (c : Word m) (w : Price m) (b : Vec) :
    (∑ k, atTime c w b 0 k) = (∑ k, b k) - ∑ j, w j := by
  unfold atTime
  rw [Finset.sum_sub_distrib, Finset.sum_comm]
  simp

theorem trace_unique {p : ℕ → Vec} {c : Word m} {w : Price m} {b : Vec}
    (h : ∀ j : Fin m, Tick (p j.val) (p (j.val+1)) (c j) (w j)) (endp : p m = b) :
    ∀ t ≤ m, p t = atTime c w b t := by
  intro t ht
  induction ht using Nat.decreasingInduction with
  | self => rw [endp,terminal]
  | of_succ t hlt ih =>
    let j : Fin m := ⟨t,hlt⟩
    funext k
    have hx := (h j).2.2 k
    change p (t+1) k = _ at hx
    rw [ih,increment c w b j] at hx
    exact (add_right_cancel hx).symm

def Limit (w : Price m) := 1 - ∑ j, w j
def budget (a : Vec) (w : Price m) (k : Col) := (∑ i, a i) - a k - Limit w
def obj (a : Vec) (w : Price m) := 2*(∑ i, a i) + 3*(∑ j, w j)

/-- Vertex, midpoint and individual row inequalities of the dual. -/
structure Legal (c : Word m) (a : Vec) (w : Price m) : Prop where
  nonneg : ∀ i, 0 ≤ a i
  rows : ∀ j, 0 ≤ w j
  vertex : ∀ i, Limit w ≤ a i
  mid : ∀ k, 0 ≤ atTime c w (budget a w) 0 k
  pivot : ∀ j k, k ≠ c j → w j ≤ atTime c w (budget a w) j.val k

theorem sum_budget (a : Vec) (w : Price m) :
    (∑ i, budget a w i) = 2*(∑ i, a i) - 3*Limit w := by
  simp only [budget,Fin.sum_univ_three]
  ring

theorem relaxation {c : Word m} {a : Vec} {w : Price m} (hl : Legal c a w) :
    ∃ t q, Ordered t ∧ Run t m q ∧ 1+total t ≤ 2*(q.x+q.y) ∧ obj a w = 3+total q := by
  let b := budget a w
  have ht : ∀ j < m, ∃ i u, Tick (atTime c w b j) (atTime c w b (j+1)) i u := by
    intro j hj
    let l : Fin m := ⟨j,hj⟩
    exact ⟨c l,w l,hl.rows l,hl.pivot l,increment c w b l⟩
  obtain ⟨t,q,hp,ho,hpath,hq⟩ := sort_path _ hl.mid ht
  rw [terminal] at hq
  have hs := (rep_total hp).symm
  rw [initial] at hs
  have hb := (rep_total hq).symm
  have hsum := sum_budget a w
  refine ⟨t,q,ho,hpath,?_,?_⟩
  · obtain ⟨i,j,k,_,_,_,hk⟩ := hq
    have ha := hl.vertex k
    unfold total at hb
    unfold budget at hk
    unfold Limit at ha hsum hk
    linarith
  · unfold Limit at hsum
    unfold obj
    linarith

/-- An equal-terminal path with the indicated initial total yields actual
nonnegative support and row prices. This direction must preserve labels. -/
theorem from_path {t : Triple} {d : ℝ} (hd : 0 ≤ d)
    (ht : Ordered t) (he : 4*d - total t = 1) (run : Run t m ⟨d,d,d⟩) :
    ∃ (c : Word m), ∃ a w, Legal c a w ∧ obj a w = 3+3*d := by
  let v : Vec := ![t.x,t.y,t.z]
  have rv : Rep v t := ⟨0,1,2,by unfold Distinct; decide,rfl,rfl,rfl⟩
  obtain ⟨p,hp,hq,h⟩ := label_path rv run
  have ex : ∀ j : Fin m, ∃ i u, Tick (p j.val) (p (j.val+1)) i u :=
    fun j => h _ j.isLt
  choose c w hw using ex
  let a : Vec := fun _ => d
  have path := trace_unique (c:=c) (w:=w) hw (show p m = a from rep_eq hq)
  have start := path 0 (Nat.zero_le m)
  rw [hp] at start
  have hs := initial c w a
  rw [←start,rep_total rv] at hs
  have ha : (∑ i, a i) = 3*d := by simp only [a,Fin.sum_univ_three]; ring
  have hw1 : Limit w = d := by unfold Limit; linarith
  have hb : budget a w = a := by
    funext i
    rw [budget,ha,hw1]
    change 3*d-d-d = d
    ring
  refine ⟨c,a,w,⟨fun _ => hd,fun j => (hw j).1,fun _ => hw1.le,?_,?_⟩,?_⟩
  · rw [hb,←start]
    intro k
    fin_cases k
    · exact ht.1
    · exact ht.1.trans ht.2.1
    · exact ht.1.trans (ht.2.1.trans ht.2.2)
  · intro j k hkj
    rw [hb,← path _ j.isLt.le]
    exact (hw j).2.1 _ hkj
  · unfold obj
    linarith

def objectives (m : ℕ) : Set ℝ :=
  {y | ∃ (c : Word m), ∃ a w, Legal c a w ∧ obj a w = y}

/-- The dual optimum over all words, with a realising word for every length. -/
theorem cheapest (n : ℕ) :
    IsLeast (objectives (n+4)) (3+3*(pad n).x/(4*(pad n).x-2)) := by
  constructor
  · obtain ⟨⟨_,xy,yz⟩,_,hp⟩ := pad_ok n
    let P := (pad n).x
    let s := 1/(4*P-2)
    have hd : 0 < 4*P-2 := by unfold P; linarith
    have hs : 0 < s := one_div_pos.mpr hd
    have hps : s ≤ P*s := le_mul_of_one_le_left hs.le (by unfold P; linarith)
    have path := cap_run (hs.le.trans hps) (attain n hs.le)
    have hq : cap (P*s) (scale s (pad n)) = ⟨P*s,P*s,P*s⟩ := by
      simp only [cap,scale,P,min_self,min_eq_right (mul_le_mul_of_nonneg_right xy hs.le),
        min_eq_right (mul_le_mul_of_nonneg_right (xy.trans yz) hs.le)]
    have start : cap (P*s) ⟨0,s,s⟩ = ⟨0,s,s⟩ := by
      simp [cap,min_eq_left hps,min_eq_left (hs.le.trans hps)]
    rw [start,hq] at path
    have eqn : s * (4*P-2) = 1 := div_mul_cancel₀ 1 hd.ne'
    have id : 4*(P*s) - total ⟨0,s,s⟩ = 1 := by unfold total; linarith
    convert from_path (hs.le.trans hps) ⟨le_rfl,hs.le,le_rfl⟩ id path using 1
    simp only [objectives,Set.mem_ofPred_eq]
    have e : 3*(P*s) = 3*(pad n).x/(4*(pad n).x-2) := by unfold s P;ring
    rw [e]
  · rintro _ ⟨c,a,w,h,rfl⟩
    obtain ⟨t,q,ho,hp,ht,he⟩ := relaxation h
    rw [he]
    exact add_le_add_right ((dual_minimum n).2 (show total q ∈ terminalTotals n
      from ⟨t,q,ho,hp,ht,rfl⟩)) _

/-- The three move types. An invalid pivot (omitting its own colour)
duplicates the midpoint, thus adding no new primal or dual inequality. -/
abbrev Move (m : ℕ) := Col ⊕ (Col ⊕ (Fin m × Col))
abbrev Charge (m : ℕ) := Col ⊕ Fin m

def capacity : Charge m → ℝ := Sum.elim (fun _ => 2) (fun _ => 3)

def axis (r : Move m) (i : Col) : ℝ :=
  match r with
  | .inl k => if k = i then 1 else 0
  | .inr (.inl k) => 1 - if k = i then 1 else 0
  | .inr (.inr (_,k)) => 1 - if k = i then 1 else 0

def miss (c : Word m) (r : Move m) (l : Fin m) : ℝ :=
  match r with
  | .inl _ => 1
  | .inr (.inl k) => 1 - if c l = k then 1 else 0
  | .inr (.inr (j,k)) =>
    if k = c j then 1 - if c l = k then 1 else 0
    else 1 - (if j = l then 1 else 0) -
        (if j.val+1 ≤ l.val ∧ c l = k then 1 else 0)

def cost (c : Word m) (r : Move m) : Charge m → ℝ :=
  Sum.elim (axis r) (miss c r)

theorem price_sum (q : Charge m → ℝ) :
    (∑ k, q k * capacity k) = obj (q ∘ Sum.inl) (q ∘ Sum.inr) := by
  rw [Fintype.sum_sum_type]
  simp only [capacity,Sum.elim_inl,Sum.elim_inr,←Finset.sum_mul,obj,Function.comp_apply]
  ring

theorem price_of_move (c : Word m) (q : Charge m → ℝ) (r : Move m) :
    (∑ k, q k * cost c r k) =
    (∑ i, q (.inl i) * axis r i) + ∑ j, q (.inr j) * miss c r j :=
  Fintype.sum_sum_type _

theorem price_vertex (c : Word m) (q : Charge m → ℝ) (i : Col) :
    (1 ≤ ∑ k, q k * cost c (.inl i) k) ↔ Limit (q ∘ Sum.inr) ≤ q (.inl i) := by
  rw [price_of_move]
  simp only [axis,miss,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true,
             Limit,Function.comp_apply]
  constructor <;> intro <;> linarith

theorem price_mid (c : Word m) (q : Charge m → ℝ) (k : Col) :
    (1 ≤ ∑ i, q i * cost c (.inr (.inl k)) i) ↔
      0 ≤ atTime c (q ∘ Sum.inr) (budget (q ∘ Sum.inl) (q ∘ Sum.inr)) 0 k := by
  rw [price_of_move]
  simp only [axis,miss,mul_sub,mul_ite,mul_one,mul_zero,Finset.sum_sub_distrib,
       Finset.sum_ite_eq,Finset.mem_univ,ite_true,atTime,budget,Limit,Function.comp_apply,
       Nat.zero_le,true_and]
  constructor <;> intro <;> linarith

theorem price_pivot (c : Word m) (q : Charge m → ℝ) (j : Fin m) (k : Col)
    (hk : k ≠ c j) :
    (1 ≤ ∑ i, q i * cost c (.inr (.inr (j,k))) i) ↔
      q (.inr j) ≤ atTime c (q ∘ Sum.inr) (budget (q ∘ Sum.inl) (q ∘ Sum.inr)) j.val k := by
  have e := increment c (q ∘ Sum.inr) (budget (q ∘ Sum.inl) (q ∘ Sum.inr)) j k
  rw [ite_eq_right hk.symm,add_zero] at e
  rw [price_of_move,←e]
  simp only [axis,miss,ite_eq_right hk,mul_sub,mul_ite,mul_one,mul_zero,
        Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true,atTime,budget,
        Limit,Function.comp_apply]
  constructor <;> intro <;> linarith

theorem legal_iff (c : Word m) (q : Charge m → ℝ) :
    Prices (cost c) q ↔ Legal c (q ∘ Sum.inl) (q ∘ Sum.inr) := by
  constructor
  · rintro ⟨h,f⟩
    exact ⟨fun i => h (.inl i), fun j => h (.inr j),
           fun i => (price_vertex c q i).mp (f _), fun k => (price_mid c q k).mp (f _),
           fun j k hk => (price_pivot c q j k hk).mp (f _)⟩
  · intro h
    constructor
    · rintro (i|j)
      · exact h.nonneg i
      · exact h.rows j
    · rintro (i|k|⟨j,k⟩)
      · exact (price_vertex c q i).mpr (h.vertex i)
      · exact (price_mid c q k).mpr (h.mid k)
      · by_cases hk : k = c j
        · have eq : cost c (.inr (.inr (j,k))) = cost c (.inr (.inl k)) := by
            funext x
            cases x <;> simp [cost,axis,miss,hk]
          rw [eq]
          exact (price_mid c q k).mpr (h.mid k)
        · exact (price_pivot c q j k hk).mpr (h.pivot j k hk)

def attainable (m : ℕ) : Set ℝ := {r | ∀ c : Word m, Feasible (cost c) capacity (1-r)}

theorem certificate {L : ℝ} (hL : 0 ≤ L) :
    (∀ c : Word m, Feasible (cost c) capacity L) ↔
      ∀ y ∈ objectives m, 1 ≤ L*y := by
  have hc : ∀ i : Charge m, 0 < capacity i := by rintro (i|j) <;> norm_num [capacity]
  constructor
  · rintro h _ ⟨c,a,w,hl,rfl⟩
    let q : Charge m → ℝ := Sum.elim a w
    have hq : Prices (cost c) q := (legal_iff c q).mpr hl
    exact (weak (h c) hq).trans_eq (congrArg (L * ·) (price_sum q))
  · intro h c
    apply (duality hc hL).mpr
    intro q hq
    rw [price_sum]
    exact h _ ⟨c,_,_,(legal_iff c q).mp hq,rfl⟩

theorem exact_guarantee {z : ℝ} (hz : 0 < z) (hl : IsLeast (objectives m) z) :
    IsGreatest (attainable m) (1-1/z) := by
  constructor
  · unfold attainable
    simp only [Set.mem_ofPred_eq,sub_sub_cancel]
    apply (certificate (one_div_pos.mpr hz).le).mpr
    intro y hy
    rw [one_div,inv_mul_eq_div]
    exact (one_le_div hz).mpr (hl.2 hy)
  · intro r hr
    obtain ⟨c,a,w,l,he⟩ := hl.1
    let q : Charge m → ℝ := Sum.elim a w
    have hq : Prices (cost c) q := (legal_iff c q).mpr l
    have h := weak (hr c) hq
    rw [price_sum,show obj (q ∘ Sum.inl) (q ∘ Sum.inr) = z from he] at h
    linarith [(div_le_iff₀ hz).mpr h]

/-- The optimal uniform guarantee, quantified over actual distributions
on the listed moves and over every word of length n+4. -/
theorem padovan (n : ℕ) :
    IsGreatest (attainable (n+4)) ((11*(pad n).x-4)/(15*(pad n).x-6)) := by
  have hp := (pad_ok n).2.2
  have hd : 0 < 4*(pad n).x-2 := by linarith
  have hs : 0 < 15*(pad n).x-6 := by linarith
  have hz : 0 < 3+3*(pad n).x/(4*(pad n).x-2) :=
    add_pos (by norm_num) (div_pos (by linarith) hd)
  convert exact_guarantee hz (cheapest n) using 1
  have eg : 3+3*(pad n).x/(4*(pad n).x-2) = (15*(pad n).x-6)/(4*(pad n).x-2) := by
    rw [eq_div_iff hd.ne',add_mul,div_mul_cancel₀ _ hd.ne']
    ring
  rw [eg,one_div,inv_div]
  rw [div_eq_iff hs.ne',sub_mul,div_mul_cancel₀ _ hs.ne']
  ring

theorem vertices {c : Word m} {a : Vec} {w : Price m} (l : Legal c a w) :
    3 * Limit w ≤ ∑ i, a i := by
  rw [Fin.sum_univ_three]
  linarith [l.vertex 0,l.vertex 1,l.vertex 2]

theorem one_row {c : Word m} {a : Vec} {w : Price m} (l : Legal c a w) (i : Fin m) :
    w i ≤ (∑ k, a k) - 2 * Limit w := by
  have hb := l.mid (c i)
  unfold atTime budget at hb
  have h : w i ≤ ∑ j, if 0 ≤ j.val ∧ c j = c i then w j else 0 := by
    apply le_trans _ (Finset.single_le_sum (s := Finset.univ)
      (fun j _ => show 0 ≤ if 0 ≤ j.val ∧ c j = c i then w j else 0 by
        split; exact l.rows j; exact le_rfl) (Finset.mem_univ i))
    simp
  linarith [l.vertex (c i)]

theorem pair_rows {c : Word m} {a : Vec} {w : Price m} (l : Legal c a w)
    {i j : Fin m} (h : i < j) : w i + w j ≤ (∑ k, a k) - 2 * Limit w := by
  let k := c j
  let f : ℕ → Fin m → ℝ := fun t u => if t ≤ u.val ∧ c u = k then w u else 0
  have nf : ∀ t u, 0 ≤ f t u := by
    intro t u
    unfold f
    split; exact l.rows u; exact le_rfl
  have vk := l.vertex k
  by_cases e : k = c i
  · have x : w i + w j ≤ ∑ u, f 0 u := by
      have s := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ ({i,j} : Finset (Fin m))) (fun u _ _ => nf 0 u)
      simpa [f,h.ne,e.symm,show c j = k from rfl] using s
    have hb := l.mid k
    unfold atTime budget at hb
    unfold f at x
    linarith
  · have x : w j ≤ ∑ u, f i.val u := by
      have s := Finset.single_le_sum (f:=f i.val) (fun u _ => nf i.val u) (Finset.mem_univ j)
      rw [show f i.val j = w j by simp [f,k,show i.val ≤ j.val from h.le]] at s
      exact s
    have hb := l.pivot i k e
    unfold atTime budget at hb
    unfold f at x
    linarith

theorem cheapest_empty : IsLeast (objectives 0) 6 := by
  constructor
  · refine ⟨Fin.elim0, fun _ => 1, Fin.elim0, ?_, ?_⟩
    · constructor <;> norm_num [Limit,atTime,budget]
    · norm_num [obj,Fin.sum_univ_three]
  · rintro _ ⟨c,a,w,l,rfl⟩
    have h := vertices l
    simp [Limit] at h
    simp [obj]
    linarith

theorem cheapest_first_two {m : ℕ} (hm : m=1 ∨ m=2) : IsLeast (objectives m) (9/2) := by
  constructor
  · rcases hm with rfl|rfl
    · refine ⟨fun _ => 0,fun _ => 1/2,fun _ => 1/2,?_,?_⟩
      · constructor
        · norm_num
        · norm_num
        · norm_num [Limit,Fin.sum_univ_one]
        · intro k; fin_cases k <;> norm_num [atTime,budget,Limit,Fin.sum_univ_one,Fin.sum_univ_three]
        · intro j k; fin_cases j; fin_cases k <;>
            norm_num [atTime,budget,Limit,Fin.sum_univ_one,Fin.sum_univ_three]
      · norm_num [obj,Fin.sum_univ_one,Fin.sum_univ_three]
    · refine ⟨fun _ => 0,fun _ => 1/2,fun _ => 1/4,?_,?_⟩
      · constructor
        · norm_num
        · norm_num
        · norm_num [Limit,Fin.sum_univ_two]
        · intro k; fin_cases k <;> norm_num [atTime,budget,Limit,Fin.sum_univ_two,Fin.sum_univ_three]
        · intro j k; fin_cases j <;> fin_cases k <;>
            norm_num [atTime,budget,Limit,Fin.sum_univ_two,Fin.sum_univ_three]
      · norm_num [obj,Fin.sum_univ_two,Fin.sum_univ_three]
  · rintro _ ⟨c,a,w,l,rfl⟩
    have h := vertices l
    have h' : (∑ j, w j) ≤ (∑ k, a k) - 2 * Limit w := by
      rcases hm with rfl|rfl
      · rw [Fin.sum_univ_one]; exact one_row l 0
      · rw [Fin.sum_univ_two]; exact pair_rows l (by decide : (0 : Fin 2) < 1)
    unfold obj
    unfold Limit at *
    linarith

theorem cheapest_third : IsLeast (objectives 3) (21/5) := by
  constructor
  · refine ⟨![0,1,0],fun _ => 2/5,fun _ => 1/5,?_,?_⟩
    · constructor
      · norm_num
      · norm_num
      · norm_num [Limit,Fin.sum_univ_three]
      · intro k; fin_cases k <;> norm_num [atTime,budget,Limit,Fin.sum_univ_three]
      · intro j k; fin_cases j <;> fin_cases k <;>
          norm_num [atTime,budget,Limit,Fin.sum_univ_three]
    · norm_num [obj,Fin.sum_univ_three]
  · rintro _ ⟨c,a,w,l,rfl⟩
    have hv := vertices l
    have h1 := pair_rows l (by decide : (0 : Fin 3) < 1)
    have h2 := pair_rows l (by decide : (0 : Fin 3) < 2)
    have h3 := pair_rows l (by decide : (1 : Fin 3) < 2)
    simp only [Limit,obj,Fin.sum_univ_three] at *
    linarith

theorem empty : IsGreatest (attainable 0) (5/6) := by
  rw [show (5:ℝ)/6 = 1-1/6 by norm_num]
  exact exact_guarantee (by norm_num) (cheapest_empty)

theorem first_two {m : ℕ} (hm : m=1 ∨ m=2) : IsGreatest (attainable m) (7/9) := by
  rw [show (7:ℝ)/9 = 1-1/(9/2) by norm_num]
  exact exact_guarantee (by norm_num) (cheapest_first_two hm)

theorem third : IsGreatest (attainable 3) (16/21) := by
  rw [show (16:ℝ)/21 = 1-1/(21/5) by norm_num]
  exact exact_guarantee (by norm_num) (cheapest_third)

end BlueSkies.Words
