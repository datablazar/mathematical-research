module
public import BlueSkies.Patterns

/-! Sharp coverage for each fixed observation mask. The extremal tables
already have strictly positive widths, even at the anchors. -/
@[expose] public section
noncomputable section
namespace BlueSkies.Coverage
open Intervals Slacks Geometry Labels Laws Words Duality Patterns
open scoped Classical

variable {R : Type} {E : Mask R} {m : ℕ} {L : ℝ}

abbrev Role (m : ℕ) := Fin m ⊕ Col

theorem assign [Fintype R] (he : effective E = m+3) :
    ∃ role : R → Role m, (∀ j, ∃ r, Full E r ∧ role r = .inl j) ∧
      ∀ i, ∃ r, Pair E r i ∧ role r = .inr i := by
  have hk := kind_count E
  unfold effective at he
  have eq : Fintype.card (Whole E) = Fintype.card (Fin m ⊕ Extra E) := by
    rw [Fintype.card_sum,Fintype.card_fin]
    omega
  let σ := Fintype.equivOfCardEq eq
  let role (r : R) : Role m :=
    if h : Full E r then (σ ⟨r,h⟩).map id Subtype.val
    else if p : ∃ i, Pair E r i then .inr p.choose else .inr 0
  have e (x : Whole E) : role x.val = (σ x).map id Subtype.val := by
    simp [role,x.property]
  refine ⟨role,?_,?_⟩
  · intro j
    obtain ⟨x,h⟩ := σ.surjective (.inl j)
    exact ⟨x.val,x.property,by rw [e,h]; rfl⟩
  · intro i
    by_cases h : Kind E i
    · obtain ⟨r,p,n⟩ := h
      have hex : ∃ k, Pair E r k := ⟨i,p⟩
      have eq' : hex.choose = i := by
        by_contra hn
        exact n (full_of_two hex.choose_spec p hn)
      refine ⟨r,p,?_⟩
      simp [role,n,hex,eq']
    · obtain ⟨x,h⟩ := σ.surjective (.inr ⟨i,h⟩)
      exact ⟨x.val,⟨x.property i,x.property _⟩,by rw [e,h]; rfl⟩

def anchorL (k : Col) : Vec := fun i => if k=i then 1/3 else -1
def anchorU (k : Col) : Vec := fun i => if k+1=i then 0 else 2

theorem anchor_ok (k i : Col) :
    anchorL k i < anchorU k i ∧ anchorL k i - anchorU k (i+1) ≤ 1/3 ∧
    1/3 ≤ anchorU k i - anchorL k (i+1) := by
  fin_cases k <;> fin_cases i <;> norm_num [anchorL,anchorU]

/-- A simultaneous realisation of any sum-two slack triple below one. -/
theorem row {s : Vec} (hu : ∀ i, s i < 1) (h : ∑ i,s i = 2) :
    ∃ l u : Vec, ∀ i, l i < u i ∧ l i - u (i+1) = 1/3-s i ∧
      u i - l (i+1) = 1/3 := by
  let w (i : Col) := 1 - s (i+1)
  have e : ∑ i, (w i - 1/3) = 0 := by
    rw [Fin.sum_univ_three]
    rw [Fin.sum_univ_three] at h
    change (1-s 1-1/3)+(1-s 2-1/3)+(1-s 0-1/3)=0
    linarith
  obtain ⟨l,hl⟩ := integrate (d:=fun i => w i - 1/3) e
  refine ⟨l,fun i => l i+w i,fun i => ?_⟩
  have hi : l (i+1)-l i = w i-1/3 := congrFun hl i
  have he := cycle_sum s i
  rw [h] at he
  simp only [w,step] at *
  exact ⟨by linarith [hu (i+1)],by linarith,by linarith⟩

def centre : Vec := fun _ => 1/3

theorem example_table (c : Word m) [Fintype R] (he : effective E = m+3) :
    ∃ B : Bands R, (∀ r i, B.l r i < B.u r i) ∧ Normal E B centre ∧
      ∀ j, ∃ r, Core E B centre r ∧ hard c j = slack E B centre r := by
  obtain ⟨f,hf,ha⟩ := assign he
  choose l u h using fun j => row (hard_lt c j) (hard_sum c j)
  let low (r : R) := Sum.elim l anchorL (f r)
  let high (r : R) := Sum.elim u anchorU (f r)
  have hv (r i) : low r i < high r i ∧ low r i - high r (i+1) ≤ 1/3 ∧
      1/3 ≤ high r i - low r (i+1) := by
    unfold low high
    cases f r with
    | inl j =>
      simp only [Sum.elim_inl]
      exact ⟨(h j i).1,((h j i).2.1).trans_le (sub_le_self _ ((valid_hard c).pos j i).le),
        (h j i).2.2.ge⟩
    | inr k => exact anchor_ok k i
  let B : Bands R := ⟨low,high,fun r i => (hv r i).1.le⟩
  have et : (∑ i, centre i) = 1 := by norm_num [centre]
  refine ⟨B,fun r i => (hv r i).1,⟨fun r i _ => (hv r i).2,by rw [et];norm_num,?_⟩,?_⟩
  · intro i
    obtain ⟨r,p,e⟩ := ha i
    exact ⟨r,p,by simp [lo,B,low,high,e,anchorL,anchorU,centre]⟩
  · intro j
    obtain ⟨r,p,e⟩ := hf j
    have eq : hard c j = slack E B centre r := by
      funext i
      have hp : Pair E r i := ⟨p _,p _⟩
      rw [slack,ite_eq_left hp,et,div_one]
      simp only [lo,B,low,high,e,Sum.elim_inl,(h j i).2.1,centre]
      ring
    exact ⟨r,⟨p,by rw [←eq]; exact (valid_hard c).pos j⟩,eq⟩

/-- A limit valid for all pairwise compatible tables on E, with the
same limit attained on a table of strictly positive interval lengths. -/
def Sharp (E : Mask R) (q : ℝ) : Prop :=
  (∀ B, PairwiseOK E B → Covered E B (1-q)) ∧
  ∃ B, (∀ r i, B.l r i < B.u r i) ∧ PairwiseOK E B ∧
    ∀ t : ℝ, t ≤ 1 → Covered E B (1-t) → t ≤ q

theorem expenditure {c : Word m} {B : Bands R} (n : Normal E B centre)
    (h : ∀ j, ∃ r, Core E B centre r ∧ hard c j = slack E B centre r)
    (x : Covered E B L) : Feasible (cost c) capacity L := by
  obtain ⟨I,fi,μ,f,hs⟩ := necessary n x
  apply upper
  refine ⟨I,fi,μ.p,μ.ok,f,?_⟩
  rintro (i|j)
  · simp only [axis_fee,capacity,Sum.elim_inl]
    exact (hs.coord i).trans_eq (mul_comm _ _)
  · obtain ⟨r,hr,e⟩ := h j
    simp only [row_fee e,capacity,Sum.elim_inr]
    exact (hs.row r hr).trans_eq (mul_comm _ _)

variable [Fintype R]
theorem extremal (he : effective E = m+3) {z : ℝ} (hz : 0 < z)
    (hb : IsLeast (objectives m) z) : Sharp E (1-1/z) := by
  constructor
  · intro B hp
    exact uniform he.le hp (by linarith [one_div_pos.mpr hz]) (exact_guarantee hz hb).1
  · obtain ⟨c,a,w,h,ho⟩ := hb.1
    obtain ⟨B,hw,n,hs⟩ := example_table c he
    refine ⟨B,hw,(tests_iff E B).mpr ⟨_,n.test⟩,fun t _ ht => ?_⟩
    let q : Charge m → ℝ := Sum.elim a w
    have hq : Prices (cost c) q := (legal_iff c q).mpr h
    have e := weak (expenditure n hs ht) hq
    rw [price_sum,show obj (q ∘ Sum.inl) (q ∘ Sum.inr) = z from ho] at e
    linarith [(div_le_iff₀ hz).mpr e]

theorem small (he : effective E < 3) : Sharp E 1 := by
  let B : Bands R := ⟨fun _ _ => 0,fun _ _ => 1,fun _ _ => zero_le_one⟩
  refine ⟨fun _ hp => trivial_pattern he hp (by norm_num),B,fun _ _ => zero_lt_one,
    ?_,fun _ h _ => h⟩
  exact fun _ => ⟨fun _ => 0,fun _ => 0,fun _ _ _ _ => by simp [Inside,B]⟩

theorem three (he : effective E = 3) : Sharp E (5/6) := by
  rw [show (5:ℝ)/6 = 1-1/6 by norm_num]
  exact extremal (m:=0) he (by norm_num) cheapest_empty

theorem four_five (he : effective E = 4 ∨ effective E = 5) : Sharp E (7/9) := by
  rw [show (7:ℝ)/9 = 1-1/(9/2) by norm_num]
  rcases he with e|e
  · exact extremal (m:=1) e (by norm_num) (cheapest_first_two (.inl rfl))
  · exact extremal (m:=2) e (by norm_num) (cheapest_first_two (.inr rfl))

theorem six (he : effective E = 6) : Sharp E (16/21) := by
  rw [show (16:ℝ)/21 = 1-1/(21/5) by norm_num]
  exact extremal (m:=3) he (by norm_num) cheapest_third

theorem seven_onward (n : ℕ) (he : effective E = n+7) :
    Sharp E ((11*(Growth.pad n).x-4)/(15*(Growth.pad n).x-6)) := by
  have hp := (Growth.pad_ok n).2.2
  have hd : 0 < 4*(Growth.pad n).x-2 := by linarith
  have hs : 0 < 15*(Growth.pad n).x-6 := by linarith
  have hz : 0 < 3+3*(Growth.pad n).x/(4*(Growth.pad n).x-2) :=
    add_pos (by norm_num) (div_pos (by linarith) hd)
  convert extremal he hz (cheapest n) using 1
  have eg : 3+3*(Growth.pad n).x/(4*(Growth.pad n).x-2) =
       (15*(Growth.pad n).x-6)/(4*(Growth.pad n).x-2) := by
    rw [eq_div_iff hd.ne',add_mul,div_mul_cancel₀ _ hd.ne']
    ring
  rw [eg,one_div,inv_div,div_eq_iff hs.ne',sub_mul,div_mul_cancel₀ _ hs.ne']
  ring

end BlueSkies.Coverage
