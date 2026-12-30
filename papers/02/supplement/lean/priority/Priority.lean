import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open Filter Topology

/-!
# Priority scheduling for semicomputable directions

The action rule uses Nat.pair, which increases along each row. States store
the surviving scales and the number of actions of every row, including those
whose marks were erased. The evidence relation is arbitrary for malformed
rows. A successful row is specified by the exact tests in 'Reads' below.
The construction is over the reals to reason about its limit. Computability
of the witnesses and the rational linear programmes are outside this file.
-/

noncomputable section

namespace Priority

def row (p : ℕ) := p.unpair.1
def target (p : ℕ) := p.unpair.2

@[simp] theorem row_pair (e j : ℕ) : row (Nat.pair e j) = e := by simp [row]
@[simp] theorem target_pair (e j : ℕ) : target (Nat.pair e j) = j := by simp [target]
@[simp] theorem pair_rank (p : ℕ) : Nat.pair (row p) (target p) = p :=
  Nat.pair_unpair p

def eps (j : ℕ) : ℝ := (1 / 2 : ℝ) ^ j / 8
def weight (p k : ℕ) : ℝ := (1 / 2 : ℝ) ^ p * (1 / 2 : ℝ) ^ k / 16

theorem eps_pos (j : ℕ) : 0 < eps j := by unfold eps; positivity
theorem weight_pos (p k : ℕ) : 0 < weight p k := by unfold weight; positivity

/-- Restrict a proposed displacement only by surviving marks of smaller rank. -/
def cap (mark : ℕ → Option ℝ) : ℕ → ℝ
  | 0 => 1
  | p + 1 => min (cap mark p) ((mark p).elim 1 (fun b => eps (target p) * b))

theorem cap_pos {mark : ℕ → Option ℝ}
    (h : ∀ p b, mark p = some b → 0 < b) (p : ℕ) : 0 < cap mark p := by
  induction p with
  | zero => exact zero_lt_one
  | succ p ih =>
    rw [cap]
    refine lt_min ih ?_
    cases h' : mark p with
    | none => exact zero_lt_one
    | some b => exact mul_pos (eps_pos _) (h p b h')

theorem cap_le_one (mark : ℕ → Option ℝ) (p : ℕ) : cap mark p ≤ 1 := by
  induction p with
  | zero => exact le_rfl
  | succ p ih => exact (min_le_left _ _).trans ih

theorem cap_at {mark : ℕ → Option ℝ} {p q : ℕ} {b : ℝ}
    (hm : mark p = some b) (hp : p < q) : cap mark q ≤ eps (target p) * b := by
  induction q, hp using Nat.le_induction with
  | base => rw [cap, hm]; exact min_le_right _ _
  | succ q _ ih => exact (min_le_left _ _).trans ih

theorem cap_ext {m n : ℕ → Option ℝ} (p : ℕ)
    (h : ∀ q < p, m q = n q) : cap m p = cap n p := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [cap, cap, h p (by omega), ih (fun q hq => h q (by omega))]

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A row provides evidence at stage s and a unit-bounded direction at rank p. -/
structure Rule (X : Type*) [NormedAddCommGroup X] where
  column : ℕ → ℕ
  evidence : ℕ → ℕ → ℝ → X → Prop
  dir : ℕ → ℕ → X
  unit : ∀ s p, ‖dir s p‖ ≤ 1

structure State (X : Type*) where
  point : X
  mark : ℕ → Option ℝ
  count : ℕ → ℕ

def scale (a : State X) (p : ℕ) : ℝ :=
  weight p (a.count (row p)) * cap a.mark p

def Wants (R : Rule X) (s : ℕ) (a : State X) (p : ℕ) : Prop :=
  p ≤ s ∧ a.mark p = none ∧
  (∀ j < target p, a.mark (Nat.pair (row p) j) ≠ none) ∧
  R.evidence s p (eps (target p) * scale a p) a.point

open scoped Classical in
def choose (R : Rule X) (s : ℕ) (a : State X) : Option ℕ :=
  if h : ∃ p, Wants R s a p then some (Nat.find h) else none

def advance (R : Rule X) (s : ℕ) (a : State X) (p : ℕ) : State X :=
  { point := a.point + scale a p • R.dir s p
    mark := fun q => if q < p then a.mark q else if q = p then some (scale a p) else none
    count := fun e => if e = row p then a.count e + 1 else a.count e }

def run (R : Rule X) : ℕ → State X
  | 0 => ⟨0, fun _ => none, fun _ => 0⟩
  | s+1 => match choose R s (run R s) with
    | none => run R s
    | some p => advance R s (run R s) p

def pick (R : Rule X) (s : ℕ) := choose R s (run R s)

theorem step {R : Rule X} {s p : ℕ} (h : pick R s = some p) :
    run R (s+1) = advance R s (run R s) p := by
  unfold pick at h
  rw [run, h]

theorem idle {R : Rule X} {s : ℕ} (h : pick R s = none) :
    run R (s+1) = run R s := by
  unfold pick at h
  rw [run, h]

theorem wants {R : Rule X} {s p : ℕ} (h : pick R s = some p) :
    Wants R s (run R s) p := by
  classical
  unfold pick choose at h
  split at h
  · rename_i h'
    rw [← Option.some.inj h]
    exact Nat.find_spec h'
  · contradiction

theorem priority {R : Rule X} {s p : ℕ} (h : Wants R s (run R s) p) :
    ∃ q ≤ p, pick R s = some q := by
  classical
  have hex : ∃ q, Wants R s (run R s) q := ⟨p,h⟩
  exact ⟨Nat.find hex, Nat.find_min' hex h, by simp [pick, choose, hex]⟩

variable {R : Rule X} {s S t p q e j : ℕ}

theorem marks_pos (R : Rule X) (s : ℕ) :
    ∀ p b, (run R s).mark p = some b → 0 < b := by
  induction s with
  | zero => simp [run]
  | succ s ih =>
    intro p b h
    cases h' : pick R s with
    | none => rw [idle h'] at h; exact ih p b h
    | some q =>
      rw [step h'] at h
      simp only [advance] at h
      split at h
      · exact ih p b h
      · split at h
        · rw [← Option.some.inj h]
          exact mul_pos (weight_pos _ _) (cap_pos ih _)
        · contradiction

theorem scale_pos (R : Rule X) (s p : ℕ) : 0 < scale (run R s) p :=
  mul_pos (weight_pos _ _) (cap_pos (marks_pos R s) _)

theorem mark_hit (h : pick R s = some p) :
    (run R (s+1)).mark p = some (scale (run R s) p) := by
  simp [step h, advance]

/-- If no rank at most p acts, the mark at p remains unchanged. -/
theorem mark_unchanged (h : ∀ q ≤ p, pick R s ≠ some q) :
    (run R (s+1)).mark p = (run R s).mark p := by
  cases h' : pick R s with
  | none => rw [idle h']
  | some q =>
    have hlt := lt_of_not_ge (fun hq => h q hq h')
    simp [step h', advance, hlt]

/-- No action of rank less than n after the beginning of stage S. -/
def Quiet (R : Rule X) (S n : ℕ) : Prop :=
  ∀ t ≥ S, ∀ p < n, pick R t ≠ some p

theorem quiet_later (h : Quiet R S p) (ht : S ≤ t) : Quiet R t p :=
  fun _ hu _ hq => h _ (ht.trans hu) _ hq

theorem quiet_marks (h : Quiet R S p) (hq : q < p) (ht : S ≤ t) :
    (run R t).mark q = (run R S).mark q := by
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ t ht ih =>
    exact (mark_unchanged (fun _ hk => h t ht _ (lt_of_le_of_lt hk hq))).trans ih

/-- With more urgent ranks settled, a hit cannot be undone. -/
theorem preserve (h : Quiet R S p) (hs : S ≤ s) (hit : pick R s = some p) :
    Quiet R (s+1) (p+1) := by
  have hm : ∀ t ≥ s+1, (run R t).mark p = some (scale (run R s) p) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact mark_hit hit
    | succ t ht ih =>
      refine (mark_unchanged ?_).trans ih
      intro q hq heq
      rcases hq.eq_or_lt with rfl | hlt
      · have hn := (wants heq).2.1
        rw [ih] at hn
        contradiction
      · exact h t (by omega) q hlt heq
  intro t ht q hq heq
  by_cases eq : q = p
  · subst q
    have hn := (wants heq).2.1
    rw [hm t ht] at hn
    contradiction
  · exact h t (by omega) q (by omega) heq

/-- Finite injury is unconditional, even if every evidence test is malformed. -/
theorem finite_injury (R : Rule X) (p : ℕ) : ∃ S, Quiet R S p := by
  induction p with
  | zero => exact ⟨0, fun _ _ _ hp => False.elim (Nat.not_lt_zero _ hp)⟩
  | succ p ih =>
    obtain ⟨S,h⟩ := ih
    by_cases hact : ∃ s ≥ S, pick R s = some p
    · obtain ⟨s,hs,hit⟩ := hact
      exact ⟨s+1,preserve h hs hit⟩
    · refine ⟨S,?_⟩
      intro t ht q hq hit
      by_cases eq : q = p
      · subst q; exact hact ⟨t,ht,hit⟩
      · exact h t ht q (by omega) hit

/-- Count actual invocations before time t, including injuries. -/
def hits (R : Rule X) (p t : ℕ) : ℕ :=
  ∑ s ∈ Finset.range t, if pick R s = some p then 1 else 0

private def markBit (a : Option ℝ) : ℕ := if a = none then 0 else 1

/-- Each action at p either still carries a mark or has been followed by
an action at a smaller rank, which can erase only one mark at p. -/
private theorem balance (R : Rule X) (p t : ℕ) :
    hits R p t ≤ (∑ q ∈ Finset.range p, hits R q t) + markBit ((run R t).mark p) := by
  induction t with
  | zero => simp [hits]
  | succ t ih =>
    have hs (q : ℕ) : hits R q (t+1) =
        hits R q t + if pick R t = some q then 1 else 0 := Finset.sum_range_succ _ _
    simp_rw [hs]
    rw [Finset.sum_add_distrib]
    cases hit : pick R t with
    | none => simpa [idle hit] using ih
    | some q =>
      rcases lt_trichotomy q p with h | h | h
      · have hsum : (∑ i ∈ Finset.range p, if some q = some i then 1 else 0 : ℕ) = 1 := by
          simp [Finset.sum_ite_eq,Finset.mem_range,h]
        rw [hsum,ite_eq_right (by simpa using h.ne)]
        have hb : markBit ((run R t).mark p) ≤ 1 := by unfold markBit; split <;> omega
        omega
      · subst q
        rw [(wants hit).2.1] at ih
        rw [mark_hit hit]
        simp only [markBit,↓reduceIte,reduceCtorEq] at ih ⊢
        omega
      · have href : (run R (t+1)).mark p = (run R t).mark p := by
          simp [step hit,advance,h]
        rw [href,ite_eq_right (by simpa using h.ne')]
        omega

theorem prefix_bound (R : Rule X) (p t : ℕ) :
    (∑ q ∈ Finset.range p, hits R q t) + 1 ≤ 2^p := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Finset.sum_range_succ,pow_succ]
    have h := balance R p t
    have hb : markBit ((run R t).mark p) ≤ 1 := by unfold markBit; split <;> omega
    omega

/-- A uniform count bound, with no bound on the final stage. -/
theorem rank_bound (R : Rule X) (p t : ℕ) : hits R p t ≤ 2^p := by
  have h := balance R p t
  have hb : markBit ((run R t).mark p) ≤ 1 := by unfold markBit; split <;> omega
  exact h.trans ((Nat.add_le_add_left hb _).trans (prefix_bound R p t))

/-- The crucial waiting property. If the target is missing and ranks through
it are quiet, later targets cannot charge the same row. Consequently neither
its counter nor its proposed scale changes, despite arbitrary lower actions. -/
theorem waiting_interval (h : ∀ i ≥ S, i < t → ∀ q ≤ p, pick R i ≠ some q)
    (hole : (run R S).mark p = none)
    (ht : S ≤ t) :
    (run R t).count (row p) = (run R S).count (row p) ∧
    scale (run R t) p = scale (run R S) p := by
  have frozen : ∀ i ≥ S, i ≤ t → ∀ q ≤ p, (run R i).mark q = (run R S).mark q := by
    intro i hi it q hq
    induction i, hi using Nat.le_induction with
    | base => rfl
    | succ i hi ih =>
      exact (mark_unchanged (fun r hr => h i hi it r (hr.trans hq))).trans (ih (by omega))
  have fixed : ∀ i ≥ S, i ≤ t → (run R i).count (row p) = (run R S).count (row p) := by
    intro i hi it
    induction i, hi using Nat.le_induction with
    | base => rfl
    | succ i hi ih =>
      specialize ih (by omega)
      cases hit : pick R i with
      | none => rwa [idle hit]
      | some q =>
        have hq : p < q := by
          by_contra! hq
          exact h i hi it q hq hit
        have hrow : row p ≠ row q := by
          intro heq
          have hj : target p < target q := by
            have hpair : Nat.pair (row p) (target p) < Nat.pair (row p) (target q) := by
              calc
                _ = p := pair_rank p
                _ < q := hq
                _ = _ := by rw [heq, pair_rank]
            by_contra! hj
            rcases hj.eq_or_lt with hj | hj
            · rw [hj] at hpair; exact (lt_irrefl _ hpair)
            · exact (Nat.pair_lt_pair_right _ hj).not_ge hpair.le
          have hm := (wants hit).2.2.1 (target p) hj
          rw [← heq, pair_rank] at hm
          exact hm ((frozen i hi (by omega) p le_rfl).trans hole)
        simpa [step hit, advance, hrow] using ih
  have hc := fixed t ht le_rfl
  refine ⟨hc, ?_⟩
  unfold scale
  rw [hc, cap_ext p (m:=(run R t).mark) (n:=(run R S).mark)
    (fun q hq => frozen t ht le_rfl q hq.le)]

theorem waiting (h : Quiet R S (p+1)) (hole : (run R S).mark p = none)
    (ht : S ≤ t) :
    (run R t).count (row p) = (run R S).count (row p) ∧
    scale (run R t) p = scale (run R S) p :=
  waiting_interval (fun i hi _ q hq => h i hi q (by omega)) hole ht

/-- Evidence is required only if the row is observed at a *fixed* positive
tolerance for a fixed target. This does not assume that its actual requests
occur, or that any of its ranks ever act. -/
def Offers (R : Rule X) (e : ℕ) : Prop :=
  ∀ j δ, 0 < δ → ∃ S, ∀ t ≥ S,
    R.evidence t (Nat.pair e j) δ (run R t).point

theorem settled_prefix (ok : Offers R e) (j : ℕ) :
    ∃ S, ∀ t ≥ S, ∀ i < j, (run R t).mark (Nat.pair e i) ≠ none := by
  induction j with
  | zero => exact ⟨0, fun _ _ _ hj => False.elim (Nat.not_lt_zero _ hj)⟩
  | succ j ih =>
    obtain ⟨A,ha⟩ := ih
    let p := Nat.pair e j
    obtain ⟨B,hb⟩ := finite_injury R (p+1)
    let S := max A B
    have h : Quiet R S (p+1) := quiet_later hb (le_max_right _ _)
    have hm : (run R S).mark p ≠ none := by
      intro hole
      obtain ⟨T,hT⟩ := ok j _ (mul_pos (eps_pos (target p)) (scale_pos R S p))
      let t := max S (max p T)
      have ht : S ≤ t := le_max_left _ _
      have req : Wants R t (run R t) p := by
        refine ⟨(le_max_left _ _).trans (le_max_right _ _),
          (quiet_marks h (by omega) ht).trans hole, ?_, ?_⟩
        · simpa [p] using ha t ((le_max_left _ _).trans ht)
        · rw [(waiting h hole ht).2]
          exact hT t ((le_max_right _ _).trans (le_max_right _ _))
      obtain ⟨q,hq,hit⟩ := priority req
      exact h t ht q (by omega) hit
    refine ⟨S,?_⟩
    intro t ht i hi
    by_cases eq : i = j
    · subst i
      exact fun heq => hm ((quiet_marks h (Nat.lt_succ_self p) ht).symm.trans heq)
    · exact ha t ((le_max_left _ _).trans ht) i (by omega)

/-- A surviving mark comes from a specific permanent action. -/
theorem origin (h : Quiet R S (p+1)) (hm : (run R S).mark p ≠ none) :
    ∃ s, pick R s = some p ∧ Quiet R (s+1) (p+1) := by
  induction S with
  | zero => exact False.elim (hm rfl)
  | succ s ih =>
    by_cases hp : pick R s = some p
    · exact ⟨s,hp,h⟩
    have hs : ∀ q ≤ p, pick R s ≠ some q := by
      intro q hq hhit
      rcases hq.eq_or_lt with rfl | hlt
      · exact hp hhit
      · apply hm
        simp [step hhit, advance, not_lt_of_ge hlt.le, hlt.ne']
    apply ih
    · intro t ht q hq
      rcases ht.eq_or_lt with rfl | hlt
      · exact hs q (by omega)
      · exact h t hlt q hq
    · rwa [mark_unchanged hs] at hm

theorem permanent (ok : Offers R e) (j : ℕ) :
    ∃ s, pick R s = some (Nat.pair e j) ∧ Quiet R (s+1) (Nat.pair e j+1) := by
  obtain ⟨A,ha⟩ := settled_prefix ok (j+1)
  obtain ⟨B,hb⟩ := finite_injury R (Nat.pair e j+1)
  exact origin (quiet_later hb (le_max_right A B))
    (ha _ (le_max_left A B) j (Nat.lt_succ_self _))

theorem survives (ok : Offers R e) (j : ℕ) :
    ∃ s, pick R s = some (Nat.pair e j) ∧ Quiet R (s+1) (Nat.pair e j+1) ∧
      ∀ t ≥ s+1, (run R t).mark (Nat.pair e j) = some (scale (run R s) (Nat.pair e j)) := by
  obtain ⟨s,hit,hq⟩ := permanent ok j
  exact ⟨s,hit,hq,fun _ ht => (quiet_marks hq (Nat.lt_succ_self _) ht).trans (mark_hit hit)⟩

/-! The geometric budget. Bounds are derived from actual events of the
scheduler. A rank may be injured many times, so its row counter is essential. -/

theorem count_le (R : Rule X) (s e : ℕ) : (run R s).count e ≤ s := by
  induction s with
  | zero => exact le_rfl
  | succ s ih =>
    cases h : pick R s with
    | none => rw [idle h]; omega
    | some q =>
      rw [step h]
      simp only [advance]
      split <;> omega

theorem count_mono (R : Rule X) (e : ℕ) :
    Monotone (fun s => (run R s).count e) := by
  apply monotone_nat_of_le_succ
  intro s
  cases h : pick R s with
  | none => rw [idle h]
  | some p => simp only [step h,advance]; split <;> omega

theorem count_lt (h : pick R s = some p) (hst : s < t) :
    (run R s).count (row p) < (run R t).count (row p) := by
  apply lt_of_lt_of_le _ (count_mono R (row p) (show s+1 ≤ t from hst))
  simp [step h,advance]

def code (R : Rule X) (s : ℕ) : ℕ × ℕ :=
  match pick R s with
  | none => (0,0)
  | some p => (p,(run R s).count (row p))

theorem no_repeat (hs : pick R s ≠ none) (ht : pick R t ≠ none)
    (eq : code R s = code R t) : s = t := by
  obtain ⟨p,hp⟩ := Option.ne_none_iff_exists'.mp hs
  obtain ⟨q,hq⟩ := Option.ne_none_iff_exists'.mp ht
  simp [code,hp,hq] at eq
  obtain ⟨rfl,hcount⟩ := eq
  rcases lt_trichotomy s t with h | h | h
  · exact False.elim ((count_lt hp h).ne hcount)
  · exact h
  · exact False.elim ((count_lt hq h).ne hcount.symm)

def charge (R : Rule X) (s : ℕ) : ℝ :=
  if pick R s ≠ none then weight (code R s).1 (code R s).2 else 0

theorem charge_nonneg (R : Rule X) (s : ℕ) : 0 ≤ charge R s := by
  unfold charge
  split
  · exact (weight_pos _ _).le
  · exact le_rfl

private theorem rectangle (n : ℕ) :
    ∑ a ∈ Finset.range n ×ˢ Finset.range n, weight a.1 a.2 ≤ 1/4 := by
  have geo : ∑ k ∈ Finset.range n, (1/2:ℝ)^k = 2-2*(1/2:ℝ)^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  have h0 : 0 ≤ ∑ k ∈ Finset.range n, (1/2:ℝ)^k := by positivity
  have h2 : ∑ k ∈ Finset.range n, (1/2:ℝ)^k ≤ 2 := by
    rw [geo]
    exact sub_le_self _ (by positivity)
  rw [Finset.sum_product']
  have wt (p k : ℕ) : weight p k = (1/2:ℝ)^p * (1/2:ℝ)^k * 16⁻¹ := by
    rw [weight, div_eq_mul_inv]
  simp_rw [wt, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  nlinarith [mul_le_mul h2 h2 h0 (by norm_num : (0:ℝ) ≤ 2)]

theorem budget (R : Rule X) (n : ℕ) :
    ∑ s ∈ Finset.range n, charge R s ≤ 1/4 := by
  let a := (Finset.range n).filter (fun s => pick R s ≠ none)
  have inj : Set.InjOn (code R) ↑a := by
    intro s hs t ht
    exact no_repeat (Finset.mem_filter.mp hs).2 (Finset.mem_filter.mp ht).2
  have sub : a.image (code R) ⊆ Finset.range n ×ˢ Finset.range n := by
    intro b hb
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨hsn,hs'⟩ := Finset.mem_filter.mp hs
    obtain ⟨p,hp⟩ := Option.ne_none_iff_exists'.mp hs'
    have lt := Finset.mem_range.mp hsn
    simp only [code, hp, Finset.mem_product, Finset.mem_range]
    exact ⟨(wants hp).1.trans_lt lt,(count_le R s _).trans_lt lt⟩
  calc
    _ = ∑ b ∈ a.image (code R), weight b.1 b.2 := by
      rw [Finset.sum_image inj]
      exact (Finset.sum_filter (fun s => pick R s ≠ none)
        (fun s => weight (code R s).1 (code R s).2)).symm
    _ ≤ ∑ b ∈ Finset.range n ×ˢ Finset.range n, weight b.1 b.2 :=
      Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => (weight_pos _ _).le)
    _ ≤ _ := rectangle n

def delta (R : Rule X) (s : ℕ) := (run R (s+1)).point - (run R s).point

theorem delta_bound {C : ℝ} (hcap : ∀ q, pick R s = some q →
    cap (run R s).mark q ≤ C) :
    ‖delta R s‖ ≤ charge R s * C := by
  cases h : pick R s with
  | none => simp [delta, idle h, charge, h]
  | some q =>
    have hp := scale_pos R s q
    have hd : delta R s = scale (run R s) q • R.dir s q := by
      simp [delta, step h, advance]
    rw [hd,norm_smul,Real.norm_eq_abs,abs_of_pos hp]
    calc
      _ ≤ scale (run R s) q := mul_le_of_le_one_right hp.le (R.unit s q)
      _ ≤ _ := by
        simp only [scale, charge, h, code, ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte]
        exact mul_le_mul_of_nonneg_left (hcap q h) (weight_pos _ _).le

theorem delta_le (R : Rule X) (s : ℕ) : ‖delta R s‖ ≤ charge R s := by
  simpa using delta_bound (R:=R) (s:=s) (C:=1) (fun _ _ => cap_le_one _ _)

theorem partial_eq (R : Rule X) (n : ℕ) :
    ∑ s ∈ Finset.range n, delta R s = (run R n).point := by
  induction n with
  | zero => simp [run]
  | succ n ih => rw [Finset.sum_range_succ, ih, delta]; abel

def limit (R : Rule X) : X := ∑' s, delta R s

theorem converges [CompleteSpace X] (R : Rule X) :
    Tendsto (fun s => (run R s).point) atTop (𝓝 (limit R)) := by
  have h₁ : Summable (charge R) := summable_of_sum_range_le (charge_nonneg R) (budget R)
  have h₂ : Summable (delta R) := h₁.of_norm_bounded (delta_le R)
  simpa only [partial_eq,limit] using h₂.hasSum.tendsto_sum_nat

theorem tail_hold [CompleteSpace X] (hit : pick R s = some p)
    (h : Quiet R (s+1) (p+1)) :
    dist (limit R) (run R (s+1)).point ≤ eps (target p) * scale (run R s) p / 4 := by
  let C := eps (target p) * scale (run R s) p
  have hC : 0 < C := mul_pos (eps_pos _) (scale_pos _ _ _)
  rw [dist_eq_norm]
  refine le_of_tendsto ((converges R).sub tendsto_const_nhds).norm ?_
  apply eventually_atTop.mpr
  refine ⟨s+1, ?_⟩
  intro n hn
  change ‖(run R n).point - (run R (s+1)).point‖ ≤ C/4
  rw [← partial_eq, ← partial_eq, Finset.sum_range_sub_sum_range hn]
  let a := (Finset.range n).filter (fun i => s+1 ≤ i)
  have per : ∀ i ∈ a, ‖delta R i‖ ≤ charge R i * C := by
    intro i hi
    have hsi := (Finset.mem_filter.mp hi).2
    apply delta_bound
    intro q hq
    have hlt : p < q := by
      by_contra! hqp
      exact h i hsi q (by omega) hq
    exact cap_at ((quiet_marks h (Nat.lt_succ_self p) hsi).trans (mark_hit hit)) hlt
  have hle : ∑ i ∈ a, charge R i ≤ 1/4 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun i _ _ => charge_nonneg R i)).trans (budget R n)
  calc
    _ ≤ ∑ i ∈ a, ‖delta R i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ a, charge R i * C := Finset.sum_le_sum per
    _ ≤ _ := by rw [← Finset.sum_mul]; linarith [mul_le_mul_of_nonneg_right hle hC.le]

/-- A valid row's observed values have the claimed error, computations
eventually return at every requested precision, and the evidence test is the
paper's finite search. The point being approximated need not be computable.
For each stage s, column a, observed index i, and precision index m,
output s a i m records the available approximation. A target j tests
only the column R.column j. -/
structure Reads (R : Rule X) (e : ℕ) (u : ℕ → ℕ → X) where
  output : ℕ → ℕ → ℕ → ℕ → Option X
  accurate : ∀ s a i m v, output s a i m = some v → dist v (u a i) ≤ (1/2:ℝ)^m
  total : ∀ a i m, ∃ S, ∀ s ≥ S, ∃ v, output s a i m = some v
  test : ∀ s j δ, R.evidence s (Nat.pair e j) δ (run R s).point ↔
    ∃ i, j ≤ i ∧ i ≤ s ∧ ∃ m, m ≤ s ∧ ∃ v, output s (R.column j) i m = some v ∧
      dist v (run R s).point + (1/2:ℝ)^m < δ

variable {u : ℕ → ℕ → X} {col : ℕ}

theorem half_zero : Tendsto (fun n : ℕ => (1/2:ℝ)^n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem offers_of_reads [CompleteSpace X] (r : Reads R e u)
    (hu : ∀ a, Tendsto (u a) atTop (𝓝 (limit R))) : Offers R e := by
  intro j δ hδ
  have hd : 0 < δ/4 := by positivity
  obtain ⟨A,ha⟩ := Metric.tendsto_atTop.mp (hu (R.column j)) _ hd
  obtain ⟨B,hb⟩ := Metric.tendsto_atTop.mp (converges R) _ hd
  obtain ⟨m,hm⟩ := (half_zero.eventually (gt_mem_nhds hd)).exists
  let i := max A j
  obtain ⟨D,hD⟩ := r.total (R.column j) i m
  refine ⟨max (max B D) (max i m), ?_⟩
  intro s hs
  obtain ⟨v,hv⟩ := hD s (by omega)
  refine (r.test s j _).mpr ⟨i,le_max_right _ _,by omega,m,by omega,v,hv,?_⟩
  have h₁ := ha i (le_max_left _ _)
  have h₂ : dist (limit R) (run R s).point < δ/4 := by
    rw [dist_comm]
    exact hb s (by omega)
  have h₃ := r.accurate s (R.column j) i m v hv
  have h₄ := dist_triangle v (u (R.column j) i) (run R s).point
  have h₅ := dist_triangle (u (R.column j) i) (limit R) (run R s).point
  change (1/2:ℝ)^m < δ/4 at hm
  linarith

theorem near_of_hit (r : Reads R e u) (hit : pick R s = some (Nat.pair e j)) :
    ∃ i, j ≤ i ∧ i ≤ s ∧
      dist (run R s).point (u (R.column j) i) < eps j * scale (run R s) (Nat.pair e j) := by
  have h := (wants hit).2.2.2
  rw [target_pair, r.test] at h
  obtain ⟨i,hj,hi,m,_,v,hv,ht⟩ := h
  refine ⟨i,hj,hi,?_⟩
  have h₁ := r.accurate s (R.column j) i m v hv
  have h₂ := dist_triangle (run R s).point v (u (R.column j) i)
  rw [dist_comm _ v] at h₂
  linarith

theorem scale_small (R : Rule X) (s e j : ℕ) :
    scale (run R s) (Nat.pair e j) ≤ (1/2:ℝ)^j/16 := by
  let p := Nat.pair e j
  let k := (run R s).count (row p)
  have h₁ : (1/2:ℝ)^k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h₂ : (1/2:ℝ)^p ≤ (1/2:ℝ)^j :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.right_le_pair e j)
  calc
    _ ≤ weight p k := mul_le_of_le_one_right (weight_pos _ _).le (cap_le_one _ _)
    _ ≤ _ := by
      unfold weight
      linarith [mul_le_of_le_one_right (by positivity : 0 ≤ (1/2:ℝ)^p) h₁]

theorem scaled_error [CompleteSpace X] (r : Reads R e u)
    (hit : pick R s = some (Nat.pair e j)) (hq : Quiet R (s+1) (Nat.pair e j+1)) :
    ∃ i, j ≤ i ∧ i ≤ s ∧
      dist ((scale (run R s) (Nat.pair e j))⁻¹ • (limit R - u (R.column j) i))
        (R.dir s (Nat.pair e j)) ≤ 5 * eps j / 4 := by
  let p := Nat.pair e j
  let b := scale (run R s) p
  have hb : 0 < b := scale_pos _ _ _
  obtain ⟨i,hj,hi,hd⟩ := near_of_hit r hit
  refine ⟨i,hj,hi,?_⟩
  have htail := tail_hold hit hq
  rw [target_pair,dist_eq_norm] at htail
  rw [dist_eq_norm] at hd
  have hstep : (run R (s+1)).point = (run R s).point + b • R.dir s p := by
    rw [step hit]; rfl
  have heq : (limit R - u (R.column j) i) - b • R.dir s p =
      limit R - (run R (s+1)).point + ((run R s).point - u (R.column j) i) := by
    rw [hstep]
    abel
  have hnorm : ‖(limit R - u (R.column j) i) - b • R.dir s p‖ ≤ b * (5 * eps j / 4) := by
    rw [heq]
    apply (norm_add_le _ _).trans
    change _ ≤ eps j * b / 4 at htail
    change _ < eps j * b at hd
    linarith
  rw [dist_eq_norm]
  have hsmul : b⁻¹ • (limit R - u (R.column j) i) - R.dir s p =
      b⁻¹ • ((limit R - u (R.column j) i) - b • R.dir s p) := by
    rw [smul_sub _ (limit R - u (R.column j) i) (b • R.dir s p), inv_smul_smul₀ hb.ne']
  rw [hsmul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hb)]
  exact (inv_mul_le_iff₀ hb).mpr hnorm

/-- The target list comes arbitrarily close to y at arbitrarily late indices,
and the selected feasible vector is at least as close to the target as y.
The latter follows when y is feasible at all stages and rows choose a nearest
point to their target. -/
def Tracks (R : Rule X) (e col : ℕ) (z : ℕ → X) (y : X) : Prop :=
  (∀ N : ℕ, ∀ δ : ℝ, 0 < δ → ∃ j ≥ N, R.column j = col ∧ dist (z j) y < δ) ∧
  (∀ s j, dist (R.dir s (Nat.pair e j)) (z j) ≤ dist y (z j))

variable {z : ℕ → X} {y : X}

theorem close [CompleteSpace X] (r : Reads R e u)
    (hu : ∀ a, Tendsto (u a) atTop (𝓝 (limit R))) (hz : Tracks R e col z y)
    (N : ℕ) (δ : ℝ) (hd : 0 < δ) :
    ∃ i b, N ≤ i ∧ 0 < b ∧ b < δ ∧ dist (b⁻¹ • (limit R - u col i)) y < δ := by
  obtain ⟨M,hM⟩ := (eventually_atTop.mp (half_zero.eventually (gt_mem_nhds hd)))
  obtain ⟨j,hj,hcol,hzj⟩ := hz.1 (max N M) (δ/4) (by positivity)
  obtain ⟨s,hit,hq⟩ := permanent (offers_of_reads r hu) j
  obtain ⟨i,hi,_,hnear⟩ := scaled_error r hit hq
  rw [hcol] at hnear
  have hpow : (1/2:ℝ)^j < δ := hM j (by omega)
  refine ⟨i,scale (run R s) (Nat.pair e j),by omega,scale_pos _ _ _,?_,?_⟩
  · exact (scale_small R s e j).trans_lt (by linarith)
  · apply lt_of_le_of_lt (dist_triangle _ (R.dir s (Nat.pair e j)) _)
    have hdir := hz.2 s j
    have htri := dist_triangle (R.dir s (Nat.pair e j)) (z j) y
    rw [dist_comm y] at hdir
    unfold eps at hnear
    linarith

/-- A direction realised by actual observed indices and a positive null sequence. -/
def Direction (x : X) (u : ℕ → X) (y : X) : Prop :=
  ∃ (i : ℕ → ℕ) (b : ℕ → ℝ), StrictMono i ∧
    (∀ n, 0 < b n) ∧ Tendsto b atTop (𝓝 0) ∧
    Tendsto (fun n => (b n)⁻¹ • (x - u (i n))) atTop (𝓝 y)

theorem local_direction [CompleteSpace X] (r : Reads R e u)
    (hu : ∀ a, Tendsto (u a) atTop (𝓝 (limit R))) (hz : Tracks R e col z y) :
    Direction (limit R) (u col) y := by
  have h := fun n : ℕ => close r hu hz n ((1/2:ℝ)^n) (by positivity)
  choose i b h₁ h₂ h₃ h₄ using h
  obtain ⟨φ,hφ,hcomp⟩ := strictMono_subseq_of_id_le h₁
  refine ⟨i ∘ φ,b ∘ φ,hcomp,fun n => h₂ (φ n),?_,?_⟩
  · have hb : Tendsto b atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds half_zero ?_ ?_
      · exact fun n => (h₂ n).le
      · exact fun n => (h₃ n).le
    exact hb.comp hφ.tendsto_atTop
  · have he : Tendsto (fun n => (b n)⁻¹ • (limit R - u col (i n))) atTop (𝓝 y) := by
      rw [Metric.tendsto_atTop]
      intro δ hd
      obtain ⟨N,hN⟩ := eventually_atTop.mp (half_zero.eventually (gt_mem_nhds hd))
      exact ⟨N,fun n hn => (h₄ n).trans (hN n hn)⟩
    exact he.comp hφ.tendsto_atTop

theorem direction_rescale {w : ℕ → X} {x : X} {c : ℝ} (hc : 0 < c)
    (h : Direction x w (c • y)) : Direction x w y := by
  obtain ⟨i,b,hi,hb,ht,he⟩ := h
  refine ⟨i,fun n => c * b n,hi,fun n => mul_pos hc (hb n),?_,?_⟩
  · simpa using (tendsto_const_nhds (x:=c)).mul ht
  · have h' := (tendsto_const_nhds (x:=c⁻¹)).smul he
    simpa only [inv_smul_smul₀ hc.ne', mul_inv, mul_smul] using h'

/-! ## Witness geometry

For the paper use X = (Fin d → ℝ) with the supremum norm, and continuous
linear forms given by dot products. Accuracy is stated on the unit ball
so that the proof also applies to general real normed spaces. -/

structure Witnesses (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  good : Set ℕ
  level : ℕ → ℕ → ℕ
  estimate : ℕ → ℕ → X →L[ℝ] ℝ
  form : ℕ → X →L[ℝ] ℝ
  accurate : ∀ h ∈ good, ∀ s, 0 < level h s → ∀ y, ‖y‖ ≤ 1 →
    |estimate h s y - form h y| ≤ (1/2:ℝ)^(level h s)
  grows : ∀ h ∈ good, Monotone (level h)
  rises : ∀ h ∈ good, ∀ m, ∃ S, m ≤ level h S
  settles : ∀ h ∉ good, ∃ S, ∀ s ≥ S, level h s = level h S ∧ estimate h s = estimate h S

def Allowed (P : Witnesses X) (s e : ℕ) (y : X) : Prop :=
  ‖y‖ ≤ 1 ∧ ∀ h ≤ e, 0 < P.level h s →
    -((1/2:ℝ)^(P.level h s)) ≤ P.estimate h s y

/-- The same finite list of true witnesses is used for every direction. -/
def Dual (P : Witnesses X) (e : ℕ) (y : X) : Prop :=
  ∀ h ≤ e, h ∈ P.good → 0 ≤ P.form h y

structure Geometry (P : Witnesses X) (R : Rule X) (z : ℕ → X) : Prop where
  recurrent : ∀ col y, ‖y‖ ≤ 1 → ∀ N : ℕ, ∀ δ : ℝ, 0 < δ → ∃ j ≥ N,
    R.column j = col ∧ dist (z j) y < δ
  feasible : ∀ s p, Allowed P s (row p) (R.dir s p)
  nearest : ∀ s e j y, Allowed P s e y →
    dist (R.dir s (Nat.pair e j)) (z j) ≤ dist y (z j)

variable {P : Witnesses X} {h m n : ℕ}

/-- One false witness, including all the inequalities before it settles. -/
theorem eventually_false (bad : h ∉ P.good) :
    ∀ᶠ y in 𝓝 (0 : X), ∀ s, -((1/2:ℝ)^(P.level h s)) ≤ P.estimate h s y := by
  obtain ⟨T,hT⟩ := P.settles h bad
  have ev : ∀ᶠ y in 𝓝 (0 : X), ∀ s ∈ Set.Iic T,
      -((1/2:ℝ)^(P.level h s)) ≤ P.estimate h s y := by
    apply (eventually_all_finite (Set.finite_Iic T)).mpr
    intro s _
    have hpos : -((1/2:ℝ)^(P.level h s)) < P.estimate h s 0 := by
      rw [map_zero]
      exact neg_lt_zero.mpr (by positivity)
    exact (((P.estimate h s).continuous.tendsto 0).eventually
      (lt_mem_nhds hpos)).mono (fun _ ht => ht.le)
  apply ev.mono
  intro y hy s
  rcases le_total s T with hs | hs
  · exact hy s hs
  · rw [(hT s hs).1, (hT s hs).2]
    exact hy T (Set.mem_Iic.mpr le_rfl)

/-- One closed ball works for all stages, not just at a permanent action. -/
theorem inner (P : Witnesses X) (e : ℕ) :
    ∃ η : ℝ, 0 < η ∧ ∀ y, Dual P e y → ‖y‖ ≤ η → ∀ s, Allowed P s e y := by
  have ev : ∀ᶠ y in 𝓝 (0 : X), ∀ h ∈ Set.Iic e, h ∉ P.good →
      ∀ s, -((1/2:ℝ)^(P.level h s)) ≤ P.estimate h s y := by
    apply (eventually_all_finite (Set.finite_Iic e)).mpr
    intro h _
    by_cases hg : h ∈ P.good
    · exact Eventually.of_forall fun _ hbad => False.elim (hbad hg)
    · exact (eventually_false hg).mono (fun _ hy _ => hy)
  obtain ⟨δ,hδ,holds⟩ := Metric.eventually_nhds_iff.mp ev
  refine ⟨min 1 (δ/2),lt_min zero_lt_one (by positivity),?_⟩
  intro y hd hy s
  obtain ⟨hu,hb⟩ := le_min_iff.mp hy
  refine ⟨hu,?_⟩
  intro h he hl
  by_cases hg : h ∈ P.good
  · have ha := (abs_le.mp (P.accurate h hg s hl y hu)).1
    linarith [hd h he hg]
  · exact holds (by rw [dist_zero_right]; linarith) h he hg s

theorem tracks_of_dual (G : Geometry P R z) (hd : Dual P e y) :
    ∃ c : ℝ, 0 < c ∧ Tracks R e col z (c • y) := by
  obtain ⟨η,hη,small⟩ := inner P e
  let c := η / (‖y‖ + 1)
  have hc : 0 < c := div_pos hη (by positivity)
  have hy : ‖c • y‖ ≤ η := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hc]
    have heq : c * (‖y‖ + 1) = η := div_mul_cancel₀ _ (by positivity)
    linarith
  have hd' : Dual P e (c • y) := by
    intro h he hg
    rw [map_smul,smul_eq_mul]
    exact mul_nonneg hc.le (hd h he hg)
  have allowed := small _ hd' hy
  exact ⟨c,hc,G.recurrent col _ (allowed 0).1,fun s j => G.nearest s e j _ (allowed s)⟩

theorem on_dual [CompleteSpace X] (G : Geometry P R z) (r : Reads R e u)
    (hu : ∀ a, Tendsto (u a) atTop (𝓝 (limit R))) (hd : Dual P e y) :
    Direction (limit R) (u col) y := by
  obtain ⟨c,hc,hz⟩ := tracks_of_dual (col:=col) G hd
  exact direction_rescale hc (local_direction r hu hz)

/-- The order obstruction before finite-dimensional separation. -/
theorem from_below {w : ℕ → X} {x : X} (d : Direction x w y) (v : X →L[ℝ] ℝ)
    (hv : ∀ᶠ i in atTop, v (w i) ≤ v x) : 0 ≤ v y := by
  obtain ⟨i,b,hi,hb,_,he⟩ := d
  apply ge_of_tendsto ((v.continuous.tendsto y).comp he)
  apply (hi.tendsto_atTop.eventually hv).mono
  intro n hn
  change 0 ≤ v ((b n)⁻¹ • (x - w (i n)))
  rw [map_smul,smul_eq_mul,map_sub]
  exact mul_nonneg (inv_pos.mpr (hb n)).le (sub_nonneg.mpr hn)

/-! ## Quantitative tails for true witnesses

The two bounds below concern finite intervals of arbitrary length. In the
first the output is a sum of norms from one row. In the second it is the
total negative projected mass from rows subject to the given constraint. -/

def rowCost (R : Rule X) (e s : ℕ) : ℝ :=
  match pick R s with
  | none => 0
  | some p => if row p = e then ‖delta R s‖ else 0

def remaining (R : Rule X) (e s : ℕ) : ℝ :=
  (1/2:ℝ)^((run R s).count e) / 8

theorem pay_row (R : Rule X) (e s : ℕ) :
    rowCost R e s ≤ remaining R e s - remaining R e (s+1) := by
  cases hit : pick R s with
  | none => simp [rowCost,hit,remaining,idle hit]
  | some p =>
    by_cases he : e = row p
    · subst e
      simp only [rowCost,hit,↓reduceIte,remaining,step hit,advance,pow_succ]
      apply (delta_le R s).trans
      simp only [charge,code,hit,ne_eq,reduceCtorEq,not_false_eq_true,↓reduceIte,weight]
      have hp : (1/2:ℝ)^p ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hk : 0 ≤ (1/2:ℝ)^((run R s).count (row p)) := by positivity
      linarith [mul_le_mul_of_nonneg_right hp hk]
    · simp [rowCost,hit,Ne.symm he,remaining,step hit,advance,he]

theorem row_tail (R : Rule X) (e : ℕ) (hs : S ≤ n) :
    ∑ s ∈ Finset.Ico S n, rowCost R e s ≤ (1/2:ℝ)^((run R S).count e) / 8 := by
  calc
    _ ≤ ∑ s ∈ Finset.Ico S n, (remaining R e s - remaining R e (s+1)) :=
      Finset.sum_le_sum (fun s _ => pay_row R e s)
    _ = remaining R e S - remaining R e n := by
      rw [← neg_sub (remaining R e n), ← Finset.sum_Ico_sub _ hs, ← Finset.sum_neg_distrib]
      simp only [neg_sub]
    _ ≤ _ := sub_le_self _ (by unfold remaining; positivity)

def loss (P : Witnesses X) (R : Rule X) (h s : ℕ) : ℝ :=
  match pick R s with
  | none => 0
  | some p => if h ≤ row p then max 0 (-(P.form h (delta R s))) else 0

theorem good_estimate (G : Geometry P R z) (hg : h ∈ P.good)
    (hl : 0 < P.level h s) (hp : h ≤ row p) :
    -(2 * (1/2:ℝ)^(P.level h s)) ≤ P.form h (R.dir s p) := by
  have hd := (G.feasible s p).2 h hp hl
  have he := (abs_le.mp (P.accurate h hg s hl _ (R.unit s p))).2
  linarith

theorem loss_bound (G : Geometry P R z) (hg : h ∈ P.good) (hm : 0 < m)
    (hl : m ≤ P.level h s) :
    loss P R h s ≤ charge R s * (2 * (1/2:ℝ)^m) := by
  have ht : 0 ≤ charge R s * (2 * (1/2:ℝ)^m) := mul_nonneg (charge_nonneg R s) (by positivity)
  cases hit : pick R s with
  | none => simpa only [loss,hit] using ht
  | some p =>
    simp only [loss,hit]
    split
    · rename_i hp
      refine max_le ht ?_
      have hd : delta R s = scale (run R s) p • R.dir s p := by
        simp [delta,step hit,advance]
      rw [hd,map_smul,smul_eq_mul,← mul_neg]
      have hform : -(P.form h (R.dir s p)) ≤ 2 * (1/2:ℝ)^m := by
        have hpow : (1/2:ℝ)^(P.level h s) ≤ (1/2:ℝ)^m :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hl
        linarith [good_estimate G hg (hm.trans_le hl) hp]
      have hb : scale (run R s) p ≤ charge R s := by
        simp only [scale,charge,code,hit,ne_eq,reduceCtorEq,not_false_eq_true,↓reduceIte]
        exact mul_le_of_le_one_right (weight_pos _ _).le (cap_le_one _ _)
      exact (mul_le_mul_of_nonneg_left hform (scale_pos R s p).le).trans
        (mul_le_mul_of_nonneg_right hb (by positivity))
    · exact ht

/-- The estimate is available from any stage whose level reaches m. -/
theorem projection_tail (G : Geometry P R z) (hg : h ∈ P.good) (hm : 0 < m)
    (hs : m ≤ P.level h S) (n : ℕ) :
    ∑ s ∈ Finset.Ico S n, loss P R h s ≤ 2 * (1/2:ℝ)^m / 4 := by
  have sub : Finset.Ico S n ⊆ Finset.range n :=
    fun _ hi => Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2
  have hle : ∑ s ∈ Finset.Ico S n, charge R s ≤ 1/4 :=
    (Finset.sum_le_sum_of_subset_of_nonneg sub (fun s _ _ => charge_nonneg R s)).trans
      (budget R n)
  calc
    _ ≤ ∑ s ∈ Finset.Ico S n, charge R s * (2 * (1/2:ℝ)^m) :=
      Finset.sum_le_sum (fun _ hi =>
        loss_bound G hg hm (hs.trans (P.grows h hg (Finset.mem_Ico.mp hi).1)))
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      linarith [mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ 2 * (1/2:ℝ)^m)]

private theorem full_tail (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (S : ℕ) (b : ℝ)
    (hb : ∀ n ≥ S, ∑ i ∈ Finset.Ico S n, f i ≤ b) :
    Summable (fun i => f (S+i)) ∧ ∑' i, f (S+i) ≤ b := by
  have h : ∀ n, ∑ i ∈ Finset.range n, f (S+i) ≤ b := by
    intro n
    simpa only [Finset.sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
      using hb (S+n) (by omega)
  have hsum := summable_of_sum_range_le (fun i => hf (S+i)) h
  exact ⟨hsum,hsum.tsum_le_of_sum_range_le h⟩

theorem row_total (R : Rule X) (e S : ℕ) :
    Summable (fun i => rowCost R e (S+i)) ∧
    ∑' i, rowCost R e (S+i) ≤ (1/2:ℝ)^((run R S).count e) / 8 := by
  apply full_tail (rowCost R e) _ _ _ (fun _ hs => row_tail R e hs)
  intro i
  unfold rowCost
  split
  · exact le_rfl
  · split
    · exact norm_nonneg _
    · exact le_rfl

theorem projection_total (G : Geometry P R z) (hg : h ∈ P.good) (hm : 0 < m)
    (hs : m ≤ P.level h S) :
    Summable (fun i => loss P R h (S+i)) ∧
    ∑' i, loss P R h (S+i) ≤ 2 * (1/2:ℝ)^m / 4 := by
  apply full_tail (loss P R h) _ _ _ (fun n _ => projection_tail G hg hm hs n)
  intro i
  unfold loss
  split
  · exact le_rfl
  · split
    · exact le_max_left _ _
    · exact le_rfl

/-! ## Consistency check on the real line

Observe the stage sequence itself. At stage s the exact i = s output
makes the finite test equivalent to a simple inequality, with no appeal
to the future limit. Every true form in this example is the zero form,
so the dual is the whole line. -/

namespace Example

def forms : Witnesses ℝ where
  good := Set.univ
  level := fun _ s => s
  estimate := fun _ _ => 0
  form := fun _ => 0
  accurate := by intros; simp
  grows := by intros; exact monotone_id
  rises := fun _ _ m => ⟨m,le_rfl⟩
  settles := fun h hh => False.elim (hh (Set.mem_univ h))

def observe (z : ℕ → ℝ) (hz : ∀ j, ‖z j‖ ≤ 1) : Rule ℝ where
  column := row
  evidence := fun s p δ _ => target p ≤ s ∧ (1/2:ℝ)^s < δ
  dir := fun _ p => z (target p)
  unit := fun _ p => hz (target p)

def reader (z : ℕ → ℝ) (hz : ∀ j, ‖z j‖ ≤ 1) (e : ℕ) :
    Reads (observe z hz) e (fun _ i => (run (observe z hz) i).point) where
  output := fun s _ i _ => if i ≤ s then some (run (observe z hz) i).point else none
  accurate := by
    intro s _ i m v hv
    split at hv
    · rw [← Option.some.inj hv,dist_self]
      positivity
    · contradiction
  total := fun _ i _ => ⟨i,fun _ hi => ⟨_,ite_eq_left hi⟩⟩
  test := by
    intro s j δ
    change target (Nat.pair e j) ≤ s ∧ (1/2:ℝ)^s < δ ↔ _
    rw [target_pair]
    constructor
    · rintro ⟨hj,hd⟩
      exact ⟨s,hj,le_rfl,s,le_rfl,_,ite_eq_left le_rfl,by simpa using hd⟩
    · rintro ⟨i,hj,hi,m,hm,v,_,ht⟩
      refine ⟨hj.trans hi,?_⟩
      have hpow : (1/2:ℝ)^s ≤ (1/2:ℝ)^m :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
      exact hpow.trans_lt ((le_add_of_nonneg_left dist_nonneg).trans_lt ht)

theorem targets :
    ∃ z : ℕ → ℝ, (∀ j, ‖z j‖ ≤ 1) ∧
      ∀ a y, ‖y‖ ≤ 1 → ∀ N : ℕ, ∀ δ : ℝ, 0 < δ → ∃ j ≥ N,
        row j = a ∧ dist (z j) y < δ := by
  let B := Metric.closedBall (0:ℝ) 1
  have : Nonempty B := ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩
  obtain ⟨d,hd⟩ := TopologicalSpace.exists_dense_seq B
  let z : ℕ → ℝ := fun j => (d (target (target j)) : ℝ)
  have hz : ∀ j, ‖z j‖ ≤ 1 := by
    intro j
    simpa only [z,Metric.mem_closedBall,dist_zero_right] using
      (show (d (target (target j)) : ℝ) ∈ Metric.closedBall (0:ℝ) 1 from (d (target (target j))).property)
  refine ⟨z,hz,?_⟩
  intro a y hy N δ hδ
  have hB : y ∈ B := Metric.mem_closedBall.mpr (by rwa [dist_zero_right])
  obtain ⟨k,hk⟩ := hd.exists_dist_lt ⟨y,hB⟩ hδ
  refine ⟨Nat.pair a (Nat.pair N k),
    (Nat.left_le_pair N k).trans (Nat.right_le_pair a (Nat.pair N k)),
    row_pair a (Nat.pair N k),?_⟩
  rw [dist_comm]
  simpa only [z,target_pair,Subtype.dist_eq] using hk

theorem simultaneous :
    ∃ (P : Witnesses ℝ) (R : Rule ℝ) (z : ℕ → ℝ) (u : ℕ → ℕ → ℝ), Geometry P R z ∧
    (∀ a, Tendsto (u a) atTop (𝓝 (limit R))) ∧ (∀ e, Nonempty (Reads R e u)) ∧
    (∀ e y, Dual P e y) ∧ (∀ a y, Direction (limit R) (u a) y) := by
  obtain ⟨z,hz,hrec⟩ := targets
  have G : Geometry forms (observe z hz) z := by
    constructor
    · exact hrec
    · intro s p
      refine ⟨hz _,?_⟩
      intro h _ _
      change -((1/2:ℝ)^s) ≤ 0
      exact neg_nonpos.mpr (by positivity)
    · intro s e j y _
      simp [observe,target_pair]
  have hall : ∀ e y, Dual forms e y := by
    intro e y h _ _
    exact le_rfl
  let u : ℕ → ℕ → ℝ := fun _ i => (run (observe z hz) i).point
  have hu : ∀ a, Tendsto (u a) atTop (𝓝 (limit (observe z hz))) :=
    fun _ => converges (observe z hz)
  have r : ∀ e, Reads (observe z hz) e u := reader z hz
  exact ⟨forms,observe z hz,z,u,G,hu,fun e => ⟨r e⟩,hall,
    fun a y => on_dual (col:=a) (u:=u) G (r 0) hu (hall 0 y)⟩

end Example

end Priority

open Priority

/-- The analytical implication of the construction, simultaneously for
every row satisfying the finite observation test. Neither convergence of
the stage sequence nor stabilisation of the scheduler is a hypothesis. -/
theorem lab_result {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (P : Witnesses X) (R : Rule X) (z : ℕ → X)
    (G : Geometry P R z) :
    (∀ p t, hits R p t ≤ 2^p) ∧
    (∀ p, ∃ S, Quiet R S p) ∧
    Tendsto (fun s => (run R s).point) atTop (𝓝 (limit R)) ∧
    (∀ h ∈ P.good, ∀ m : ℕ, 0 < m → ∃ S, m ≤ P.level h S ∧
      ∑' i, loss P R h (S+i) ≤ 2 * (1/2:ℝ)^m / 4) ∧
    (∀ (e : ℕ) (u : ℕ → ℕ → X), Reads R e u →
      (∀ a, Tendsto (u a) atTop (𝓝 (limit R))) →
      (∀ j, ∃ s, pick R s = some (Nat.pair e j) ∧ Quiet R (s+1) (Nat.pair e j+1) ∧
        ∀ t ≥ s+1, (run R t).mark (Nat.pair e j) = some (scale (run R s) (Nat.pair e j))) ∧
      (∀ a y, Dual P e y → Direction (limit R) (u a) y)) := by
  refine ⟨rank_bound R, finite_injury R, converges R, ?_, ?_⟩
  · intro h hg m hm
    obtain ⟨S,hS⟩ := P.rises h hg m
    exact ⟨S,hS,(projection_total G hg hm hS).2⟩
  · intro e u r hu
    exact ⟨survives (offers_of_reads r hu),fun a _ => on_dual (col:=a) G r hu⟩

end
