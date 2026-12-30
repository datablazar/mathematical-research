import Mathlib.Data.Nat.Pairing
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open Filter Topology

/-!
# A two-payment construction

Ranks are Nat.pair e j. Terms are indexed from zero in order of issue.
The scheduler operates on data supplied through a table of stage outputs.
All tests use the state before the transition. A stage may report arbitrary
output for an invalid candidate. Theorems about a valid candidate add explicit
hypotheses only for its own table entries.
-/

noncomputable section
namespace Payment

def row (p : ℕ) := p.unpair.1
def trial (p : ℕ) := p.unpair.2

@[simp] theorem row_pair (e j : ℕ) : row (Nat.pair e j) = e := by simp [row]
@[simp] theorem trial_pair (e j : ℕ) : trial (Nat.pair e j) = j := by simp [trial]
@[simp] theorem pair_rank (p : ℕ) : Nat.pair (row p) (trial p) = p := Nat.pair_unpair p

theorem row_le (p : ℕ) : row p ≤ p := by
  simpa only [pair_rank] using Nat.left_le_pair (row p) (trial p)

def size (p : ℕ) (L : ℝ) := L / ((p:ℝ)+1)
def first (p : ℕ) (L : ℝ) := ((row p:ℝ)+1) * size p L
def weight (p h : ℕ) := (1/2:ℝ)^p * (1/2:ℝ)^h / 32

theorem size_pos (p : ℕ) {L : ℝ} (hl : 0 < L) : 0 < size p L := by
  unfold size; positivity

theorem first_pos (p : ℕ) {L : ℝ} (hl : 0 < L) : 0 < first p L :=
  mul_pos (by positivity) (size_pos p hl)

theorem factor_size (p : ℕ) (L : ℝ) : ((p:ℝ)+1) * size p L = L := by
  exact mul_div_cancel₀ _ (by positivity)

theorem first_le (p : ℕ) {L : ℝ} (hl : 0 < L) : first p L ≤ L := by
  have h : (row p:ℝ) ≤ p := by exact_mod_cast row_le p
  exact (mul_le_mul_of_nonneg_right (add_le_add_left h 1) (size_pos p hl).le).trans_eq
    (factor_size p L)

theorem size_le_first (p : ℕ) {L : ℝ} (hl : 0 < L) : size p L ≤ first p L :=
  le_mul_of_one_le_left (size_pos p hl).le (by simp)

theorem weight_pos (p h : ℕ) : 0 < weight p h := by unfold weight; positivity

/-- The cost parameter is one plus the stored natural. Missing multipliers
contribute zero to the observed partial sum and do not trigger failure. -/
structure Rule where
  fee : ℕ → ℕ
  seen : ℕ → ℕ → ℕ → Option ℕ
  baseline : ℕ → ℕ → ℝ

def cost (R : Rule) (e : ℕ) : ℝ := (R.fee e:ℝ) + 1
def threshold (R : Rule) (e : ℕ) : ℝ := (2 * cost R e + 2) * ((e:ℝ) + 1)

theorem cost_pos (R : Rule) (e : ℕ) : 0 < cost R e := by unfold cost; positivity
theorem threshold_pos (R : Rule) (e : ℕ) : 0 < threshold R e := by
  unfold threshold cost
  positivity

inductive Phase where
  | fresh
  | waiting (L : ℝ)
  | held (L : ℝ) (index : ℕ)
  deriving DecidableEq

open Phase

structure State where
  phase : ℕ → Phase
  history : ℕ → ℕ
  current : ℕ → ℕ
  paid : ℝ
  used : ℕ
  term : ℕ → ℝ

def start : State := ⟨fun _ => fresh, fun _ => 0, fun _ => 0, 0, 0, fun _ => 0⟩

def restraint (q : ℕ) : Phase → ℝ
  | fresh => 1
  | waiting L | held L _ => first q L

def cap (a : State) : ℕ → ℝ
  | 0 => 1
  | q+1 => min (cap a q) (restraint q (a.phase q))

def reserve (a : State) (p : ℕ) := weight p (a.history p) * cap a p

def debt (q : ℕ) : Phase → ℝ
  | fresh => 0
  | waiting L => L
  | held L _ => L - first q L

def topup (q : ℕ) : Phase → ℝ
  | held L _ => L - first q L
  | _ => 0

def immediate (q : ℕ) : Phase → ℝ
  | fresh => 0
  | waiting L => first q L
  | held L _ => L - first q L

def canceled (a : State) (s p : ℕ) : ℝ :=
  ∑ q ∈ Finset.Ico (p+1) s, topup q (a.phase q)

def known (R : Rule) (s e : ℕ) (a : State) : ℝ :=
  ∑ i ∈ Finset.range a.used, ((R.seen s e i).getD 0 : ℝ) * a.term i

def low (R : Rule) (s e i : ℕ) : Prop :=
  ∃ k, R.seen s e i = some k ∧ (k:ℝ) < threshold R e

def eligible (R : Rule) (s : ℕ) (a : State) (p : ℕ) : Prop :=
  p ≤ s ∧ a.current (row p) = trial p ∧
    match a.phase p with
    | fresh => True
    | waiting L => cost R (row p) * a.paid - first p L <
        known R s (row p) a + R.baseline s (row p)
    | held _ i => low R s (row p) i

open scoped Classical in
def choose (R : Rule) (s : ℕ) (a : State) : Option ℕ :=
  if h : ∃ p, eligible R s a p then some (Nat.find h) else none

def nextPhase (a : State) (p : ℕ) : Phase :=
  match a.phase p with
  | fresh => waiting (reserve a p)
  | waiting L => held L a.used
  | held _ _ => fresh

def nextTrial (a : State) (p e : ℕ) : ℕ :=
  match a.phase p with
  | held _ _ => if e = row p then a.current e + 1 else a.current e
  | _ => a.current e

def advance (s : ℕ) (a : State) (p : ℕ) : State :=
  { phase := fun q => if q < p then a.phase q else if q = p then nextPhase a p else fresh
    history := fun q => if q = p ∧ a.phase p = fresh then a.history q + 1 else a.history q
    current := nextTrial a p
    paid := a.paid + immediate p (a.phase p) + canceled a s p
    used := match a.phase p with
      | waiting _ => a.used + 1
      | _ => a.used
    term := fun i => match a.phase p with
      | waiting L => if i = a.used then size p L else a.term i
      | _ => a.term i }

def run (R : Rule) : ℕ → State
  | 0 => start
  | s+1 => match choose R s (run R s) with
    | none => run R s
    | some p => advance s (run R s) p

def pick (R : Rule) (s : ℕ) := choose R s (run R s)

variable {R : Rule} {s t u p q j e i S T n : ℕ} {L : ℝ}

theorem step (h : pick R s = some p) : run R (s+1) = advance s (run R s) p := by
  unfold pick at h
  rw [run,h]

theorem idle (h : pick R s = none) : run R (s+1) = run R s := by
  unfold pick at h
  rw [run,h]

theorem allowed (h : pick R s = some p) : eligible R s (run R s) p := by
  classical
  unfold pick choose at h
  split at h
  · rename_i hex
    rw [← Option.some.inj h]
    exact Nat.find_spec hex
  · contradiction

theorem priority (h : eligible R s (run R s) p) : ∃ q ≤ p, pick R s = some q := by
  classical
  have hex : ∃ q, eligible R s (run R s) q := ⟨p,h⟩
  exact ⟨Nat.find hex,Nat.find_min' hex h,by simp [pick,choose,hex]⟩

theorem same_pick {U : Rule} (h : ∀ p, eligible R s (run R s) p ↔ eligible U s (run U s) p) :
    pick R s = pick U s := by
  cases hr : pick R s with
  | none =>
    cases hu : pick U s with
    | none => rfl
    | some q =>
      obtain ⟨_,_,hx⟩ := priority ((h q).mpr (allowed hu))
      rw [hr] at hx
      contradiction
  | some p =>
    obtain ⟨q,hq,hu⟩ := priority ((h p).mp (allowed hr))
    obtain ⟨k,hk,he⟩ := priority ((h q).mpr (allowed hu))
    rw [hr] at he
    obtain rfl := Option.some.inj he
    rw [hu,le_antisymm hk hq]

theorem phase_at (hit : pick R s = some p) :
    (run R (s+1)).phase p = nextPhase (run R s) p := by
  simp [step hit,advance]

theorem phase_lt (hit : pick R s = some p) (h : q < p) :
    (run R (s+1)).phase q = (run R s).phase q := by
  simp [step hit,advance,h]

theorem phase_gt (hit : pick R s = some p) (h : p < q) :
    (run R (s+1)).phase q = fresh := by
  simp [step hit,advance,not_lt_of_ge h.le,h.ne']

theorem used_mono (R : Rule) : Monotone (fun s => (run R s).used) := by
  apply monotone_nat_of_le_succ
  intro s
  cases h : pick R s with
  | none => rw [idle h]
  | some p =>
    rw [step h]
    simp only [advance]
    split <;> omega

theorem trial_mono (R : Rule) (e : ℕ) : Monotone (fun s => (run R s).current e) := by
  apply monotone_nat_of_le_succ
  intro s
  cases h : pick R s with
  | none => rw [idle h]
  | some p =>
    simp only [step h,advance,nextTrial]
    split
    · split <;> omega
    · exact le_rfl

theorem term_fixed (hi : i < (run R s).used) (ht : s ≤ t) :
    (run R t).term i = (run R s).term i := by
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ t ht ih =>
    have hlt : i < (run R t).used := hi.trans_le (used_mono R ht)
    cases h : pick R t with
    | none => rwa [idle h]
    | some p =>
      rw [step h]
      simp only [advance]
      split <;> simp [hlt.ne,ih]

theorem outside (R : Rule) (s : ℕ) (h : s ≤ p) : (run R s).phase p = fresh := by
  induction s with
  | zero => rfl
  | succ s ih =>
    cases hit : pick R s with
    | none => rw [idle hit]; exact ih (by omega)
    | some q => exact phase_gt hit ((allowed hit).1.trans_lt h)

section StateFacts

/-! Every active rank is the current trial for its candidate. A held
term has already been issued and its index bounds the trial number. -/

def validAt (a : State) (p : ℕ) : Prop :=
  match a.phase p with
  | fresh => True
  | waiting L => 0 < L
  | held L i => 0 < L ∧ trial p ≤ i ∧ i < a.used

structure Good (a : State) : Prop where
  current : ∀ p, a.phase p ≠ fresh → a.current (row p) = trial p
  proper : ∀ p, validAt a p
  count : ∀ e, a.current e ≤ a.used
  positive : ∀ i < a.used, 0 < a.term i

variable {a : State}

theorem wait_pos (h : Good a) (ph : a.phase p = waiting L) : 0 < L := by
  simpa [validAt,ph] using h.proper p

theorem held_facts (h : Good a) (ph : a.phase p = held L i) :
    0 < L ∧ trial p ≤ i ∧ i < a.used := by
  simpa [validAt,ph] using h.proper p

theorem cap_pos (h : Good a) (p : ℕ) : 0 < cap a p := by
  induction p with
  | zero => exact zero_lt_one
  | succ p ih =>
    rw [cap]
    refine lt_min ih ?_
    cases ph : a.phase p with
    | fresh => exact zero_lt_one
    | waiting L => exact first_pos p (wait_pos h ph)
    | held L i => exact first_pos p (held_facts h ph).1

theorem cap_le_one (a : State) (p : ℕ) : cap a p ≤ 1 := by
  induction p with
  | zero => exact le_rfl
  | succ p ih => exact (min_le_left _ _).trans ih

theorem cap_at (a : State) (hp : p < q) : cap a q ≤ restraint p (a.phase p) := by
  induction q, hp using Nat.le_induction with
  | base => exact min_le_right _ _
  | succ q _ ih => exact (min_le_left _ _).trans ih

theorem reserve_pos (h : Good a) (p : ℕ) : 0 < reserve a p :=
  mul_pos (weight_pos _ _) (cap_pos h _)

theorem current_unique (h : Good a) (hq : a.phase q ≠ fresh)
    (hp : a.current (row p) = trial p) (he : row q = row p) : q = p := by
  have hq' := h.current q hq
  rw [he,hp] at hq'
  calc
    q = Nat.pair (row q) (trial q) := (pair_rank _).symm
    _ = p := by rw [he,← hq',pair_rank]

theorem good_next (h : Good a) (hp : a.current (row p) = trial p) :
    Good (advance s a p) := by
  have hu : a.used ≤ (advance s a p).used := by
    simp only [advance]
    split <;> omega
  constructor
  · intro q hn
    rcases lt_trichotomy q p with hq | hq | hq
    · have live : a.phase q ≠ fresh := by simpa [advance,hq] using hn
      have ne : row q ≠ row p := fun he => hq.ne (current_unique h live hp he)
      simp only [advance,nextTrial]
      split <;> simp [ne,h.current q live]
    · subst q
      cases ph : a.phase p with
      | fresh => simp [advance,nextTrial,ph,hp]
      | waiting L => simp [advance,nextTrial,ph,hp]
      | held L i => simp [advance,nextPhase,ph] at hn
    · simp [advance,not_lt_of_ge hq.le,hq.ne'] at hn
  · intro q
    rcases lt_trichotomy q p with hq | hq | hq
    · have heq : (advance s a p).phase q = a.phase q := by simp [advance,hq]
      unfold validAt
      rw [heq]
      cases ph : a.phase q with
      | fresh => trivial
      | waiting L => exact wait_pos h ph
      | held L i =>
        obtain ⟨hl,hi,ht⟩ := held_facts h ph
        exact ⟨hl,hi,ht.trans_le hu⟩
    · subst q
      cases ph : a.phase p with
      | fresh => simpa [validAt,advance,nextPhase,ph] using reserve_pos h p
      | waiting L =>
        have hlo : trial p ≤ a.used := hp ▸ h.count (row p)
        simp [validAt,advance,nextPhase,ph,wait_pos h ph,hlo]
      | held L i => simp [validAt,advance,nextPhase,ph]
    · simp [validAt,advance,not_lt_of_ge hq.le,hq.ne']
  · intro e
    cases ph : a.phase p with
    | held L i =>
      simp only [advance,nextTrial,ph]
      split
      · next he =>
        subst e
        rw [hp]
        obtain ⟨_,hi,ht⟩ := held_facts h ph
        omega
      · exact h.count e
    | _ =>
      exact (show (advance s a p).current e = a.current e by simp [advance,nextTrial,ph]).le.trans
        ((h.count e).trans hu)
  · intro i hi
    cases ph : a.phase p with
    | waiting L =>
      simp only [advance,ph] at hi ⊢
      split
      · exact size_pos _ (wait_pos h ph)
      · exact h.positive i (by omega)
    | _ =>
      simp only [advance,ph] at hi ⊢
      exact h.positive i hi

theorem good (R : Rule) (s : ℕ) : Good (run R s) := by
  induction s with
  | zero =>
    constructor
    · simp [run,start]
    · simp [run,start,validAt]
    · simp [run,start]
    · simp [run,start]
  | succ s ih =>
    cases hit : pick R s with
    | none => rwa [idle hit]
    | some p => rw [step hit]; exact good_next ih (allowed hit).2.1

theorem debt_nonneg (h : Good a) (p : ℕ) : 0 ≤ debt p (a.phase p) := by
  cases ph : a.phase p with
  | fresh => exact le_rfl
  | waiting L => exact (wait_pos h ph).le
  | held L i => exact sub_nonneg.mpr (first_le _ (held_facts h ph).1)

theorem topup_bounds (h : Good a) (p : ℕ) :
    0 ≤ topup p (a.phase p) ∧ topup p (a.phase p) ≤ debt p (a.phase p) := by
  cases ph : a.phase p with
  | fresh => exact ⟨le_rfl,le_rfl⟩
  | waiting L => exact ⟨le_rfl,(wait_pos h ph).le⟩
  | held L i => exact ⟨sub_nonneg.mpr (first_le _ (held_facts h ph).1),le_rfl⟩

theorem canceled_nonneg (h : Good a) (s p : ℕ) : 0 ≤ canceled a s p :=
  Finset.sum_nonneg fun q _ => (topup_bounds h q).1

theorem paid_mono (R : Rule) : Monotone (fun s => (run R s).paid) := by
  apply monotone_nat_of_le_succ
  intro s
  cases hit : pick R s with
  | none => rw [idle hit]
  | some p =>
    have hi : 0 ≤ immediate p ((run R s).phase p) := by
      cases ph : (run R s).phase p with
      | fresh => exact le_rfl
      | waiting L => exact (first_pos _ (wait_pos (good R s) ph)).le
      | held L i => exact sub_nonneg.mpr (first_le _ (held_facts (good R s) ph).1)
    simp only [step hit,advance]
    linarith [canceled_nonneg (good R s) s p]

end StateFacts

section Budget

/-! A reserve is charged exactly once, regardless of how long it waits,
whether its term is issued, and when any remaining payment is made. -/

theorem history_le (R : Rule) (s p : ℕ) : (run R s).history p ≤ s := by
  induction s with
  | zero => exact le_rfl
  | succ s ih =>
    cases h : pick R s with
    | none => rw [idle h]; omega
    | some q =>
      rw [step h]
      simp only [advance]
      split <;> omega

theorem history_mono (R : Rule) (p : ℕ) :
    Monotone (fun s => (run R s).history p) := by
  apply monotone_nat_of_le_succ
  intro s
  cases h : pick R s with
  | none => rw [idle h]
  | some q => simp only [step h,advance]; split <;> omega

def event (R : Rule) (s : ℕ) : Option ℕ :=
  match pick R s with
  | none => none
  | some p => if (run R s).phase p = fresh then some p else none

theorem event_spec (h : event R s = some p) :
    pick R s = some p ∧ (run R s).phase p = fresh := by
  cases hit : pick R s with
  | none => simp [event,hit] at h
  | some q =>
    simp only [event,hit] at h
    split at h
    · obtain rfl := Option.some.inj h
      exact ⟨rfl,by assumption⟩
    · contradiction

def code (R : Rule) (s : ℕ) : ℕ × ℕ :=
  match event R s with
  | none => (0,0)
  | some p => (p,(run R s).history p)

theorem history_lt (h : event R s = some p) (hst : s < t) :
    (run R s).history p < (run R t).history p := by
  apply lt_of_lt_of_le _ (history_mono R p (show s+1 ≤ t from hst))
  obtain ⟨hit,ph⟩ := event_spec h
  simp [step hit,advance,ph]

theorem no_repeat (hs : event R s ≠ none) (ht : event R t ≠ none)
    (eq : code R s = code R t) : s = t := by
  obtain ⟨p,hp⟩ := Option.ne_none_iff_exists'.mp hs
  obtain ⟨q,hq⟩ := Option.ne_none_iff_exists'.mp ht
  simp [code,hp,hq] at eq
  obtain ⟨rfl,hcount⟩ := eq
  rcases lt_trichotomy s t with h | h | h
  · exact False.elim ((history_lt hp h).ne hcount)
  · exact h
  · exact False.elim ((history_lt hq h).ne hcount.symm)

def charge (R : Rule) (s : ℕ) : ℝ :=
  if event R s ≠ none then weight (code R s).1 (code R s).2 else 0

theorem charge_nonneg (R : Rule) (s : ℕ) : 0 ≤ charge R s := by
  unfold charge
  split
  · exact (weight_pos _ _).le
  · exact le_rfl

private theorem rectangle (n : ℕ) :
    ∑ a ∈ Finset.range n ×ˢ Finset.range n, weight a.1 a.2 ≤ 1/8 := by
  have geo : ∑ k ∈ Finset.range n, (1/2:ℝ)^k = 2-2*(1/2:ℝ)^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  have h0 : 0 ≤ ∑ k ∈ Finset.range n, (1/2:ℝ)^k := by positivity
  have h2 : ∑ k ∈ Finset.range n, (1/2:ℝ)^k ≤ 2 := by
    rw [geo]
    exact sub_le_self _ (by positivity)
  rw [Finset.sum_product']
  have wt (p k : ℕ) : weight p k = (1/2:ℝ)^p * (1/2:ℝ)^k * 32⁻¹ := by
    rw [weight, div_eq_mul_inv]
  simp_rw [wt, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  nlinarith [mul_le_mul h2 h2 h0 (by norm_num : (0:ℝ) ≤ 2)]

theorem budget (R : Rule) (n : ℕ) :
    ∑ s ∈ Finset.range n, charge R s ≤ 1/8 := by
  let a := (Finset.range n).filter (fun s => event R s ≠ none)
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
    exact ⟨(allowed (event_spec hp).1).1.trans_lt lt,(history_le R s _).trans_lt lt⟩
  calc
    _ = ∑ b ∈ a.image (code R), weight b.1 b.2 := by
      rw [Finset.sum_image inj]
      exact (Finset.sum_filter (fun s => event R s ≠ none)
        (fun s => weight (code R s).1 (code R s).2)).symm
    _ ≤ ∑ b ∈ Finset.range n ×ˢ Finset.range n, weight b.1 b.2 :=
      Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => (weight_pos _ _).le)
    _ ≤ _ := rectangle n


def spent (R : Rule) (s : ℕ) : ℝ := ∑ t ∈ Finset.range s, charge R t

theorem spent_le (R : Rule) (s : ℕ) : spent R s ≤ 1/8 := budget R s
theorem spent_nonneg (R : Rule) (s : ℕ) : 0 ≤ spent R s :=
  Finset.sum_nonneg (fun t _ => charge_nonneg R t)
theorem spent_succ (R : Rule) (s : ℕ) : spent R (s+1) = spent R s + charge R s :=
  Finset.sum_range_succ _ _
theorem spent_mono (R : Rule) : Monotone (spent R) := by
  apply monotone_nat_of_le_succ
  intro s
  rw [spent_succ]
  exact le_add_of_nonneg_right (charge_nonneg _ _)

def due (a : State) (s n : ℕ) : ℝ := ∑ q ∈ Finset.Ico n s, debt q (a.phase q)

theorem due_nonneg (R : Rule) (s n : ℕ) : 0 ≤ due (run R s) s n :=
  Finset.sum_nonneg (fun q _ => debt_nonneg (good R s) q)

theorem due_extend (R : Rule) (s n : ℕ) :
    due (run R s) (s+1) n = due (run R s) s n := by
  by_cases hn : n ≤ s
  · simp [due,Finset.sum_Ico_succ_top hn,outside R s (p:=s) le_rfl,debt]
  · simp [due,Finset.Ico_eq_empty_of_le (show s+1 ≤ n by omega),
      Finset.Ico_eq_empty_of_le (show s ≤ n by omega)]

theorem due_reset (hit : pick R s = some p) :
    due (run R (s+1)) (s+1) (p+1) = 0 := by
  apply Finset.sum_eq_zero
  intro q hq
  rw [phase_gt hit (Finset.mem_Ico.mp hq).1]
  rfl

theorem due_split (a : State) (hn : n ≤ p) (hp : p ≤ s) :
    due a (s+1) n = due a p n + debt p (a.phase p) + due a (s+1) (p+1) := by
  unfold due
  rw [← Finset.sum_Ico_consecutive _ (show n ≤ p+1 by omega) (Nat.succ_le_succ hp),
    Finset.sum_Ico_succ_top hn]

/-- The earlier ranks' outstanding payments have not changed. -/
theorem due_prefix (hit : pick R s = some p) (n : ℕ) :
    due (run R (s+1)) p n = due (run R s) p n := by
  apply Finset.sum_congr rfl
  intro q hq
  rw [phase_lt hit (Finset.mem_Ico.mp hq).2]

theorem cash_step (hit : pick R s = some p) :
    (run R (s+1)).paid = (run R s).paid + immediate p ((run R s).phase p)
      + canceled (run R s) s p := by rw [step hit]; rfl

/-- Accounting identity at the acting rank. At issue the first payment
reduces the outstanding balance by exactly that amount. -/
theorem own_step (hit : pick R s = some p) :
    immediate p ((run R s).phase p) + debt p ((run R (s+1)).phase p) =
      debt p ((run R s).phase p) + charge R s * cap (run R s) p := by
  rw [phase_at hit]
  cases ph : (run R s).phase p <;>
    simp [nextPhase,ph,immediate,debt,charge,code,event,hit,reserve]

/-- A payment to a canceled holder can be large. The outstanding balances
cover these transfers even at the stage when a smaller rank issues. -/
theorem funds_step (hit : pick R s = some p) (hn : n ≤ p) :
    (run R (s+1)).paid + due (run R (s+1)) (s+1) n ≤
      (run R s).paid + due (run R s) s n + charge R s * cap (run R s) p := by
  have hp := (allowed hit).1
  have hc : canceled (run R s) s p ≤ due (run R s) s (p+1) :=
    Finset.sum_le_sum fun q _ => (topup_bounds (good R s) q).2
  rw [cash_step hit,due_split _ hn hp,due_reset hit,due_prefix hit,
    ← due_extend R s n,due_split (run R s) hn hp,due_extend R s (p+1)]
  linarith [own_step hit]

theorem funds_bounded (R : Rule) (s : ℕ) :
    (run R s).paid + due (run R s) s 0 ≤ spent R s := by
  induction s with
  | zero => simp [run,start,due,spent]
  | succ s ih =>
    rw [spent_succ]
    cases hit : pick R s with
    | none =>
      rw [idle hit,due_extend]
      exact ih.trans (le_add_of_nonneg_right (charge_nonneg R s))
    | some p =>
      apply (funds_step hit (Nat.zero_le p)).trans
      exact add_le_add ih (mul_le_of_le_one_right (charge_nonneg R s) (cap_le_one _ _))

theorem paid_bounded (R : Rule) (s : ℕ) : (run R s).paid ≤ 1/8 := by
  exact (le_add_of_nonneg_right (due_nonneg R s 0)).trans
    ((funds_bounded R s).trans (spent_le R s))

def B (R : Rule) := ⨆ s, (run R s).paid

theorem paid_limit (R : Rule) : Tendsto (fun s => (run R s).paid) atTop (𝓝 (B R)) := by
  apply tendsto_atTop_ciSup (paid_mono R)
  exact ⟨1/8, by rintro _ ⟨s,rfl⟩; exact paid_bounded R s⟩

theorem paid_le (R : Rule) (s : ℕ) : (run R s).paid ≤ B R :=
  (paid_mono R).ge_of_tendsto (paid_limit R) s

theorem B_le (R : Rule) : B R ≤ 1/8 :=
  le_of_tendsto' (paid_limit R) (paid_bounded R)

end Budget

section Schedule

/-! No assumptions on the reporting table are used for finite injury. -/

def Quiet (R : Rule) (S n : ℕ) := ∀ t ≥ S, ∀ p < n, pick R t ≠ some p

theorem quiet_later (h : Quiet R S p) (ht : S ≤ t) : Quiet R t p :=
  fun _ hu _ hq => h _ (ht.trans hu) _ hq

theorem quiet_no_request (h : Quiet R S (p+1)) (ht : S ≤ t) :
    ¬ eligible R t (run R t) p := by
  intro hel
  obtain ⟨q,hq,hit⟩ := priority hel
  exact h t ht q (by omega) hit

theorem still (h : ∀ q ≤ p, pick R s ≠ some q) :
    (run R (s+1)).phase p = (run R s).phase p := by
  cases hit : pick R s with
  | none => rw [idle hit]
  | some q => exact phase_lt hit (lt_of_not_ge (fun hq => h q hq hit))

theorem phase_interval (hs : S ≤ t)
    (h : ∀ s ≥ S, s < t → ∀ q ≤ p, pick R s ≠ some q) :
    (run R t).phase p = (run R S).phase p := by
  induction t,hs using Nat.le_induction with
  | base => rfl
  | succ t ht ih =>
    exact (still (h t ht (by omega))).trans (ih (fun s h₁ h₂ => h s h₁ (by omega)))

theorem quiet_phase (h : Quiet R S (p+1)) (ht : S ≤ t) :
    (run R t).phase p = (run R S).phase p :=
  phase_interval ht (fun s hs _ q hq => h s hs q (by omega))

private def fuel : Phase → ℕ
  | fresh => 3
  | waiting _ => 2
  | held _ _ => 1

/-- Once smaller ranks have settled, there can be at most one
initialisation, one issue and one failure at this rank. -/
private theorem stop (n : ℕ) (h : Quiet R S p)
    (hn : fuel ((run R S).phase p) ≤ n) : ∃ T, Quiet R T (p+1) := by
  classical
  induction n generalizing S with
  | zero => cases ph : (run R S).phase p <;> simp [ph,fuel] at hn
  | succ n ih =>
    by_cases hx : ∃ t, S ≤ t ∧ pick R t = some p
    · let t := Nat.find hx
      obtain ⟨ht,hit⟩ : S ≤ t ∧ pick R t = some p := Nat.find_spec hx
      have same : (run R t).phase p = (run R S).phase p := by
        apply phase_interval ht
        intro s hs hst q hq heq
        rcases hq.eq_or_lt with rfl | hlt
        · exact hst.not_ge (Nat.find_min' hx ⟨hs,heq⟩)
        · exact h s hs q hlt heq
      rw [← same] at hn
      cases ph : (run R t).phase p with
      | fresh =>
        apply ih (quiet_later h (show S ≤ t+1 by omega))
        simp only [phase_at hit,nextPhase,ph,fuel] at *
        omega
      | waiting L =>
        apply ih (quiet_later h (show S ≤ t+1 by omega))
        simp only [phase_at hit,nextPhase,ph,fuel] at *
        omega
      | held L i =>
        refine ⟨t+1,?_⟩
        intro u hu q hq heq
        by_cases hp : q = p
        · subst q
          have hnext : (run R (t+1)).current (row p) = trial p + 1 := by
            simp [step hit,advance,nextTrial,ph,(allowed hit).2.1]
          have hle : (run R (t+1)).current (row p) ≤ (run R u).current (row p) :=
            trial_mono R _ hu
          rw [hnext,(allowed heq).2.1] at hle
          omega
        · exact h u (by omega) q (by omega) heq
    · refine ⟨S,?_⟩
      intro t ht q hq hit
      by_cases heq : q = p
      · subst q; exact hx ⟨t,ht,hit⟩
      · exact h t ht q (by omega) hit

theorem finite_injury (R : Rule) (p : ℕ) : ∃ S, Quiet R S p := by
  induction p with
  | zero => exact ⟨0,fun _ _ _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ p ih =>
    obtain ⟨S,h⟩ := ih
    exact stop _ h le_rfl

/-- An issue may predate the stage at which quietness was established.
Recover its actual pre-transition state and the absence of later injuries. -/
theorem origin (h : Quiet R S (p+1)) (ph : (run R S).phase p = held L i) :
    ∃ s, pick R s = some p ∧ (run R s).phase p = waiting L ∧
      (run R s).used = i ∧ Quiet R (s+1) (p+1) := by
  induction S with
  | zero => contradiction
  | succ s ih =>
    by_cases hit : pick R s = some p
    · rw [phase_at hit] at ph
      cases f : (run R s).phase p with
      | fresh => simp [nextPhase,f] at ph
      | waiting M =>
        simp [nextPhase,f] at ph
        exact ⟨s,hit,by rw [f,ph.1],ph.2,h⟩
      | held M t => simp [nextPhase,f] at ph
    · have hs : ∀ q ≤ p, pick R s ≠ some q := by
        intro q hq he
        rcases hq.eq_or_lt with rfl | hlt
        · exact hit he
        · rw [phase_gt he hlt] at ph
          contradiction
      apply ih
      · intro t ht q hq
        rcases ht.eq_or_lt with rfl | hlt
        · exact hs q (by omega)
        · exact h t hlt q hq
      · rwa [still hs] at ph

def Offers (R : Rule) (e : ℕ) : Prop :=
  ∀ b : ℝ, 0 < b → ∀ᶠ s in atTop, cost R e * (run R s).paid - b <
    known R s e (run R s) + R.baseline s e

theorem eventually_fixed {f : ℕ → ℕ} (hm : Monotone f) (hb : ∀ s, f s ≤ n) :
    ∃ S, ∀ t ≥ S, f t = f S := by
  classical
  have hx : ∃ k, ∃ s, f s + k = n := ⟨n-f 0,0,by have := hb 0; omega⟩
  obtain ⟨S,hS⟩ := Nat.find_spec hx
  refine ⟨S,?_⟩
  intro t ht
  have hle : Nat.find hx ≤ n-f t := Nat.find_min' hx ⟨t,by have := hb t; omega⟩
  have := hm ht
  have := hb t
  omega

structure Permanent (R : Rule) (s p : ℕ) (L : ℝ) : Prop where
  hit : pick R s = some p
  wait : (run R s).phase p = waiting L
  quiet : Quiet R (s+1) (p+1)

theorem secure (ho : Offers R e) (hb : ∀ t, (run R t).current e ≤ n) :
    ∃ s p L, row p = e ∧ Permanent R s p L := by
  obtain ⟨T,hT⟩ := eventually_fixed (trial_mono R e) hb
  let p := Nat.pair e ((run R T).current e)
  have he : row p = e := row_pair _ _
  obtain ⟨U,hU⟩ := finite_injury R (p+1)
  let S := max p (max T U)
  have h : Quiet R S (p+1) := quiet_later hU (by unfold S; omega)
  have ready : ∀ t ≥ S, p ≤ t ∧ (run R t).current (row p) = trial p := by
    intro t ht
    rw [he]
    exact ⟨by unfold S at ht; omega,(hT t (by unfold S at ht; omega)).trans
      (trial_pair _ _).symm⟩
  cases ph : (run R S).phase p with
  | fresh =>
    exfalso
    apply quiet_no_request h le_rfl
    exact ⟨(ready S le_rfl).1,(ready S le_rfl).2,by rw [ph]; trivial⟩
  | waiting L =>
    have hl := first_pos p (wait_pos (good R S) ph)
    obtain ⟨t,ht,htest⟩ := ((eventually_ge_atTop S).and (ho _ hl)).exists
    exfalso
    apply quiet_no_request h ht
    refine ⟨(ready t ht).1,(ready t ht).2,?_⟩
    rw [quiet_phase h ht,ph]
    simpa only [he] using htest
  | held L i =>
    obtain ⟨s,hit,wait,_,hq⟩ := origin h ph
    exact ⟨s,p,L,he,hit,wait,hq⟩

theorem holds (h : Permanent R s p L) (ht : s+1 ≤ t) :
    (run R t).phase p = held L (run R s).used := by
  rw [quiet_phase h.quiet ht,phase_at h.hit,nextPhase,h.wait]

theorem no_low (h : Permanent R s p L) (ht : s+1 ≤ t) :
    ¬ low R t (row p) (run R s).used := by
  intro bad
  have ph := holds h ht
  apply quiet_no_request h.quiet ht
  refine ⟨(allowed h.hit).1.trans (by omega), (good R t).current p (by rw [ph]; simp),?_⟩
  rw [ph]
  exact bad

end Schedule

section Protection

/-! Protection of a waiting or held rank. The sum on the left includes
every payment already made and every outstanding balance at larger ranks.
The outstanding balances at the issue stage cannot be discarded. -/

theorem protected_step (h : ∀ q ≤ p, pick R s ≠ some q) :
    (run R (s+1)).paid + due (run R (s+1)) (s+1) (p+1) ≤
      (run R s).paid + due (run R s) s (p+1) +
        charge R s * restraint p ((run R s).phase p) := by
  cases hit : pick R s with
  | none =>
    rw [idle hit,due_extend]
    simp [charge,event,hit]
  | some q =>
    have hq : p < q := lt_of_not_ge (fun hle => h q hle hit)
    apply (funds_step hit (show p+1 ≤ q from hq)).trans
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (cap_at _ hq) (charge_nonneg R s))

/-- This includes reservations that will be paid upon cancellation at the
very stage this rank issues. -/
theorem waiting_debt (ph : (run R s).phase p = waiting L) :
    due (run R s) s (p+1) ≤ spent R s * first p L := by
  induction s with
  | zero => contradiction
  | succ s ih =>
    have hpos := first_pos p (wait_pos (good R (s+1)) ph)
    by_cases hit : pick R s = some p
    · rw [due_reset hit]
      exact mul_nonneg (spent_nonneg R _) hpos.le
    · have stable : ∀ q ≤ p, pick R s ≠ some q := by
        intro q hq heq
        rcases hq.eq_or_lt with rfl | hlt
        · exact hit heq
        · rw [phase_gt heq hlt] at ph
          contradiction
      have ph' := (still stable).symm.trans ph
      have ht := protected_step stable
      rw [ph',restraint] at ht
      have hm : (run R s).paid ≤ (run R (s+1)).paid := paid_mono R (Nat.le_succ s)
      rw [spent_succ,add_mul]
      linarith [ih ph']

theorem paid_under (h : Permanent R s p L) (ht : s+1 ≤ t) :
    (run R t).paid + due (run R t) t (p+1) ≤
      (run R s).paid + first p L + spent R t * first p L := by
  induction t,ht using Nat.le_induction with
  | base =>
    rw [due_reset h.hit,cash_step h.hit,h.wait,immediate,add_zero]
    have hcan : canceled (run R s) s p ≤ due (run R s) s (p+1) :=
      Finset.sum_le_sum fun q _ => (topup_bounds (good R s) q).2
    apply add_le_add le_rfl
    exact (hcan.trans (waiting_debt h.wait)).trans (mul_le_mul_of_nonneg_right
      (spent_mono R (Nat.le_succ s)) (first_pos _ (wait_pos (good R s) h.wait)).le)
  | succ t ht ih =>
    have hstep := protected_step (R:=R) (s:=t) (p:=p) (fun q hq => h.quiet t ht q (by omega))
    rw [holds h ht,restraint] at hstep
    rw [spent_succ,add_mul]
    linarith

/-- The final bound uses the pre-issue amount and therefore includes
all cancellations made during the issue. -/
theorem protected_total (h : Permanent R s p L) :
    B R ≤ (run R s).paid + first p L + first p L / 8 := by
  apply le_of_tendsto (paid_limit R)
  apply eventually_atTop.mpr
  refine ⟨s+1,?_⟩
  intro t ht
  have hpos := first_pos p (wait_pos (good R s) h.wait)
  have hbound := mul_le_mul_of_nonneg_right (spent_le R t) hpos.le
  linarith [paid_under h ht,due_nonneg R t (p+1)]

/-- For the dummy row the first payment is always permitted and a held
term always fails. A bounded trial number would contradict permanence. -/
structure Dummy (R : Rule) (e : ℕ) : Prop where
  one : cost R e = 1
  reports : ∀ s i, R.seen s e i = some 0
  ten : ∀ s, R.baseline s e = 10

theorem dummy_offers (d : Dummy R e) : Offers R e := by
  intro b hb
  apply Eventually.of_forall
  intro s
  simp [d.one,known,d.reports,d.ten]
  linarith [paid_bounded R s]

theorem unbounded_trial (d : Dummy R e) (n : ℕ) : ∃ s, n ≤ (run R s).current e := by
  by_contra! h
  obtain ⟨s,p,L,he,hp⟩ := secure (dummy_offers d) (fun t => (h t).le)
  apply no_low hp (show s+1 ≤ s+1 from le_rfl)
  rw [he]
  exact ⟨0,d.reports _ _,by simpa only [Nat.cast_zero] using threshold_pos R e⟩

theorem issues_unbounded (d : Dummy R e) :
    Tendsto (fun s => (run R s).used) atTop atTop := by
  apply (used_mono R).tendsto_atTop_atTop
  intro n
  obtain ⟨s,hs⟩ := unbounded_trial d n
  exact ⟨s,hs.trans ((good R s).count e)⟩

end Protection

section Weighted

/-! Terms are indexed by issue count. No term is charged to the observed
weighted sum before it actually occurs. -/

def InfiniteIssues (R : Rule) := Tendsto (fun s => (run R s).used) atTop atTop

open scoped Classical in
def terms (R : Rule) (i : ℕ) : ℝ :=
  if h : ∃ s, i < (run R s).used then (run R (Nat.find h)).term i else 0

theorem term_eq (hi : i < (run R s).used) : terms R i = (run R s).term i := by
  have h : ∃ s, i < (run R s).used := ⟨s,hi⟩
  simp only [terms,h,↓reduceDIte]
  exact (term_fixed (Nat.find_spec h) (Nat.find_min' h hi)).symm

theorem after_issue (hit : pick R s = some p) (wait : (run R s).phase p = waiting L) :
    (run R (s+1)).used = (run R s).used + 1 ∧
    terms R ((run R s).used) = size p L := by
  have hu : (run R (s+1)).used = (run R s).used + 1 := by simp [step hit,advance,wait]
  refine ⟨hu,?_⟩
  rw [term_eq (show (run R s).used < (run R (s+1)).used by omega)]
  simp [step hit,advance,wait]

theorem terms_pos (hi : InfiniteIssues R) (i : ℕ) : 0 < terms R i := by
  obtain ⟨s,hs⟩ := (tendsto_atTop.mp hi (i+1)).exists
  rw [term_eq (show i < (run R s).used from hs)]
  exact (good R s).positive i hs

/-- A represented multiplier and lower approximation. No growth rate and
no uniform reporting time are supplied. -/
structure Reports (R : Rule) (e : ℕ) (f : ℕ → ℕ) (Z : ℝ) : Prop where
  accurate : ∀ s i k, R.seen s e i = some k → k = f i
  total : ∀ i, ∀ᶠ s in atTop, R.seen s e i = some (f i)
  lower : ∀ s, R.baseline s e ≤ Z
  converges : Tendsto (fun s => R.baseline s e) atTop (𝓝 Z)
  grows : Tendsto f atTop atTop

def weighted (R : Rule) (f : ℕ → ℕ) (i : ℕ) := (f i:ℝ) * terms R i

variable {f : ℕ → ℕ} {W Z : ℝ}

theorem weighted_nonneg (hi : InfiniteIssues R) (f : ℕ → ℕ) (i : ℕ) :
    0 ≤ weighted R f i := mul_nonneg (Nat.cast_nonneg _) (terms_pos hi i).le

theorem known_le (r : Reports R e f Z) (s : ℕ) :
    known R s e (run R s) ≤ ∑ i ∈ Finset.range (run R s).used, weighted R f i := by
  apply Finset.sum_le_sum
  intro i hi
  have hi' := Finset.mem_range.mp hi
  rw [weighted,term_eq hi']
  cases h : R.seen s e i with
  | none =>
    simp only [Option.getD_none,Nat.cast_zero,zero_mul]
    exact mul_nonneg (Nat.cast_nonneg _) ((good R s).positive i hi').le
  | some k => simp [r.accurate s i k h]

theorem observed_prefix (hi : InfiniteIssues R) (r : Reports R e f Z) (n : ℕ) :
    ∀ᶠ s in atTop, ∑ i ∈ Finset.range n, weighted R f i ≤ known R s e (run R s) := by
  have ht : ∀ᶠ s in atTop, ∀ i ∈ Finset.range n, R.seen s e i = some (f i) :=
    (eventually_all_finset _).mpr (fun i _ => r.total i)
  apply ((tendsto_atTop.mp hi n).and ht).mono
  intro s hs
  obtain ⟨hs,ht⟩ := hs
  calc
    _ = ∑ i ∈ Finset.range n, ((R.seen s e i).getD 0 : ℝ) * (run R s).term i := by
      apply Finset.sum_congr rfl
      intro i hi'
      have hl := (Finset.mem_range.mp hi').trans_le hs
      simp [weighted,term_eq hl,ht i hi']
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hs)
      intro i hu _
      exact mul_nonneg (Nat.cast_nonneg _) ((good R s).positive i (Finset.mem_range.mp hu)).le

theorem known_limit (hi : InfiniteIssues R) (r : Reports R e f Z)
    (hw : HasSum (weighted R f) W) :
    Tendsto (fun s => known R s e (run R s)) atTop (𝓝 W) := by
  rw [Metric.tendsto_atTop]
  intro δ hd
  obtain ⟨n,hn⟩ := (hw.tendsto_sum_nat.eventually
    (lt_mem_nhds (show W-δ < W by linarith))).exists
  obtain ⟨S,hS⟩ := eventually_atTop.mp (observed_prefix hi r n)
  refine ⟨S,?_⟩
  intro s hs
  have hu : known R s e (run R s) ≤ W := (known_le r s).trans
    ((hw.summable.sum_le_tsum _ (fun i _ => weighted_nonneg hi f i)).trans_eq hw.tsum_eq)
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [hS s hs]

theorem valid_offers (hi : InfiniteIssues R) (r : Reports R e f Z)
    (hw : HasSum (weighted R f) W) (he : cost R e * B R = W + Z) : Offers R e := by
  intro b hb
  have ht := (known_limit hi r hw).add r.converges
  rw [← he] at ht
  apply (ht.eventually (lt_mem_nhds (show cost R e * B R - b < cost R e * B R
    by linarith))).mono
  intro s hs
  exact lt_of_le_of_lt (sub_le_sub_right
    (mul_le_mul_of_nonneg_left (paid_le R s) (cost_pos R e).le) b) hs

end Weighted

section Exclusion

/-! A candidate equality would force a permanent issue at the candidate
and hence a strict excess over its claimed total. -/

variable {f : ℕ → ℕ} {W Z : ℝ}

/-- A failed trial number is no greater than the index it just released.
Thus a cutoff for low multipliers also bounds the current trial number. -/
theorem trial_bound (r : Reports R e f Z) : ∃ n, ∀ s, (run R s).current e ≤ n := by
  have hg : Tendsto (fun i => (f i:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp r.grows
  obtain ⟨n,hn⟩ := eventually_atTop.mp (tendsto_atTop.mp hg (threshold R e))
  refine ⟨n,?_⟩
  intro s
  induction s with
  | zero => exact Nat.zero_le _
  | succ s ih =>
    cases hit : pick R s with
    | none => rwa [idle hit]
    | some q =>
      simp only [step hit,advance,nextTrial]
      cases ph : (run R s).phase q with
      | fresh => exact ih
      | waiting L => exact ih
      | held L i =>
        simp only
        split
        · next he =>
          subst e
          have hlow : low R s (row q) i := by
            have := (allowed hit).2.2
            rw [ph] at this
            exact this
          obtain ⟨k,hk,hlt⟩ := hlow
          rw [r.accurate s i k hk] at hlt
          have hi : i < n := lt_of_not_ge (fun h => hlt.not_ge (hn i h))
          rw [(allowed hit).2.1]
          exact Nat.succ_le_of_lt ((held_facts (good R s) ph).2.1.trans_lt hi)
        · exact ih

theorem permanent_factor (r : Reports R (row p) f Z) (h : Permanent R s p L) :
    threshold R (row p) ≤ (f (run R s).used:ℝ) := by
  obtain ⟨t,ht,hk⟩ := ((eventually_ge_atTop (s+1)).and (r.total (run R s).used)).exists
  exact le_of_not_gt (fun hlt => no_low h ht ⟨_,hk,hlt⟩)

/-- The new term is outside the pre-transition partial sum, even if its
multiplier had already been reported. -/
theorem new_mass (hi : InfiniteIssues R) (r : Reports R (row p) f Z)
    (hw : HasSum (weighted R f) W) (h : Permanent R s p L) :
    known R s (row p) (run R s) + R.baseline s (row p) +
      (2 * cost R (row p) + 2) * first p L ≤ W + Z := by
  let t := (run R s).used
  have hsum : (∑ i ∈ Finset.range (t+1), weighted R f i) ≤ W :=
    (hw.summable.sum_le_tsum _ (fun i _ => weighted_nonneg hi f i)).trans_eq hw.tsum_eq
  rw [Finset.sum_range_succ] at hsum
  have hmass : (2 * cost R (row p) + 2) * first p L ≤ weighted R f t := by
    rw [weighted,show terms R t = size p L from (after_issue h.hit h.wait).2,
      first,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (permanent_factor r h)
      (size_pos p (wait_pos (good R s) h.wait)).le
  have hknown : known R s (row p) (run R s) ≤ ∑ i ∈ Finset.range t, weighted R f i :=
    known_le r s
  linarith [r.lower s]

/-- A multiplier at or above the failure threshold forces an overshoot. -/
theorem excess (hi : InfiniteIssues R) (r : Reports R (row p) f Z)
    (hw : HasSum (weighted R f) W) (h : Permanent R s p L) :
    cost R (row p) * B R < W + Z := by
  have hb := first_pos p (wait_pos (good R s) h.wait)
  have hc := cost_pos R (row p)
  have ht : cost R (row p) * (run R s).paid - first p L <
      known R s (row p) (run R s) + R.baseline s (row p) := by
    have hh := (allowed h.hit).2.2
    rw [h.wait] at hh
    exact hh
  have hres := mul_le_mul_of_nonneg_left (protected_total h) hc.le
  linarith [new_mass hi r hw h,mul_pos hc hb]

theorem excludes (hi : InfiniteIssues R) (r : Reports R e f Z)
    (hw : HasSum (weighted R f) W) : cost R e * B R ≠ W + Z := by
  intro he
  obtain ⟨_,hb⟩ := trial_bound r
  obtain ⟨s,p,L,heq,h⟩ := secure (valid_offers hi r hw he) hb
  subst e
  exact (excess hi r hw h).ne he

end Exclusion

section Series

/-! Both sums are taken at actual stages. Output terms are in issue order.
Only existence of infinitely many issues is used in this section. -/

def initial (R : Rule) (n : ℕ) := ∑ i ∈ Finset.range n, terms R i
def partialA (R : Rule) (s : ℕ) := initial R (run R s).used
def A (R : Rule) := ∑' i, terms R i

theorem initial_succ (R : Rule) (n : ℕ) :
    initial R (n+1) = initial R n + terms R n := Finset.sum_range_succ _ _

theorem partial_term (R : Rule) (s : ℕ) :
    partialA R s = ∑ i ∈ Finset.range (run R s).used, (run R s).term i :=
  Finset.sum_congr rfl (fun _ hi => term_eq (Finset.mem_range.mp hi))

theorem initial_strict (hi : InfiniteIssues R) : StrictMono (initial R) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [initial_succ]
  exact lt_add_of_pos_right _ (terms_pos hi i)

theorem partial_mono (hi : InfiniteIssues R) : Monotone (partialA R) :=
  (initial_strict hi).monotone.comp (used_mono R)

theorem gain_one (R : Rule) (s : ℕ) :
    partialA R (s+1) - partialA R s ≤ (run R (s+1)).paid - (run R s).paid := by
  unfold partialA
  cases hit : pick R s with
  | none => simp [idle hit]
  | some p =>
    have hc := canceled_nonneg (good R s) s p
    cases ph : (run R s).phase p with
    | waiting L =>
      obtain ⟨hu,ha⟩ := after_issue hit ph
      rw [hu,initial_succ,ha,cash_step hit,ph,immediate]
      linarith [size_le_first p (wait_pos (good R s) ph)]
    | fresh | held =>
      have hu : (run R (s+1)).used = (run R s).used := by simp [step hit,advance,ph]
      rw [hu,sub_self]
      exact sub_nonneg.mpr (paid_mono R (Nat.le_succ s))

theorem gain (R : Rule) (ht : S ≤ t) :
    partialA R t - partialA R S ≤ (run R t).paid - (run R S).paid := by
  induction t,ht using Nat.le_induction with
  | base => simp
  | succ t _ ih => linarith [gain_one R t]

theorem partial_le_paid (R : Rule) (s : ℕ) : partialA R s ≤ (run R s).paid := by
  have h := gain R (Nat.zero_le s)
  have h0 : partialA R 0 = 0 := by simp [partialA,initial,run,start]
  rw [h0,show (run R 0).paid = 0 from rfl,sub_zero,sub_zero] at h
  exact h

theorem A_sum (hi : InfiniteIssues R) : HasSum (terms R) (A R) := by
  apply Summable.hasSum
  apply summable_of_sum_range_le (fun i => (terms_pos hi i).le) (c:=1/8)
  intro n
  obtain ⟨s,hs⟩ := (tendsto_atTop.mp hi n).exists
  exact ((initial_strict hi).monotone hs).trans
    ((partial_le_paid R s).trans (paid_bounded R s))

theorem partial_limit (hi : InfiniteIssues R) : Tendsto (partialA R) atTop (𝓝 (A R)) :=
  (A_sum hi).tendsto_sum_nat.comp hi

theorem strict_tails (hi : InfiniteIssues R) (s : ℕ) :
    partialA R s < A R ∧ (run R s).paid < B R := by
  obtain ⟨t,ht,hu⟩ := ((eventually_ge_atTop s).and
    (tendsto_atTop.mp hi ((run R s).used+1))).exists
  have hgt : partialA R s < partialA R t := initial_strict hi hu
  have hpaid : (run R s).paid < (run R t).paid := by linarith [gain R ht]
  exact ⟨hgt.trans_le ((partial_mono hi).ge_of_tendsto (partial_limit hi) t),
    hpaid.trans_le (paid_le R t)⟩

theorem positive_totals (hi : InfiniteIssues R) : 0 < A R ∧ 0 < B R := by
  have h0 : partialA R 0 = 0 := by simp [partialA,initial,run,start]
  have h := strict_tails hi 0
  rwa [h0,show (run R 0).paid = 0 from rfl] at h

end Series

section Window

/-! Fix a multiplier m and a finite window of issue indices [l,n).
Count unpaid top-ups only for terms in that window and rows below m.
The resulting balance is zero at entry and eventually returns to zero.
This comparison does not assume the final payment ratios tend to infinity. -/

variable {l m : ℕ}

def owed (m l n p : ℕ) : Phase → ℝ
  | held L i => if row p < m ∧ l ≤ i ∧ i < n then L - first p L else 0
  | _ => 0

def window (m l n : ℕ) (a : State) (s : ℕ) :=
  ∑ p ∈ Finset.Ico 0 s, owed m l n p (a.phase p)

theorem owed_le (m l n : ℕ) (h : Good a) (p : ℕ) :
    owed m l n p (a.phase p) ≤ topup p (a.phase p) := by
  cases ph : a.phase p with
  | fresh | waiting => exact le_rfl
  | held L i =>
    simp only [owed,topup]
    split
    · exact le_rfl
    · exact sub_nonneg.mpr (first_le _ (held_facts h ph).1)

theorem window_extend (m l n : ℕ) (R : Rule) (s : ℕ) :
    window m l n (run R s) (s+1) = window m l n (run R s) s := by
  simp [window,Finset.sum_range_succ,outside R s (p:=s) le_rfl,owed]

theorem window_entry (m n : ℕ) (R : Rule) (s : ℕ) :
    window m (run R s).used n (run R s) s = 0 := by
  apply Finset.sum_eq_zero
  intro p _
  cases ph : (run R s).phase p with
  | fresh | waiting => rfl
  | held L i => simp [owed,not_le_of_gt (held_facts (good R s) ph).2.2]

theorem window_change (m l n : ℕ) (hit : pick R s = some p) :
    immediate p ((run R s).phase p) + owed m l n p ((run R (s+1)).phase p)
      - owed m l n p ((run R s).phase p) ≤
    ((run R (s+1)).paid + window m l n (run R (s+1)) (s+1)) -
      ((run R s).paid + window m l n (run R s) s) := by
  let f := fun q => owed m l n q ((run R s).phase q)
  let g := fun q => owed m l n q ((run R (s+1)).phase q)
  have hs := (allowed hit).1
  have left : (∑ q ∈ Finset.Ico 0 p, g q) = ∑ q ∈ Finset.Ico 0 p, f q := by
    apply Finset.sum_congr rfl
    intro q hq
    simp only [f,g,phase_lt hit (Finset.mem_Ico.mp hq).2]
  have right : (∑ q ∈ Finset.Ico (p+1) (s+1), g q) = 0 := by
    apply Finset.sum_eq_zero
    intro q hq
    simp only [g,phase_gt hit (Finset.mem_Ico.mp hq).1,owed]
  have canceled_le : ∑ q ∈ Finset.Ico (p+1) (s+1), f q ≤ canceled (run R s) s p := by
    by_cases pe : p = s
    · subst p
      simp [canceled]
    · rw [Finset.sum_Ico_succ_top (by omega : p+1 ≤ s)]
      have hzero : f s = 0 := by simp [f,outside R s (p:=s) le_rfl,owed]
      rw [hzero,add_zero]
      exact Finset.sum_le_sum fun q _ => owed_le m l n (good R s) q
  have before : window m l n (run R s) s =
      (∑ q ∈ Finset.Ico 0 p, f q) + f p + ∑ q ∈ Finset.Ico (p+1) (s+1), f q := by
    rw [← window_extend]
    exact ((Finset.sum_Ico_consecutive f (Nat.zero_le (p+1)) (Nat.succ_le_succ hs)).symm).trans
      (by rw [Finset.sum_Ico_succ_top (Nat.zero_le p)])
  have after : window m l n (run R (s+1)) (s+1) = (∑ q ∈ Finset.Ico 0 p, f q) + g p := by
    change (∑ q ∈ Finset.Ico 0 (s+1), g q) = _
    rw [← Finset.sum_Ico_consecutive g (Nat.zero_le (p+1)) (Nat.succ_le_succ hs),
      right,add_zero,Finset.sum_Ico_succ_top (Nat.zero_le p),left]
  rw [before,after,cash_step hit]
  change immediate p _ + g p - f p ≤ _
  linarith

def clipped (R : Rule) (n s : ℕ) := initial R (min n (run R s).used)

theorem own_gain (hit : pick R s = some p) (hm : m ≤ p) (hl : l ≤ (run R s).used) (n : ℕ) :
    (m:ℝ) * (clipped R n (s+1) - clipped R n s) ≤
    immediate p ((run R s).phase p) + owed m l n p ((run R (s+1)).phase p)
      - owed m l n p ((run R s).phase p) := by
  unfold clipped
  rw [phase_at hit]
  cases ph : (run R s).phase p with
  | fresh => simp [step hit,advance,nextPhase,ph,immediate,owed]
  | held L i =>
    have hb := first_le p (held_facts (good R s) ph).1
    have hu : (run R (s+1)).used = (run R s).used := by simp [step hit,advance,ph]
    simp only [hu,sub_self,mul_zero,nextPhase,ph,immediate,owed]
    split <;> linarith
  | waiting L =>
    obtain ⟨hu,ha⟩ := after_issue hit ph
    have hp := wait_pos (good R s) ph
    have hb := first_pos p hp
    simp only [hu,nextPhase,ph,immediate,owed,sub_zero]
    by_cases hn : (run R s).used < n
    · rw [min_eq_right (by omega : (run R s).used+1 ≤ n),min_eq_right hn.le,
        initial_succ,ha,add_sub_cancel_left]
      by_cases he : row p < m
      · have hc : (m:ℝ) ≤ (p:ℝ)+1 := by exact_mod_cast (show m ≤ p+1 by omega)
        have ht := mul_le_mul_of_nonneg_right hc (size_pos p hp).le
        rw [factor_size] at ht
        rw [ite_eq_left ⟨he,hl,hn⟩]
        linarith
      · rw [ite_eq_right (by simp [he]),add_zero,first]
        have hc : (m:ℝ) ≤ (row p:ℝ)+1 := by exact_mod_cast (show m ≤ row p+1 by omega)
        exact mul_le_mul_of_nonneg_right hc (size_pos p hp).le
    · rw [min_eq_left (by omega : n ≤ (run R s).used+1),
        min_eq_left (by omega : n ≤ (run R s).used),ite_eq_right (by simp [hn])]
      linarith

theorem window_step (h : Quiet R S m) (hs : S ≤ s) (n : ℕ) :
    (m:ℝ) * (clipped R n (s+1) - clipped R n s) ≤
    ((run R (s+1)).paid + window m (run R S).used n (run R (s+1)) (s+1)) -
      ((run R s).paid + window m (run R S).used n (run R s) s) := by
  cases hit : pick R s with
  | none =>
    simp only [clipped,idle hit,window_extend,sub_self,mul_zero]
    exact le_rfl
  | some p =>
    have hm : m ≤ p := le_of_not_gt (fun hlt => h s hs p hlt hit)
    exact (own_gain hit hm (used_mono R hs) n).trans (window_change _ _ _ hit)

theorem window_bound (h : Quiet R S m) (ht : S ≤ t) (n : ℕ) :
    (m:ℝ) * (clipped R n t - clipped R n S) ≤
    (run R t).paid + window m (run R S).used n (run R t) t - (run R S).paid := by
  induction t,ht using Nat.le_induction with
  | base => simp [window_entry]
  | succ t ht ih => linarith [window_step h ht n]

end Window

section Tails

variable {m : ℕ}

def Clear (R : Rule) (e S n t : ℕ) : Prop :=
  ∀ p, row p = e → ∀ L i, (run R t).phase p = held L i →
    i < (run R S).used ∨ n ≤ i

/-- For one candidate either the trial stabilises and its surviving term
was already issued at the beginning of each late window, or the trial
numbers eventually exceed any fixed upper endpoint. -/
theorem clear_row (R : Rule) (e : ℕ) :
    ∀ᶠ S in atTop, ∀ n, ∀ᶠ t in atTop, Clear R e S n t := by
  by_cases hb : ∃ k, ∀ t, (run R t).current e ≤ k
  · obtain ⟨_,hb⟩ := hb
    obtain ⟨T,hT⟩ := eventually_fixed (trial_mono R e) hb
    let q := Nat.pair e ((run R T).current e)
    obtain ⟨U,hU⟩ := finite_injury R (q+1)
    apply (eventually_ge_atTop (max T U)).mono
    intro S hS n
    apply (eventually_ge_atTop S).mono
    intro t ht p he L i ph
    have hcur := (good R t).current p (by rw [ph]; simp)
    rw [he,hT t (by omega)] at hcur
    have heq : q = p := by unfold q; rw [hcur,← he,pair_rank]
    subst p
    have old : (run R S).phase q = held L i := by
      rw [← quiet_phase (quiet_later hU (show U ≤ S by omega)) ht]
      exact ph
    exact Or.inl (held_facts (good R S) old).2.2
  · push Not at hb
    apply Eventually.of_forall
    intro S n
    obtain ⟨T,hT⟩ := hb n
    apply (eventually_ge_atTop T).mono
    intro t ht p he L i ph
    have hcur := (good R t).current p (by rw [ph]; simp)
    have hle : n ≤ (run R t).current e := hT.le.trans (trial_mono R e ht)
    rw [← he,hcur] at hle
    exact Or.inr (hle.trans (held_facts (good R t) ph).2.1)

theorem window_clears (R : Rule) (m : ℕ) :
    ∀ᶠ S in atTop, ∀ n, ∀ᶠ t in atTop,
      window m (run R S).used n (run R t) t = 0 := by
  have he : ∀ᶠ S in atTop, ∀ e ∈ Set.Iio m, ∀ n, ∀ᶠ t in atTop, Clear R e S n t :=
    (eventually_all_finite (Set.finite_Iio m)).mpr (fun e _ => clear_row R e)
  apply he.mono
  intro S hS n
  have ht : ∀ᶠ t in atTop, ∀ e ∈ Set.Iio m, Clear R e S n t :=
    (eventually_all_finite (Set.finite_Iio m)).mpr (fun e he => hS e he n)
  apply ht.mono
  intro t ht
  apply Finset.sum_eq_zero
  intro p _
  cases ph : (run R t).phase p with
  | fresh | waiting => rfl
  | held L i =>
    simp only [owed]
    apply ite_eq_right
    rintro ⟨hm,hl,hn⟩
    rcases ht _ hm p rfl L i ph with h | h <;> omega

/-- For every fixed multiplier the full tail comparison eventually holds.
The later stage that clears a finite window need not be effective. -/
theorem tail_comparison (hi : InfiniteIssues R) (m : ℕ) :
    ∀ᶠ S in atTop, (m:ℝ) * (A R - partialA R S) ≤ B R - (run R S).paid := by
  obtain ⟨T,hT⟩ := finite_injury R m
  apply ((eventually_ge_atTop T).and (window_clears R m)).mono
  rintro S ⟨hS,hclear⟩
  apply le_of_tendsto (((partial_limit hi).sub (tendsto_const_nhds (x:=partialA R S))).const_mul
    (m:ℝ))
  apply (eventually_ge_atTop S).mono
  intro t ht
  obtain ⟨u,hu,hw⟩ := ((eventually_ge_atTop t).and (hclear (run R t).used)).exists
  have h := window_bound (quiet_later hT hS) (ht.trans hu) (run R t).used
  rw [hw,add_zero,clipped,clipped,min_eq_left (used_mono R hu),min_eq_right (used_mono R ht)] at h
  exact h.trans (sub_le_sub_right (paid_le R u) _)

def ratio (R : Rule) (s : ℕ) := (A R - partialA R s) / (B R - (run R s).paid)

theorem vanishing (hi : InfiniteIssues R) : Tendsto (ratio R) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m,hm⟩ := exists_nat_gt (1/ε)
  obtain ⟨S,hS⟩ := eventually_atTop.mp (tail_comparison hi m)
  refine ⟨S,?_⟩
  intro s hs
  have ht := strict_tails hi s
  have den := sub_pos.mpr ht.2
  have num := sub_pos.mpr ht.1
  have hprec := (div_lt_iff₀ hε).mp hm
  have hnon : 0 ≤ (m:ℝ) := by positivity
  have hmul : (m:ℝ) * ratio R s ≤ 1 := by
    rw [ratio,← mul_div_assoc,div_le_iff₀ den,one_mul]
    exact hS s hs
  rw [Real.dist_eq,sub_zero,abs_of_pos (show 0 < ratio R s from div_pos num den)]
  by_contra! he
  exact hprec.not_ge ((mul_le_mul_of_nonneg_left he hnon).trans hmul)

end Tails

section Issues

/-! Sampling immediately before each issue yields strict approximations,
even if the stage sequences contain pauses or cancellations. -/

def Issue (R : Rule) (s i : ℕ) : Prop :=
  (run R s).used = i ∧ ∃ p L, pick R s = some p ∧ (run R s).phase p = waiting L

theorem issue_before (h : i < (run R s).used) : ∃ t < s, Issue R t i := by
  induction s with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ s ih =>
    by_cases hi : i < (run R s).used
    · obtain ⟨t,ht,he⟩ := ih hi
      exact ⟨t,by omega,he⟩
    cases hit : pick R s with
    | none => rw [idle hit] at h; contradiction
    | some p =>
      cases ph : (run R s).phase p with
      | waiting L =>
        rw [(after_issue hit ph).1] at h
        exact ⟨s,by omega,by omega,p,L,hit,ph⟩
      | fresh | held =>
        have hu : (run R (s+1)).used = (run R s).used := by simp [step hit,advance,ph]
        rw [hu] at h
        contradiction

theorem issue_unique (hs : Issue R s i) (ht : Issue R t i) : s = t := by
  have hbound : ∀ a b, Issue R a i → Issue R b i → a ≤ b := by
    intro a b ha hb
    by_contra! hlt
    obtain ⟨hb,p,L,hit,ph⟩ := hb
    have hle : (run R (b+1)).used ≤ (run R a).used := used_mono R hlt
    rw [(after_issue hit ph).1,hb,ha.1] at hle
    omega
  exact le_antisymm (hbound _ _ hs ht) (hbound _ _ ht hs)

theorem exists_issues (hi : InfiniteIssues R) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ (∀ i, Issue R (σ i) i) ∧
      StrictMono (fun i => partialA R (σ i)) ∧
      StrictMono (fun i => (run R (σ i)).paid) ∧
      Tendsto (fun i => partialA R (σ i)) atTop (𝓝 (A R)) ∧
      Tendsto (fun i => (run R (σ i)).paid) atTop (𝓝 (B R)) ∧
      Tendsto (fun i => ratio R (σ i)) atTop (𝓝 0) := by
  have hex : ∀ i, ∃ s, Issue R s i := by
    intro i
    obtain ⟨s,hs⟩ := (tendsto_atTop.mp hi (i+1)).exists
    obtain ⟨t,_,ht⟩ := issue_before (R:=R) (s:=s) (i:=i) hs
    exact ⟨t,ht⟩
  choose σ hσ using hex
  have hm : StrictMono σ := by
    intro i j hij
    by_contra! hn
    have hle : (run R (σ j)).used ≤ (run R (σ i)).used := used_mono R hn
    rw [(hσ j).1,(hσ i).1] at hle
    omega
  have ha : StrictMono (fun i => partialA R (σ i)) := by
    intro i j hij
    apply initial_strict hi
    rw [(hσ i).1,(hσ j).1]
    exact hij
  have hb : StrictMono (fun i => (run R (σ i)).paid) := by
    intro i j hij
    have h := gain R (hm hij).le
    linarith [ha hij]
  exact ⟨σ,hm,hσ,ha,hb,(partial_limit hi).comp hm.tendsto_atTop,
    (paid_limit R).comp hm.tendsto_atTop,(vanishing hi).comp hm.tendsto_atTop⟩

end Issues

section Ramp

/-! Without an effectiveness requirement an unbounded weighting always
exists. This also supplies an example with a genuine summable candidate.
Choosing the cutoffs below uses the final sum A. -/

namespace Example

def ramp (d : ℕ → ℕ) (i : ℕ) : ℕ :=
  ∑ j ∈ Finset.range i, if d j ≤ i then 1 else 0

theorem ramp_grows (d : ℕ → ℕ) : Tendsto (ramp d) atTop atTop := by
  apply tendsto_atTop.mpr
  intro n
  have hall : ∀ᶠ i in atTop, ∀ j ∈ Finset.range n, d j ≤ i :=
    (eventually_all_finset _).mpr (fun j _ => eventually_ge_atTop (d j))
  apply ((eventually_ge_atTop n).and hall).mono
  rintro i ⟨hi,hj⟩
  calc
    _ = ∑ _j ∈ Finset.range n, (1:ℕ) := by simp
    _ = ∑ j ∈ Finset.range n, if d j ≤ i then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro j h
      rw [ite_eq_left (hj j h)]
    _ ≤ ramp d i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hi)
      (fun _ _ _ => Nat.zero_le _)

theorem ramp_bound (hi : InfiniteIssues R) (d : ℕ → ℕ)
    (hd : ∀ j, A R - initial R (d j) < (1/2:ℝ)^j) (n : ℕ) :
    ∑ i ∈ Finset.range n, weighted R (ramp d) i ≤ 2 := by
  have hsum (n : ℕ) : initial R n ≤ A R :=
    ((A_sum hi).summable.sum_le_tsum _ (fun i _ => (terms_pos hi i).le)).trans_eq
      (A_sum hi).tsum_eq
  have per (i : ℕ) (i_lt : i ∈ Finset.range n) :
      weighted R (ramp d) i ≤ ∑ j ∈ Finset.range n, if d j ≤ i then terms R i else 0 := by
    calc
      _ = ∑ j ∈ Finset.range i, if d j ≤ i then terms R i else 0 := by
        rw [weighted,ramp,Nat.cast_sum,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        split <;> simp
      _ ≤ _ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (Finset.mem_range.mp i_lt).le)
        intro j _ _
        split
        · exact (terms_pos hi i).le
        · exact le_rfl
  have block (j : ℕ) :
      ∑ i ∈ Finset.range n, (if d j ≤ i then terms R i else 0) ≤ (1/2:ℝ)^j := by
    by_cases h : d j ≤ n
    · rw [← Finset.sum_filter,← Finset.sum_range_sub_sum_range h]
      change initial R n - initial R (d j) ≤ _
      exact (sub_le_sub_right (hsum n) _).trans (hd j).le
    · have hz : ∑ i ∈ Finset.range n, (if d j ≤ i then terms R i else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi'
        exact ite_eq_right (by have := Finset.mem_range.mp hi'; omega)
      rw [hz]
      positivity
  have geo : ∑ j ∈ Finset.range n, (1/2:ℝ)^j = 2 - 2 * (1/2:ℝ)^n := by
    clear per block
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ,ih,pow_succ]; ring
  calc
    _ ≤ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, if d j ≤ i then terms R i else 0 :=
      Finset.sum_le_sum per
    _ ≤ ∑ j ∈ Finset.range n, (1/2:ℝ)^j := by
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum (fun j _ => block j)
    _ ≤ 2 := by rw [geo]; exact sub_le_self _ (by positivity)

theorem slow_factors (hi : InfiniteIssues R) :
    ∃ g : ℕ → ℕ, Tendsto g atTop atTop ∧ Summable (weighted R (fun i => 8+g i)) := by
  have hex : ∀ j : ℕ, ∃ n, A R - initial R n < (1/2:ℝ)^j := by
    intro j
    have ht : Tendsto (initial R) atTop (𝓝 (A R)) := (A_sum hi).tendsto_sum_nat
    obtain ⟨n,hn⟩ := (ht.eventually
      (lt_mem_nhds (show A R - (1/2:ℝ)^j < A R from sub_lt_self _ (by positivity)))).exists
    exact ⟨n,by linarith⟩
  choose d hd using hex
  have h := summable_of_sum_range_le (weighted_nonneg hi (ramp d)) (ramp_bound hi d hd)
  refine ⟨ramp d,ramp_grows _,?_⟩
  have hsum := ((A_sum hi).summable.mul_left (8:ℝ)).add h
  apply hsum.congr
  intro i
  simp [weighted,add_mul]

end Example

end Ramp

section Sample

/-! The hypotheses on reports and existence of a finite weighted sum can
hold simultaneously. The following example is a consistency check, using
real stage data with no claim of computability. -/

namespace Example

def table (g : ℕ → ℕ) : Rule where
  fee := fun _ => 0
  seen := fun _ e i => some (if e = 1 then 8 + g i else 0)
  baseline := fun _ _ => 10

theorem is_dummy (g : ℕ → ℕ) : Dummy (table g) 0 := by
  constructor
  · simp [table,cost]
  · intros; simp [table]
  · intros; rfl

theorem test_low (g : ℕ → ℕ) (s e i : ℕ) : low (table g) s e i ↔ e ≠ 1 := by
  by_cases he : e = 1
  · subst e
    norm_num [low,table,threshold,cost]
  · simp [low,table,he]
    exact threshold_pos (table g) e

theorem automatic (g : ℕ → ℕ) {a : State} (hg : Good a) (hb : a.paid ≤ 1/8)
    (ph : a.phase p = waiting L) (s : ℕ) :
    cost (table g) (row p) * a.paid - first p L <
      known (table g) s (row p) a + (table g).baseline s (row p) := by
  have hk : 0 ≤ known (table g) s (row p) a :=
    Finset.sum_nonneg (fun i hi =>
      mul_nonneg (Nat.cast_nonneg _) (hg.positive i (Finset.mem_range.mp hi)).le)
  have hc : cost (table g) (row p) = 1 := by simp [table,cost]
  rw [hc,show (table g).baseline s (row p) = 10 from rfl]
  linarith [first_pos p (wait_pos hg ph)]

theorem same_tests (f g : ℕ → ℕ) {a : State} (hg : Good a) (hb : a.paid ≤ 1/8)
    (s p : ℕ) : eligible (table f) s a p ↔ eligible (table g) s a p := by
  unfold eligible
  cases ph : a.phase p with
  | fresh => rfl
  | waiting L => simp only [automatic f hg hb ph s,automatic g hg hb ph s]
  | held L i => simp only [test_low]

theorem same_run (f g : ℕ → ℕ) (s : ℕ) : run (table f) s = run (table g) s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have hp : pick (table f) s = pick (table g) s := by
      apply same_pick
      intro p
      rw [ih]
      exact same_tests f g (good _ _) (paid_bounded _ _) s p
    cases hit : pick (table f) s with
    | none => rw [idle hit,idle (hp.symm.trans hit),ih]
    | some p => rw [step hit,step (hp.symm.trans hit),ih]

theorem same_terms (f g : ℕ → ℕ) : terms (table f) = terms (table g) := by
  funext i
  obtain ⟨s,hs⟩ := (tendsto_atTop.mp (issues_unbounded (is_dummy f)) (i+1)).exists
  have h : i < (run (table f) s).used := hs
  rw [term_eq h,same_run f g s]
  rw [same_run f g s] at h
  exact (term_eq h).symm

theorem compatible :
    ∃ R f W, Dummy R 0 ∧ Reports R 1 f 10 ∧ HasSum (weighted R f) W ∧
      cost R 1 * B R ≠ W + 10 := by
  let zero : ℕ → ℕ := fun _ => 0
  obtain ⟨g,hg,hs⟩ := slow_factors (R:=table zero) (issues_unbounded (is_dummy zero))
  let f := fun i => 8 + g i
  have hr : Reports (table g) 1 f 10 := by
    constructor
    · intro s i k hk
      simpa [table,f,eq_comm] using hk
    · intro i
      exact Eventually.of_forall (fun _ => by simp [table,f])
    · exact fun _ => le_rfl
    · exact tendsto_const_nhds
    · exact tendsto_atTop_mono (fun i => Nat.le_add_left (g i) 8) hg
  have heq : weighted (table zero) f = weighted (table g) f := by
    funext i
    rw [weighted,weighted,same_terms zero g]
  have hw : Summable (weighted (table g) f) := heq ▸ hs
  exact ⟨table g,f,_,is_dummy g,hr,hw.hasSum,excludes (issues_unbounded (is_dummy g)) hr hw.hasSum⟩

end Example

end Sample

section Rational

/-! The choices of transition may use arbitrary reports, but the actual
amounts, pre-issue partial sums and stage payments are rational. -/

def RationalValue (x : ℝ) : Prop := ∃ q : ℚ, (q:ℝ) = x

namespace RationalValue

variable {x y : ℝ}

theorem zero : RationalValue 0 := ⟨0,by simp⟩
theorem one : RationalValue 1 := ⟨1,by simp⟩
theorem nat (j : ℕ) : RationalValue (j:ℝ) := ⟨j,by simp⟩

theorem add (h : RationalValue x) (k : RationalValue y) : RationalValue (x + y) := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := k
  exact ⟨a+b,by simp⟩

theorem sub (h : RationalValue x) (k : RationalValue y) : RationalValue (x - y) := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := k
  exact ⟨a-b,by simp⟩

theorem mul (h : RationalValue x) (k : RationalValue y) : RationalValue (x * y) := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := k
  exact ⟨a*b,by simp⟩

theorem div (h : RationalValue x) (k : RationalValue y) : RationalValue (x / y) := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := k
  exact ⟨a/b,by simp⟩

theorem minimum (h : RationalValue x) (k : RationalValue y) : RationalValue (min x y) := by
  rcases le_total x y with hxy | hyx
  · rwa [min_eq_left hxy]
  · rwa [min_eq_right hyx]

theorem sum (f : ℕ → ℝ) (I : Finset ℕ) (h : ∀ i ∈ I, RationalValue (f i)) :
    RationalValue (∑ i ∈ I, f i) := by
  induction I using Finset.induction_on with
  | empty => simpa using zero
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem size_rat (p : ℕ) (h : RationalValue L) : RationalValue (size p L) :=
  h.div ((nat p).add one)
theorem first_rat (p : ℕ) (h : RationalValue L) : RationalValue (first p L) :=
  ((nat (row p)).add one).mul (size_rat p h)
theorem weight_rat (p i : ℕ) : RationalValue (weight p i) :=
  ⟨(1/2:ℚ)^p * (1/2:ℚ)^i / 32,by simp [weight]⟩

end RationalValue

def rationalPhase : Phase → Prop
  | fresh => True
  | waiting L | held L _ => RationalValue L

variable {a : State}

theorem cap_rat (h : ∀ q, rationalPhase (a.phase q)) (p : ℕ) : RationalValue (cap a p) := by
  induction p with
  | zero => exact RationalValue.one
  | succ p ih =>
    rw [cap]
    apply ih.minimum
    have hp := h p
    cases ph : a.phase p with
    | fresh => exact RationalValue.one
    | waiting L | held L =>
      rw [ph] at hp
      exact RationalValue.first_rat p hp

theorem rational_stage (R : Rule) (s : ℕ) :
    (∀ q, rationalPhase ((run R s).phase q)) ∧ RationalValue (run R s).paid ∧
    (∀ i, RationalValue ((run R s).term i)) := by
  induction s with
  | zero => exact ⟨fun _ => trivial,RationalValue.zero,fun _ => RationalValue.zero⟩
  | succ s ih =>
    cases hit : pick R s with
    | none => rwa [idle hit]
    | some p =>
      obtain ⟨h,paid,term⟩ := ih
      have hp := h p
      have hr : RationalValue (reserve (run R s) p) :=
        (RationalValue.weight_rat _ _).mul (cap_rat h p)
      refine ⟨?_,?_,?_⟩
      · intro q
        rcases lt_trichotomy q p with hq | hq | hq
        · rw [phase_lt hit hq]; exact h q
        · subst q
          rw [phase_at hit,nextPhase]
          cases ph : (run R s).phase p with
          | fresh => exact hr
          | waiting L => rw [ph] at hp; exact hp
          | held => trivial
        · rw [phase_gt hit hq]; trivial
      · rw [cash_step hit]
        apply RationalValue.add
        · apply paid.add
          cases ph : (run R s).phase p with
          | fresh => exact RationalValue.zero
          | waiting L => rw [ph] at hp; exact RationalValue.first_rat p hp
          | held L i =>
            rw [ph,rationalPhase] at hp
            exact hp.sub (RationalValue.first_rat p hp)
        · apply RationalValue.sum
          intro q _
          cases ph : (run R s).phase q with
          | fresh | waiting => exact RationalValue.zero
          | held L i =>
            have hq := h q
            rw [ph,rationalPhase] at hq
            exact hq.sub (RationalValue.first_rat q hq)
      · intro i
        simp only [step hit,advance]
        cases ph : (run R s).phase p with
        | fresh | held => exact term i
        | waiting L =>
          rw [ph] at hp
          simp only
          split
          · exact RationalValue.size_rat p hp
          · exact term i

theorem rational_approximants (R : Rule) (s : ℕ) :
    RationalValue (partialA R s) ∧ RationalValue ((run R s).paid) := by
  rw [partial_term]
  exact ⟨RationalValue.sum _ _ (fun i _ => (rational_stage R s).2.2 i),
    (rational_stage R s).2.1⟩

theorem rational_terms (hi : InfiniteIssues R) (i : ℕ) : RationalValue (terms R i) := by
  obtain ⟨s,hs⟩ := (tendsto_atTop.mp hi (i+1)).exists
  rw [term_eq (show i < (run R s).used from hs)]
  exact (rational_stage R s).2.2 i

end Rational

section Locality

/-! The first n stages inspect only candidates and issue indices below n.
These are extensional dependence bounds, without a machine model. -/

theorem used_le (R : Rule) (s : ℕ) : (run R s).used ≤ s := by
  induction s with
  | zero => exact le_rfl
  | succ s ih =>
    cases hit : pick R s with
    | none => rw [idle hit]; omega
    | some p => simp only [step hit,advance]; split <;> omega

theorem finite_dependence {U : Rule} (n : ℕ)
    (fee : ∀ e < n, R.fee e = U.fee e)
    (base : ∀ s < n, ∀ e ≤ s, R.baseline s e = U.baseline s e)
    (seen : ∀ s < n, ∀ e ≤ s, ∀ i < s, R.seen s e i = U.seen s e i) :
    run R n = run U n := by
  induction n with
  | zero => rfl
  | succ s ih =>
    have prev := ih (fun e h => fee e (by omega)) (fun t h => base t (by omega))
      (fun t h => seen t (by omega))
    have h : pick R s = pick U s := by
      apply same_pick
      intro p
      rw [prev]
      by_cases hp : p ≤ s
      · have he := (row_le p).trans hp
        have hc : cost R (row p) = cost U (row p) := by simp [cost,fee _ (show row p < s+1 by omega)]
        have hk : known R s (row p) (run U s) = known U s (row p) (run U s) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [seen _ (by omega) _ he _ ((Finset.mem_range.mp hi).trans_le (used_le U s))]
        unfold eligible
        cases ph : (run U s).phase p with
        | fresh => rfl
        | waiting L => rw [hc,hk,base s (by omega) _ he]
        | held L i =>
          have hlt := (held_facts (good U s) ph).2.2.trans_le (used_le U s)
          simp only [low,threshold,hc,seen s (by omega) _ he i hlt]
      · simp only [eligible,hp,false_and]
    cases hit : pick R s with
    | none => rw [idle hit,idle (h.symm.trans hit),prev]
    | some p => rw [step hit,step (h.symm.trans hit),prev]

end Locality

end Payment
end

open Payment

/-- Within an arbitrary table containing a dummy row, the actual
construction has positive rational terms and vanishing tail ratios. No
represented successful multiplier program with a convergent lower
approximation can satisfy the proposed equality. -/
theorem lab_result (R : Rule) (d : ℕ) (dummy : Dummy R d) :
    (∀ p, ∃ S, Quiet R S p) ∧ InfiniteIssues R ∧
    (∀ i, 0 < terms R i ∧ RationalValue (terms R i)) ∧ HasSum (terms R) (A R) ∧
    (0 < A R ∧ 0 < B R ∧ B R ≤ 1/8) ∧
    (∀ s, RationalValue (partialA R s) ∧ RationalValue ((run R s).paid) ∧
      partialA R s < A R ∧ (run R s).paid < B R) ∧
    Tendsto (partialA R) atTop (𝓝 (A R)) ∧
    Tendsto (fun s => (run R s).paid) atTop (𝓝 (B R)) ∧
    Tendsto (ratio R) atTop (𝓝 0) ∧
    (∀ (e : ℕ) (f : ℕ → ℕ) (Z W : ℝ), Reports R e f Z →
      HasSum (weighted R f) W → cost R e * B R ≠ W + Z) := by
  have hi : InfiniteIssues R := issues_unbounded dummy
  obtain ⟨ha,hb⟩ := positive_totals hi
  exact ⟨finite_injury R,hi,fun i => ⟨terms_pos hi i,rational_terms hi i⟩,
    A_sum hi,⟨ha,hb,B_le R⟩,fun s => ⟨(rational_approximants R s).1,
      (rational_approximants R s).2,strict_tails hi s⟩,
    partial_limit hi,paid_limit R,vanishing hi,fun _ _ _ _ r hw => excludes hi r hw⟩
