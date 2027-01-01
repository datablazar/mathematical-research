module
public import BlueSkies.CoverageScalesLevels

/-! Bellman relaxation for the difference constraints. A strict
improvement at step d yields a witness walk of length d. Any repeated
column on a shorter segment contradicts a deletion fit. -/
@[expose] public section
noncomputable section
namespace BlueSkies.CoverageScales.Table
open Finset Duality Laws
open scoped Classical

variable {R : Type} {d : ℕ} [Fintype R] (B : Table R d)

def candidates (v : Fin d → ℝ) (j : Fin d) : Finset ℝ :=
  insert (v j) ((univ.filter fun z : R × Fin d => z.2 ∈ B.E z.1 ∧ j ∈ B.E z.1).image
    fun z => v z.2 + (B.l z.1 z.2 - B.u z.1 j))

theorem stay_mem (v : Fin d → ℝ) (j : Fin d) : v j ∈ B.candidates v j :=
  mem_insert_self _ _

def step (v : Fin d → ℝ) (j : Fin d) :=
  (B.candidates v j).max' ⟨v j,B.stay_mem v j⟩

theorem step_bound (v : Fin d → ℝ) (r : R) (i j : Fin d)
    (hi : i ∈ B.E r) (hj : j ∈ B.E r) :
    v i + (B.l r i - B.u r j) ≤ B.step v j := by
  refine le_max' _ _ (mem_insert.mpr (.inr (mem_image.mpr ?_)))
  exact ⟨(r,i),mem_filter.mpr ⟨mem_univ _,hi,hj⟩,rfl⟩

theorem improvement (hb : ¬ B.Fit) (v : Fin d → ℝ) : ∃ j, v j < B.step v j := by
  by_contra! h
  apply hb
  have pair (r : R) (i : Fin d) (hi : i ∈ B.E r) (j : Fin d) (hj : j ∈ B.E r) :
      B.l r i + v i ≤ B.u r j + v j := by
    linarith [(B.step_bound v r i j hi hj).trans (h j)]
  choose z hz using fun r => B.intersect r (fun i => i ∈ B.E r) v (pair r)
  exact ⟨z,v,hz⟩

def pot : ℕ → Fin d → ℝ
  | 0 => fun _ => 0
  | n+1 => B.step (pot n)

theorem pot_mono (i : Fin d) : Monotone fun n => B.pot n i := by
  apply monotone_nat_of_le_succ
  intro n
  exact le_max' _ _ (B.stay_mem (B.pot n) i)

def Record (n : ℕ) (j : Fin d) : Prop := ∀ m < n, B.pot m j < B.pot n j

def Witness (n : ℕ) (i j : Fin d) : Prop :=
  ∃ r, i ∈ B.E r ∧ j ∈ B.E r ∧
    B.pot (n+1) j = B.pot n i + (B.l r i - B.u r j)

theorem previous {n : ℕ} {j : Fin d} (h : B.Record (n+1) j) :
    ∃ i, B.Record n i ∧ B.Witness n i j := by
  have mem : B.pot (n+1) j ∈ B.candidates (B.pot n) j := max'_mem _ ⟨_,B.stay_mem (B.pot n) j⟩
  rcases mem_insert.mp mem with e|e
  · exact ((h n (Nat.lt_succ_self _)).ne' e).elim
  obtain ⟨⟨r,i⟩,hi,eq⟩ := mem_image.mp e
  obtain ⟨a,b⟩ := (mem_filter.mp hi).2
  change B.pot n i + (B.l r i - B.u r j) = B.pot (n+1) j at eq
  refine ⟨i,?_,r,a,b,eq.symm⟩
  intro k hk
  have le : B.pot k i + (B.l r i - B.u r j) ≤ B.pot (k+1) j :=
    B.step_bound (B.pot k) r i j a b
  linarith [h (k+1) (Nat.succ_lt_succ hk)]

structure Trace (n : ℕ) (p : ℕ → Fin d) : Prop where
  record : ∀ k ≤ n, B.Record k (p k)
  edge : ∀ k < n, B.Witness k (p k) (p (k+1))

theorem trace_to (n : ℕ) (j : Fin d) (h : B.Record n j) :
    ∃ p : ℕ → Fin d, p n = j ∧ B.Trace n p := by
  induction n generalizing j with
  | zero => exact ⟨fun _ => j,rfl,fun _ _ _ hk => by omega,fun _ hk => by omega⟩
  | succ n ih =>
    obtain ⟨i,hi,e⟩ := B.previous h
    obtain ⟨p,hp,t⟩ := ih i hi
    let q (k : ℕ) := if k=n+1 then j else p k
    have low (k : ℕ) (hk : k ≤ n) : q k = p k := ite_eq_right (by omega)
    have tip : q (n+1) = j := ite_eq_left rfl
    refine ⟨q,tip,?_,?_⟩
    · intro k hk
      rcases lt_or_eq_of_le hk with lt|rfl
      · rw [low k (by omega)]
        exact t.record k (by omega)
      · rwa [tip]
    · intro k hk
      rw [low k (by omega)]
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with lt|rfl
      · rw [low _ lt]
        exact t.edge k lt
      · rwa [tip,hp]

theorem trace_exists (hd : 3 ≤ d) (hb : ¬ B.Fit) : ∃ p, B.Trace d p := by
  obtain ⟨j,hj⟩ := B.improvement hb (B.pot (d-1))
  have he : B.step (B.pot (d-1)) j = B.pot d j := by
    change B.pot (d-1+1) j = _
    rw [Nat.sub_add_cancel (show 1 ≤ d by omega)]
  rw [he] at hj
  have r : B.Record d j := fun _ hm => (B.pot_mono j (show _ ≤ d-1 by omega)).trans_lt hj
  obtain ⟨p,_,t⟩ := B.trace_to d j r
  exact ⟨p,t⟩

variable {B} {p : ℕ → Fin d}

theorem Trace.no_short_return (t : B.Trace d p) (hc : B.Local)
    {m n : ℕ} (hmn : m < n) (hn : n ≤ d) (hs : n-m < d) : p m ≠ p n := by
  intro eq
  have card : ((Ico m n).image p).card < (univ : Finset (Fin d)).card := by
    rw [card_univ,Fintype.card_fin]
    exact card_image_le.trans_lt ((Nat.card_Ico m n).trans_lt hs)
  obtain ⟨c,_,hc'⟩ := exists_mem_notMem_of_card_lt_card card
  obtain ⟨z,y,h⟩ := hc c
  have skip (i : ℕ) (lo : m ≤ i) (hi : i < n) : p i ≠ c :=
    fun e => hc' (mem_image.mpr ⟨i,mem_Ico.mpr ⟨lo,hi⟩,e⟩)
  have cut (i : ℕ) (lo : m ≤ i) (hi : i ≤ n) : p i ≠ c := by
    rcases lt_or_eq_of_le hi with e|rfl
    · exact skip i lo e
    · rw [← eq]
      exact skip m le_rfl hmn
  have mono (i : ℕ) (lo : m ≤ i) (hi : i ≤ n) :
      B.pot i (p i) - y (p i) ≤ B.pot m (p m) - y (p m) := by
    induction i,lo using Nat.le_induction with
    | base => exact le_rfl
    | succ i lo ih =>
      obtain ⟨r,ha,hb,hv⟩ := t.edge i (by omega)
      have l := (h r _ ha (cut i lo (by omega))).1
      have u := (h r _ hb (cut (i+1) (by omega) hi)).2
      linarith [ih (by omega)]
  have e := mono n hmn.le le_rfl
  rw [eq] at e
  exact (t.record n hn m hmn).not_ge (by linarith)

end BlueSkies.CoverageScales.Table
