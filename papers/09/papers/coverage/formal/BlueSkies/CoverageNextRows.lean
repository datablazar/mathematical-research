module
public import BlueSkies.CoverageNextLaw

/-! Extract the ordered list of oriented adjacent pairs from the actual
rows. The first d anchors are excluded by counting disjoint row witnesses. -/
@[expose] public section
noncomputable section
namespace BlueSkies.CoverageScales.Triples
open Finset Duality Laws
open scoped Classical

variable {R : Type} {d : ℕ} [NeZero d] {B : Table R d}

def Loaded (C : Cycle B) (r : R) := 2 ≤ (B.edges r).card ∧ ∀ i ∈ B.edges r, 0 < C.slack r i

theorem adjacent (hd : 3 ≤ d) {i k : Fin d} {r : R} (hw : (B.E r).card ≤ 3)
    (hi : i ∈ B.edges r) (hk : k ∈ B.edges r) (ne : i ≠ k) : i+1 = k ∨ k+1 = i := by
  by_contra! bad
  have sub : ({i,i+1} ∪ {k,k+1} : Finset (Fin d)) ⊆ B.E r := by
    obtain ⟨a,b⟩ := (B.edges_iff _ _).mp hi
    obtain ⟨c,e⟩ := (B.edges_iff _ _).mp hk
    intro x hx
    simp only [mem_union,mem_insert,mem_singleton] at hx
    rcases hx with (rfl|rfl)|(rfl|rfl) <;> assumption
  have disj : Disjoint ({i,i+1} : Finset (Fin d)) {k,k+1} := by
    rw [disjoint_left]
    intro x hx
    simp only [mem_insert,mem_singleton] at *
    rcases hx with rfl|rfl <;> simp [ne,bad.1,bad.2.symm]
  have le := (card_le_card sub).trans hw
  rw [card_union_of_disjoint disj,card_pair (succ_ne hd i).symm,
    card_pair (succ_ne hd k).symm] at le
  omega

structure Pair (C : Cycle B) (r : R) (c a : Fin d) (s : ℝ) : Prop where
  ne : c ≠ a
  adj : c+1 = a ∨ a+1 = c
  edges : ∀ i ∈ B.edges r, i = c ∨ i = a
  nn : 0 ≤ s
  half : s ≤ 1/2
  lo : s ≤ C.slack r c
  hi : 1-s ≤ C.slack r a

theorem read_pair {C : Cycle B} (hd : 4 ≤ d) (hw : ∀ r, (B.E r).card ≤ 3)
    (r : {r // Loaded C r}) :
    ∃ c a s, Pair C r.val c a s := by
  have wide := r.property.1
  have hne : (B.edges r.val).Nonempty := card_pos.mp (by omega)
  have size : (B.edges r.val).card = 2 :=
    le_antisymm (edge_count (d:=d) (w:=3) (a:=2)
      ⟨C.dim,le_rfl,.inl ⟨rfl,hd⟩⟩ hne ((card_le_card (B.boundary_sub _)).trans (hw _))) wide
  obtain ⟨u,k,ne,he⟩ := card_eq_two.mp size
  have core (i k : Fin d) (ne : i ≠ k) (he : B.edges r.val = {i,k})
      (le : C.slack r.val i ≤ C.slack r.val k) :
      Pair C r.val i k (min (1/2) (C.slack r.val i)) := by
    have hi : i ∈ B.edges r.val := by simp [he]
    have hk : k ∈ B.edges r.val := by simp [he]
    refine ⟨ne,adjacent C.dim (hw _) hi hk ne,by simp [he],
      le_min (by norm_num) (C.nonneg r.val i hi),min_le_left _ _,min_le_right _ _,?_⟩
    have sep := C.separation hi hk ne
    rcases min_choice (1/2) (C.slack r.val i) with f|f <;> rw [f] <;> linarith
  rcases le_total (C.slack r.val u) (C.slack r.val k) with h|h
  · exact ⟨_,_,_,core u k ne he h⟩
  exact ⟨_,_,_,core k u ne.symm (he.trans (pair_comm _ _)) h⟩

variable [Fintype R]

abbrev Index (C : Cycle B) := Fin (Fintype.card {r // Loaded C r})

theorem rows_le (C : Cycle B) : d + Fintype.card (Index C) ≤ Fintype.card R := by
  choose g active low using C.anchor
  let u : Fin d → {r // ¬ Loaded C r} := fun i =>
    ⟨g i,fun h => (h.2 i (active i)).ne' (low i)⟩
  have inj : Function.Injective u := by
    intro i k e
    have eq : g i = g k := congrArg Subtype.val e
    by_contra ne
    have h := C.separation (active i) (eq.symm ▸ active k : k ∈ B.edges (g i)) ne
    rw [low i,eq,low k] at h
    linarith
  have le := Fintype.card_le_of_injective u inj
  rw [Fintype.card_fin,Fintype.card_subtype_compl] at le
  unfold Index
  rw [Fintype.card_fin]
  have hd := C.dim
  omega

theorem ordered (C : Cycle B) (hd : 4 ≤ d) (hw : ∀ r, (B.E r).card ≤ 3) :
    ∃ (c a : Index C → Fin d) (s : Index C → ℝ) (e : Index C ≃ {r // Loaded C r}),
      Monotone s ∧ ∀ j, Pair C (e j).val (c j) (a j) (s j) := by
  choose c a s hs using read_pair (C:=C) hd hw
  obtain ⟨rank,mono⟩ := Pattern.ranks s
  refine ⟨c ∘ rank.symm,a ∘ rank.symm,s ∘ rank.symm,rank.symm,?_,fun j => hs _⟩
  intro j k le
  exact mono _ _ (by simpa)

theorem handles (C : Cycle B) (hw : ∀ r, (B.E r).card ≤ 3)
    {c a : Index C → Fin d} {s : Index C → ℝ}
    {e : Index C ≃ {r // Loaded C r}} (ho : Monotone s)
    (hp : ∀ j, Pair C (e j).val (c j) (a j) (s j))
    {v : Index C → ℝ} (h : Solves (entry c a) v) :
    B.Admits (1/total d v) := by
  have den := total_pos h
  have nn : ∀ j, 0 ≤ s j := fun j => (hp j).nn
  have half : ∀ j, s j ≤ 1/2 := fun j => (hp j).half
  have mem := route_mem c a nn half
  apply C.allocate (μ:=mixture h) (by positivity) mem
  intro r A sub
  by_cases ha : A.Nonempty
  case neg =>
    have empty : A = ∅ := not_nonempty_iff_eq_empty.mp ha
    simp [empty,Hit,prob,boundary]
  by_cases cheap : A.card ≤ 1 ∨ ∃ k ∈ B.edges r, C.slack r k = 0
  · obtain ⟨i,imp⟩ := simple_row (C.row r (hw r)) sub cheap ha
    refine (Laws.mono (mixture h) (fun z => imp _ (mem z))).trans
      ((coordinate h s i).trans ?_)
    rw [div_mul_eq_mul_div,one_mul]
    exact div_le_div_of_nonneg_right (by exact_mod_cast boundary_two C.dim ha) den.le
  push Not at cheap
  have loaded : Loaded C r := ⟨cheap.1.trans_le (card_le_card sub),fun i hi =>
    lt_of_le_of_ne (C.nonneg _ _ hi) (cheap.2 i hi).symm⟩
  obtain ⟨j,ej⟩ := e.surjective ⟨r,loaded⟩
  have pair : Pair C r (c j) (a j) (s j) := by simpa [ej] using hp j
  have pay := joint c a h nn half ho (fun i => (hp i).ne) j
    (fun k hk => pair.edges k (sub hk)) pair.lo pair.hi
  refine pay.trans ?_
  have count : 3 ≤ (boundary A).card := by
    by_cases hA : A = univ
    · rw [hA,boundary_all,card_univ,Fintype.card_fin]
      exact C.dim
    have g := boundary_growth ha hA
    omega
  rw [div_mul_eq_mul_div,one_mul]
  exact div_le_div_of_nonneg_right (by exact_mod_cast count) den.le

theorem compress (C : Cycle B) (hd : 4 ≤ d) (hw : ∀ r, (B.E r).card ≤ 3) :
    ∃ (c a : Index C → Fin d) (v : Index C → ℝ),
      (∀ i, c i+1 = a i ∨ a i+1 = c i) ∧
      Solves (entry c a) v ∧ B.Admits (1/total d v) := by
  obtain ⟨c,a,s,e,ho,hp⟩ := ordered C hd hw
  obtain ⟨v,hv,_⟩ := exists_unique c a
  exact ⟨c,a,v,fun i => (hp i).adj,hv,handles C hw ho hp hv⟩

end BlueSkies.CoverageScales.Triples
