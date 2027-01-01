import BlueSkies.CoverageScalesMeasure

/-!
Sharp marginal coverage when the observed intervals have equal lengths
within each row. This supplement uses the original real interval tables,
column deletions and arbitrary joint probability measures.

The guarantee uses vertices and midpoints of consecutive vertices. At most
one edge in a row has slack below one half. Its endpoints are then
disjoint from the endpoints of every other active edge. Sharpness uses
anchors and consecutive windows with any one prescribed positive length.
-/

noncomputable section
namespace BlueSkies.CoverageScales.EqualLengths
open Finset Duality Laws
open scoped Classical

variable {R : Type} {d w a : ℕ} {B : Table R d}

/-- Only the observed cells constrain these lengths. -/
def WithinRows (B : Table R d) : Prop :=
  ∀ r i, i ∈ B.E r → ∀ j, j ∈ B.E r → B.u r i - B.l r i = B.u r j - B.l r j

def Common (B : Table R d) (h : ℝ) : Prop :=
  ∀ r i, i ∈ B.E r → B.u r i - B.l r i = h

theorem Common.within {h : ℝ} (e : Common B h) : WithinRows B :=
  fun r i hi j hj => (e r i hi).trans (e r j hj).symm

theorem WithinRows.reorder (e : WithinRows B) (p : Equiv.Perm (Fin d)) :
    WithinRows (B.reorder p) := fun r i hi j hj =>
  e r _ ((B.reorder_mem p r i).mp hi) _ ((B.reorder_mem p r j).mp hj)

/-- The auxiliary edge count includes a single edge when w = 2. -/
structure Shape (d w a : ℕ) : Prop where
  dim : 3 ≤ d
  lower : 1 ≤ a
  span : (w = a+1 ∧ w < d) ∨ (w = a ∧ a = d)

theorem shape_exists (hd : 3 ≤ d) (hw : 2 ≤ w) (hwd : w ≤ d) :
    ∃ a, Shape d w a := by
  rcases hwd.eq_or_lt with eq|lt
  · exact ⟨d,hd,by omega,.inr ⟨eq,rfl⟩⟩
  · exact ⟨w-1,hd,by omega,.inl ⟨by omega,lt⟩⟩

theorem Shape.bounds (sz : Shape d w a) : 2 ≤ w ∧ a ≤ w ∧ w ≤ d ∧ w ≤ 2*a := by
  have := sz.dim
  have := sz.lower
  rcases sz.span with h|h <;> omega

def denom (d w a : ℕ) : ℝ := d * (2*(a:ℝ) + w)
def loss (d w a : ℕ) : ℝ := 2*(a:ℝ) / denom d w a

/-- The worst achievable coverage under the row length restriction. -/
def guarantee (d w : ℕ) : ℝ :=
  if w < d then 1 - 2*((w:ℝ)-1)/(d*(3*(w:ℝ)-2))
  else 1 - 2/(3*(d:ℝ))

theorem Shape.denom_pos (sz : Shape d w a) : 0 < denom d w a := by
  have hd : 0 < d := lt_of_lt_of_le (by decide) sz.dim
  have ha : 0 < a := sz.lower
  unfold denom
  positivity

theorem Shape.loss_pos (sz : Shape d w a) : 0 < loss d w a :=
  div_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr sz.lower)) sz.denom_pos

theorem Shape.formula (sz : Shape d w a) : guarantee d w = 1 - loss d w a := by
  have hd : (0:ℝ) < d := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) sz.dim)
  unfold guarantee loss denom
  rcases sz.span with ⟨eq,h⟩|⟨eq,h⟩
  · rw [ite_eq_left h,eq,Nat.cast_add,Nat.cast_one]
    ring
  · subst w
    subst a
    rw [ite_eq_right (lt_irrefl _)]
    field_simp
    ring

variable [NeZero d]

/-! ## Equal-length geometry on a positive cycle -/

theorem two_steps_ne (hd : 3 ≤ d) (i : Fin d) : i+1+1 ≠ i := by
  intro h
  have e : (1 : Fin d) + 1 = 0 := add_left_cancel
    (show i+(1+1) = i+0 by simpa only [← add_assoc,add_zero] using h)
  have v := congrArg Fin.val e
  rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (show 1 < d by omega),
    Nat.mod_eq_of_lt (by omega),Fin.val_zero] at v
  omega

/-- The reverse comparison is off the forward cycle even with three columns. -/
theorem reverse_edge (C : Cycle B) (r : R) (i : Fin d) (hi : i ∈ B.edges r) :
    C.L i ≤ B.u r i - B.l r (i+1) := by
  obtain ⟨a,b⟩ := (B.edges_iff r i).mp hi
  obtain ⟨y,hy⟩ := C.draw_exists (vertex_mem (i+1))
  have rev := C.off_edge (vertex_mem (i+1)) hy r (i+1) i b a (two_steps_ne C.dim i).symm
  have step := hy i
  simp only [diff,vertex,ite_eq_right (succ_ne C.dim i),mul_zero,sub_zero] at step
  linarith only [rev,step]

/-- Skipping the middle cell is also off the forward cycle. In a triangle
this comparison is itself a reverse edge. -/
theorem shortcut (C : Cycle B) (r : R) (i : Fin d)
    (hi : i ∈ B.edges r) (hj : i+1 ∈ B.edges r) :
    C.total + B.l r i - B.u r (i+1+1) ≤ C.L i + C.L (i+1) := by
  obtain ⟨y,hy⟩ := C.draw_exists (vertex_mem i)
  have short := C.off_edge (vertex_mem i) hy r i (i+1+1)
    ((B.edges_iff r i).mp hi).1 ((B.edges_iff r (i+1)).mp hj).2 (succ_ne C.dim (i+1))
  have h₁ := hy i
  have h₂ := hy (i+1)
  simp [diff,vertex,(succ_ne C.dim i).symm] at h₁ h₂
  linarith only [short,h₁,h₂]

/-- Both active neighbouring slacks strictly exceed one half. All comparisons
before the last step use unnormalised lengths, which may be zero. -/
theorem active_neighbours (C : Cycle B) (e : WithinRows B) (r : R) (i : Fin d)
    (hi : i ∈ B.edges r) (hj : i+1 ∈ B.edges r)
    (si : C.slack r i < 1) (sj : C.slack r (i+1) < 1) :
    1/2 < C.slack r i ∧ 1/2 < C.slack r (i+1) := by
  obtain ⟨u,v⟩ := (B.edges_iff r i).mp hi
  have z := ((B.edges_iff r (i+1)).mp hj).2
  have pos : 0 < C.total := C.pos
  rw [Cycle.slack,div_lt_iff₀ pos,Table.weight] at si sj
  constructor <;> rw [Cycle.slack,lt_div_iff₀ pos,Table.weight] <;>
    linarith only [e r i u (i+1) v,e r (i+1) v (i+1+1) z,shortcut C r i hi hj,
      reverse_edge C r i hi,reverse_edge C r (i+1) hj,si,sj]

/-! ## A common law on vertices and consecutive midpoints -/

abbrev Trials (d : ℕ) := Fin d ⊕ Fin d

def point : Trials d → Fin d → ℝ := Sum.elim vertex (splitPoint (1/2))

theorem point_mem (z : Trials d) : point z ∈ simplex (Fin d) := by
  rcases z with i|i
  · exact vertex_mem i
  · exact convex_simplex _ (vertex_mem i) (vertex_mem (i+1))
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1-1/2) (by norm_num)

omit [NeZero d] in
theorem Shape.mid_nn (sz : Shape d w a) : 0 ≤ 2*(a:ℝ)-w :=
  sub_nonneg.mpr (by exact_mod_cast sz.bounds.2.2.2)

def law (sz : Shape d w a) : Law (Trials d) where
  p z := Sum.elim (fun _ => 2*(w:ℝ)) (fun _ => 2*(a:ℝ)-w) z / denom d w a
  ok := by
    refine ⟨fun z => div_nonneg ?_ sz.denom_pos.le,?_⟩
    · rcases z with i|i
      · exact mul_nonneg (by norm_num) (Nat.cast_nonneg _)
      · exact sz.mid_nn
    · rw [← sum_div]
      apply (div_eq_one_iff_eq sz.denom_pos.ne').mpr
      simp only [Trials,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,sum_const,
        card_univ,Fintype.card_fin,nsmul_eq_mul,denom]
      ring

omit [NeZero d] in
theorem prob_le (sz : Shape d w a) (P : Trials d → Prop) {u v b : ℝ}
    (hu : (∑ i, bit (P (.inl i))) ≤ u)
    (hv : (∑ i, bit (P (.inr i))) ≤ v)
    (h : 2*w*u + (2*a-w)*v ≤ 2*a*b) :
    prob (law sz) P ≤ loss d w a * b := by
  simp only [prob,Trials,law,loss,div_mul_eq_mul_div,← sum_div]
  apply (div_le_div_iff_of_pos_right sz.denom_pos).mpr
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,← mul_sum]
  exact (add_le_add (mul_le_mul_of_nonneg_left hu (by positivity))
    (mul_le_mul_of_nonneg_left hv sz.mid_nn)).trans h

theorem axis_bound (sz : Shape d w a) (k : Fin d) :
    prob (law sz) (fun z => 0 < point z k) ≤ loss d w a * 2 := by
  apply prob_le sz _ (u:=1) (v:=2)
  · refine (count_bound {k} _ (Equiv.refl _) ?_).trans (by simp)
    intro i hi
    by_contra hn
    have ne : i ≠ k := by simpa using hn
    simp [point,vertex,ne] at hi
  · apply count_pair k
    intro i hi
    change 0 < splitPoint (1/2) i k at hi
    rcases split_cases sz.dim (1/2) i k with h|h|h
    · exact .inl h.1
    · exact .inr h.1
    · exact (hi.ne' h).elim
  · exact le_of_eq (by ring)

/-- A nonempty proper set of edges touches at least one more cell than
its cardinality. In the full-width case touching each start suffices. -/
theorem capacity (sz : Shape d w a) (A : Finset (Fin d))
    (hw : (boundary A).card ≤ w) :
    w*(A.card:ℝ) ≤ a*((boundary A).card:ℝ) := by
  rcases sz.span with ⟨eq,lt⟩|⟨eq,_⟩
  · by_cases h : A.Nonempty
    case neg =>
      rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero,mul_zero]
      positivity
    have proper : A ≠ univ := by
      intro e
      rw [e,boundary_all,card_univ,Fintype.card_fin] at hw
      omega
    have growth := boundary_growth h proper
    have card : (A.card:ℝ) ≤ a := by exact_mod_cast (show A.card ≤ a by omega)
    have grow : (A.card:ℝ)+1 ≤ (boundary A).card := by exact_mod_cast growth
    rw [eq,Nat.cast_add,Nat.cast_one]
    linarith only [card,mul_le_mul_of_nonneg_left grow (Nat.cast_nonneg a)]
  · rw [eq]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card
      (show A ⊆ boundary A from fun _ hi => (in_boundary hi).1))) (Nat.cast_nonneg _)

/-- No midpoint costs anything on edges at or above the half threshold. -/
theorem high_bound (sz : Shape d w a) (A : Finset (Fin d)) (s : Fin d → ℝ)
    (hw : (boundary A).card ≤ w) (hi : ∀ i ∈ A, 1/2 ≤ s i) :
    prob (law sz) (fun z => Hit A s (point z)) ≤ loss d w a * (boundary A).card := by
  apply prob_le sz _ (u:=A.card) (v:=0)
  · apply count_bound A _ (Equiv.refl _)
    exact fun _ hit => vertex_hits (s:=s) (fun i h => by linarith only [hi i h]) hit
  · have empty (i : Fin d) : ¬ Hit A s (point (.inr i)) := by
      rintro ⟨k,hk,h⟩
      change s k < splitPoint (1/2) i k at h
      rcases split_cases sz.dim (1/2) i k with ⟨_,e⟩|⟨_,e⟩|e <;>
        linarith only [hi k hk,h,e]
    simp [empty]
  · linarith only [capacity sz A hw]

/-! ## The Hall inequalities and the table guarantee -/

theorem isolated (C : Cycle B) (e : WithinRows B) (r : R)
    {A : Finset (Fin d)} (hA : A ⊆ B.edges r)
    (active : ∀ i ∈ A, C.slack r i < 1) (k : Fin d) (hk : k ∈ A)
    (low : C.slack r k < 1/2) :
    Disjoint (boundary {k}) (boundary (A.erase k)) := by
  have separate (i : Fin d) (hi : i ∈ A.erase k) : k ≠ i ∧ k+1 ≠ i ∧ k ≠ i+1 := by
    obtain ⟨ne,mem⟩ := mem_erase.mp hi
    refine ⟨ne.symm,?_,?_⟩
    · rintro rfl
      exact low.asymm (active_neighbours C e r k (hA hk) (hA mem)
        (active k hk) (active _ mem)).1
    · rintro rfl
      exact low.asymm (active_neighbours C e r i (hA mem) (hA hk)
        (active i mem) (active _ hk)).2
  apply disjoint_left.mpr
  intro x hx hy
  have xeq : x = k ∨ x = k+1 := by simpa [boundary] using hx
  rcases mem_union.mp hy with hi|hi
  · exact xeq.elim (fun h => (separate x hi).1 h.symm)
      (fun h => (separate x hi).2.1 h.symm)
  · obtain ⟨i,hmem,rfl⟩ := mem_image.mp hi
    exact xeq.elim (fun h => (separate i hmem).2.2 h.symm)
      (fun h => (separate i hmem).1 (add_right_cancel h.symm))

section HallReduction
variable {X : Type} [Fintype X] {μ : Law X} {f : X → Fin d → ℝ} {L : ℝ}

theorem active_bound (C : Cycle B) (e : WithinRows B) (r : R)
    (nonnegative : 0 ≤ L) (axis : ∀ k, prob μ (fun z => 0 < f z k) ≤ L*2)
    (high : ∀ A ⊆ B.edges r, (∀ i ∈ A, 1/2 ≤ C.slack r i) →
      prob μ (fun z => Hit A (C.slack r) (f z)) ≤ L * (boundary A).card)
    (A : Finset (Fin d)) (hA : A ⊆ B.edges r) (active : ∀ i ∈ A, C.slack r i < 1) :
    prob μ (fun z => Hit A (C.slack r) (f z)) ≤ L * (boundary A).card := by
  by_cases ex : ∃ i ∈ A, C.slack r i < 1/2
  case neg =>
    exact high A hA (fun i hi => le_of_not_gt fun h => ex ⟨i,hi,h⟩)
  obtain ⟨k,hk,low⟩ := ex
  have disj := isolated C e r hA active k hk low
  have sub : boundary (A.erase k) ⊆ boundary A := boundary_mono (erase_subset _ _)
  have count := card_le_card (union_subset (boundary_mono (singleton_subset_iff.mpr hk)) sub)
  rw [card_union_of_disjoint disj,boundary_singleton C.dim] at count
  have hi (i : Fin d) (h : i ∈ A.erase k) : 1/2 ≤ C.slack r i := by
    obtain ⟨ne,mem⟩ := mem_erase.mp h
    linarith only [low,C.separation (hA mem) (hA hk) ne]
  have rest := high _ ((erase_subset _ _).trans hA) hi
  refine le_trans (Laws.union μ (B:=fun z => 0 < f z k)
    (C:=fun z => Hit (A.erase k) (C.slack r) (f z)) ?_) ?_
  · rintro z ⟨i,hi,h⟩
    by_cases eq : i = k
    · subst i
      exact .inl ((C.nonneg r k (hA hk)).trans_lt h)
    · exact .inr ⟨i,mem_erase.mpr ⟨eq,hi⟩,h⟩
  · apply le_trans (add_le_add (axis k) rest)
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast count) nonnegative

/-- The same reduction proves the sharp bound and the exact support test. -/
theorem reduce_hall (C : Cycle B) (e : WithinRows B) (r : R)
    (nonnegative : 0 ≤ L) (simplex_mem : ∀ z, f z ∈ simplex (Fin d))
    (axis : ∀ k, prob μ (fun z => 0 < f z k) ≤ L*2)
    (high : ∀ A ⊆ B.edges r, (∀ i ∈ A, 1/2 ≤ C.slack r i) →
      prob μ (fun z => Hit A (C.slack r) (f z)) ≤ L * (boundary A).card) :
    Hall μ f (B.edges r) (C.slack r) L := by
  intro A hA
  let S := A.filter (fun i => C.slack r i < 1)
  have sub : S ⊆ A := filter_subset _ _
  have cap := card_le_card (boundary_mono sub)
  have h := active_bound C e r nonnegative axis high S (sub.trans hA)
    (fun _ hi => (mem_filter.mp hi).2)
  apply le_trans _ (h.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr cap) nonnegative))
  apply Laws.mono
  rintro z ⟨i,hi,hit⟩
  have le : f z i ≤ 1 :=
    (single_le_sum (f:=f z) (fun j _ => (simplex_mem z).1 j) (mem_univ i)).trans_eq
      (simplex_mem z).2
  exact ⟨i,mem_filter.mpr ⟨hi,hit.trans_le le⟩,hit⟩

end HallReduction

theorem all_hall (sz : Shape d w a) (C : Cycle B) (e : WithinRows B)
    (r : R) (hw : (B.E r).card ≤ w) :
    Hall (law sz) point (B.edges r) (C.slack r) (loss d w a) := by
  apply reduce_hall C e r sz.loss_pos.le point_mem (axis_bound sz)
  intro A hA hi
  exact high_bound sz A _ ((card_le_card ((boundary_mono hA).trans (B.boundary_sub r))).trans hw) hi

theorem admits [Fintype R] (sz : Shape d w a) (hc : B.Local)
    (hw : ∀ r, (B.E r).card ≤ w) (e : WithinRows B) :
    B.Admits (loss d w a) := by
  by_cases fit : B.Fit
  · exact Table.fit_admits fit sz.loss_pos.le
  obtain ⟨p,⟨C⟩⟩ := Table.cycle_exists sz.dim hc fit
  apply B.unorder p
  exact C.allocate (μ:=law sz) sz.loss_pos.le point_mem
    (fun r => all_hall sz C (e.reorder p) r ((B.reorder_width p r).le.trans (hw r)))

/-- A finite law achieves the bound and hence so does an unrestricted law. -/
theorem lower_bound [Fintype R] (hd : 3 ≤ d) (hw : 2 ≤ w) (hwd : w ≤ d)
    (hc : B.Local) (hb : ∀ r, (B.E r).card ≤ w) (e : WithinRows B) :
    B.Covers (guarantee d w) ∧ B.possible (guarantee d w) ∧
    guarantee d w ≤ B.optimum := by
  obtain ⟨a,sz⟩ := shape_exists hd hw hwd
  rw [sz.formula,B.unrestricted.1]
  have h : B.Covers (1-loss d w a) :=
    Table.covers_iff.mpr ⟨sz.loss_pos.le,admits sz hc hb e⟩
  exact ⟨h,(B.atomic _).mpr h,B.coverage_max.2 h⟩

/-! ## A matching table, at any prescribed positive length -/

/-- There are d two-cell anchors and d cyclic windows. -/
abbrev Rows (d : ℕ) := Fin d ⊕ Fin d

def mask (a : ℕ) : Rows d → Finset (Fin d) :=
  Sum.elim (fun i => boundary {i}) (fun c => boundary (block a c))

def left (h t : ℝ) : Rows d → Fin d → ℝ :=
  Sum.elim (fun i j => if i = j then t else -h) (fun _ _ => 0)

def exampleTable (d a : ℕ) [NeZero d] (h t : ℝ) (hh : 0 ≤ h) : Table (Rows d) d where
  E := mask a
  l := left h t
  u r i := left h t r i + h
  ok _ _ _ := le_add_of_nonneg_right hh

variable {h t : ℝ} {hh : 0 ≤ h}

theorem common_example : Common (exampleTable d a h t hh) h := by
  intro r i _
  exact add_sub_cancel_left _ _

theorem window_size (sz : Shape d w a) (c : Fin d) :
    (boundary (block a c)).card = w := by
  by_cases ha : 2 ≤ a
  · exact boundary_block ⟨sz.dim,ha,sz.span⟩ c
  have lo := sz.lower
  have dim := sz.dim
  have eq : a = 1 := by omega
  have w2 : w = 2 := by rcases sz.span with u|u <;> omega
  have single : block a c = {c} := by
    ext i
    rw [mem_block,eq,Nat.lt_one_iff,mem_singleton]
    exact Fin.val_eq_zero_iff.trans sub_eq_zero
  rw [single,boundary_singleton sz.dim,w2]

theorem example_width (sz : Shape d w a) (r : Rows d) :
    ((exampleTable d a h t hh).E r).card ≤ w := by
  rcases r with i|c
  · exact (boundary_singleton sz.dim i).le.trans sz.bounds.1
  · exact (window_size sz c).le

/-- With column k deleted, take steps t except for the closing step.
The remaining column values span at most (d-2)t. -/
theorem deletion_path (hd : 3 ≤ d) (ht : 0 < t) (k : Fin d) :
    ∃ y : Fin d → ℝ, (∀ i, i ≠ k → diff y i = t) ∧
      (∀ i, i ≠ k → y i ≤ y (k-1) ∧ y (k-1) - y i ≤ ((d:ℝ)-2)*t) := by
  have zero : (∑ i, (t - d*t*vertex k i)) = 0 := by
    rw [sum_sub_distrib,← mul_sum,(vertex_mem k).2,mul_one,
      sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sub_self]
  obtain ⟨y,hy⟩ := integrate hd zero
  have step (i : Fin d) (ne : i ≠ k) : diff y i = t := by
    simpa [vertex,ne.symm] using hy i
  have inc (i : Fin d) (ne : i ≠ k) : y i ≤ y (i+1) :=
    sub_nonneg.mp ((step i ne).symm ▸ ht.le : 0 ≤ diff y i)
  have prev : k-1 ≠ k := by
    have g := succ_ne hd (k-1)
    rw [sub_add_cancel] at g
    exact g.symm
  have e := step (k-1) prev
  rw [diff,sub_add_cancel] at e
  have f := hy k
  simp [diff,vertex] at f
  refine ⟨y,step,fun i ne => ⟨?_,?_⟩⟩
  · exact cut_max y (k-1) (fun j _ hne => inc j (by simpa using hne)) i (by simpa using ne)
  · linarith only [e,f,after_min y k inc i]

theorem example_local (hd : 3 ≤ d) (ht : 0 < t)
    (range_ok : ((d:ℝ)-2)*t ≤ h ∨ a = 0) :
    (exampleTable d a h t hh).Local := by
  intro k
  obtain ⟨y,step,span⟩ := deletion_path hd ht k
  refine ⟨Sum.elim (fun i => y (i+1)) (fun _ => y (k-1)),y,?_⟩
  rintro (i|c) j hj ne
  · have mem : j = i ∨ j = i+1 := by simpa [exampleTable,mask,boundary] using hj
    rcases mem with rfl|rfl
    · have e := step j ne
      rw [diff] at e
      simp only [Table.inside,exampleTable,left,Sum.elim_inl,ite_true,eq_self]
      constructor <;> linarith only [e,hh]
    · simp [Table.inside,exampleTable,left,(succ_ne hd i).symm,hh]
  · rcases range_ok with ok|zero
    · obtain ⟨le,gap⟩ := span j ne
      exact ⟨sub_nonneg.mpr le,(gap.trans ok).trans_eq (zero_add h).symm⟩
    · simp [exampleTable,mask,zero,block,boundary] at hj

/-! ## A pointwise price bound on the original assignments

The argument here can work directly with the column differences. In the
case of a single failed anchor inequality, their zero sum forces that
difference below the window threshold. No projection is necessary.
-/

theorem first_failure (ht : 0 < t) (y : Fin d → ℝ) :
    ∃ i, diff y i < t := by
  by_contra! no
  have le := sum_le_sum (s:=univ) (fun i _ => no i)
  rw [sum_diff,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at le
  exact (mul_pos (Nat.cast_pos.mpr (NeZero.pos d)) ht).not_ge le

theorem single_failure (y : Fin d → ℝ) (i : Fin d)
    (ok : ∀ j, j ≠ i → t ≤ diff y j) :
    diff y i ≤ -((d:ℝ)-1)*t := by
  have le := sum_le_sum (s:=univ.erase i) (fun j hj => ok j (mem_erase.mp hj).1)
  rw [sum_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_sub (NeZero.pos d),Nat.cast_one] at le
  have eq := add_sum_erase univ (diff y) (mem_univ i)
  rw [sum_diff] at eq
  linarith only [le,eq]

theorem pointwise_price (sz : Shape d w a) (ht : 0 < t) (upper : h < ((d:ℝ)-1)*t)
    (y : Fin d → ℝ) :
    2*(a:ℝ) ≤ a*(∑ i, bit (diff y i < t)) +
      ∑ c, bit (∃ i ∈ block a c, diff y i < -h) := by
  obtain ⟨i,hi⟩ := first_failure ht y
  by_cases ex : ∃ j, j ≠ i ∧ diff y j < t
  · obtain ⟨j,ne,hj⟩ := ex
    have hits := at_least_two (P:=fun k => diff y k < t) i j ne.symm hi hj
    rw [mul_comm (2:ℝ)]
    exact (mul_le_mul_of_nonneg_left hits (Nat.cast_nonneg a)).trans
      (le_add_of_nonneg_right (sum_nonneg fun _ _ => nn _))
  · have small : diff y i < -h := by
      have all (j : Fin d) (ne : j ≠ i) : t ≤ diff y j :=
        le_of_not_gt fun bad => ex ⟨j,ne,bad⟩
      linarith only [single_failure y i all,upper]
    let S := univ.filter fun c => i ∈ block a c
    have card : S.card = a := starts_card (sz.bounds.2.1.trans sz.bounds.2.2.1) i
    have windows := count_le (fun c => ∃ j ∈ block a c, diff y j < -h) S
      (fun c hc => ⟨i,(mem_filter.mp hc).2,small⟩)
    rw [card] at windows
    have anchor := at_least_one (P:=fun j => diff y j < t) i hi
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left anchor (Nat.cast_nonneg a)) windows)
    exact le_of_eq (by ring)

theorem anchor_weight (hd : 3 ≤ d) (i : Fin d) :
    (exampleTable d a h t hh).weight (.inl i) i = t := by
  simp [Table.weight,exampleTable,left,(succ_ne hd i).symm]

theorem example_infeasible (hd : 3 ≤ d) (ht : 0 < t) :
    ¬ (exampleTable d a h t hh).Fit := by
  rintro ⟨z,y,fit⟩
  obtain ⟨i,bad⟩ := first_failure ht y
  obtain ⟨u,v⟩ := in_boundary (mem_singleton_self i)
  have lo := Table.weight_le (fit (.inl i) i u) (fit (.inl i) (i+1) v)
  rw [anchor_weight hd] at lo
  exact bad.not_ge lo

theorem row_price {X : Type} [Fintype X] {μ : Law X} {L p : ℝ}
    {y : X → Fin d → ℝ} {z : X → R → ℝ} (r : R) (J : Finset (Fin d))
    (support : B.E r = boundary J) (weight : ∀ i ∈ J, B.weight r i = p)
    (hp : ∀ i, prob μ (fun x => B.miss r i (z x r) (y x)) ≤ L) :
    prob μ (fun x => ∃ i ∈ J, diff (y x) i < p) ≤ L * (boundary J).card := by
  apply union_price μ _ _ _ _ hp
  rintro x ⟨i,hi,bad⟩
  obtain ⟨u,v⟩ := in_boundary hi
  by_cases inside : B.inside r i (z x r) (y x)
  · refine ⟨i+1,v,by rw [support]; exact v,fun g => ?_⟩
    exact bad.not_ge ((weight i hi).symm.le.trans (Table.weight_le inside g))
  · exact ⟨i,u,by rw [support]; exact u,inside⟩

theorem price_bound (sz : Shape d w a) (ht : 0 < t) (upper : h < ((d:ℝ)-1)*t)
    {L : ℝ} (adm : (exampleTable d a h t hh).Admits L) :
    loss d w a ≤ L := by
  obtain ⟨X,inst,μ,z,y,hp⟩ := adm
  have anchors (i : Fin d) : prob μ (fun x => diff (y x) i < t) ≤ L*2 := by
    have h := row_price (p:=t) (z:=z) (y:=y) (.inl i) {i} rfl
      (fun j hj => by rw [mem_singleton.mp hj]; exact anchor_weight sz.dim i) (hp (.inl i))
    simpa [boundary_singleton sz.dim] using h
  have windows (c : Fin d) :
      prob μ (fun x => ∃ i ∈ block a c, diff (y x) i < -h) ≤ L*w := by
    rw [← window_size sz c]
    exact row_price (z:=z) (y:=y) (.inr c) (block a c) rfl
      (fun _ _ => by simp [Table.weight,exampleTable,left]) (hp (.inr c))
  have q := mean_count (P:=fun x i => diff (y x) i < t) anchors
  have b := mean_count (P:=fun x c => ∃ i ∈ block a c, diff (y x) i < -h) windows
  apply (div_le_iff₀ sz.denom_pos).mpr
  refine le_trans ((CoverageScales.mean_const μ (2*(a:ℝ))).symm.le.trans
    (Laws.compare μ fun x => pointwise_price sz ht upper (y x))) ?_
  simp only [mul_add,sum_add_distrib]
  rw [show (∑ x, μ.p x * (a * ∑ i, bit (diff (y x) i < t))) =
      a * (∑ x, μ.p x * ∑ i, bit (diff (y x) i < t)) by
    rw [mul_sum (a:=(a:ℝ))]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _]
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left q (Nat.cast_nonneg _)) b)
  unfold denom
  exact le_of_eq (by ring)

theorem example_optimum (sz : Shape d w a) (ht : 0 < t)
    (lo : ((d:ℝ)-2)*t ≤ h) (hi : h < ((d:ℝ)-1)*t) :
    (exampleTable d a h t hh).optimum = guarantee d w := by
  let E := exampleTable d a h t hh
  have hc : E.Local := example_local sz.dim ht (.inl lo)
  have hopt : IsLeast {L | E.Admits L} (loss d w a) :=
    ⟨admits sz hc (example_width sz) common_example.within,fun _ adm => price_bound sz ht hi adm⟩
  rw [E.unrestricted.1,Table.optimum_Q sz.loss_pos.le hopt,sz.formula]

/-- One finite example per prescribed positive h, with every window of
size exactly w. This includes both w = 2 and w = d. -/
theorem sharp_table (hd : 3 ≤ d) (hw : 2 ≤ w) (hwd : w ≤ d) (pos : 0 < h) :
    ∃ E : Table (Rows d) d, E.Local ∧ ¬ E.Fit ∧ Common E h ∧
      (∀ r, (E.E r).card ≤ w) ∧ (∀ c, (E.E (.inr c)).card = w) ∧
      E.optimum = guarantee d w := by
  obtain ⟨a,sz⟩ := shape_exists hd hw hwd
  let t := h / ((d:ℝ)-2)
  have dp : 0 < (d:ℝ)-2 := by linarith only [show (3:ℝ) ≤ d by exact_mod_cast hd]
  have ht : 0 < t := div_pos pos dp
  have lo : ((d:ℝ)-2)*t = h := mul_div_cancel₀ _ dp.ne'
  have hi : h < ((d:ℝ)-1)*t := by linarith only [lo,ht]
  exact ⟨exampleTable d a h t pos.le,example_local hd ht (.inl lo.le),example_infeasible hd ht,
    common_example,example_width sz,window_size sz,example_optimum sz ht lo.le hi⟩

def rowValues (d w : ℕ) : Set ℝ :=
  {q | ∃ (R : Type) (_ : Fintype R) (E : Table R d), E.Local ∧
    (∀ r, (E.E r).card ≤ w) ∧ WithinRows E ∧ E.optimum = q}

def commonValues (d w : ℕ) (h : ℝ) : Set ℝ :=
  {q | ∃ (R : Type) (_ : Fintype R) (E : Table R d), E.Local ∧
    (∀ r, (E.E r).card ≤ w) ∧ Common E h ∧ E.optimum = q}

/-- Exact minima of the unrestricted-law optimum, over all rowwise equal
lengths (zero allowed) and separately for each positive common length. -/
theorem sharp_minima (hd : 3 ≤ d) (hw : 2 ≤ w) (hwd : w ≤ d) :
    IsLeast (rowValues d w) (guarantee d w) ∧
    ∀ h : ℝ, 0 < h → IsLeast (commonValues d w h) (guarantee d w) := by
  have lower : ∀ q ∈ rowValues d w, guarantee d w ≤ q := by
    rintro _ ⟨R,inst,E,hc,hb,e,rfl⟩
    exact (lower_bound hd hw hwd hc hb e).2.2
  have common (u : ℝ) (hu : 0 < u) : guarantee d w ∈ commonValues d w u := by
    obtain ⟨E,hc,_,e,hb,_,eq⟩ := sharp_table hd hw hwd hu
    exact ⟨_,inferInstance,E,hc,hb,e,eq⟩
  have sub (u : ℝ) : commonValues d w u ⊆ rowValues d w := by
    rintro _ ⟨R,inst,E,hc,hb,e,eq⟩
    exact ⟨R,inst,E,hc,hb,e.within,eq⟩
  exact ⟨⟨sub 1 (common 1 zero_lt_one),fun q => lower q⟩,
    fun u hu => ⟨common u hu,fun q hq => lower q (sub u hq)⟩⟩

/-! ## Boundary case. All intervals are points -/

omit [NeZero d] in
theorem Common.reorder (e : Common B h) (p : Equiv.Perm (Fin d)) :
    Common (B.reorder p) h := fun r i hi => e r _ ((B.reorder_mem p r i).mp hi)

omit [NeZero d] in
theorem reorder_admits {L : ℝ} (adm : B.Admits L) (p : Equiv.Perm (Fin d)) :
    (B.reorder p).Admits L := by
  obtain ⟨X,inst,μ,z,y,hp⟩ := adm
  refine ⟨X,inst,μ,z,fun x i => y x (p i),fun r i => le_trans ?_ (hp r (p i))⟩
  apply Laws.mono
  intro x hx
  exact ⟨(B.reorder_mem p r i).mp hx.1,hx.2⟩

theorem point_slack (C : Cycle B) (e : Common B 0)
    (r : R) (i : Fin d) (hi : i ∈ B.edges r) : C.slack r i = 0 := by
  obtain ⟨u,v⟩ := (B.edges_iff r i).mp hi
  have same : C.L i = B.weight r i := by
    refine le_antisymm ?_ (C.bound r i hi)
    unfold Table.weight
    linarith only [reverse_edge C r i hi,e r i u,e r (i+1) v]
  rw [Cycle.slack,same,sub_self,zero_div]

theorem point_no_scale [Fintype R] (C : Cycle B) (e : Common B 0) :
    C.levels.card = 0 := by
  by_contra! bad
  obtain ⟨u,hu⟩ := card_pos.mp (Nat.pos_of_ne_zero bad)
  obtain ⟨r,hr⟩ := (C.mem_levels u).mp hu
  obtain ⟨i,hi⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) hr.1)
  exact hr.2.1.not_ge ((hr.2.2.2.1 i hi).trans_eq (point_slack C e r i hi))

/-- This is an instancewise equality, including the feasible and empty cases. -/
theorem point_optimum [Fintype R] (hd : 3 ≤ d) (hc : B.Local) (e : Common B 0) :
    B.optimum = if B.Fit then 1 else 1 - 1/(2*(d:ℝ)) := by
  rw [B.unrestricted.1]
  by_cases fit : B.Fit
  · rw [ite_eq_left fit]
    have h : B.Covers B.Q := B.coverage_max.1
    exact le_antisymm h.1 (by simpa using Table.bound_Q le_rfl (Table.fit_admits fit le_rfl))
  · rw [ite_eq_right fit]
    obtain ⟨p,⟨C⟩⟩ := Table.cycle_exists hd hc fit
    have opt := C.no_scale_optimum (point_no_scale C (e.reorder p))
    exact Table.optimum_Q (by positivity)
      ⟨B.unorder p opt.1,fun _ adm => opt.2 (reorder_admits adm p)⟩

/-- Dropping empty windows leaves d anchors, each with two point cells. -/
theorem point_table (hd : 3 ≤ d) :
    ∃ A : Table (Fin d) d, A.Local ∧ ¬ A.Fit ∧ Common A 0 ∧
      (∀ r, (A.E r).card = 2) ∧ A.optimum = 1 - 1/(2*(d:ℝ)) := by
  let E := exampleTable d 0 0 1 le_rfl
  let A : Table (Fin d) d := ⟨fun r => E.E (.inl r),fun r => E.l (.inl r),
      fun r => E.u (.inl r),fun r => E.ok (.inl r)⟩
  have full : E.Local := example_local hd zero_lt_one (.inr rfl)
  have hc : A.Local := by
    intro k
    obtain ⟨z,y,fit⟩ := full k
    exact ⟨fun r => z (.inl r),y,fun r => fit (.inl r)⟩
  have fail : ¬ A.Fit := by
    rintro ⟨z,y,fit⟩
    have bad : ¬ E.Fit := example_infeasible hd zero_lt_one
    apply bad
    refine ⟨Sum.elim z (fun _ => 0),y,?_⟩
    rintro (i|c) j hj
    · exact fit i j hj
    · simp [E,exampleTable,mask,block,boundary] at hj
  have e : Common A 0 := fun r i hi =>
    common_example (d:=d) (a:=0) (h:=0) (t:=1) (hh:=le_rfl) (.inl r) i hi
  exact ⟨A,hc,fail,e,boundary_singleton hd,
    (point_optimum hd hc e).trans (ite_eq_right fail)⟩

theorem point_minimum (hd : 3 ≤ d) (hw : 2 ≤ w) :
    IsLeast (commonValues d w 0) (1 - 1/(2*(d:ℝ))) := by
  obtain ⟨A,hc,_,e,width,eq⟩ := point_table hd
  refine ⟨⟨_,inferInstance,A,hc,fun r => (width r).le.trans hw,e,eq⟩,?_⟩
  rintro _ ⟨R,inst,E,hc,_,e,rfl⟩
  rw [point_optimum hd hc e]
  split
  · exact sub_le_self _ (by positivity)
  · exact le_rfl

/-! ## Exact finite-support test for a specified table

For this test the candidate list includes every two-coordinate midpoint.
The guarantee above used only the consecutive ones. The list concerns the
simplex law, before the allocation of the row parameters.
-/

abbrev Short (d : ℕ) := Fin d ⊕ {s : Finset (Fin d) // s.card = 2}

def shortPoint : Short d → Fin d → ℝ :=
  Sum.elim vertex (fun s i => if i ∈ s.val then 1/2 else 0)

theorem short_count (d : ℕ) : Fintype.card (Short d) = d + d.choose 2 := by
  simp [Short]

omit [NeZero d] in
theorem short_mem (z : Short d) : shortPoint z ∈ simplex (Fin d) := by
  rcases z with i|s
  · exact vertex_mem i
  · change (fun i => if i ∈ s.val then (1:ℝ)/2 else 0) ∈ simplex (Fin d)
    constructor
    · intro i
      by_cases hi : i ∈ s.val <;> norm_num [hi]
    · rw [← sum_filter]
      norm_num [s.property]

omit [NeZero d] in
/-- A replacement never adds a positive coordinate. Whenever a new
coordinate exceeds one half it is unchanged from the original draw. -/
theorem replace_draw {x : Fin d → ℝ} (hx : x ∈ simplex (Fin d)) :
    ∃ z : Short d, (∀ i, 0 < shortPoint z i → 0 < x i) ∧
      (∀ i, 1/2 < shortPoint z i → shortPoint z i = x i) := by
  by_cases two : ∃ i j, i ≠ j ∧ 0 < x i ∧ 0 < x j
  · obtain ⟨i,j,ne,hi,hj⟩ := two
    refine ⟨.inr ⟨{i,j},card_pair ne⟩,?_,?_⟩
    · intro k hk
      by_cases inPair : k ∈ ({i,j} : Finset (Fin d))
      · rcases mem_insert.mp inPair with eq|eq
        · rwa [eq]
        · rwa [mem_singleton.mp eq]
      · simp [shortPoint,inPair] at hk
    · intro k hk
      change 1/2 < (if k ∈ ({i,j} : Finset (Fin d)) then (1:ℝ)/2 else 0) at hk
      split at hk <;> norm_num at hk
  have somePos : ∃ i, 0 < x i := by
    by_contra! h
    exact one_pos.not_ge (hx.2.symm.le.trans (sum_nonpos fun i _ => h i))
  obtain ⟨i,hi⟩ := somePos
  have zero (j : Fin d) (hne : j ≠ i) : x j = 0 :=
    le_antisymm (le_of_not_gt fun hj => two ⟨j,i,hne,hj,hi⟩) (hx.1 j)
  have one : x i = 1 := by
    have h := hx.2
    rwa [sum_eq_single i (fun j _ ne => zero j ne) (by simp)] at h
  have eq (j : Fin d) : shortPoint (.inl i) j = x j := by
    by_cases h : i = j
    · subst j
      simp [shortPoint,vertex,one]
    · simp [shortPoint,vertex,h,zero j (Ne.symm h)]
  exact ⟨.inl i,fun j hj => (eq j) ▸ hj,fun j _ => eq j⟩

section Push
variable {X Y : Type} [Fintype X] [Fintype Y]

/-- Collect equal draws in a single probability mass. -/
def collect (μ : Law X) (g : X → Y) : Law Y where
  p y := ∑ x, if g x = y then μ.p x else 0
  ok := by
    refine ⟨fun y => sum_nonneg ?_,?_⟩
    · intro x _
      split
      · exact μ.ok.1 x
      · exact le_rfl
    · rw [sum_comm]
      simpa using μ.ok.2

theorem collect_event (μ : Law X) (g : X → Y) (P : Y → Prop) :
    prob (collect μ g) P = prob μ (fun x => P (g x)) := by
  simp only [prob,collect,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  simp only [ite_mul,zero_mul,Fintype.sum_ite_eq]

end Push

theorem short_hall [Fintype R] (C : Cycle B) (e : WithinRows B)
    {L : ℝ} (hl : 0 ≤ L) :
    B.Admits L ↔ ∃ μ : Law (Short d), ∀ r, Hall μ shortPoint (B.edges r) (C.slack r) L := by
  constructor
  · intro h
    obtain ⟨X,inst,μ,f,hf,hh⟩ := (C.simplex_test hl).mp h
    choose g pos large using fun x => replace_draw (hf x)
    refine ⟨collect μ g,fun r => reduce_hall C e r hl short_mem ?_ ?_⟩
    · intro k
      rw [collect_event]
      exact le_trans (Laws.mono μ fun x => pos x k) (C.anchor_tests hh k)
    · intro A hA high
      rw [collect_event]
      apply le_trans _ (hh r A hA)
      apply Laws.mono
      rintro x ⟨i,hi,hit⟩
      exact ⟨i,hi,hit.trans_eq (large x i ((high i hi).trans_lt hit))⟩
  · rintro ⟨μ,hh⟩
    exact C.allocate hl short_mem hh

/-- The original joint-law question reduces to one common law on the
short list of simplex points. The order is fixed before the target q. -/
theorem short_test [Fintype R] (hd : 3 ≤ d) (hc : B.Local) (bad : ¬ B.Fit)
    (e : WithinRows B) :
    ∃ (p : Equiv.Perm (Fin d)) (C : Cycle (B.reorder p)), ∀ q : ℝ,
      B.possible q ↔ q ≤ 1 ∧ ∃ μ : Law (Short d), ∀ r,
        Hall μ shortPoint ((B.reorder p).edges r) (C.slack r) (1-q) := by
  obtain ⟨p,⟨C⟩⟩ := Table.cycle_exists hd hc bad
  refine ⟨p,C,fun q => ?_⟩
  have equiv : B.possible q ↔ 0 ≤ 1-q ∧ B.Admits (1-q) := by
    rw [B.atomic,← Table.covers_iff,sub_sub_cancel]
  rw [equiv]
  constructor
  · rintro ⟨hl,adm⟩
    exact ⟨sub_nonneg.mp hl,(short_hall C (e.reorder p) hl).mp (reorder_admits adm p)⟩
  · rintro ⟨hq,lawOK⟩
    have hl := sub_nonneg.mpr hq
    exact ⟨hl,B.unorder p ((short_hall C (e.reorder p) hl).mpr lawOK)⟩

/-! ## Explicit endpoint allocations for the short list -/

section Allocation
variable {X : Type} [Fintype X] {μ : Law X} {f : X → Fin d → ℝ} {J : Finset (Fin d)}
  {s : Fin d → ℝ} {L : ℝ}

def endpoints (J : Finset (Fin d)) (s v : Fin d → ℝ) :=
  boundary (J.filter fun i => s i < v i)

/-- Allocation masses are unconditional. Entries outside the conflicting
pair are fixed at zero and can be removed from the programme. -/
def Allocation (μ : Law X) (S : X → Finset (Fin d)) (L : ℝ) : Prop :=
  ∃ a : X → Fin d → ℝ, (∀ x i, 0 ≤ a x i) ∧ (∀ x i, i ∉ S x → a x i = 0) ∧
    (∀ x, (S x).Nonempty → (∑ i, a x i) = μ.p x) ∧ ∀ i, (∑ x, a x i) ≤ L

abbrev Choice (S : X → Finset (Fin d)) :=
  {g : X → Fin d // ∀ x, (S x).Nonempty → g x ∈ S x}

omit [Fintype X] in
theorem cheapest (S : X → Finset (Fin d)) (q : Fin d → ℝ) :
    ∃ g : Choice S, ∀ x i, i ∈ S x → q (g.val x) ≤ q i := by
  have pick (x : X) : ∃ j, ((S x).Nonempty → j ∈ S x) ∧ ∀ i ∈ S x, q j ≤ q i := by
    by_cases h : (S x).Nonempty
    · obtain ⟨j,hj,m⟩ := exists_min_image _ q h
      exact ⟨j,fun _ => hj,m⟩
    · exact ⟨0,fun he => (h he).elim,fun i hi => (h ⟨i,hi⟩).elim⟩
  choose g valid min using pick
  exact ⟨⟨g,valid⟩,min⟩

theorem allocate_endpoints (hl : 0 ≤ L) (hall : Hall μ f J s L) :
    Allocation μ (fun x => endpoints J s (f x)) L := by
  let S x := endpoints J s (f x)
  let mass (g : Choice S) x i :=
    if g.val x = i then (if (S x).Nonempty then μ.p x else 0) else 0
  let M (g : Choice S) i := ∑ x, mass g x i
  have : Nonempty (Choice S) := ⟨(cheapest S (fun _ => 0)).choose⟩
  obtain ⟨p,hp,q,hq,bound⟩ := simplex_minimax M
  obtain ⟨g,hg⟩ := cheapest S q
  let price x := if (S x).Nonempty then q (g.val x) else 0
  have cost : (∑ i, q i * M g i) ≤ L := by
    have le : (∑ x, μ.p x * price x) ≤ L * ∑ i, q i := by
      apply hall_price hl hall hq.1
      intro x t pos paid
      have ne : (S x).Nonempty := by
        by_contra no
        simp [price,no] at paid
        exact pos.not_ge paid
      rw [show price x = q (g.val x) from ite_eq_left ne] at paid
      have hit : (J.filter fun i => s i < f x i).Nonempty := by
        by_contra no
        simp [S,endpoints,not_nonempty_iff_eq_empty.mp no,boundary] at ne
      obtain ⟨i,hi⟩ := hit
      obtain ⟨u,v⟩ := in_boundary hi
      exact ⟨i,mem_filter.mpr ⟨(mem_filter.mp hi).1,paid.trans (hg x _ u),
        paid.trans (hg x _ v)⟩,(mem_filter.mp hi).2⟩
    rw [hq.2,mul_one] at le
    simp only [M,mul_sum]
    rw [sum_comm]
    apply le_trans _ le
    exact sum_le_sum fun x _ => by
      by_cases ne : (S x).Nonempty <;> simp [mass,price,ne,mul_ite,mul_comm]
  refine ⟨fun x i => ∑ v, p v * mass v x i,?_,?_,?_,?_⟩
  · intro x i
    refine sum_nonneg fun v _ => mul_nonneg (hp.1 v) ?_
    unfold mass
    split_ifs <;> first | exact μ.ok.1 x | exact le_rfl
  · intro x i outside
    apply sum_eq_zero
    intro v _
    by_cases ne : (S x).Nonempty
    · have diff : v.val x ≠ i := fun eq => outside (eq ▸ v.property x ne)
      simp [mass,diff]
    · simp [mass,ne]
  · intro x ne
    change (S x).Nonempty at ne
    rw [sum_comm]
    simp [mass,ne,← sum_mul,hp.2]
  · intro i
    rw [sum_comm]
    simpa only [M,mul_sum] using (bound i g).trans cost

theorem endpoint_pair (C : Cycle B) (r : R) {v : Fin d → ℝ} (hv : v ∈ simplex (Fin d))
    {i : Fin d} (hi : i ∈ B.edges r) (hit : C.slack r i < v i) :
    endpoints (B.edges r) (C.slack r) v = boundary {i} := by
  unfold endpoints
  congr 1
  ext j
  rw [mem_filter,mem_singleton]
  exact ⟨fun h => C.unique_hit hv h.1 hi h.2 hit,fun eq => eq.symm ▸ And.intro hi hit⟩

theorem allocation_iff (C : Cycle B) (r : R) (hf : ∀ x, f x ∈ simplex (Fin d)) (hl : 0 ≤ L) :
    Hall μ f (B.edges r) (C.slack r) L ↔
      Allocation μ (fun x => endpoints (B.edges r) (C.slack r) (f x)) L := by
  refine ⟨allocate_endpoints hl,?_⟩
  rintro ⟨a,nnA,zero,full,budget⟩ A hA
  calc
    _ ≤ ∑ x, ∑ j ∈ boundary A, a x j := by
      apply sum_le_sum
      intro x _
      by_cases hit : Hit A (C.slack r) (f x)
      · rw [yes hit,mul_one]
        obtain ⟨i,hi,vi⟩ := hit
        have eq := endpoint_pair C r (hf x) (hA hi) vi
        have ne : (endpoints (B.edges r) (C.slack r) (f x)).Nonempty :=
          eq.symm ▸ ⟨i,(in_boundary (mem_singleton_self i)).1⟩
        rw [← full x ne]
        refine (sum_subset (subset_univ (boundary A)) ?_).symm.le
        intro j _ out
        apply zero
        change j ∉ endpoints (B.edges r) (C.slack r) (f x)
        rw [eq]
        exact fun member => out (boundary_mono (singleton_subset_iff.mpr hi) member)
      · rw [no hit,mul_zero]
        exact sum_nonneg fun j _ => nnA x j
    _ ≤ _ := by
      rw [sum_comm]
      simpa only [nsmul_eq_mul,mul_comm] using
        sum_le_card_nsmul (boundary A) (fun i => ∑ x, a x i) L (fun i _ => budget i)

end Allocation

theorem endpoint_count (C : Cycle B) (r : R) (z : Short d) :
    (endpoints (B.edges r) (C.slack r) (shortPoint z)).card =
      if Hit (B.edges r) (C.slack r) (shortPoint z) then 2 else 0 := by
  split
  · next hit =>
      obtain ⟨i,hi,vi⟩ := hit
      rw [endpoint_pair C r (short_mem z) hi vi,boundary_singleton C.dim]
  · next none =>
      have empty : ((B.edges r).filter fun i => C.slack r i < shortPoint z i) = ∅ :=
        not_nonempty_iff_eq_empty.mp fun ⟨i,hi⟩ =>
          none ⟨i,(mem_filter.mp hi).1,(mem_filter.mp hi).2⟩
      simp [endpoints,empty,boundary]

/-- Exact feasibility via simplex masses and nonnegative row allocations.
Each conflicting row and draw has two available allocation entries. -/
theorem short_lp [Fintype R] (hd : 3 ≤ d) (hc : B.Local) (bad : ¬ B.Fit)
    (e : WithinRows B) :
    ∃ (p : Equiv.Perm (Fin d)) (C : Cycle (B.reorder p)), ∀ q : ℝ,
      B.possible q ↔ q ≤ 1 ∧ ∃ μ : Law (Short d), ∀ r,
        Allocation μ (fun z => endpoints ((B.reorder p).edges r) (C.slack r) (shortPoint z)) (1-q) := by
  obtain ⟨p,C,test⟩ := short_test hd hc bad e
  refine ⟨p,C,fun q => ?_⟩
  rw [test]
  refine and_congr_right fun hq => exists_congr fun μ => forall_congr' fun r => ?_
  exact allocation_iff C r short_mem (sub_nonneg.mpr hq)

/-! ## The full-width example with repeated windows removed -/

/-- One representative of the identical complete rows suffices.
The d anchors and the remaining row have the prescribed common length. -/
theorem one_full_row (hd : 3 ≤ d) (pos : 0 < h) :
    ∃ A : Table (Fin d ⊕ Unit) d, A.Local ∧ ¬ A.Fit ∧ Common A h ∧
      (∀ i, A.E (.inl i) = boundary {i}) ∧ A.E (.inr ()) = univ ∧
      A.optimum = guarantee d d := by
  let t := h / ((d:ℝ)-2)
  have dp : 0 < (d:ℝ)-2 := by linarith only [show (3:ℝ) ≤ d by exact_mod_cast hd]
  have ht : 0 < t := div_pos pos dp
  have lo : ((d:ℝ)-2)*t = h := mul_div_cancel₀ _ dp.ne'
  have hi : h < ((d:ℝ)-1)*t := by linarith only [lo,ht]
  have sz : Shape d d d := ⟨hd,by omega,.inr ⟨rfl,rfl⟩⟩
  let E := exampleTable d d h t pos.le
  let pick : Fin d ⊕ Unit → Rows d := Sum.elim Sum.inl (fun _ => .inr 0)
  let copy : Rows d → Fin d ⊕ Unit := Sum.elim Sum.inl (fun _ => .inr ())
  let A : Table (Fin d ⊕ Unit) d := ⟨fun r => E.E (pick r),fun r => E.l (pick r),
    fun r => E.u (pick r),fun r => E.ok (pick r)⟩
  have full (c : Fin d) : E.E (.inr c) = univ :=
    eq_univ_of_card _ (by rw [Fintype.card_fin]; exact window_size sz c)
  have same (r) : E.E r = A.E (copy r) := by
    rcases r with i|c
    · rfl
    · exact (full c).trans (full 0).symm
  have inside (r i z y) : E.inside r i z y ↔ A.inside (copy r) i z y := by
    rcases r with i|c <;> rfl
  have hc : A.Local := by
    have localE : E.Local := example_local hd ht (.inl lo.le)
    intro k
    obtain ⟨z,y,fit⟩ := localE k
    exact ⟨fun r => z (pick r),y,fun r => fit (pick r)⟩
  have bad : ¬ A.Fit := by
    rintro ⟨z,y,fit⟩
    have fail : ¬ E.Fit := example_infeasible hd ht
    exact fail ⟨fun r => z (copy r),y,fun r i mem =>
      (inside _ _ _ _).mpr (fit (copy r) i ((same r) ▸ mem))⟩
  have len : Common E h := common_example
  have e : Common A h := fun r => len (pick r)
  have incur {L : ℝ} (adm : A.Admits L) : E.Admits L := by
    obtain ⟨X,inst,μ,z,y,ok⟩ := adm
    refine ⟨X,inst,μ,fun x r => z x (copy r),y,fun r i => le_trans ?_ (ok (copy r) i)⟩
    apply Laws.mono
    intro x miss
    exact ⟨(same r) ▸ miss.1,fun covered => miss.2 ((inside r i _ _).mpr covered)⟩
  have opt : IsLeast {L | A.Admits L} (loss d d d) :=
    ⟨admits sz hc (full_width A) e.within,fun _ adm => price_bound sz ht hi (incur adm)⟩
  exact ⟨A,hc,bad,e,fun _ => rfl,full 0,A.unrestricted.1.trans
    ((Table.optimum_Q sz.loss_pos.le opt).trans sz.formula.symm)⟩

/-! ## Specialisations and axiom audit -/

theorem small_values :
    guarantee 3 2 = 5/6 ∧ guarantee 3 3 = 7/9 ∧
    guarantee 4 2 = 7/8 ∧ guarantee 4 3 = 6/7 ∧ guarantee 4 4 = 5/6 := by
  norm_num [guarantee]

#print axioms lower_bound
#print axioms example_optimum
#print axioms sharp_table
#print axioms sharp_minima
#print axioms point_optimum
#print axioms point_table
#print axioms point_minimum
#print axioms short_count
#print axioms short_test
#print axioms endpoint_count
#print axioms short_lp
#print axioms one_full_row
#print axioms small_values

end BlueSkies.CoverageScales.EqualLengths

open Lean in
run_cmd do
  let env ← getEnv
  let permitted := #[`propext, `Quot.sound, `Classical.choice]
  let mut checked := 0
  let mut proofs := 0
  for (name,c) in env.constants.map₂ do
    if c.isUnsafe then throwError "Unexpected unsafe declaration {name}"
    for ax in (← collectAxioms name) do
      unless permitted.contains ax do throwError "Unexpected axiom {ax} in {name}"
    if c.isTheorem && !name.isInternal && !isPrivateName name then
      proofs := proofs + 1
    checked := checked + 1
  unless proofs > 0 do throwError "No proofs found in supplement"
  IO.println s!"Checked {checked} local declarations including {proofs} named theorems."
  IO.println "All axiom dependencies are within the project's allowlist."
