module
public import BlueSkies.Laws

/-! Deterministic interval tables with an arbitrary observation mask.
Column indices are cyclic, starting at zero. -/

@[expose] public section
noncomputable section
namespace BlueSkies.Intervals
open Geometry Labels Laws
open scoped Classical

variable {R : Type}

abbrev Mask (R : Type) := R → Col → Prop
def Pair (E : Mask R) (r : R) (i : Col) := E r i ∧ E r (i+1)
def Full (E : Mask R) (r : R) := ∀ i, E r i
def Kind (E : Mask R) (i : Col) := ∃ r, Pair E r i ∧ ¬ Full E r

theorem roll (i : Col) : i+1+2 = i := by fin_cases i <;> rfl
theorem roll' (i : Col) : i+2+1 = i := by fin_cases i <;> rfl
theorem step (i : Col) : i+1+1 = i+2 := by fin_cases i <;> rfl
theorem circle (i k : Col) : k = i ∨ k = i+1 ∨ k = i+2 := by
  exact exhaust (a:=i) (b:=i+1) (c:=i+2)
    (by fin_cases i <;> unfold Distinct <;> decide) k

theorem full_of_two {E : Mask R} {r : R} {i k : Col}
    (hi : Pair E r i) (hk : Pair E r k) (hn : i ≠ k) : Full E r := by
  intro j
  rcases circle i j with h|h|h
  · rw [h]; exact hi.1
  · rw [h]; exact hi.2
  · rw [h]
    rcases circle i k with e|e|e
    · exact (hn e.symm).elim
    · rw [e] at hk
      rw [← step]; exact hk.2
    · rw [←e]; exact hk.1

structure Bands (R : Type) where
  l : R → Vec
  u : R → Vec
  ok : ∀ r i, l r i ≤ u r i

def Inside (B : Bands R) (r : R) (i : Col) (x : ℝ) (y : Vec) :=
  B.l r i ≤ x - y i ∧ x - y i ≤ B.u r i

def lo (B : Bands R) (r : R) (i : Col) := B.l r i - B.u r (i+1)
def hi (B : Bands R) (r : R) (i : Col) := B.u r i - B.l r (i+1)
def diff (y : Vec) : Vec := fun i => y (i+1) - y i

theorem sum_diff (y : Vec) : (∑ i, diff y i) = 0 := by
  rw [Fin.sum_univ_three]
  change (y 1-y 0)+(y 2-y 1)+(y 0-y 2) = 0
  ring

theorem integrate {d : Vec} (h : (∑ i, d i) = 0) : ∃ y, diff y = d := by
  refine ⟨![0,d 0,d 0+d 1],?_⟩
  rw [Fin.sum_univ_three] at h
  funext i
  fin_cases i
  · exact sub_zero _
  · exact add_sub_cancel_left _ _
  · change (0:ℝ) - (d 0 + d 1) = d 2; linarith

theorem bounds {B : Bands R} {r : R} {i : Col} {x : ℝ} {y : Vec}
    (hx : Inside B r i x y) (hu : Inside B r (i+1) x y) :
    lo B r i ≤ diff y i ∧ diff y i ≤ hi B r i := by
  unfold Inside at *
  unfold lo hi diff
  constructor <;> linarith

theorem intersect (B : Bands R) (r : R) (keep : Col → Prop) (y : Vec)
    (h : ∀ i, keep i → keep (i+1) → lo B r i ≤ diff y i ∧ diff y i ≤ hi B r i) :
    ∃ x : ℝ, ∀ i, keep i → Inside B r i x y := by
  let S := Finset.univ.filter keep
  by_cases hs : S.Nonempty
  case neg =>
    exact ⟨0,fun i hi => (hs ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩).elim⟩
  obtain ⟨k,hk,hmax⟩ := Finset.exists_max_image S (fun i => B.l r i + y i) hs
  have hk' := (Finset.mem_filter.mp hk).2
  refine ⟨B.l r k + y k,fun i hi => ⟨?_,?_⟩⟩
  · exact le_sub_iff_add_le.mpr (hmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩))
  · rcases circle k i with e | e | e
    · rw [e]; linarith [B.ok r k]
    · subst i
      have he := (h k hk' hi).1
      unfold lo diff at he
      linarith
    · have ee : i+1 = k := by rw [e,roll']
      have he := (h i hi (by rwa [ee])).2
      unfold Intervals.hi diff at he
      rw [ee] at he
      linarith

def PairwiseOK (E : Mask R) (B : Bands R) : Prop :=
  ∀ i : Col, ∃ (x : R → ℝ) (y : Vec), ∀ r k, E r k → (k=i ∨ k=i+1) → Inside B r k (x r) y

def Tests (E : Mask R) (B : Bands R) (d : Vec) : Prop :=
  ∀ r i, Pair E r i → lo B r i ≤ d i ∧ d i ≤ hi B r i

theorem same_pair (i k : Col) (h : k = i ∨ k = i+1) (h' : k+1 = i ∨ k+1 = i+1) :
    k = i := by fin_cases i <;> fin_cases k <;> simp_all

theorem tests_iff (E : Mask R) (B : Bands R) :
    PairwiseOK E B ↔ ∃ d, Tests E B d := by
  constructor
  · intro h
    choose x y hz using h
    exact ⟨fun i => diff (y i) i,fun r i p =>
      bounds (hz i r i p.1 (Or.inl rfl)) (hz i r _ p.2 (Or.inr rfl))⟩
  · rintro ⟨d,ht⟩ i
    let y : Vec := fun k => if i=k then 0 else d i
    have e : diff y i = d i := by
      have hn : i ≠ i+1 := by fin_cases i <;> decide
      simp [diff,y,hn]
    have f : ∀ r, ∃ x, ∀ k, E r k ∧ (k=i ∨ k=i+1) → Inside B r k x y := by
      intro r
      apply intersect
      rintro k ⟨hk,ho⟩ ⟨hv,hp⟩
      have hki := same_pair i k ho hp
      subst k; rw [e]; exact ht r i ⟨hk,hv⟩
    choose x hx using f
    exact ⟨x,y,fun r k ho hp => hx r k ⟨ho,hp⟩⟩

def Covered (E : Mask R) (B : Bands R) (L : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (μ : Law I) (x : I → R → ℝ) (y : I → Vec),
    ∀ r i, E r i → prob μ (fun j => ¬Inside B r i (x j r) (y j)) ≤ L

theorem fit {E : Mask R} {B : Bands R} {d : Vec} {L : ℝ}
    (ht : Tests E B d) (he : (∑ i, d i) = 0) (hl : 0 ≤ L) :
    Covered E B L := by
  obtain ⟨y,rfl⟩ := integrate he
  choose x hx using fun r => intersect B r (E r) y (fun i a b => ht r i ⟨a,b⟩)
  let μ : Law Unit := ⟨fun _ => 1,by constructor <;> simp⟩
  refine ⟨Unit,inferInstance,μ,fun _ => x,fun _ => y,fun r i h => ?_⟩
  simpa [prob,bit,hx r i h] using hl

def flip (B : Bands R) : Bands R :=
  ⟨fun r i => -B.u r i,fun r i => -B.l r i,fun r i => neg_le_neg (B.ok r i)⟩

theorem unflip {E : Mask R} {B : Bands R} {L : ℝ} (h : Covered E (flip B) L) :
    Covered E B L := by
  obtain ⟨I,fi,μ,x,y,h⟩ := h
  refine ⟨I,fi,μ,fun j r => -x j r,fun j i => -y j i,fun r i ho => ?_⟩
  apply le_trans _ (h r i ho)
  apply Laws.mono
  intro j hn hf
  apply hn
  simp only [Inside,flip] at *
  constructor <;> linarith

structure Normal (E : Mask R) (B : Bands R) (a : Vec) : Prop where
  test : Tests E B a
  pos : 0 < ∑ i, a i
  achieves : ∀ i, ∃ r, Pair E r i ∧ lo B r i = a i

theorem missing {E : Mask R} {B : Bands R} {L : ℝ} (hl : 0 ≤ L) {d : Vec}
    (ht : Tests E B d) (i : Col) (h : ¬∃ r, Pair E r i) : Covered E B L := by
  let g := fun j => d j - if i = j then (∑ l, d l) else 0
  refine fit (d:=g) ?_ ?_ hl
  · intro r k hk
    have he : i ≠ k := by intro e; exact h ⟨r,e.symm ▸ hk⟩
    simpa [g,he] using ht r k hk
  · simp [g,Finset.sum_sub_distrib]

theorem close {a b : Vec} (h : ∀ i, a i ≤ b i)
    (ha : (∑ i, a i) ≤ 0) (hb : 0 ≤ ∑ i, b i) :
    ∃ d : Vec, (∑ i, d i) = 0 ∧ ∀ i, a i ≤ d i ∧ d i ≤ b i := by
  rw [Fin.sum_univ_three] at ha hb
  obtain ⟨x,y,z,hl,hu,il,iu,jl,ju,e⟩ :=
    (Triangle.close (h 0) (h 1) (h 2)).mp ⟨ha,hb⟩
  refine ⟨![x,y,z],?_,?_⟩
  · rw [Fin.sum_univ_three];exact e
  · intro i; fin_cases i
    · exact ⟨hl,hu⟩
    · exact ⟨il,iu⟩
    · exact ⟨jl,ju⟩

theorem normalize [Fintype R] {E : Mask R} {B : Bands R} {L : ℝ}
    (hp : PairwiseOK E B) (hl : 0 ≤ L) :
    Covered E B L ∨ (∃ a, Normal E B a) ∨ (∃ a, Normal E (flip B) a) := by
  obtain ⟨d,hd⟩ := (tests_iff E B).mp hp
  by_cases all : ∀ i, ∃ r, Pair E r i
  case neg =>
    obtain ⟨i,h⟩ := not_forall.mp all
    exact Or.inl (missing hl hd i h)
  let S i := Finset.univ.filter (fun r => Pair E r i)
  have ne (i) : (S i).Nonempty := by
    obtain ⟨r,h⟩ := all i
    exact ⟨r,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  choose f hf fl using fun i => Finset.exists_max_image _ (fun r => lo B r i) (ne i)
  choose g hg gu using fun i => Finset.exists_min_image _ (fun r => hi B r i) (ne i)
  let a i := lo B (f i) i
  let b i := hi B (g i) i
  have ab (i) : a i ≤ b i :=
    (hd _ _ (Finset.mem_filter.mp (hf i)).2).1.trans (hd _ _ (Finset.mem_filter.mp (hg i)).2).2
  have hh (r i) (h : Pair E r i) : lo B r i ≤ a i ∧ b i ≤ hi B r i :=
    ⟨fl i r (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩),
     gu i r (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)⟩
  by_cases ha : 0 < ∑ i, a i
  · refine Or.inr (Or.inl ⟨a,?_,ha,fun i => ⟨_,(Finset.mem_filter.mp (hf i)).2,rfl⟩⟩)
    exact fun r i h => ⟨(hh r i h).1,(ab i).trans (hh r i h).2⟩
  by_cases hb : 0 ≤ ∑ i, b i
  · obtain ⟨z,he,hz⟩ := close ab (le_of_not_gt ha) hb
    refine Or.inl (fit (d:=z) ?_ he hl)
    exact fun r i h => ⟨(hh r i h).1.trans (hz i).1,(hz i).2.trans (hh r i h).2⟩
  · refine Or.inr (Or.inr ⟨fun i => -b i,?_,?_,?_⟩)
    · intro r i h
      have lo' := (hh r i h).1.trans (ab i)
      have hi' := (hh r i h).2
      simp only [lo,hi,flip] at *
      constructor <;> linarith
    · rw [Finset.sum_neg_distrib]; linarith
    · intro i
      refine ⟨_,(Finset.mem_filter.mp (hg i)).2,?_⟩
      simp only [lo,b,hi,flip]
      ring

end BlueSkies.Intervals
