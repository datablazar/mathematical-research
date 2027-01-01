module
public import BlueSkies.Slacks

/-! Every observation pattern, including repeated two-cell rows and
singletons. A distinct two-cell type frees one complete row. -/
@[expose] public section
noncomputable section
namespace BlueSkies.Patterns
open Intervals Slacks Geometry Labels Laws Words Duality
open scoped Classical

variable {R : Type} {E : Mask R} {B : Bands R} {a : Vec} {m : ℕ} {L : ℝ}
abbrev Whole (E : Mask R) := { r // Full E r }
abbrev Extra (E : Mask R) := { i // ¬Kind E i }
abbrev Interior (E : Mask R) (B : Bands R) (a : Vec) := { r // Core E B a r }

theorem kind_count (E : Mask R) :
    Fintype.card {i // Kind E i} + Fintype.card (Extra E) = 3 := by
  rw [← Fintype.card_sum,Fintype.card_congr (Equiv.sumCompl (Kind E))]
  exact Fintype.card_fin 3

theorem inject (n : Normal E B a) :
    Nonempty ((Interior E B a ⊕ Extra E) ↪ Whole E) := by
  choose r p e using anchor n
  have hf (i : Extra E) : Full E (r i.val) := by
    by_contra h
    exact i.property ⟨_,p _,h⟩
  let f (u : Interior E B a) : Whole E := ⟨u.val,u.property.1⟩
  let g (i : Extra E) : Whole E := ⟨r i.val,hf i⟩
  have dis (x : Interior E B a) (i : Extra E) : f x ≠ g i := by
    intro h
    have he : x.val = r i.val := congrArg Subtype.val h
    have hp := x.property.2 i.val
    rw [he,e] at hp
    exact lt_irrefl _ hp
  refine ⟨⟨Sum.elim f g,?_⟩⟩
  rintro (x|i) (y|j) h
  · exact congrArg Sum.inl (Subtype.ext (congrArg (fun z : Whole E => z.val) (show f x = f y from h)))
  · exact (dis x j h).elim
  · exact (dis y i h.symm).elim
  · have eq : r i.val = r j.val := congrArg Subtype.val (show g i = g j from h)
    apply congrArg Sum.inr
    apply Subtype.ext
    by_contra hn
    have hu := sep n (r i.val) i.val j.val hn
    rw [e,eq,e] at hu
    norm_num at hu

variable [Fintype R]
def effective (E : Mask R) := Fintype.card (Whole E) + Fintype.card {i // Kind E i}

theorem count (n : Normal E B a) :
    Fintype.card (Interior E B a) + 3 ≤ effective E := by
  obtain ⟨e⟩ := inject n
  have h := Fintype.card_le_of_injective e e.injective
  rw [Fintype.card_sum] at h
  unfold effective
  have hk := kind_count E
  omega

theorem trivial_pattern (he : effective E < 3) (h : PairwiseOK E B) (hl : 0 ≤ L) :
    Covered E B L := by
  rcases normalize h hl with done | ⟨a,n⟩ | ⟨a,n⟩
  · exact done
  · have := count n; omega
  · have := count n; omega

theorem pad_rows (n : Normal E B a) (he : effective E ≤ m+3) :
    ∃ s : Table m, Valid s ∧ ∀ r, Core E B a r → ∃ j, s j = slack E B a r := by
  have h : Fintype.card (Interior E B a) ≤ Fintype.card (Fin m) := by
    rw [Fintype.card_fin]
    have := count n; omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  let s := Function.extend e (fun r => slack E B a r.val) (fun _ _ => (1:ℝ))
  have eq (r) : s (e r) = slack E B a r.val := e.injective.extend_apply _ _ _
  have all (j : Fin m) : (∀ i, 0 < s j i) ∧ (∀ i k, i ≠ k → 1 ≤ s j i + s j k) := by
    by_cases x : ∃ r, e r = j
    · obtain ⟨r,rfl⟩ := x
      rw [eq]
      exact ⟨r.property.2,sep n r.val⟩
    · unfold s
      rw [Function.extend_apply' _ _ _ x]
      norm_num
  exact ⟨s,⟨fun j => (all j).1,fun j => (all j).2⟩,
    fun r hr => ⟨_,eq ⟨r,hr⟩⟩⟩

omit [Fintype R] in
theorem row_fee {s : Table m} {r : R} {j : Fin m} (e : s j = slack E B a r)
    (x : Angle) : fee s x (.inr j) = bit (∃ k, clash E B a r k x) := by
  have h : (∃ k, clash E B a r k x) ↔ ¬fits s j x.val := by
    simp [fits,e,clash]
  rw [h]
  by_cases hx : fits s j x.val <;> simp [hx,fee,bit]

omit [Fintype R] in
theorem axis_fee (s : Table m) (i : Col) (x : Angle) :
    fee s x (.inl i) = bit (0 < x.val i) := by
  by_cases hx : 0 < x.val i <;> simp [hx,fee,bit]

theorem cover (n : Normal E B a) (he : effective E ≤ m+3)
    (h : ∀ c : Word m, Feasible (cost c) capacity L) : Covered E B L := by
  obtain ⟨s,hs,e⟩ := pad_rows n he
  obtain ⟨I,fi,p,hp,f,hf⟩ := lower hs h
  let μ : Law I := ⟨p,hp⟩
  apply sufficient (μ:=μ) (f:=f) n
  constructor
  · intro i
    have ht := hf (.inl i)
    simp only [axis_fee,capacity,Sum.elim_inl] at ht
    rw [mul_comm] at ht
    exact ht
  · intro r hr
    obtain ⟨j,he⟩ := e r hr
    have ht := hf (.inr j)
    simp only [row_fee he,capacity,Sum.elim_inr] at ht
    exact ht.trans_eq (mul_comm _ _)

theorem uniform (he : effective E ≤ m+3) (hp : PairwiseOK E B) (hl : 0 ≤ L)
    (h : ∀ c : Word m, Feasible (cost c) capacity L) : Covered E B L := by
  rcases normalize hp hl with done | ⟨a,n⟩ | ⟨a,n⟩
  · exact done
  · exact cover n he h
  · exact unflip (cover n he h)

end BlueSkies.Patterns
