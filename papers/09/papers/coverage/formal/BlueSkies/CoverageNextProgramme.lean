module
public import BlueSkies.CoverageNextWitness

/-! One linear programme for all cell-wise miss targets of a fixed word.
The mass of a move may be charged fractionally to endpoints in each row. -/
@[expose] public section
noncomputable section
namespace BlueSkies.CoverageScales.Pattern
open Finset Duality Laws
open scoped Classical

variable {R : Type} [Fintype R] {d : ℕ} [NeZero d] {W : Word R d}
  {E : Mask R d} {L : R → Fin d → ℝ}

abbrev Move (W : Word R d) := {z : Play R d // W.legal z}

/-- A probability distribution over moves. The allocation variables are
unconditional masses, bounded above by the probability of their own move. -/
def LP (W : Word R d) (E : Mask R d) (L : R → Fin d → ℝ) :=
  ∃ (p : Law (Move W)) (a : Move W → R → Fin d → ℝ),
    (∀ z r i, 0 ≤ a z r i ∧ a z r i ≤ p.p z) ∧
    (∀ z r i, Both E r i → W.charges z.val r i → p.p z ≤ a z r i + a z r (i+1)) ∧
    ∀ r i, (∑ z, a z r i) ≤ L r i

/-- A mixture of retained submasks, without a prescribed cardinality. -/
def Mixture (E : Mask R d) (P : Mask R d → Prop) (L : R → Fin d → ℝ) :=
  ∃ (X : Type) (_ : Fintype X) (μ : Law X) (A : X → Mask R d),
    (∀ x, A x ≤ E) ∧ (∀ x, P (A x)) ∧
    ∀ r i, prob μ (fun x => i ∈ E r ∧ i ∉ A x r) ≤ L r i

variable {X Z : Type} [Fintype X] [Fintype Z]

omit [NeZero d] in
theorem collapse [DecidableEq Z] (z : X → Z) (w : X → ℝ) :
    (∑ k, ∑ x, if z x = k then w x else 0) = ∑ x, w x := by
  rw [sum_comm]
  simp

theorem aggregate (hm : Mixture E W.safe L) : LP W E L := by
  obtain ⟨I,inst,μ,A,hA,hc,h⟩ := hm
  have chooseMove (x : I) :
      ∃ z : Move W, ∀ r i, W.charges z.val r i → ¬ Both (A x) r i := by
    obtain ⟨z,hz,he⟩ := hc x
    exact ⟨⟨z,hz⟩,he⟩
  choose z hz using chooseMove
  let p (k : Move W) := ∑ x, if z x=k then μ.p x else 0
  have ps : p ∈ simplex (Move W) :=
    ⟨fun k => sum_nonneg fun x _ => by split <;> first | exact μ.ok.1 x | exact le_rfl,
      (collapse z μ.p).trans μ.ok.2⟩
  let m (x : I) (r : R) (i : Fin d) := bit (i ∈ E r ∧ i ∉ A x r)
  let a (k : Move W) (r : R) (i : Fin d) :=
    ∑ x, if z x=k then μ.p x * m x r i else 0
  refine ⟨⟨p,ps⟩,a,?_,?_,?_⟩
  · intro k r i
    change 0 ≤ a k r i ∧ a k r i ≤ p k
    constructor
    · apply sum_nonneg
      intro x _
      split
      · exact mul_nonneg (μ.ok.1 x) (nn _)
      · exact le_rfl
    · apply sum_le_sum
      intro x _
      split
      · exact mul_le_of_le_one_right (μ.ok.1 x) (unit_bound _)
      · exact le_rfl
  · intro k r i active hit
    change p k ≤ _
    unfold a
    rw [←sum_add_distrib]
    apply sum_le_sum
    intro x _
    split
    case isFalse => simp
    case isTrue eq =>
      subst k
      have le : 1 ≤ m x r i + m x r (i+1) := by
        unfold m
        by_cases e : i ∈ A x r
        · have ne : i+1 ∉ A x r := fun f => hz x r i hit ⟨e,f⟩
          rw [yes (show i+1 ∈ E r ∧ i+1 ∉ A x r from ⟨active.2,ne⟩)]
          exact le_add_of_nonneg_left (nn _)
        rw [yes (show i ∈ E r ∧ i ∉ A x r from ⟨active.1,e⟩)]
        exact le_add_of_nonneg_right (nn _)
      rw [← mul_add]
      exact le_mul_of_one_le_right (μ.ok.1 x) le
  · intro r i
    exact (collapse z (fun x => μ.p x * m x r i)).le.trans (h r i)

omit [Fintype R] in
theorem allocate_pair (hd : 3 ≤ d) (P : Fin d → Prop)
    (single : ∀ i k, P i → P k → i = k)
    (p : ℝ) (a : Fin d → ℝ) (A : Finset (Fin d))
    (ok : ∀ i, 0 ≤ a i ∧ a i ≤ p)
    (capacity : ∀ i, i ∈ A → i+1 ∈ A → P i → p ≤ a i + a (i+1)) :
    ∃ t : ℝ, ∃ kept : Bool → Finset (Fin d),
     (0 ≤ t ∧ t ≤ 1) ∧ (∀ b, kept b ⊆ A) ∧
     (∀ b i, P i → ¬ (i ∈ kept b ∧ i+1 ∈ kept b)) ∧
     ∀ i, p * (t * bit (i ∉ kept true ∧ i ∈ A) +
                (1-t) * bit (i ∉ kept false ∧ i ∈ A)) ≤ a i := by
  by_cases e : ∃ i, i ∈ A ∧ i+1 ∈ A ∧ P i
  case neg =>
    refine ⟨0,fun _ => A,⟨le_rfl,zero_le_one⟩,fun _ => Subset.rfl,
      fun _ i pi both => e ⟨i,both.1,both.2,pi⟩,fun i => ?_⟩
    simpa [bit] using (ok i).1
  obtain ⟨i,hi,hj,pi⟩ := e
  let kept (b : Bool) := A.erase (if b then i else i+1)
  have ne := succ_ne hd i
  obtain ⟨nn,hp,tail,head⟩ := fractions (ok i).1 (ok i).2
  refine ⟨a i / p,kept,⟨nn,hp⟩,fun _ => erase_subset _ _,?_,?_⟩
  · intro b k hk
    rw [single k i hk pi]
    cases b <;> simp [kept]
  intro k
  by_cases eq : k=i
  · subst k
    simpa [kept,hi,Ne.symm ne,bit] using tail.le
  by_cases he : k=i+1
  · subst k
    have le : p * (1 - a i / p) ≤ a (i+1) := by linarith [capacity i hi hj pi]
    simpa [kept,hj,ne,bit] using le
  simpa [kept,eq,he,bit] using (ok k).1


/-- A coin assigned to every row of every move can be tossed in advance. -/
theorem sample (hd : 3 ≤ d) (hp : LP W E L) : Mixture E W.safe L := by
  obtain ⟨p,a,ok,sat,budget⟩ := hp
  choose t keep ht sub accept bound using
    fun (z : Move W) (r : R) => allocate_pair hd (W.charges z.val r)
      (fun _ _ h g => W.single h g) (p.p z) (a z r) (E r) (ok z r)
      (fun i hi hj => sat z r i ⟨hi,hj⟩)
  let c : Coins (Move W × R) := ⟨fun k => t k.1 k.2,fun k => ht k.1 k.2⟩
  let ν := toss c
  let A (x : Move W × (Move W × R → Bool)) (r : R) := keep x.1 r (x.2 (x.1,r))
  refine ⟨_,inferInstance,extend p ν,A,fun x r => sub x.1 r _,
    fun x => ⟨x.1.val,x.1.property,fun r i => accept x.1 r _ i⟩,?_⟩
  intro r i
  unfold prob
  rw [Fintype.sum_prod_type]
  apply le_trans _ (budget r i)
  apply sum_le_sum
  intro z _
  let g (b : Bool) := bit (i ∉ keep z r b ∧ i ∈ E r)
  have split (f : Move W × R → Bool) :
      bit (i ∈ E r ∧ i ∉ A (z,f) r) =
        bit (f (z,r) = true) * g true + bit (f (z,r) = false) * g false := by
    cases eq : f (z,r) <;> simp [bit,A,eq,g,and_comm]
  simp only [extend,split,mul_assoc,←mul_sum]
  rw [show (∑ f, ν.p f * (bit (f (z,r) = true) * g true +
        bit (f (z,r) = false) * g false)) =
      prob ν (fun f => f (z,r) = true) * g true +
      prob ν (fun f => f (z,r) = false) * g false by
      simp only [prob,sum_mul,mul_add,sum_add_distrib,mul_assoc]]
  unfold ν
  rw [toss_marginal,toss_marginal]
  exact bound z r i

theorem programme (hd : 3 ≤ d) : LP W E L ↔ Mixture E W.safe L :=
  ⟨sample hd,aggregate⟩

end BlueSkies.CoverageScales.Pattern
