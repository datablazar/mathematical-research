module
public import BlueSkies.CoverageNextTriples

/-! An odd set of arrows linked by a partial permutation and switching
colour along each link. Removing the first two arrows reduces their
successor value by a factor four. This is sharp on a single path. -/
@[expose] public section
noncomputable section
namespace BlueSkies.CoverageScales.Triples
open Finset Duality Laws
open scoped Classical

def oddLoss (r : ℕ) : ℝ := (1+1/2^r)/18

theorem oddLoss_pos (r : ℕ) : 0 < oddLoss r := by unfold oddLoss; positivity

theorem oddLoss_le {r : ℕ} (hr : 1 ≤ r) : oddLoss r ≤ 1/12 := by
  have h : (2:ℝ)^1 ≤ 2^r := pow_le_pow_right₀ (by norm_num) hr
  unfold oddLoss
  linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2^1) h]

theorem oddLoss_succ (r : ℕ) : oddLoss (r+2) = 1/24 + oddLoss r / 4 := by
  unfold oddLoss
  rw [pow_add]
  ring

namespace Alternating
variable {V : Type} {s : Finset V} {f : V → ℝ} {edge : V → V → Prop} {colour : V → Prop}

structure System (s : Finset V) (f : V → ℝ) (edge : V → V → Prop) (colour : V → Prop) : Prop where
  next : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, edge i j → edge i k → j = k
  flip : ∀ i ∈ s, ∀ j ∈ s, edge i j → (colour j ↔ ¬ colour i)
  step : ∀ i ∈ s, ∀ j ∈ s, edge i j → f j = -(f i)/2

theorem System.restrict (h : System s f edge colour) {t : Finset V} (sub : t ⊆ s) :
    System t f edge colour :=
  ⟨fun i a j b k c => h.next i (sub a) j (sub b) k (sub c),
    fun i a j b => h.flip i (sub a) j (sub b),fun i a j b => h.step i (sub a) j (sub b)⟩

theorem System.periodic (h : System s f edge colour)
    (all : ∀ i ∈ s, ∃ j ∈ s, edge j i) :
    Even s.card ∧ ∑ i ∈ s, f i = 0 := by
  choose pred good using (show ∀ i, ∃ j, i ∈ s → j ∈ s ∧ edge j i from fun i => by
    by_cases hi : i ∈ s
    · obtain ⟨j,hj,e⟩ := all i hi
      exact ⟨j,fun _ => ⟨hj,e⟩⟩
    exact ⟨i,fun h => (hi h).elim⟩)
  have inj : Set.InjOn pred s := by
    intro i hi j hj eq
    obtain ⟨a,b⟩ := good i hi
    obtain ⟨_,c⟩ := good j hj
    rw [←eq] at c
    exact h.next _ a i hi j hj b c
  have perm : s.image pred = s := by
    refine eq_of_subset_of_card_le ?_ (card_image_iff.mpr inj).symm.le
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact (good j hj).1
  have same (g : V → ℝ) : ∑ i ∈ s, g (pred i) = ∑ i ∈ s, g i :=
    (sum_image inj).symm.trans (by rw [perm])
  have alt (i) (hi : i ∈ s) : f i = -(f (pred i))/2 :=
    h.step _ (good i hi).1 i hi (good i hi).2
  have line := sum_congr rfl alt
  rw [←sum_div,sum_neg_distrib,same] at line
  refine ⟨?_,by linarith⟩
  let g (i) : ℝ := if colour i then 1 else 0
  have turn (i) (hi : i ∈ s) : g i + g (pred i) = 1 := by
    by_cases e : colour (pred i) <;> simp [g,h.flip _ (good i hi).1 i hi (good i hi).2,e]
  have sum := sum_congr rfl turn
  rw [sum_add_distrib,same,sum_const,nsmul_eq_mul,mul_one] at sum
  unfold g at sum
  rw [sum_boole] at sum
  exact ⟨#{i ∈ s | colour i},by exact_mod_cast sum.symm⟩

theorem System.bound (h : System s f edge colour) {A : ℝ} (ha : 0 ≤ A)
    (start : ∀ i ∈ s, (¬ ∃ j ∈ s, edge j i) → A ≤ f i) :
    0 ≤ ∑ i ∈ s, f i ∧ (¬ Even s.card → 12*A*oddLoss s.card ≤ ∑ i ∈ s, f i) := by
  induction s using Finset.strongInductionOn generalizing A with
  | _ s ih =>
    by_cases all : ∀ i ∈ s, ∃ j ∈ s, edge j i
    · obtain ⟨even,zero⟩ := h.periodic all
      exact ⟨zero.ge,fun hn => (hn even).elim⟩
    push Not at all
    obtain ⟨i,hi,src⟩ := all
    have ai := start i hi (by simpa using src)
    let t := s.erase i
    have lt : t ⊂ s := erase_ssubset hi
    have eq : ∑ j ∈ t, f j + f i = ∑ j ∈ s, f j := sum_erase_add s f hi
    by_cases outgoing : ∃ j ∈ s, edge i j
    case neg =>
      have step (k) (hk : k ∈ t) (none : ¬ ∃ j ∈ t, edge j k) : A ≤ f k := by
        apply start _ (lt.1 hk)
        rintro ⟨j,hj,e⟩
        by_cases ji : j=i
        · exact outgoing ⟨k,lt.1 hk,ji ▸ e⟩
        exact none ⟨j,mem_erase.mpr ⟨ji,hj⟩,e⟩
      have lower := (ih t lt (h.restrict lt.1) ha step).1
      have loss := mul_le_mul_of_nonneg_left (oddLoss_le (card_pos.mpr ⟨i,hi⟩)) ha
      exact ⟨by linarith,fun _ => by linarith⟩
    obtain ⟨j,hj,ij⟩ := outgoing
    have ji : j ≠ i := by rintro rfl; exact src _ hi ij
    have hjt : j ∈ t := mem_erase.mpr ⟨ji,hj⟩
    let u := t.erase j
    have lt' : u ⊂ t := erase_ssubset hjt
    have sub : u ⊂ s := lt'.trans lt
    have pair := h.step _ hi _ hj ij
    have eq' : ∑ k ∈ u, f k + f j = ∑ k ∈ t, f k := sum_erase_add t f hjt
    have step (k) (hk : k ∈ u) (none : ¬ ∃ l ∈ u, edge l k) : A/4 ≤ f k := by
      by_cases e : ∃ l ∈ s, edge l k
      case neg => linarith [start _ (sub.1 hk) e]
      obtain ⟨l,hl,lk⟩ := e
      by_cases li : l=i
      · subst l
        exact ((mem_erase.mp hk).1 (h.next _ hi _ (sub.1 hk) _ hj lk ij)).elim
      by_cases lj : l=j
      · subst l
        linarith only [h.step _ hj _ (sub.1 hk) lk,pair,ai]
      exact (none ⟨l,mem_erase.mpr ⟨lj,mem_erase.mpr ⟨li,hl⟩⟩,lk⟩).elim
    obtain ⟨nn,lower⟩ := ih u sub (h.restrict sub.1) (by positivity : 0 ≤ A/4) step
    refine ⟨by linarith,fun odd => ?_⟩
    have size : s.card = u.card + 2 := by
      have a : t.card = s.card-1 := card_erase_of_mem hi
      have b : u.card = t.card-1 := card_erase_of_mem hjt
      have := card_pos.mpr ⟨j,hjt⟩
      omega
    specialize lower (by rw [Nat.even_iff] at odd ⊢; omega)
    rw [size,oddLoss_succ]
    linarith

end Alternating

end BlueSkies.CoverageScales.Triples
