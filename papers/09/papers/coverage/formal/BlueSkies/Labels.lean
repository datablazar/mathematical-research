module

public import BlueSkies.Growth
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases

/-! Lifting the sorted growth calculation back to labelled counters.
Repeated entries (ties) are allowed at every step. -/

@[expose] public section
namespace BlueSkies.Labels
open Growth

abbrev Col := Fin 3
abbrev Vec := Col → ℝ

def Distinct (a b c : Col) := a ≠ b ∧ a ≠ c ∧ b ≠ c

theorem exhaust {a b c : Col} (h : Distinct a b c) (i : Col) :
    i = a ∨ i = b ∨ i = c := by unfold Distinct at h; unfold Col at *; omega

def Rep (v : Vec) (t : Triple) : Prop :=
  ∃ a b c, Distinct a b c ∧ v a = t.x ∧ v b = t.y ∧ v c = t.z

theorem rep_total {v : Vec} {t : Triple} (h : Rep v t) : ∑ i, v i = total t := by
  obtain ⟨a,b,c,ha,hx,hy,hz⟩ := h
  unfold total
  rw [← hx,← hy,← hz, Fin.sum_univ_three]
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [Distinct] at ha ⊢ <;> ring

theorem rep_le {v : Vec} {t : Triple} (h : Rep v t) {x : ℝ}
    (h1 : t.x ≤ x) (h2 : t.y ≤ x) (h3 : t.z ≤ x) : ∀ i, v i ≤ x := by
  obtain ⟨a,b,c,ha,hx,hy,hz⟩ := h
  intro i
  rcases exhaust ha i with rfl | rfl | rfl <;> grind

theorem rep_eq {v : Vec} {x : ℝ} (h : Rep v ⟨x,x,x⟩) : v = fun _ => x := by
  obtain ⟨a,b,c,ha,hx,hy,hz⟩ := h
  funext i
  rcases exhaust ha i with rfl | rfl | rfl <;> exact ‹_›

theorem insert {a b c : Col} (h : Distinct a b c) (v : Vec) (hbc : v b ≤ v c) :
    Rep v (ins (v a) (v b) (v c)) := by
  unfold Distinct at h
  by_cases h1 : v a ≤ v b
  · exact ⟨a,b,c,h,min_eq_left h1 |>.symm,
      by simp [ins,max_eq_right h1,min_eq_left hbc],
      by simp [ins,max_eq_right (h1.trans hbc)]⟩
  have h2 : v b ≤ v a := le_of_not_ge h1
  by_cases h3 : v a ≤ v c
  · refine ⟨b,a,c,by unfold Distinct; grind,?_⟩
    simp [ins,min_eq_right h2,max_eq_left h2,min_eq_left h3,max_eq_right h3]
  · have h4 : v c ≤ v a := le_of_not_ge h3
    refine ⟨b,c,a,by unfold Distinct; grind,?_⟩
    simp [ins,min_eq_right h2,max_eq_left h2,min_eq_right h4,max_eq_left h4]

theorem sorted (v : Vec) (hn : ∀ i, 0 ≤ v i) :
    ∃ t, Rep v t ∧ Ordered t := by
  suffices ∀ a b c, Distinct a b c → v b ≤ v c → ∃ t, Rep v t ∧ Ordered t by
    rcases le_total (v 1) (v 2) with h|h
    · exact this 0 1 2 (by unfold Distinct; decide) h
    · exact this 0 2 1 (by unfold Distinct; decide) h
  intro a b c h hbc
  refine ⟨_,insert h v hbc,?_⟩
  have ha := hn a
  have hb := hn b
  simp only [Ordered,ins,min_def,max_def]
  grind

def Tick (v u : Vec) (i : Col) (w : ℝ) : Prop :=
  0 ≤ w ∧ (∀ k, k ≠ i → w ≤ v k) ∧ ∀ k, u k = v k + if i = k then w else 0

theorem resort {a b c : Col} {v u : Vec} {w : ℝ}
    (h : Distinct a b c) (hl : v b ≤ v c) (f : Tick v u a w) :
    Rep u (ins (v a+w) (v b) (v c)) := by
  have ua : u a = v a+w := by simp [f.2.2]
  have ub : u b = v b := by simp [f.2.2,h.1]
  have uc : u c = v c := by simp [f.2.2,h.2.1]
  rw [←ua,←ub,←uc]
  exact insert h u (by rwa [ub,uc])

theorem one_sorted {v u : Vec} {t : Triple} (r : Rep v t) (o : Ordered t)
    {i : Col} {w : ℝ} (d : Tick v u i w) :
    ∃ q, Rep u q ∧ Step t q := by
  obtain ⟨a,b,c,h,x,y,z⟩ := r
  rcases exhaust h i with rfl|rfl|rfl
  · refine ⟨_,resort h (by rw [y,z]; exact o.2.2) d,o,w,d.1,Or.inl ⟨?_,?_⟩⟩
    · exact (d.2.1 b h.1.symm).trans_eq y
    · rw [x,y,z]
  · have h' : Distinct i a c := by unfold Distinct at *; grind
    refine ⟨_,resort h' (by rw [x,z]; exact o.2.1.trans o.2.2) d,o,w,d.1,
         Or.inr (Or.inl ⟨?_,?_⟩)⟩
    · exact (d.2.1 a h.1).trans_eq x
    · rw [x,y,z]
  · have h' : Distinct i a b := by unfold Distinct at *; grind
    refine ⟨_,resort h' (by rw [x,y]; exact o.2.1) d,o,w,d.1,
         Or.inr (Or.inr ⟨?_,?_⟩)⟩
    · exact (d.2.1 a h.2.1).trans_eq x
    · rw [x,y,z]

theorem use_counter {a b c : Col} {v : Vec} {w : ℝ} (h : Distinct a b c)
    (hl : v b ≤ v c) (hw : 0 ≤ w) (hm : w ≤ v b) :
    ∃ u i w', Rep u (ins (v a+w) (v b) (v c)) ∧ Tick v u i w' := by
  let u : Vec := fun k => v k + if a = k then w else 0
  have t : Tick v u a w := by
    refine ⟨hw,fun k hk => ?_,fun _ => rfl⟩
    rcases exhaust h k with e|e|e
    · exact (hk e).elim
    · rwa [e]
    · exact e.symm ▸ hm.trans hl
  exact ⟨_,_,_,resort h hl t,t⟩

theorem one_labelled {v : Vec} {t q : Triple} (r : Rep v t) (s : Step t q) :
    ∃ u i w, Rep u q ∧ Tick v u i w := by
  obtain ⟨a,b,c,h,x,y,z⟩ := r
  obtain ⟨⟨_,hxy,hyz⟩, w, hw, ⟨hu,rfl⟩|⟨hu,rfl⟩|⟨hu,rfl⟩⟩ := s
  · rw [←x,←y,←z]
    exact use_counter h (by rwa [y,z]) hw (by rwa [y])
  · rw [←x,←y,←z]
    exact use_counter (a:=b) (b:=a) (c:=c) (by unfold Distinct at *; grind)
      (by rw [x,z]; exact hxy.trans hyz) hw (by rwa [x])
  · rw [←x,←y,←z]
    exact use_counter (a:=c) (b:=a) (c:=b) (by unfold Distinct at *; grind)
      (by rwa [x,y]) hw (by rwa [x])

theorem sort_path {n : ℕ} (p : ℕ → Vec) (hp : ∀ i, 0 ≤ p 0 i)
    (h : ∀ j < n, ∃ i w, Tick (p j) (p (j+1)) i w) :
    ∃ t q, Rep (p 0) t ∧ Ordered t ∧ Run t n q ∧ Rep (p n) q := by
  induction n with
  | zero =>
    obtain ⟨t,r,o⟩ := sorted _ hp
    exact ⟨t,t,r,o,rfl,r⟩
  | succ n ih =>
    obtain ⟨t,r,rt,ot,path,rr⟩ := ih (fun j hj => h j (by omega))
    obtain ⟨i,w,d⟩ := h n (by omega)
    obtain ⟨q,rq,s⟩ := one_sorted rr (ordered_last path ot) d
    exact ⟨_,_,rt,ot,⟨r,path,s⟩,rq⟩

theorem label_path {n : ℕ} {t q : Triple} {v : Vec} (r : Rep v t)
    (h : Run t n q) :
    ∃ p : ℕ → Vec, p 0 = v ∧ Rep (p n) q ∧
      ∀ j < n, ∃ i w, Tick (p j) (p (j+1)) i w := by
  induction n generalizing q with
  | zero =>
    have e : q = t := h
    exact ⟨fun _ => v,rfl,by rwa [e],by simp⟩
  | succ n ih =>
    obtain ⟨u,pr,st⟩ := h
    obtain ⟨p,hp,rp,path⟩ := ih pr
    obtain ⟨z,i,w,rz,d⟩ := one_labelled rp st
    refine ⟨fun k => if k = n+1 then z else p k,by simp [hp],by simpa,?_⟩
    intro j hj
    by_cases e : j = n
    · subst j
      simpa using (show ∃ i w, Tick (p n) z i w from ⟨i,w,d⟩)
    · simp only [ite_eq_right (show j ≠ n+1 by omega), ite_eq_right (show j+1 ≠ n+1 by omega)]
      exact path j (by omega)
end BlueSkies.Labels
