import TailEstimates

open Finset

variable {n : ℕ}

private theorem common_omit_three (P : Finset (Fin n)) (a b c : Fin n) :
    commonIntersection ![P.erase a,P.erase b,P.erase c] = P\{a,b,c} := by
  classical
  ext x
  simp only [commonIntersection,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_sdiff,
    Finset.mem_insert,Finset.mem_singleton]
  constructor
  · intro h
    have h0 := Finset.mem_erase.mp (show x ∈ P.erase a from h 0)
    have h1 := Finset.mem_erase.mp (show x ∈ P.erase b from h 1)
    have h2 := Finset.mem_erase.mp (show x ∈ P.erase c from h 2)
    exact ⟨h0.2,by tauto⟩
  · rintro ⟨hp,hn⟩ j
    fin_cases j
    · change x ∈ P.erase a; exact Finset.mem_erase.mpr ⟨by tauto,hp⟩
    · change x ∈ P.erase b; exact Finset.mem_erase.mpr ⟨by tauto,hp⟩
    · change x ∈ P.erase c; exact Finset.mem_erase.mpr ⟨by tauto,hp⟩

theorem omit_prefix_cross (G : Family n) (hShift : shiftedFamily G)
    (hG : tripleIntersecting G 3) (P : Finset (Fin n)) (hP : P.card=5) (hOrd : orderedPrefix P)
    {a b c : Fin n} (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (T : Fin 3 → Finset (Fin n))
    (hT : ∀ k, T k ∈ tailFamily G P (![P.erase a,P.erase b,P.erase c] k)) :
    1 ≤ (commonIntersection T).card := by
  classical
  have sub : ({a,b,c} : Finset (Fin n)) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> assumption
  have three : ({a,b,c} : Finset (Fin n)).card=3 := by simp [hab,hac,hbc]
  have small : (commonIntersection ![P.erase a,P.erase b,P.erase c]).card<3 := by
    rw [common_omit_three,Finset.card_sdiff_of_subset sub,hP,three]
    decide
  have h := tailFamily_cross_bound G 3 hShift hG P (by omega) hOrd
    ![P.erase a,P.erase b,P.erase c] T hT small
  change 3+2*P.card ≤ (P.erase a).card+(P.erase b).card+(P.erase c).card+(commonIntersection T).card at h
  rw [Finset.card_erase_of_mem ha,Finset.card_erase_of_mem hb,Finset.card_erase_of_mem hc,hP] at h
  omega

theorem omit_prefix_nested (G : Family n) (hShift : shiftedFamily G)
    (P : Finset (Fin n)) {a b : Fin n} (ha : a ∈ P) (hb : b ∈ P) (hab : a<b) :
    tailFamily G P (P.erase a) ⊆ tailFamily G P (P.erase b) := by
  classical
  have eq : shiftedSet a b (P.erase a)=P.erase b := by
    ext x
    simp only [shiftedSet,Finset.mem_sdiff,Finset.mem_union,Finset.mem_singleton,Finset.mem_erase]
    constructor
    · rintro ⟨hp|rfl,hn⟩
      · exact ⟨hn,hp.2⟩
      · exact ⟨hn,ha⟩
    · rintro ⟨hn,hp⟩
      by_cases h : x=a
      · exact ⟨Or.inr h,hn⟩
      · exact ⟨Or.inl ⟨h,hp⟩,hn⟩
  have sub := tailFamily_shift_prefix_subset G hShift P (P.erase a) ha hb hab
    (Finset.notMem_erase _ _) (Finset.mem_erase.mpr ⟨ne_of_gt hab,hb⟩)
  rwa [eq] at sub

theorem omit_prefix_inner_triple (G : Family n) (hShift : shiftedFamily G)
    (hG : tripleIntersecting G 3) (P : Finset (Fin n)) (hP : P.card=5) (hOrd : orderedPrefix P)
    {a b c : Fin n} (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) (hab : a<b) (hbc : b<c) :
    tripleIntersecting (tailFamily G P (P.erase a)) 1 := by
  intro T hT
  have ab := omit_prefix_nested G hShift P ha hb hab
  have bc := omit_prefix_nested G hShift P hb hc hbc
  apply omit_prefix_cross G hShift hG P hP hOrd ha hb hc (ne_of_lt hab) (ne_of_lt (hab.trans hbc)) (ne_of_lt hbc) T
  intro k
  fin_cases k
  · exact hT 0
  · exact ab (hT 1)
  · exact bc (ab (hT 2))
