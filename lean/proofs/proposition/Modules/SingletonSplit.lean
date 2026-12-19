import OmitPrefix

open Finset

variable {n : ℕ}

/-- Closure under shifts at points of the current ground set. -/
def relativeShifted (S : Finset (Fin n)) (G : Family n) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i < j → ∀ A ∈ G, i ∉ A → j ∈ A → shiftedSet i j A ∈ G

private theorem common_three_eq (A B C : Finset (Fin n)) :
    commonIntersection ![A,B,C] = (A ∩ B) ∩ C := by
  ext x
  simp only [commonIntersection,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_inter]
  constructor
  · intro h; exact ⟨⟨h 0,h 1⟩,h 2⟩
  · rintro ⟨⟨ha,hb⟩,hc⟩ i; fin_cases i <;> assumption

private theorem triple_bound (G : Family n) (t : ℕ) (hG : tripleIntersecting G t)
    {A B C : Finset (Fin n)} (ha : A ∈ G) (hb : B ∈ G) (hc : C ∈ G) :
    t ≤ ((A ∩ B) ∩ C).card := by
  have h := hG ![A,B,C] (by intro i; fin_cases i <;> assumption)
  rwa [common_three_eq] at h

theorem omit_singleton_mem (G : Family n) (x : Fin n) {A : Finset (Fin n)} :
    A ∈ tailFamily G {x} ∅ ↔ A ∈ G ∧ x ∉ A := by
  constructor
  · intro h
    obtain ⟨B,hB,hp,ht⟩ := (tailFamily_mem G {x} ∅ A).mp h
    have hx : x ∉ B := by
      intro hx
      have hmem : x ∈ B ∩ {x} := Finset.mem_inter.mpr ⟨hx,by simp⟩
      rw [hp] at hmem
      simp at hmem
    have eq : B \ {x} = B := by
      ext y
      simp only [Finset.mem_sdiff,Finset.mem_singleton]
      exact ⟨And.left,fun hy => ⟨hy,fun h => hx (h ▸ hy)⟩⟩
    rw [eq] at ht
    exact ⟨ht ▸ hB,ht ▸ hx⟩
  · rintro ⟨hA,hx⟩
    apply (tailFamily_mem G {x} ∅ A).mpr
    refine ⟨A,hA,?_,?_⟩
    · ext y; simp only [Finset.mem_inter,Finset.mem_singleton,Finset.notMem_empty,iff_false]
      rintro ⟨hy,rfl⟩; exact hx hy
    · ext y
      simp only [Finset.mem_sdiff,Finset.mem_singleton]
      exact ⟨And.left,fun hy => ⟨hy,fun h => hx (h ▸ hy)⟩⟩

theorem singleton_omit_triple (S : Finset (Fin n)) (G : Family n) (t : ℕ)
    (ht : 1 ≤ t) (hG : tripleIntersecting G t) (hWithin : familyWithin S G)
    (hShift : relativeShifted S G) {x : Fin n} (hx : x ∈ S)
    (hMin : ∀ y ∈ S, y ≠ x → x < y) :
    tripleIntersecting (tailFamily G {x} ∅) (t+2) := by
  intro T hT
  have hs i := (omit_singleton_mem G x).1 (hT i)
  let A := T 0
  let B := T 1
  let C := T 2
  let I := (A ∩ B) ∩ C
  have orig : t ≤ I.card := triple_bound G t hG (hs 0).1 (hs 1).1 (hs 2).1
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < I.card by omega)
  have hyA := (Finset.mem_inter.mp (Finset.mem_inter.mp hy).1).1
  have hyB := (Finset.mem_inter.mp (Finset.mem_inter.mp hy).1).2
  have hyS := hWithin A (hs 0).1 hyA
  have hyx : y ≠ x := fun e => (hs 0).2 (e ▸ hyA)
  let A' := shiftedSet x y A
  have hA' : A' ∈ G := hShift x hx y hyS (hMin y hyS hyx) A (hs 0).1 (hs 0).2 hyA
  have one : (A' ∩ B) ∩ C = I.erase y := by
    ext z
    simp only [A',I,shiftedSet,Finset.mem_inter,Finset.mem_sdiff,Finset.mem_union,
      Finset.mem_singleton,Finset.mem_erase]
    constructor
    · rintro ⟨⟨⟨hz|rfl,hn⟩,hb⟩,hc⟩
      · exact ⟨hn,⟨⟨hz,hb⟩,hc⟩⟩
      · exact ((hs 1).2 hb).elim
    · rintro ⟨hn,⟨⟨ha,hb⟩,hc⟩⟩; exact ⟨⟨⟨Or.inl ha,hn⟩,hb⟩,hc⟩
  have first := triple_bound G t hG hA' (hs 1).1 (hs 2).1
  rw [one,Finset.card_erase_of_mem hy] at first
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0 < (I.erase y).card by
    rw [Finset.card_erase_of_mem hy]; omega)
  have hzB := (Finset.mem_inter.mp (Finset.mem_inter.mp (Finset.mem_erase.mp hz).2).1).2
  have hzS := hWithin B (hs 1).1 hzB
  have hzx : z ≠ x := fun e => (hs 1).2 (e ▸ hzB)
  let B' := shiftedSet x z B
  have hB' : B' ∈ G := hShift x hx z hzS (hMin z hzS hzx) B (hs 1).1 (hs 1).2 hzB
  have two : (A' ∩ B') ∩ C = (I.erase y).erase z := by
    ext w
    simp only [B',A',I,shiftedSet,Finset.mem_inter,Finset.mem_sdiff,Finset.mem_union,
      Finset.mem_singleton,Finset.mem_erase]
    constructor
    · rintro ⟨⟨⟨ha|e,hny⟩,⟨hb|f,hnz⟩⟩,hc⟩
      · exact ⟨hnz,hny,⟨⟨ha,hb⟩,hc⟩⟩
      · exact ((hs 2).2 (f ▸ hc)).elim
      · exact ((hs 2).2 (e ▸ hc)).elim
      · exact ((hs 2).2 (e ▸ hc)).elim
    · rintro ⟨hnz,hny,⟨⟨ha,hb⟩,hc⟩⟩
      exact ⟨⟨⟨Or.inl ha,hny⟩,⟨Or.inl hb,hnz⟩⟩,hc⟩
  have second := triple_bound G t hG hA' hB' (hs 2).1
  rw [two,Finset.card_erase_of_mem hz,Finset.card_erase_of_mem hy] at second
  have eq : commonIntersection T = I := by
    ext u
    simp only [commonIntersection,I,A,B,C,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_inter]
    constructor
    · intro h; exact ⟨⟨h 0,h 1⟩,h 2⟩
    · rintro ⟨⟨ha,hb⟩,hc⟩ i; fin_cases i <;> assumption
  rw [eq]
  omega
