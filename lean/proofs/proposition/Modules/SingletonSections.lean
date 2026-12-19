import SingletonSplit

open Finset

variable {n : ℕ}

theorem tail_singleton_within (S : Finset (Fin n)) (G : Family n) (hG : familyWithin S G)
    (x : Fin n) (K : Finset (Fin n)) : familyWithin (S.erase x) (tailFamily G {x} K) := by
  intro A hA y hy
  obtain ⟨B,hB,_,eq⟩ := (tailFamily_mem G {x} K A).1 hA
  rw [← eq] at hy
  exact Finset.mem_erase.mpr ⟨by simpa using (Finset.mem_sdiff.mp hy).2,hG B hB (Finset.mem_sdiff.mp hy).1⟩

theorem singleton_split_card (G : Family n) (x : Fin n) :
    G.card = (tailFamily G {x} ∅).card + (tailFamily G {x} {x}).card := by
  classical
  have h := tailFamily_sum G {x}
  have eq : ({x}:Finset (Fin n)).powerset = {∅,{x}} := by
    ext K
    simp only [Finset.mem_powerset,Finset.mem_insert,Finset.mem_singleton]
    exact Finset.subset_singleton_iff
  rw [eq] at h
  simpa [Finset.sum_insert] using h

theorem include_singleton_mem (G : Family n) (x : Fin n) {A : Finset (Fin n)} :
    A ∈ tailFamily G {x} {x} ↔ insert x A ∈ G ∧ x ∉ A := by
  constructor
  · intro h
    obtain ⟨B,hB,hp,eq⟩ := (tailFamily_mem G {x} {x} A).1 h
    have hx : x ∈ B := by
      have hmem : x ∈ B ∩ {x} := hp.symm ▸ Finset.mem_singleton_self x
      exact (Finset.mem_inter.mp hmem).1
    have hnot : x ∉ A := eq ▸ (by simp : x ∉ B \ {x})
    have restore : insert x A = B := by
      rw [← eq]
      ext y
      simp only [Finset.mem_insert,Finset.mem_sdiff,Finset.mem_singleton]
      constructor
      · rintro (rfl | ⟨hy,_⟩) <;> assumption
      · intro hy
        by_cases e : y=x
        · exact Or.inl e
        · exact Or.inr ⟨hy,e⟩
    exact ⟨restore.symm ▸ hB,hnot⟩
  · rintro ⟨hA,hx⟩
    apply (tailFamily_mem G {x} {x} A).2
    refine ⟨insert x A,hA,?_,?_⟩
    · ext y
      simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
      constructor
      · exact And.right
      · intro h; exact ⟨Or.inl h,h⟩
    · ext y
      simp only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton]
      constructor
      · rintro ⟨e|hy,hn⟩
        · exact (hn e).elim
        · exact hy
      · intro hy; exact ⟨Or.inr hy,fun e => hx (e ▸ hy)⟩

theorem singleton_include_triple (G : Family n) (t : ℕ) (hG : tripleIntersecting G (t+1))
    (x : Fin n) : tripleIntersecting (tailFamily G {x} {x}) t := by
  intro T hT
  have hs i := (include_singleton_mem G x).1 (hT i)
  let U : Fin 3 → Finset (Fin n) := fun i => insert x (T i)
  have h := hG U (fun i => (hs i).1)
  have eq : commonIntersection U = insert x (commonIntersection T) := by
    ext y
    simp only [U,commonIntersection,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert]
    by_cases e : y=x <;> simp [e]
  have hn : x ∉ commonIntersection T := by
    intro hmem
    exact (hs 0).2 ((Finset.mem_filter.mp hmem).2 0)
  rw [eq,Finset.card_insert_of_notMem hn] at h
  omega

theorem singleton_include_nontrivial (S : Finset (Fin n)) (G : Family n) (x : Fin n) (hx : x∈S)
    (hCo : ∀ y∈S, S.erase y∈G) : ∀ y∈S.erase x, ∃ B∈tailFamily G {x} {x}, y∉B := by
  intro y hy
  obtain ⟨hne,hyS⟩ := Finset.mem_erase.mp hy
  let A := (S.erase y).erase x
  have hRest : insert x A = S.erase y := Finset.insert_erase (Finset.mem_erase.mpr ⟨hne.symm,hx⟩)
  refine ⟨A,(include_singleton_mem G x).2 ⟨hRest.symm ▸ hCo y hyS,Finset.notMem_erase _ _⟩,?_⟩
  exact fun h => Finset.notMem_erase y S (Finset.mem_erase.mp h).2

theorem singleton_include_pair (S : Finset (Fin n)) (G : Family n) (t : ℕ)
    (hG : tripleIntersecting G t) (x : Fin n) (hOmit : S.erase x∈G)
    (ht : 1≤t) : crossPair (tailFamily G {x} {x}) (tailFamily G {x} {x}) := by
  intro A ha B hb
  have hA := (include_singleton_mem G x).1 ha
  have hB := (include_singleton_mem G x).1 hb
  have bound := hG ![insert x A,insert x B,S.erase x] (by intro i; fin_cases i; exact hA.1; exact hB.1; exact hOmit)
  have sub : commonIntersection ![insert x A,insert x B,S.erase x] ⊆ A∩B := by
    intro y hy
    have hh := (Finset.mem_filter.mp hy).2
    have notx : y ≠ x := (Finset.mem_erase.mp (show y∈S.erase x from hh 2)).1
    have ha' : y ∈ insert x A := hh 0
    have hb' : y ∈ insert x B := hh 1
    exact Finset.mem_inter.mpr ⟨(Finset.mem_insert.mp ha').resolve_left notx,(Finset.mem_insert.mp hb').resolve_left notx⟩
  exact Finset.card_pos.mp (lt_of_lt_of_le (Nat.zero_lt_of_lt ht) (bound.trans (Finset.card_le_card sub)))
