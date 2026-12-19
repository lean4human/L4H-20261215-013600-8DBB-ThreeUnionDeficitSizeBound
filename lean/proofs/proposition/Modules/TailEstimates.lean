import CrossPair

open Finset

variable {n : ℕ}

private theorem tuple_common_const (K : Finset (Fin n)) :
    commonIntersection (fun _ : Fin 3 => K)=K := by
  ext x
  simp [commonIntersection]

private theorem tuple_common_two (K L : Finset (Fin n)) :
    commonIntersection ![K,K,L]=K∩L := by
  classical
  ext x
  simp only [commonIntersection,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_inter]
  constructor
  · intro h; exact ⟨h 0,h 2⟩
  · rintro ⟨hK,hL⟩ i; fin_cases i <;> assumption

theorem tail_pair_small_prefix_cross (G : Family n) (hN : nontrivialFamily G)
    (hG : tripleIntersecting G 3) (P K L : Finset (Fin n))
    (small : (K∩L).card ≤ 3) : crossPair (tailFamily G P K) (tailFamily G P L) := by
  intro T hT U hU
  obtain ⟨A,hA,ah,atEq⟩ := (tailFamily_mem G P K T).1 hT
  obtain ⟨B,hB,bh,bt⟩ := (tailFamily_mem G P L U).1 hU
  have hp := nontrivial_threewise_pair G hN hG hA hB
  by_contra h
  have eq : A∩B=K∩L := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxa,hxb⟩ := Finset.mem_inter.mp hx
      by_cases hP : x ∈ P
      · rw [← ah,← bh]
        exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hxa,hP⟩,Finset.mem_inter.mpr ⟨hxb,hP⟩⟩
      · have xT : x ∈ T  := atEq ▸ Finset.mem_sdiff.mpr ⟨hxa,hP⟩
        have xU : x ∈ U := bt ▸ Finset.mem_sdiff.mpr ⟨hxb,hP⟩
        exact (h ⟨x,Finset.mem_inter.mpr ⟨xT,xU⟩⟩).elim
    · intro hx
      rw [← ah,← bh] at hx
      obtain ⟨hxa,hxb⟩ := Finset.mem_inter.mp hx
      exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hxa).1,(Finset.mem_inter.mp hxb).1⟩
  rw [eq] at hp
  omega

theorem tail_pair_small_prefix_sum (G : Family n) (hN : nontrivialFamily G)
    (hG : tripleIntersecting G 3) (P K L : Finset (Fin n))
    (small : (K∩L).card ≤ 3) : (tailFamily G P K).card+(tailFamily G P L).card ≤ 2^(Pᶜ : Finset (Fin n)).card :=
  crossPair_sum_bound Pᶜ _ _
    (fun _ h=>tailFamily_subset_compl G P K h)
    (fun _ h=>tailFamily_subset_compl G P L h)
    (tail_pair_small_prefix_cross G hN hG P K L small)

theorem tail_small_two_triple_seven (G : Family n) (hShift : shiftedFamily G)
    (hG : tripleIntersecting G 3) (P K : Finset (Fin n)) (hP : P.card=5)
    (hOrd : orderedPrefix P) (hK : K.card ≤ 2) : tripleIntersecting (tailFamily G P K) 7 := by
  intro T hT
  have bound := tailFamily_cross_bound G 3 hShift hG P (by omega) hOrd (fun _=>K) T hT
    (by rw [tuple_common_const]; omega)
  rw [hP] at bound
  dsimp at bound
  omega

theorem tailFamily_shift_prefix_subset (G : Family n) (hShift : shiftedFamily G)
    (P K : Finset (Fin n)) {i j : Fin n} (hi : i ∈ P) (hj : j ∈ P) (hij : i<j)
    (ni : i ∉ K) (mj : j ∈ K) : tailFamily G P K ⊆ tailFamily G P (shiftedSet i j K) := by
  intro T hT
  obtain ⟨A,hA,prefixEq,tailEq⟩ := (tailFamily_mem G P K T).1 hT
  have haI : i ∉ A := by
    intro h; exact ni (prefixEq ▸ Finset.mem_inter.mpr ⟨h,hi⟩)
  have haJ : j ∈ A := (Finset.mem_inter.mp (prefixEq.symm ▸ mj)).1
  have shifted : shiftedSet i j A ∈ G := hShift i j hij A hA haI haJ
  apply (tailFamily_mem G P (shiftedSet i j K) T).2
  refine ⟨shiftedSet i j A,shifted,?_,?_⟩
  · rw [← prefixEq]
    ext x
    simp only [shiftedSet,Finset.mem_sdiff,Finset.mem_union,Finset.mem_singleton,Finset.mem_inter]
    constructor
    · intro h
      rcases h.1.1 with hA|heq
      · exact ⟨Or.inl ⟨hA,h.2⟩,h.1.2⟩
      · exact ⟨Or.inr heq,h.1.2⟩
    · rintro ⟨⟨hA,hP⟩|heq,hnj⟩
      · exact ⟨⟨Or.inl hA,hnj⟩,hP⟩
      · exact ⟨⟨Or.inr heq,hnj⟩,heq.symm ▸ hi⟩
  · rw [← tailEq]
    ext x
    simp only [shiftedSet,Finset.mem_sdiff,Finset.mem_union,Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hA|heq,_⟩,hnP⟩
      · exact ⟨hA,hnP⟩
      · exact (hnP (heq.symm ▸ hi)).elim
    · rintro ⟨hA,hnP⟩
      exact ⟨⟨Or.inl hA,fun eq=>hnP (eq.symm▸hj)⟩,hnP⟩

theorem tail_three_noninitial_triple_four (G : Family n) (hShift : shiftedFamily G)
    (hG : tripleIntersecting G 3) (P K : Finset (Fin n)) (hP : P.card=5)
    (hOrd : orderedPrefix P) (hK : K.card=3) {i j : Fin n} (hi : i ∈ P) (hj : j ∈ P)
    (hij : i<j) (ni : i ∉ K) (mj : j ∈ K) : tripleIntersecting (tailFamily G P K) 4 := by
  classical
  intro T hT
  let L := shiftedSet i j K
  have sub := tailFamily_shift_prefix_subset G hShift P K hi hj hij ni mj
  have small : (K∩L).card<3 := by
    have hsub : K∩L ⊆ K.erase j := by
      intro x hx
      obtain ⟨hK,hL⟩ := Finset.mem_inter.mp hx
      apply Finset.mem_erase.mpr
      exact ⟨(Finset.mem_sdiff.mp hL).2 ∘ Finset.mem_singleton.mpr,hK⟩
    have h := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem mj,hK] at h
    omega
  have cardL : L.card=K.card := by
    have eq : L=UV.compress ({i}:Finset (Fin n)) ({j}:Finset (Fin n)) K := by
      rw [UV.compress_of_disjoint_of_le (Finset.disjoint_singleton_left.mpr ni) (Finset.singleton_subset_iff.mpr mj)]
      rfl
    rw [eq,UV.card_compress (by simp)]
  have bound := tailFamily_cross_bound G 3 hShift hG P (by omega) hOrd ![K,K,L] T
    (by intro k; fin_cases k; exact hT 0; exact hT 1; exact sub (hT 2))
    (by rwa [tuple_common_two])
  rw [hP] at bound
  change 3+2*5 ≤ K.card+K.card+L.card+(commonIntersection T).card at bound
  omega
