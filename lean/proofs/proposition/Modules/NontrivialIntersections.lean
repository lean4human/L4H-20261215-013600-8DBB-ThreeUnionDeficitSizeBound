import ComplementReduction

open Finset

variable {n : ℕ}

private theorem common_three (A B C : Finset (Fin n)) :
    commonIntersection ![A,B,C] = (A ∩ B) ∩ C := by
  classical
  ext x
  simp only [commonIntersection,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_inter]
  constructor
  · intro h
    exact ⟨⟨h 0,h 1⟩,h 2⟩
  · rintro ⟨⟨ha,hb⟩,hc⟩ i
    fin_cases i <;> assumption

private theorem triple_card (G : Family n) (hG : tripleIntersecting G 3)
    (A B C : Finset (Fin n)) (hA : A∈G) (hB : B∈G) (hC : C∈G) :
    3 ≤ ((A∩B)∩C).card := by
  have h := hG ![A,B,C] (by intro i; fin_cases i <;> assumption)
  rwa [common_three] at h

theorem nontrivial_threewise_pair (G : Family n) (hN : nontrivialFamily G)
    (hG : tripleIntersecting G 3) {A B : Finset (Fin n)} (hA : A∈G) (hB : B∈G) :
    4 ≤ (A∩B).card := by
  classical
  have h3 : 3≤(A∩B).card := by
    simpa [Finset.inter_comm B A] using triple_card G hG A A B hA hA hB
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0<(A∩B).card by omega)
  obtain ⟨C,hC,hnx⟩ := hN x
  have sub : (A∩B)∩C ⊆ (A∩B).erase x := by
    intro y hy
    obtain ⟨hy,hyC⟩ := Finset.mem_inter.mp hy
    exact Finset.mem_erase.mpr ⟨fun eq => hnx (eq ▸ hyC),hy⟩
  have hle := Finset.card_le_card sub
  rw [Finset.card_erase_of_mem hx] at hle
  have h3' := triple_card G hG A B C hA hB hC
  omega

theorem nontrivial_threewise_member (G : Family n) (hN : nontrivialFamily G)
    (hG : tripleIntersecting G 3) {A : Finset (Fin n)} (hA : A∈G) :
    5 ≤ A.card := by
  classical
  have h4 : 4≤A.card := by simpa using nontrivial_threewise_pair G hN hG hA hA
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0<A.card by omega)
  obtain ⟨B,hB,hnx⟩ := hN x
  have sub : A∩B ⊆ A.erase x := by
    intro y hy
    obtain ⟨hy,hyB⟩ := Finset.mem_inter.mp hy
    exact Finset.mem_erase.mpr ⟨fun eq => hnx (eq ▸ hyB),hy⟩
  have hle := Finset.card_le_card sub
  rw [Finset.card_erase_of_mem hx] at hle
  have hp := nontrivial_threewise_pair G hN hG hA hB
  omega
