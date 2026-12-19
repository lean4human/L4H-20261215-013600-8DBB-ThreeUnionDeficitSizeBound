import CrossThreeSum

open Finset

variable {n : ℕ}

theorem cross_omit_omit_gain (S : Finset (Fin n)) (A B C : Family n) (t : ℕ) (ht : 1≤t)
    (hB : familyWithin S B) (sB : relativeShifted S B) (h : crossTriple A B C t)
    (x : Fin n) (hx : x∈S) (hMin : ∀ y∈S, y≠x → x<y) (p : Bool) :
    crossTriple (bitSection A x p) (bitSection B x false) (bitSection C x false) (t+1) := by
  intro a ha b hb c hc
  obtain ⟨ha',hna⟩ := (bitSection_mem A x p a).1 ha
  obtain ⟨hb',hnb⟩ := (bitSection_mem B x false b).1 hb
  obtain ⟨hc',hnc⟩ := (bitSection_mem C x false c).1 hc
  have orig := (cross_mixed_sections A B C t h x p false false (Or.inr (Or.inl rfl))) a ha b hb c hc
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0<((a∩b)∩c).card by omega)
  have hyb := (Finset.mem_inter.mp (Finset.mem_inter.mp hy).1).2
  have hyS := hB b hb' hyb
  have hnyx : y≠x := fun e=>hnb (e ▸ hyb)
  have shifted := sB x hx y hyS (hMin y hyS hnyx) b hb' hnb hyb
  have after := h _ ha' _ shifted _ hc'
  change t ≤ ((liftBit x p a∩shiftedSet x y b)∩c).card at after
  have sub : (liftBit x p a∩shiftedSet x y b)∩c ⊆ ((a∩b)∩c).erase y := by
    intro z hz
    simp only [Finset.mem_inter,shiftedSet,Finset.mem_sdiff,
      Finset.mem_union,Finset.mem_singleton,Finset.mem_erase] at hz ⊢
    have hnx : z≠x := fun e=>hnc (e ▸ hz.2)
    have hA : z∈a := by have ha := hz.1.1; cases p <;> simpa [liftBit,hnx] using ha
    exact ⟨hz.1.2.2,⟨⟨hA,hz.1.2.1.resolve_right hnx⟩,hz.2⟩⟩
  have bd := after.trans (Finset.card_le_card sub)
  rw [Finset.card_erase_of_mem hy] at bd
  omega

theorem cross_all_omit_gain (S : Finset (Fin n)) (A B C : Family n) (t : ℕ) (ht : 1≤t)
    (hA : familyWithin S A) (hB : familyWithin S B) (sA : relativeShifted S A) (sB : relativeShifted S B)
    (h : crossTriple A B C t) (x : Fin n) (hx : x∈S) (hMin : ∀ y∈S, y≠x → x<y) :
    crossTriple (bitSection A x false) (bitSection B x false) (bitSection C x false) (t+2) := by
  intro a ha b hb c hc
  obtain ⟨ha',hna⟩ := (bitSection_mem A x false a).1 ha
  obtain ⟨hb',hnb⟩ := (bitSection_mem B x false b).1 hb
  obtain ⟨hc',hnc⟩ := (bitSection_mem C x false c).1 hc
  let I := (a∩b)∩c
  have orig : t+1≤I.card := cross_omit_omit_gain S A B C t ht hB sB h x hx hMin false a ha b hb c hc
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0<I.card by omega)
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0<(I.erase y).card by rw [Finset.card_erase_of_mem hy]; omega)
  have hya := (Finset.mem_inter.mp (Finset.mem_inter.mp hy).1).1
  have hzb := (Finset.mem_inter.mp (Finset.mem_inter.mp (Finset.mem_erase.mp hz).2).1).2
  have hyS := hA a ha' hya
  have hzS := hB b hb' hzb
  have ma := sA x hx y hyS (hMin y hyS (fun e=>hna (e ▸ hya))) a ha' hna hya
  have mb := sB x hx z hzS (hMin z hzS (fun e=>hnb (e ▸ hzb))) b hb' hnb hzb
  have after := h _ ma _ mb _ hc'
  have sub : (shiftedSet x y a∩shiftedSet x z b)∩c ⊆ (I.erase y).erase z := by
    intro w hw
    simp only [I,Finset.mem_inter,shiftedSet,Finset.mem_sdiff,Finset.mem_union,Finset.mem_singleton,Finset.mem_erase] at hw ⊢
    have hnx : w≠x := fun e=>hnc (e ▸ hw.2)
    exact ⟨hw.1.2.2,hw.1.1.2,⟨⟨hw.1.1.1.resolve_right hnx,hw.1.2.1.resolve_right hnx⟩,hw.2⟩⟩
  have bd := after.trans (Finset.card_le_card sub)
  rw [Finset.card_erase_of_mem hz,Finset.card_erase_of_mem hy] at bd
  change t+2 ≤ I.card
  omega
