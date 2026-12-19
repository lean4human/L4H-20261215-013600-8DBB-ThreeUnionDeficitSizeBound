import CrossTwoSum

open Finset

variable {n : ℕ}

theorem trivial_contains_min (S : Finset (Fin n)) (G : Family n) (hShift : relativeShifted S G)
    (x : Fin n) (hx : x∈S) (hMin : ∀ y∈S, y≠x → x<y) (hN : ¬relativeNontrivial S G) :
    ∀ A∈G, x∈A := by
  unfold relativeNontrivial at hN
  push Not at hN
  obtain ⟨y,hy,hAll⟩ := hN
  intro A hA
  by_contra hnx
  have hne : y≠x := fun e=>hnx (e ▸ hAll A hA)
  have moved := hShift x hx y hy (hMin y hy hne) A hA hnx (hAll A hA)
  have hm := hAll _ moved
  simp [shiftedSet] at hm

theorem cross_inc_omit_omit_two (S : Finset (Fin n)) (A B C : Family n) (hB : familyWithin S B)
    (sB : relativeShifted S B) (h : crossTriple A B C 1) (x : Fin n) (hx : x∈S)
    (hMin : ∀ y∈S, y≠x → x<y) :
    crossTriple (bitSection A x true) (bitSection B x false) (bitSection C x false) 2 := by
  intro a ha b hb c hc
  obtain ⟨ha',hna⟩ := (bitSection_mem A x true a).1 ha
  obtain ⟨hb',hnb⟩ := (bitSection_mem B x false b).1 hb
  obtain ⟨hc',hnc⟩ := (bitSection_mem C x false c).1 hc
  have orig := (cross_mixed_sections A B C 1 h x true false false (Or.inr (Or.inl rfl))) a ha b hb c hc
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0<((a∩b)∩c).card by omega)
  have hyb := (Finset.mem_inter.mp (Finset.mem_inter.mp hy).1).2
  have hyS := hB b hb' hyb
  have hnyx : y≠x := fun e=>hnb (e ▸ hyb)
  have shifted := sB x hx y hyS (hMin y hyS hnyx) b hb' hnb hyb
  have after := h _ ha' _ shifted _ hc'
  change 1 ≤ ((insert x a∩shiftedSet x y b)∩c).card at after
  have sub : (insert x a∩shiftedSet x y b)∩c ⊆ ((a∩b)∩c).erase y := by
    intro z hz
    simp only [Finset.mem_inter,Finset.mem_insert,shiftedSet,Finset.mem_sdiff,
      Finset.mem_union,Finset.mem_singleton,Finset.mem_erase] at hz ⊢
    have hnx : z≠x := fun e=>hnc (e ▸ hz.2)
    exact ⟨hz.1.2.2,⟨⟨hz.1.1.resolve_left hnx,hz.1.2.1.resolve_right hnx⟩,hz.2⟩⟩
  have bd := after.trans (Finset.card_le_card sub)
  rw [Finset.card_erase_of_mem hy] at bd
  omega

private theorem trivial_pair_bound (S : Finset (Fin n)) (A B C : Family n)
    (hA : familyWithin S A) (hB : familyWithin S B) (hC : familyWithin S C)
    (uA : relativeUpward S A) (uB : relativeUpward S B) (uC : relativeUpward S C)
    (sC : relativeShifted S C) (nA : A.Nonempty) (nB : B.Nonempty) (nC : C.Nonempty)
    (h : crossTriple A B C 1) (nonA : relativeNontrivial S A) (notC : ¬relativeNontrivial S C)
    (x : Fin n) (hx : x∈S) (hMin : ∀ y∈S, y≠x → x<y) :
    3*(A.card+B.card+C.card) ≤ 4*2^S.card := by
  have allC := trivial_contains_min S C sC x hx hMin notC
  have emptyC : (bitSection C x false).card=0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro c hc
    have hc' := (bitSection_mem C x false c).1 hc
    exact hc'.2 (allC c hc'.1)
  have nAO := bitSection_omit_nonempty S A nonA x hx
  have nBI := bitSection_inc_nonempty S B hB uB nB x hx
  have nCI := bitSection_inc_nonempty S C hC uC nC x hx
  have hCross := cross_mixed_sections A B C 1 h x false true true (Or.inl rfl)
  have crossBC := crossTriple_pair _ _ _ 1 (by decide) (crossTriple_cycle _ _ _ 1 hCross) nAO
  have bd := crossPair_sum_bound (S.erase x) _ _ (bitSection_within S B hB x true) (bitSection_within S C hC x true) crossBC
  have bSub := Finset.card_le_card (bitSection_omit_le_inc S B hB uB x hx)
  have bSplit := bitSection_sum B x
  have cSplit := bitSection_sum C x
  have powEq : 2^S.card = 2*2^(S.erase x).card := by
    rw [(Finset.card_erase_add_one hx).symm,pow_succ,Nat.mul_comm]
  have ab := crossPair_sum_bound S A B hA hB (crossTriple_pair A B C 1 (by decide) h nC)
  have hCA := crossTriple_cycle B C A 1 (crossTriple_cycle A B C 1 h)
  have ca := crossPair_sum_bound S C A hC hA (crossTriple_pair C A B 1 (by decide) hCA nB)
  by_cases ord : B.card≤C.card
  · omega
  · omega

/-- A weaker version of Frankl's auxiliary sum bound suffices for the three
cross-intersection case: at most 4/3 of the power set with one nontrivial family. -/
theorem cross_one_nontrivial_sum (S : Finset (Fin n)) (A B C : Family n)
    (hA : familyWithin S A) (hB : familyWithin S B) (hC : familyWithin S C)
    (uA : relativeUpward S A) (uB : relativeUpward S B) (uC : relativeUpward S C)
    (sA : relativeShifted S A) (sB : relativeShifted S B) (sC : relativeShifted S C)
    (nA : A.Nonempty) (nB : B.Nonempty) (nC : C.Nonempty)
    (h : crossTriple A B C 1) (nonA : relativeNontrivial S A)
    (allBound : relativeNontrivial S B → relativeNontrivial S C → A.card+B.card+C.card≤2^S.card) :
    3*(A.card+B.card+C.card) ≤ 4*2^S.card := by
  by_cases he : S=∅
  · subst S
    obtain ⟨a,ha⟩ := nA
    obtain ⟨b,hb⟩ := nB
    obtain ⟨c,hc⟩ := nC
    have eq : a=∅ := Finset.subset_empty.mp (hA a ha)
    have bound := h a ha b hb c hc
    simp [eq] at bound
  · classical
    have hs := Finset.nonempty_iff_ne_empty.mpr he
    let x := S.min' hs
    have hx : x∈S := Finset.min'_mem S hs
    have hMin (y : Fin n) (hy : y∈S) (hne : y≠x) : x<y :=
      lt_of_le_of_ne (Finset.min'_le S y hy) hne.symm
    by_cases nb : relativeNontrivial S B <;> by_cases nc : relativeNontrivial S C
    · have b := allBound nb nc; omega
    · exact trivial_pair_bound S A B C hA hB hC uA uB uC sC nA nB nC h nonA nc x hx hMin
    · have swap : crossTriple A C B 1 := crossTriple_swap₁ C A B 1 (crossTriple_cycle B C A 1 (crossTriple_cycle A B C 1 h))
      have bd := trivial_pair_bound S A C B hA hC hB uA uC uB sB nA nC nB swap nonA nb x hx hMin
      omega
    · exact trivial_pair_bound S A B C hA hB hC uA uB uC sC nA nB nC h nonA nc x hx hMin
