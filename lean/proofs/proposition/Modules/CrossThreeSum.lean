import CrossNontrivialAux

open Finset

variable {n : ℕ}

private theorem family_card_zero_if_contains (G : Family n) (x : Fin n) (h : ∀ A∈G, x∈A) :
    (bitSection G x false).card=0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro A hA
  have ha := (bitSection_mem G x false A).1 hA
  exact ha.2 (h A ha.1)

/-- The weak r=3 form of Frankl's Theorem 11 for shifted upward families. -/
theorem cross_three_nontrivial_sum (S : Finset (Fin n)) (A B C : Family n)
    (hA : familyWithin S A) (hB : familyWithin S B) (hC : familyWithin S C)
    (uA : relativeUpward S A) (uB : relativeUpward S B) (uC : relativeUpward S C)
    (sA : relativeShifted S A) (sB : relativeShifted S B) (sC : relativeShifted S C)
    (nA : A.Nonempty) (nB : B.Nonempty) (nC : C.Nonempty)
    (nnA : relativeNontrivial S A) (nnB : relativeNontrivial S B) (nnC : relativeNontrivial S C)
    (h : crossTriple A B C 1) : A.card+B.card+C.card≤2^S.card := by
  classical
  induction S using Finset.strongInductionOn generalizing A B C with
  | _ S ih =>
    by_cases he : S=∅
    · subst S
      obtain ⟨a,ha⟩ := nA
      obtain ⟨b,hb⟩ := nB
      obtain ⟨c,hc⟩ := nC
      have eq : a=∅ := Finset.subset_empty.mp (hA a ha)
      have bound := h a ha b hb c hc
      simp [eq] at bound
    · have hs := Finset.nonempty_iff_ne_empty.mpr he
      let x := S.min' hs
      have hx : x∈S := Finset.min'_mem S hs
      have hMin (y : Fin n) (hy : y∈S) (hne : y≠x) : x<y :=
        lt_of_le_of_ne (Finset.min'_le S y hy) hne.symm
      let T := S.erase x
      have ss : T⊂S := Finset.erase_ssubset hx
      have powEq : 2^S.card=2*2^T.card := by
        have eq : S.card=T.card+1 := (Finset.card_erase_add_one hx).symm
        rw [eq,pow_succ,Nat.mul_comm]
      have step (D E F : Family n) (hD : familyWithin S D) (hE : familyWithin S E) (hF : familyWithin S F)
          (uD : relativeUpward S D) (uE : relativeUpward S E) (uF : relativeUpward S F)
          (sD : relativeShifted S D) (sE : relativeShifted S E) (sF : relativeShifted S F)
          (nD : D.Nonempty) (nE : E.Nonempty) (nF : F.Nonempty)
          (nnD : relativeNontrivial S D) (nnE : relativeNontrivial S E) (nnF : relativeNontrivial S F)
          (hDEF : crossTriple D E F 1) (noD : relativeNontrivial T (bitSection D x false)) :
          D.card+E.card+F.card≤2^S.card := by
        have b1 := ih T ss _ _ _ (bitSection_within S D hD x false) (bitSection_within S E hE x true)
          (bitSection_within S F hF x true) (bitSection_upperward S D uD x hx false)
          (bitSection_upperward S E uE x hx true) (bitSection_upperward S F uF x hx true)
          (bitSection_shifted S D sD x false) (bitSection_shifted S E sE x true) (bitSection_shifted S F sF x true)
          (bitSection_omit_nonempty S D nnD x hx) (bitSection_inc_nonempty S E hE uE nE x hx)
          (bitSection_inc_nonempty S F hF uF nF x hx) noD (bitSection_inc_nontriv S E hE uE nnE x hx)
          (bitSection_inc_nontriv S F hF uF nnF x hx)
          (cross_mixed_sections D E F 1 hDEF x false true true (Or.inl rfl))
        have b2 := cross_two_sum_bound T _ _ _ (bitSection_within S D hD x true)
          (bitSection_within S E hE x false) (bitSection_within S F hF x false)
          (bitSection_upperward S D uD x hx true) (bitSection_upperward S E uE x hx false)
          (bitSection_upperward S F uF x hx false) (bitSection_inc_nonempty S D hD uD nD x hx)
          (bitSection_omit_nonempty S E nnE x hx) (bitSection_omit_nonempty S F nnF x hx)
          (cross_inc_omit_omit_two S D E F hE sE hDEF x hx hMin)
        have sd := bitSection_sum D x
        have se := bitSection_sum E x
        have sf := bitSection_sum F x
        rw [powEq]
        omega
      by_cases oa : relativeNontrivial T (bitSection A x false)
      · exact step A B C hA hB hC uA uB uC sA sB sC nA nB nC nnA nnB nnC h oa
      by_cases ob : relativeNontrivial T (bitSection B x false)
      · have b := step B C A hB hC hA uB uC uA sB sC sA nB nC nA nnB nnC nnA (crossTriple_cycle A B C 1 h) ob
        omega
      by_cases oc : relativeNontrivial T (bitSection C x false)
      · have b := step C A B hC hA hB uC uA uB sC sA sB nC nA nB nnC nnA nnB
          (crossTriple_cycle B C A 1 (crossTriple_cycle A B C 1 h)) oc
        omega
      have ts : T.Nonempty := by
        obtain ⟨a,ha⟩ := bitSection_omit_nonempty S A nnA x hx
        obtain ⟨b,hb⟩ := bitSection_inc_nonempty S B hB uB nB x hx
        obtain ⟨c,hc⟩ := bitSection_inc_nonempty S C hC uC nC x hx
        have bd := cross_mixed_sections A B C 1 h x false true true (Or.inl rfl) a ha b hb c hc
        obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0<((a∩b)∩c).card by omega)
        exact ⟨z,bitSection_within S A hA x false a ha (Finset.mem_inter.mp (Finset.mem_inter.mp hz).1).1⟩
      let y := T.min' ts
      have hy : y∈T := Finset.min'_mem T ts
      have hMin2 (z : Fin n) (hz : z∈T) (hne : z≠y) : y<z := lt_of_le_of_ne (Finset.min'_le T z hz) hne.symm
      let U := T.erase y
      have ss2 : U⊂T := Finset.erase_ssubset hy
      have ssU : U⊂S := ss2.trans ss
      have powEq2 : 2^T.card=2*2^U.card := by
        have eq : T.card=U.card+1 := (Finset.card_erase_add_one hy).symm
        rw [eq,pow_succ,Nat.mul_comm]
      let sec (D : Family n) (p q : Bool) := bitSection (bitSection D x p) y q
      have secSup (D : Family n) (hD : familyWithin S D) (p q : Bool) : familyWithin U (sec D p q) :=
        bitSection_within T _ (bitSection_within S D hD x p) y q
      have secUp (D : Family n) (uD : relativeUpward S D) (p q : Bool) : relativeUpward U (sec D p q) :=
        bitSection_upperward T _ (bitSection_upperward S D uD x hx p) y hy q
      have secShift (D : Family n) (sD : relativeShifted S D) (p q : Bool) : relativeShifted U (sec D p q) :=
        bitSection_shifted T _ (bitSection_shifted S D sD x p) y q
      have secNN (D : Family n) (hD : familyWithin S D) (uD : relativeUpward S D)
          (nnD : relativeNontrivial S D) : relativeNontrivial U (sec D true true) :=
        bitSection_inc_nontriv T _ (bitSection_within S D hD x true) (bitSection_upperward S D uD x hx true)
          (bitSection_inc_nontriv S D hD uD nnD x hx) y hy
      have secN11 (D : Family n) (hD : familyWithin S D) (uD : relativeUpward S D)
          (nD : D.Nonempty) : (sec D true true).Nonempty :=
        bitSection_inc_nonempty T _ (bitSection_within S D hD x true) (bitSection_upperward S D uD x hx true)
          (bitSection_inc_nonempty S D hD uD nD x hx) y hy
      have secN10 (D : Family n) (hD : familyWithin S D) (uD : relativeUpward S D)
          (nnD : relativeNontrivial S D) : (sec D true false).Nonempty :=
        bitSection_omit_nonempty T _ (bitSection_inc_nontriv S D hD uD nnD x hx) y hy
      have secN01 (D : Family n) (hD : familyWithin S D) (uD : relativeUpward S D)
          (nnD : relativeNontrivial S D) : (sec D false true).Nonempty :=
        bitSection_inc_nonempty T _ (bitSection_within S D hD x false) (bitSection_upperward S D uD x hx false)
          (bitSection_omit_nonempty S D nnD x hx) y hy
      have cardParts (D : Family n) (sD : relativeShifted S D) (oD : ¬relativeNontrivial T (bitSection D x false)) :
          D.card=(sec D true true).card+(sec D true false).card+(sec D false true).card := by
        have all := trivial_contains_min T _ (bitSection_shifted S D sD x false) y hy hMin2 oD
        have emp := family_card_zero_if_contains (bitSection D x false) y all
        have d0 := bitSection_sum D x
        have d1 := bitSection_sum (bitSection D x false) y
        have d2 := bitSection_sum (bitSection D x true) y
        change (bitSection D x false).card=(sec D false false).card+(sec D false true).card at d1
        change (bitSection D x true).card=(sec D true false).card+(sec D true true).card at d2
        change (sec D false false).card=0 at emp
        omega
      have group (D E F : Family n) (hD : familyWithin S D) (hE : familyWithin S E) (hF : familyWithin S F)
          (uD : relativeUpward S D) (uE : relativeUpward S E) (uF : relativeUpward S F)
          (sD : relativeShifted S D) (sE : relativeShifted S E) (sF : relativeShifted S F)
          (nD : D.Nonempty) (nnD : relativeNontrivial S D) (nnE : relativeNontrivial S E) (nnF : relativeNontrivial S F)
          (hDEF : crossTriple D E F 1) :
          3*((sec D true true).card+(sec E true false).card+(sec F false true).card)≤4*2^U.card := by
        have mixed := cross_mixed_sections D E F 1 hDEF x true true false (Or.inr (Or.inr rfl))
        have mixed2 : crossTriple (sec D true true) (sec E true false) (sec F false true) 1 :=
          cross_mixed_sections _ _ _ 1 mixed y true false true (Or.inr (Or.inl rfl))
        have nd := secN11 D hD uD nD
        have ne := secN10 E hE uE nnE
        have nf := secN01 F hF uF nnF
        have ndn := secNN D hD uD nnD
        apply cross_one_nontrivial_sum U _ _ _ (secSup D hD true true) (secSup E hE true false)
          (secSup F hF false true) (secUp D uD true true) (secUp E uE true false) (secUp F uF false true)
          (secShift D sD true true) (secShift E sE true false) (secShift F sF false true) nd ne nf mixed2 ndn
        intro neb nfb
        exact ih U ssU _ _ _ (secSup D hD true true) (secSup E hE true false) (secSup F hF false true)
          (secUp D uD true true) (secUp E uE true false) (secUp F uF false true)
          (secShift D sD true true) (secShift E sE true false) (secShift F sF false true)
          nd ne nf ndn neb nfb mixed2
      have pA := cardParts A sA oa
      have pB := cardParts B sB ob
      have pC := cardParts C sC oc
      have g1 := group A B C hA hB hC uA uB uC sA sB sC nA nnA nnB nnC h
      have g2 := group B C A hB hC hA uB uC uA sB sC sA nB nnB nnC nnA (crossTriple_cycle A B C 1 h)
      have g3 := group C A B hC hA hB uC uA uB sC sA sB nC nnC nnA nnB
        (crossTriple_cycle B C A 1 (crossTriple_cycle A B C 1 h))
      rw [powEq,powEq2]
      omega
