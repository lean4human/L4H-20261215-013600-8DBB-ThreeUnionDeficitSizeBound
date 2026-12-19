import CrossSections

open Finset

variable {n : ℕ}

private theorem family_size_bound (S : Finset (Fin n)) (G : Family n) (h : familyWithin S G) :
    G.card≤2^S.card := by
  have sub : G⊆S.powerset := fun A ha=>Finset.mem_powerset.mpr (h A ha)
  simpa using Finset.card_le_card sub

private theorem three_cross_pair_sum (S : Finset (Fin n)) (A B C : Family n)
    (hA : familyWithin S A) (hB : familyWithin S B) (hC : familyWithin S C)
    (nA : A.Nonempty) (nB : B.Nonempty) (nC : C.Nonempty) (h : crossTriple A B C 1) :
    2*(A.card+B.card+C.card)≤3*2^S.card := by
  have hBC := crossTriple_cycle A B C 1 h
  have hCA := crossTriple_cycle B C A 1 hBC
  have ab := crossPair_sum_bound S A B hA hB (crossTriple_pair A B C 1 (by decide) h nC)
  have bc := crossPair_sum_bound S B C hB hC (crossTriple_pair B C A 1 (by decide) hBC nA)
  have ca := crossPair_sum_bound S C A hC hA (crossTriple_pair C A B 1 (by decide) hCA nB)
  omega

/-- For three nonempty cross two-intersecting upward families, their total
cardinality is at most the number of subsets of the ground set. -/
theorem cross_two_sum_bound (S : Finset (Fin n)) (A B C : Family n)
    (hA : familyWithin S A) (hB : familyWithin S B) (hC : familyWithin S C)
    (uA : relativeUpward S A) (uB : relativeUpward S B) (uC : relativeUpward S C)
    (nA : A.Nonempty) (nB : B.Nonempty) (nC : C.Nonempty) (h : crossTriple A B C 2) :
    A.card+B.card+C.card≤2^S.card := by
  classical
  induction S using Finset.strongInductionOn generalizing A B C with
  | _ S ih =>
    by_cases he : S=∅
    · subst S
      obtain ⟨a,ha⟩ := nA
      obtain ⟨b,hb⟩ := nB
      obtain ⟨c,hc⟩ := nC
      have eq : a=∅ := Finset.subset_empty.mp (hA a ha)
      have h2 := h a ha b hb c hc
      simp [eq] at h2
    · obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr he
      let T := S.erase x
      have ss : T⊂S := Finset.erase_ssubset hx
      have powEq : 2^S.card=2*2^T.card := by
        have eq : S.card=T.card+1 := (Finset.card_erase_add_one hx).symm
        rw [eq,pow_succ,Nat.mul_comm]
      have step (D E F : Family n) (hD : familyWithin S D) (hE : familyWithin S E) (hF : familyWithin S F)
          (uD : relativeUpward S D) (uE : relativeUpward S E) (uF : relativeUpward S F)
          (nD : D.Nonempty) (nE : E.Nonempty) (nF : F.Nonempty) (hDEF : crossTriple D E F 2)
          (noD : (bitSection D x false).Nonempty) : D.card+E.card+F.card≤2^S.card := by
        let d₀ := bitSection D x false
        let d₁ := bitSection D x true
        let e₀ := bitSection E x false
        let e₁ := bitSection E x true
        let f₀ := bitSection F x false
        let f₁ := bitSection F x true
        have niD : d₁.Nonempty := bitSection_inc_nonempty S D hD uD nD x hx
        have niE : e₁.Nonempty := bitSection_inc_nonempty S E hE uE nE x hx
        have niF : f₁.Nonempty := bitSection_inc_nonempty S F hF uF nF x hx
        have bound (p q r : Bool) (hp : (bitSection D x p).Nonempty) (hq : (bitSection E x q).Nonempty)
            (hr : (bitSection F x r).Nonempty) (hmiss : p=false ∨ q=false ∨ r=false) :
            (bitSection D x p).card+(bitSection E x q).card+(bitSection F x r).card≤2^T.card :=
          ih T ss _ _ _ (bitSection_within S D hD x p) (bitSection_within S E hE x q) (bitSection_within S F hF x r)
            (bitSection_upperward S D uD x hx p) (bitSection_upperward S E uE x hx q)
            (bitSection_upperward S F uF x hx r) hp hq hr (cross_mixed_sections D E F 2 hDEF x p q r hmiss)
        have b1 : d₀.card+e₁.card+f₁.card≤2^T.card := bound false true true noD niE niF (Or.inl rfl)
        have eqD : D.card=d₀.card+d₁.card := bitSection_sum D x
        have eqE : E.card=e₀.card+e₁.card := bitSection_sum E x
        have eqF : F.card=f₀.card+f₁.card := bitSection_sum F x
        rw [powEq]
        by_cases noE : e₀.Nonempty <;> by_cases noF : f₀.Nonempty
        · have b2 : d₁.card+e₀.card+f₀.card≤2^T.card := bound true false false niD noE noF (Or.inr (Or.inl rfl))
          omega
        · have b2 : d₁.card+e₀.card+f₁.card≤2^T.card := bound true false true niD noE niF (Or.inr (Or.inl rfl))
          have z : f₀.card=0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp noF)
          omega
        · have b2 : d₁.card+e₁.card+f₀.card≤2^T.card := bound true true false niD niE noF (Or.inr (Or.inr rfl))
          have z : e₀.card=0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp noE)
          omega
        · have zE : e₀.card=0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp noE)
          have zF : f₀.card=0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp noF)
          have b2 := family_size_bound T d₁ (bitSection_within S D hD x true)
          omega
      by_cases oA : (bitSection A x false).Nonempty
      · exact step A B C hA hB hC uA uB uC nA nB nC h oA
      by_cases oB : (bitSection B x false).Nonempty
      · have h' := crossTriple_cycle A B C 2 h
        have r := step B C A hB hC hA uB uC uA nB nC nA h' oB
        omega
      by_cases oC : (bitSection C x false).Nonempty
      · have h' := crossTriple_cycle B C A 2 (crossTriple_cycle A B C 2 h)
        have r := step C A B hC hA hB uC uA uB nC nA nB h' oC
        omega
      have zA : (bitSection A x false).card=0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp oA)
      have zB : (bitSection B x false).card=0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp oB)
      have zC : (bitSection C x false).card=0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp oC)
      have sumA := bitSection_sum A x
      have sumB := bitSection_sum B x
      have sumC := bitSection_sum C x
      have b := three_cross_pair_sum T _ _ _ (bitSection_within S A hA x true) (bitSection_within S B hB x true)
        (bitSection_within S C hC x true) (bitSection_inc_nonempty S A hA uA nA x hx)
        (bitSection_inc_nonempty S B hB uB nB x hx) (bitSection_inc_nonempty S C hC uC nC x hx)
        (cross_all_inc A B C 1 h x)
      rw [powEq]
      omega
