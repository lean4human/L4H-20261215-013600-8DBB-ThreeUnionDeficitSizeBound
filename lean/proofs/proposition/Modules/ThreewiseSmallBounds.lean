import RelativeNontrivial

open Finset

variable {n : ℕ}

private theorem threewise_pair_bound (S : Finset (Fin n)) (G : Family n)
    (hWithin : familyWithin S G) (hG : tripleIntersecting G 1) : 2*G.card ≤ 2^S.card := by
  have cross : crossPair G G := by
    intro A hA B hB
    have bound := hG ![A,A,B] (by intro i; fin_cases i <;> assumption)
    have sub : commonIntersection ![A,A,B] ⊆ A∩B := by
      intro x hx
      have h := (Finset.mem_filter.mp hx).2
      exact Finset.mem_inter.mpr ⟨h 0,h 2⟩
    exact Finset.card_pos.mp (by have := bound.trans (Finset.card_le_card sub); omega)
  have := crossPair_sum_bound S G G hWithin hWithin cross
  omega

private theorem smaller_power (S : Finset (Fin n)) (x : Fin n) (hx : x∈S) :
    2^S.card = 2*2^(S.erase x).card := by
  have eq : S.card = (S.erase x).card+1 := (Finset.card_erase_add_one hx).symm
  rw [eq,pow_succ,Nat.mul_comm]

private theorem trivial_omit_empty (G : Family n) (x : Fin n) (hx : ∀ A∈G,x∈A) :
    tailFamily G {x} ∅=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro A hA
  obtain ⟨B,hB,hp,_⟩ := (tailFamily_mem G {x} ∅ A).1 hA
  have hmem : x∈B∩{x} := Finset.mem_inter.mpr ⟨hx B hB,by simp⟩
  rw [hp] at hmem
  exact Finset.notMem_empty _ hmem

private theorem positive_on_empty (G : Family n) (t : ℕ) (ht : 1≤t)
    (hWithin : familyWithin (∅ : Finset (Fin n)) G) (hG : tripleIntersecting G t) : G.card=0 := by
  have emp : G=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro A hA
    have eq : A=∅ := Finset.subset_empty.mp (hWithin A hA)
    have bound := hG (fun _ => A) (fun _ => hA)
    have common : commonIntersection (fun _ : Fin 3 => A)=A := by ext x; simp [commonIntersection]
    rw [common,eq,Finset.card_empty] at bound
    omega
  simp [emp]

private theorem max_three_bound (S : Finset (Fin n))
    (h : ∀ G : Family n, familyWithin S G → tripleIntersecting G 3 → 8*G.card≤2^S.card) :
    8*intersectionMax S 3≤2^S.card := by
  obtain ⟨G,hWithin,hG,hCard⟩ := exists_intersectionMax S 3
  rw [← hCard]
  exact h G hWithin hG

/-- Simultaneous estimates for one-, two- and three-fold intersection. The
nontrivial 1-intersecting bound is the three-family Brace–Daykin theorem. -/
theorem threewise_small_bounds (S : Finset (Fin n)) :
    (∀ G : Family n, familyWithin S G → tripleIntersecting G 2 → 4*G.card≤2^S.card) ∧
    (∀ G : Family n, familyWithin S G → tripleIntersecting G 3 → 8*G.card≤2^S.card) ∧
    (∀ G : Family n, familyWithin S G → tripleIntersecting G 1 → relativeNontrivial S G → 16*G.card≤5*2^S.card) ∧
    (∀ G : Family n, familyWithin S G → tripleIntersecting G 2 → relativeNontrivial S G → 128*G.card≤25*2^S.card) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases he : S=∅
    · subst S
      refine ⟨?_,?_,?_,?_⟩
      · intro G hWithin hG; rw [positive_on_empty G 2 (by decide) hWithin hG]; norm_num
      · intro G hWithin hG; rw [positive_on_empty G 3 (by decide) hWithin hG]; norm_num
      · intro G hWithin hG _; rw [positive_on_empty G 1 (by decide) hWithin hG]; norm_num
      · intro G hWithin hG _; rw [positive_on_empty G 2 (by decide) hWithin hG]; norm_num
    · have hs : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr he
      let x := S.min' hs
      have hx : x∈S := Finset.min'_mem S hs
      have hMin (y : Fin n) (hy : y∈S) (hne : y≠x) : x<y :=
        lt_of_le_of_ne (Finset.min'_le S y hy) hne.symm
      let T := S.erase x
      have sub : T ⊂ S := Finset.erase_ssubset hx
      obtain ⟨b2,b3,bn1,bn2⟩ := ih T sub
      have powEq : 2^S.card = 2*2^T.card := smaller_power S x hx
      have threeMax := max_three_bound T b3
      have fourMax := intersectionMax_decay T 3
      have fiveMax := intersectionMax_decay T 4
      norm_num at fourMax fiveMax
      have non1 (G : Family n) (hWithin : familyWithin S G) (hG : tripleIntersecting G 1)
          (hN : relativeNontrivial S G) : 16*G.card≤5*2^S.card := by
        obtain ⟨H,hSize,hSup,hTri,hCo,hSh⟩ := exists_relative_shifted_nontrivial S G 1 hWithin hG hN
        have hOmit := singleton_omit_triple S H 1 (by decide) hTri hSup hSh hx hMin
        have hOmitBound := b3 _ (tail_singleton_within S H hSup x ∅) hOmit
        have hIncSup := tail_singleton_within S H hSup x {x}
        have pair := singleton_include_pair S H 1 hTri x (hCo x hx) (by decide)
        have hIncBound := crossPair_sum_bound T _ _ hIncSup hIncSup pair
        have split := singleton_split_card H x
        change 8*(tailFamily H {x} ∅).card ≤ 2^T.card at hOmitBound
        rw [powEq]
        omega
      have non2 (G : Family n) (hWithin : familyWithin S G) (hG : tripleIntersecting G 2)
          (hN : relativeNontrivial S G) : 128*G.card≤25*2^S.card := by
        obtain ⟨H,hSize,hSup,hTri,hCo,hSh⟩ := exists_relative_shifted_nontrivial S G 2 hWithin hG hN
        have hOmit := singleton_omit_triple S H 2 (by decide) hTri hSup hSh hx hMin
        have hOmitBound := card_le_intersectionMax T 4 _ hOmit (tail_singleton_within S H hSup x ∅)
        have hIncSup := tail_singleton_within S H hSup x {x}
        have hIncTri := singleton_include_triple H 1 hTri x
        have hIncN := singleton_include_nontrivial S H x hx hCo
        have hIncBound := bn1 _ hIncSup hIncTri hIncN
        have split := singleton_split_card H x
        rw [powEq]
        omega
      refine ⟨?_,?_,non1,non2⟩
      · intro G hWithin hG
        by_cases hN : relativeNontrivial S G
        · have := non2 G hWithin hG hN
          omega
        · unfold relativeNontrivial at hN
          push Not at hN
          obtain ⟨y,hy,hyAll⟩ := hN
          have hEmpty := trivial_omit_empty G y hyAll
          have split := singleton_split_card G y
          have hInc := singleton_include_triple G 1 hG y
          have bp := threewise_pair_bound (S.erase y) _ (tail_singleton_within S G hWithin y {y}) hInc
          rw [hEmpty,Finset.card_empty] at split
          rw [smaller_power S y hy]
          omega
      · intro G hWithin hG
        by_cases hN : relativeNontrivial S G
        · obtain ⟨H,hSize,hSup,hTri,hCo,hSh⟩ := exists_relative_shifted_nontrivial S G 3 hWithin hG hN
          have hOmit := singleton_omit_triple S H 3 (by decide) hTri hSup hSh hx hMin
          have hOmitBound := card_le_intersectionMax T 5 _ hOmit (tail_singleton_within S H hSup x ∅)
          have hIncSup := tail_singleton_within S H hSup x {x}
          have hIncTri := singleton_include_triple H 2 hTri x
          have hIncN := singleton_include_nontrivial S H x hx hCo
          have hIncBound := bn2 _ hIncSup hIncTri hIncN
          have split := singleton_split_card H x
          rw [powEq]
          omega
        · unfold relativeNontrivial at hN
          push Not at hN
          obtain ⟨y,hy,hyAll⟩ := hN
          have hEmpty := trivial_omit_empty G y hyAll
          have split := singleton_split_card G y
          have hInc := singleton_include_triple G 2 hG y
          have hSub := Finset.erase_ssubset hy
          have bp := (ih (S.erase y) hSub).1 _ (tail_singleton_within S G hWithin y {y}) hInc
          rw [hEmpty,Finset.card_empty] at split
          rw [smaller_power S y hy]
          omega

theorem brace_daykin_three (S : Finset (Fin n)) (G : Family n)
    (hWithin : familyWithin S G) (hG : tripleIntersecting G 1) (hN : relativeNontrivial S G) :
    16*G.card≤5*2^S.card := (threewise_small_bounds S).2.2.1 G hWithin hG hN
