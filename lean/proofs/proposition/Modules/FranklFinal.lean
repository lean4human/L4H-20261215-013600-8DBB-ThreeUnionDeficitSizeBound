import FourwisePrefix

open Finset

private theorem positive_family_empty_at_zero (G : Family 0) (t : ℕ) (ht : 1≤t) (hG : tripleIntersecting G t) : G.card=0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro A hA
  have h := hG (fun _=>A) (fun _=>hA)
  have hle := Finset.card_le_univ (commonIntersection (fun _ : Fin 3=>A))
  rw [Fintype.card_fin] at hle
  omega

variable {n : ℕ}

private theorem nontriv_member_general (G : Family n) (t : ℕ) (ht : 1≤t) (hN : nontrivialFamily G)
    (hG : tripleIntersecting G t) {A : Finset (Fin n)} (hA : A∈G) : t+2≤A.card := by
  have hd : t+1≤A.card := by simpa using nontriv_pair_general G t ht hN hG hA hA
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0<A.card by omega)
  obtain ⟨B,hB,hnx⟩ := hN x
  have hp := nontriv_pair_general G t ht hN hG hA hB
  have sub : A∩B⊆A.erase x := by
    intro y hy
    exact Finset.mem_erase.mpr ⟨fun e=>hnx (e ▸ (Finset.mem_inter.mp hy).2),(Finset.mem_inter.mp hy).1⟩
  have le := Finset.card_le_card sub
  rw [Finset.card_erase_of_mem hx] at le
  omega

private theorem nontriv_min_ground (G : Family n) (hn : 0<n) (t : ℕ) (ht : 1≤t)
    (hG : tripleIntersecting G t) (hN : nontrivialFamily G) : t+3≤n := by
  let x : Fin n := ⟨0,hn⟩
  obtain ⟨A,hA,hx⟩ := hN x
  have sub : A⊆Finset.univ.erase x := fun y hy=>Finset.mem_erase.mpr ⟨fun e=>hx (e ▸ hy),Finset.mem_univ _⟩
  have le := Finset.card_le_card sub
  simp at le
  have b := nontriv_member_general G t ht hN hG hA
  omega

private theorem singleton_pow (n : ℕ) (hn : 0<n) (_x : Fin n) :
    2^n=2*2^(n-1) := by
  have e : n=(n-1)+1 := by omega
  calc
    2^n=2^((n-1)+1) := congrArg (fun k : ℕ=>2^k) e
    _ = _ := by rw [pow_succ,Nat.mul_comm]

private theorem erase_ground_card (x : Fin n) : (Finset.univ.erase x).card=n-1 := by simp

private theorem four_bound_relative (S : Finset (Fin n))
    (b : ∀ H : Family S.card, tripleIntersecting H 4 → 16*H.card≤2^S.card) :
    16*intersectionMax S 4≤2^S.card := by
  obtain ⟨H,hSup,hTri,hCard⟩ := exists_intersectionMax S 4
  have hd := b (pullFamily S H) (pullFamily_triple S H 4 hSup hTri)
  rwa [pullFamily_card S H hSup,hCard] at hd

private theorem zero_omit_section (G : Family n) (x : Fin n) (h : ∀ A∈G,x∈A) :
    (bitSection G x false).card=0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro A hA
  have hm := (bitSection_mem G x false A).1 hA
  exact hm.2 (h A hm.1)

private theorem inc_nontriv (G : Family n) (hN : nontrivialFamily G) (hUp : upwardFamily G) (x : Fin n) :
    relativeNontrivial (Finset.univ.erase x) (bitSection G x true) :=
  bitSection_inc_nontriv Finset.univ G (fun _ _=>Finset.subset_univ _)
    (fun A ha B sub _=>hUp A ha B sub) (fun y _=>hN y) x (Finset.mem_univ _)

private theorem inc_triple (G : Family n) (t : ℕ) (hG : tripleIntersecting G (t+1)) (x : Fin n) :
    tripleIntersecting (bitSection G x true) t := singleton_include_triple G t hG x

private theorem omit_triple_min (G : Family n) (t : ℕ) (ht : 1≤t) (hG : tripleIntersecting G t)
    (hSh : shiftedFamily G) (x : Fin n) (hx : x.val=0) : tripleIntersecting (bitSection G x false) (t+2) :=
  singleton_omit_triple Finset.univ G t ht hG (fun _ _=>Finset.subset_univ _)
    (fun i _ j _ hij=>hSh i j hij) (Finset.mem_univ _) (by
      intro y _ hne
      have hy : y.val≠0 := fun eq=>hne (Fin.ext (eq.trans hx.symm))
      change x.val<y.val
      omega)

private theorem section_within (G : Family n) (x : Fin n) (b : Bool) :
    familyWithin (Finset.univ.erase x) (bitSection G x b) :=
  bitSection_within Finset.univ G (fun _ _=>Finset.subset_univ _) x b

private theorem induction_three_small (G : Family n) (x : Fin n) (t : ℕ)
    (hG : tripleIntersecting G (t+1)) (hN : nontrivialFamily G) (hUp : upwardFamily G)
    (d v : ℕ) (b : ∀ H : Family (Finset.univ.erase x).card,
      nontrivialFamily H → tripleIntersecting H t → d*H.card≤v*2^(Finset.univ.erase x).card) :
    d*(bitSection G x true).card≤v*2^(n-1) := by
  let S := Finset.univ.erase x
  let H := bitSection G x true
  have hSup := section_within G x true
  have h := b (pullFamily S H) (pullFamily_nontrivial S H (inc_nontriv G hN hUp x))
    (pullFamily_triple S H t hSup (inc_triple G t hG x))
  rwa [pullFamily_card S H hSup,erase_ground_card] at h

private theorem bitSection_omit_first_eq (G : Family n) (k : ℕ) (hk : 0<k) (hn : k<n) (x : Fin n) (hx : x.val=0)
    (hSh : shiftedFamily G) (hUp : upwardFamily G)
    (h : ¬relativeNontrivial (initialSegment n k)ᶜ (omitSection G k hn.le ⟨0,hk⟩)) :
    (bitSection G x false).card≤2^(n-(k+1)) := by
  have eq : Fin.castLE hn.le (⟨0,hk⟩:Fin k)=x := Fin.ext hx.symm
  have hh : ¬relativeNontrivial (initialSegment n k)ᶜ
      (tailFamily G (initialSegment n k) ((initialSegment n k).erase x)) := by
    simpa [omitSection,eq] using h
  exact trivial_omit_prefix_card G hSh hUp k hk hn x hx hh

/-- Frankl's simultaneous three-wise intersection bounds, using a rational
geometric estimate and a weaker three-family sum bound. -/
theorem frankl_three_bounds (n : ℕ) :
    (∀ G : Family n, tripleIntersecting G 4 → 16*G.card≤2^n) ∧
    (∀ G : Family n, nontrivialFamily G → tripleIntersecting G 3 → 64*G.card≤7*2^n) ∧
    (∀ G : Family n, nontrivialFamily G → tripleIntersecting G 2 → 16*G.card≤3*2^n) := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n=0
    · subst n
      refine ⟨?_,?_,?_⟩
      · intro G hG; rw [positive_family_empty_at_zero G 4 (by decide) hG]; norm_num
      · intro G _ hG; rw [positive_family_empty_at_zero G 3 (by decide) hG]; norm_num
      · intro G _ hG; rw [positive_family_empty_at_zero G 2 (by decide) hG]; norm_num
    · have pos : 0<n := by omega
      let x : Fin n := ⟨0,pos⟩
      have hx : x.val=0 := rfl
      have hPow := singleton_pow n pos x
      have childFour (S : Finset (Fin n)) (hs : S.card<n) : 16*intersectionMax S 4≤2^S.card :=
        four_bound_relative S (ih S.card hs).1
      have childTwo (G : Family n) (hG : tripleIntersecting G 3) (hN : nontrivialFamily G) (hUp : upwardFamily G) :
          16*(bitSection G x true).card≤3*2^(n-1) :=
        induction_three_small G x 2 hG hN hUp 16 3 (ih _ (by rw [erase_ground_card]; omega)).2.2
      have childThree (G : Family n) (hG : tripleIntersecting G 4) (hN : nontrivialFamily G) (hUp : upwardFamily G) :
          64*(bitSection G x true).card≤7*2^(n-1) :=
        induction_three_small G x 3 hG hN hUp 64 7 (ih _ (by rw [erase_ground_card]; omega)).2.1
      have b2 (G : Family n) (hN : nontrivialFamily G) (hG : tripleIntersecting G 2) : 16*G.card≤3*2^n := by
        obtain ⟨H,hSize,hNH,hTri,hSh,hUp⟩ := exists_shifted_upward_family G 2 hG hN
        let S := Finset.univ.erase x
        have h4 := childFour S (by rw [erase_ground_card]; omega)
        rw [erase_ground_card] at h4
        have hO := card_le_intersectionMax S 4 (bitSection H x false) (omit_triple_min H 2 (by decide) hTri hSh x hx)
          (section_within H x false)
        have hI := brace_daykin_three S (bitSection H x true) (section_within H x true) (inc_triple H 1 hTri x)
          (inc_nontriv H hNH hUp x)
        rw [erase_ground_card] at hI
        have split := bitSection_sum H x
        rw [hPow]
        omega
      have b3 (G : Family n) (hN : nontrivialFamily G) (hG : tripleIntersecting G 3) : 64*G.card≤7*2^n := by
        have hMin : 5<n := by have := nontriv_min_ground G pos 3 (by decide) hG hN; omega
        obtain ⟨H,hSize,hNH,hTri,hSh,hUp⟩ := exists_shifted_upward_family G 3 hG hN
        by_cases hFirst : relativeNontrivial (initialSegment n 5)ᶜ (omitSection H 5 hMin.le 0)
        · have h4 := childFour (initialSegment n 5)ᶜ (by rw [prefix_compl_card 5 hMin.le]; omega)
          rw [prefix_compl_card 5 hMin.le] at h4
          have h := threewise_three_prefix_case H hMin hTri hNH hSh hUp hFirst h4
          omega
        · have om := bitSection_omit_first_eq H 5 (by decide) hMin x hx hSh hUp hFirst
          change (bitSection H x false).card≤2^(n-6) at om
          have inc := childTwo H hTri hNH hUp
          have eqN : 2^(n-1)=32*2^(n-6) := by
            have e : n-1=(n-6)+5 := by omega
            rw [e,pow_add]; simp [Nat.mul_comm]
          rw [eqN] at inc hPow
          have split := bitSection_sum H x
          omega
      refine ⟨?_,b3,b2⟩
      intro G hG
      by_cases hN : nontrivialFamily G
      · have hMin : 6<n := by have := nontriv_min_ground G pos 4 (by decide) hG hN; omega
        obtain ⟨H,hSize,hNH,hTri,hSh,hUp⟩ := exists_shifted_upward_family G 4 hG hN
        by_cases hFirst : relativeNontrivial (initialSegment n 6)ᶜ (omitSection H 6 hMin.le 0)
        · have h4 := childFour (initialSegment n 6)ᶜ (by rw [prefix_compl_card 6 hMin.le]; omega)
          rw [prefix_compl_card 6 hMin.le] at h4
          have h := threewise_four_prefix_case H hMin hTri hNH hSh hUp hFirst h4
          omega
        · have om := bitSection_omit_first_eq H 6 (by decide) hMin x hx hSh hUp hFirst
          change (bitSection H x false).card≤2^(n-7) at om
          have inc := childThree H hTri hNH hUp
          have eqN : 2^(n-1)=64*2^(n-7) := by
            have e : n-1=(n-7)+6 := by omega
            rw [e,pow_add]; simp [Nat.mul_comm]
          rw [eqN] at inc hPow
          have split := bitSection_sum H x
          omega
      · unfold nontrivialFamily at hN
        push Not at hN
        obtain ⟨y,hy⟩ := hN
        have z := zero_omit_section G y hy
        have bs := (threewise_small_bounds (Finset.univ.erase y)).2.1 (bitSection G y true)
          (section_within G y true) (inc_triple G 3 hG y)
        rw [erase_ground_card] at bs
        have split := bitSection_sum G y
        omega
