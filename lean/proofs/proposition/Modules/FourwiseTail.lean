import ThreewiseThreePrefix

open Finset
open scoped BigOperators

variable {n : ℕ}

theorem intersectionMax_decay_iterated (S : Finset (Fin n)) (t s : ℕ) :
    8^s*intersectionMax S (t+s)≤5^s*intersectionMax S t := by
  induction s with
  | zero => simp
  | succ s ih =>
    have h := intersectionMax_decay S (t+s)
    have step := Nat.mul_le_mul_left (8^s) h
    have step2 := Nat.mul_le_mul_left 5 ih
    change 8^s*(8*intersectionMax S (t+s+1)) ≤ 8^s*(5*intersectionMax S (t+s)) at step
    calc
      8^(s+1)*intersectionMax S (t+(s+1)) = 8^s*(8*intersectionMax S (t+s+1)) := by rw [pow_succ,Nat.add_assoc,Nat.mul_assoc]
      _ ≤ 8^s*(5*intersectionMax S (t+s)) := step
      _ = 5*(8^s*intersectionMax S (t+s)) := by ring
      _ ≤ 5*(5^s*intersectionMax S t) := step2
      _ = 5^(s+1)*intersectionMax S t := by rw [pow_succ]; ring

theorem four_high_threshold (S : Finset (Fin n)) (G : Family n) (hSup : familyWithin S G)
    (s c : ℕ) (hG : tripleIntersecting G (4+s)) (hFour : 16*intersectionMax S 4≤c) :
    (16*8^s)*G.card≤5^s*c := by
  have b := card_le_intersectionMax S (4+s) G hG hSup
  calc
    _ ≤ (16*8^s)*intersectionMax S (4+s) := Nat.mul_le_mul_left _ b
    _ = 16*(8^s*intersectionMax S (4+s)) := by ring
    _ ≤ 16*(5^s*intersectionMax S 4) := Nat.mul_le_mul_left _ (intersectionMax_decay_iterated S 4 s)
    _ = 5^s*(16*intersectionMax S 4) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hFour

/-- A rational estimate on all sections of size at most three of the six-element prefix. -/
theorem four_small_prefix_sum (G : Family n) (hn : 6≤n) (hG : tripleIntersecting G 4)
    (hSh : shiftedFamily G) (hFour : 16*intersectionMax (initialSegment n 6)ᶜ 4≤2^(n-6)) :
    10000*((∑ K∈(initialSegment n 6).powersetCard 0,(tailFamily G (initialSegment n 6) K).card)+
      (∑ K∈(initialSegment n 6).powersetCard 1,(tailFamily G (initialSegment n 6) K).card)+
      (∑ K∈(initialSegment n 6).powersetCard 2,(tailFamily G (initialSegment n 6) K).card)+
      (∑ K∈(initialSegment n 6).powersetCard 3,(tailFamily G (initialSegment n 6) K).card))≤3693*2^(n-6) := by
  let P := initialSegment n 6
  let c := 2^(n-6)
  have hP : P.card=6 := prefix_card 6 hn
  have individual (k : ℕ) (hk : k≤3) (K : Finset (Fin n)) (hK : K∈P.powersetCard k) :
      (16*8^(12-3*k))*(tailFamily G P K).card≤5^(12-3*k)*c := by
    have hcard := (Finset.mem_powersetCard.mp hK).2
    have hInt := small_prefix_threshold G 4 hG hSh P K (by omega) (prefix_ordered 6) (by omega)
    have eq : 4+2*P.card-3*K.card=4+(12-3*k) := by rw [hP,hcard]; omega
    rw [eq] at hInt
    exact four_high_threshold Pᶜ _ (fun _ h=>tailFamily_subset_compl G P K h) (12-3*k) c hInt hFour
  have s0 := sum_tail_size_bound G P 0 (3*c) 10000 (by
    intro K hK; have h := individual 0 (by decide) K hK
    change (16*8^12)*(tailFamily G P K).card ≤ 5^12*c at h
    norm_num only [Nat.reducePow,Nat.reduceMul] at h
    omega)
  have s1 := sum_tail_size_bound G P 1 (10*c) 10000 (by
    intro K hK; have h := individual 1 (by decide) K hK
    change (16*8^9)*(tailFamily G P K).card ≤ 5^9*c at h
    norm_num only [Nat.reducePow,Nat.reduceMul] at h
    omega)
  have s2 := sum_tail_size_bound G P 2 (38*c) 10000 (by
    intro K hK; have h := individual 2 (by decide) K hK
    change (16*8^6)*(tailFamily G P K).card ≤ 5^6*c at h
    norm_num only [Nat.reducePow,Nat.reduceMul] at h
    omega)
  have s3 := sum_tail_size_bound G P 3 (153*c) 10000 (by
    intro K hK; have h := individual 3 (by decide) K hK
    change (16*8^3)*(tailFamily G P K).card ≤ 5^3*c at h
    norm_num only [Nat.reducePow,Nat.reduceMul] at h
    omega)
  rw [hP] at s0 s1 s2 s3
  have ch0 : Nat.choose 6 0=1 := by decide
  have ch1 : Nat.choose 6 1=6 := by decide
  have ch2 : Nat.choose 6 2=15 := by decide
  have ch3 : Nat.choose 6 3=20 := by decide
  rw [ch0] at s0
  rw [ch1] at s1
  rw [ch2] at s2
  rw [ch3] at s3
  change 10000*((∑ K∈P.powersetCard 0,(tailFamily G P K).card)+
    (∑ K∈P.powersetCard 1,(tailFamily G P K).card)+
    (∑ K∈P.powersetCard 2,(tailFamily G P K).card)+
    (∑ K∈P.powersetCard 3,(tailFamily G P K).card))≤3693*c
  omega

theorem four_prefix_product (G : Family n) (hn : 6≤n) (hG : tripleIntersecting G 4)
    (hSh : shiftedFamily G) (K : Finset (Fin n)) (hK : K∈(initialSegment n 6).powersetCard 4)
    (hneq : K≠initialSegment n 4) :
    ((tailFamily G (initialSegment n 6) (initialSegment n 4)).card:ℝ)^2*
      (tailFamily G (initialSegment n 6) K).card≤((2:ℝ)^(n-6))^3*((5:ℝ)/8)^12 := by
  let P := initialSegment n 6
  let Q := initialSegment n 4
  let A := tailFamily G P Q
  let B := tailFamily G P K
  have hP : P.card=6 := prefix_card 6 hn
  have hQ : Q.card=4 := prefix_card 4 (by omega)
  have hkCard := (Finset.mem_powersetCard.mp hK).2
  have hSmall : (commonIntersection ![Q,Q,K]).card<4 := by
    have eq : commonIntersection ![Q,Q,K]=Q∩K := by
      ext x
      simp only [commonIntersection,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_inter]
      constructor
      · intro h; exact ⟨h 0,h 2⟩
      · intro h i; fin_cases i <;> simp_all
    rw [eq]
    have le := Finset.card_le_card (show Q∩K⊆Q from Finset.inter_subset_left)
    by_contra h
    have equal : Q∩K=Q := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have sub : Q⊆K := by rw [←equal]; exact Finset.inter_subset_right
    exact hneq (Finset.eq_of_subset_of_card_le sub (by omega)).symm
  have cross : crossTriple A A B 4 := by
    intro a ha b hb c hc
    have bd := tailFamily_cross_bound G 4 hSh hG P (by omega) (prefix_ordered 6) ![Q,Q,K] ![a,b,c]
      (by intro i; fin_cases i <;> assumption) hSmall
    have eq : commonIntersection ![a,b,c]=(a∩b)∩c := by
      ext x
      simp only [commonIntersection,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_inter]
      exact ⟨fun h=>⟨⟨h 0,h 1⟩,h 2⟩,by rintro ⟨⟨ha,hb⟩,hc⟩ i; fin_cases i <;> assumption⟩
    change 4+2*P.card≤Q.card+Q.card+K.card+(commonIntersection ![a,b,c]).card at bd
    rw [eq,hP,hQ,hkCard] at bd
    omega
  have bd := cross_product_decay Pᶜ A A B 4 (fun _ h=>tailFamily_subset_compl G P Q h)
    (fun _ h=>tailFamily_subset_compl G P Q h) (fun _ h=>tailFamily_subset_compl G P K h)
    (tail_shifted_relative G hSh P Q) (tail_shifted_relative G hSh P Q) (tail_shifted_relative G hSh P K) cross
  rw [prefix_compl_card 6 hn] at bd
  change ((A.card:ℝ)^2)*B.card≤_
  simpa [pow_two] using bd
